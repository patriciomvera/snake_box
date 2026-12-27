import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s32204 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 385069) (lf 105563719991326) (lf 385069) (lf 385069)) (node (lf 6510223439) (lf 1135023662652096558) (lf 6510223439) (lf 6510223439)) (node (lf 130307900154029) (lf 1108013062084804712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43433863536651) (lf 3375485) (lf 43433863536651) (lf 43433863536651)) (node (lf 135801968320663) (lf 136351656640566) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 936833943771676680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298276040563618513076) (lf 7305649321597894688782) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1286173) (lf 918821190502998046) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 864776895597117468) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 1130522263658627092) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238713) (lf 9076734923155465437220) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7046766631) (lf 756683905322778640) (lf 7046766631) (lf 7046766631)) (node (lf 12101460473106039095304) (lf 1134999473395974184) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906709733) (lf 1130512370469748792) (lf 15906709733) (lf 15906709733)) (lf 3457291))) (node (node (node (lf 1368201) (lf 3424597) (lf 1368201) (lf 1368201)) (node (lf 532497) (lf 112161460944936) (lf 532497) (lf 532497)) (node (lf 123159329702032) (lf 864791189248278582) (lf 123159329702032) (lf 123159329702032)) (node (lf 139654017663206) (lf 7969624018563054534664) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5435957261) (lf 711647910458277904) (lf 5435957261) (lf 5435957261)) (node (lf 11511308769138242404392) (lf 139651399532616) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12691900403601495457864) (lf 1130484879725854732) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775538391) (lf 9076734911060837531662) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10671595665) (lf 954868679756505152) (lf 10671595665) (lf 10671595665)) (node (lf 8523341855) (lf 756691601904173086) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 1130517865746268182) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050138345532) (lf 8707800052675719594040) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 128104447402149) (lf 918813493921431568) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012041) (lf 9371846801737359360040) (lf 15638012041) (lf 15638012041)) (node (lf 7449927719) (lf 972886381565771846) (lf 7449927719) (lf 7449927719)) (lf 3277079))) (node (node (node (lf 13490069641) (lf 3408225) (lf 13490069641) (lf 13490069641)) (node (lf 93091568025198314593337380) (lf 136350985551916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916693) (lf 1117004865827618892) (lf 14295916693) (lf 14295916693)) (node (lf 7852679219) (lf 7674674271766769500168) (lf 7852679219) (lf 7852679219))) (node (node (lf 82814444134824463330082835) (lf 11274838056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1007677) (lf 138552693194836) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 1130533258238197772) (lf 761931) (lf 761931)) (node (lf 9372063017957968363702) (lf 7969732112650693017622) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 319523) (lf 139646433083459) (lf 319523) (lf 319523)) (node (lf 15369674953) (lf 9150395795362336374814) (lf 15369674953) (lf 15369674953)) (node (lf 1585320401457315920) (lf 1130512369127571492) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114603713) (lf 9002983999846767853648) (lf 17114603713) (lf 17114603713))) (node (node (lf 90068884478223274941366282) (lf 900799095546380304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 7822284272944942678060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500738633) (lf 972891879123910736) (lf 66527500738633) (lf 66527500738633)) (lf 3260709))) (node (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772796951) (lf 105565196386356) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 129752774959212) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320661) (lf 7674485122781442850828) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47832446984211) (lf 14362001475) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056371) (lf 7822131141761518780444) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1044920335231418382) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 7305739405685070168100) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 30239724216359) (lf 116557896908816) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430052551) (lf 6641602578033813061672) (lf 14430052551) (lf 14430052551)) (node (lf 106994141370981130044981282) (lf 891803996086911014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 9076897092324469669996) (lf 3260675) (lf 3260675))) (node (node (lf 1062952877763674276) (lf 94568469331996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 43435743043599) (lf 1116992771199516718) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150634525732254580904) (lf 1062968269717995608) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178809)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 4362461201) (lf 116558836432926) (lf 4362461201) (lf 4362461201)) (node (lf 6510223437) (lf 7527091336166825705524) (lf 6510223437) (lf 6510223437)) (node (lf 139104127393965) (lf 1099008061853302892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593105864873607183) (lf 3473789) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 9076626847213796245654) (lf 112163071557696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1044920334828765192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040562678857908) (lf 8707601871202370748430) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478164998020038606860) (lf 1134993975838007326) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 7822338307344378200092) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1130534358286712852) (lf 16980353237) (lf 16980353237)) (node (lf 16711884985) (lf 9076843009546522525732) (lf 16711884985) (lf 16711884985))) (node (node (lf 3825541157) (lf 7527028265980833103888) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 7379508369780556333096) (lf 15638012103) (lf 15638012103)) (node (lf 16443613413) (lf 1130522266074546232) (lf 16443613413) (lf 16443613413)) (lf 3162383))) (node (node (node (lf 1630351) (lf 3424599) (lf 1630351) (lf 1630351)) (node (lf 12282405043) (lf 123156577386536) (lf 12282405043) (lf 12282405043)) (node (lf 102158438002440724053245970) (lf 9150548930943806783542) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17047609574) (lf 8781289765007005958152) (lf 17047609574) (lf 17047609574))) (node (node (lf 114908697059469) (lf 900799095143424016) (lf 114908697059469) (lf 114908697059469)) (node (lf 136901614297269) (lf 123158993305676) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043093) (lf 747682759690207244) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204444672183) (lf 8781695092272004923406) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15100797073) (lf 1135012667535679552) (lf 15100797073) (lf 15100797073)) (node (lf 12819292319) (lf 9371702681051725103134) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 1062934734277804054) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529118) (lf 8560262128882793775160) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101716168319113) (lf 1116971880478523408) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769480) (lf 9150548923247225389096) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 1044943973456347206) (lf 16040927463) (lf 16040927463)) (lf 3391773))) (node (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 12214255662) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 963886874261880910) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 7969885227341442498568) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558540946620442) (lf 138552827412566) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 1107970729880502284) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372058511608756486326) (lf 7969930271034297679894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 55528894275589) (lf 1135030259721961539) (lf 55528894275589) (lf 55528894275589)) (node (lf 15302492360) (lf 7896125284738862252062) (lf 15302492360) (lf 15302492360)) (node (lf 1843423) (lf 1130522264732368932) (lf 1843423) (lf 1843423)) (node (lf 16711950529) (lf 9003056057440805912656) (lf 16711950529) (lf 16711950529))) (node (node (lf 3020251173) (lf 9150503874056812068880) (lf 3020251173) (lf 3020251173)) (node (lf 13758980237) (lf 1144008871808450604) (lf 13758980237) (lf 13758980237)) (node (lf 7047028777) (lf 1130531063778312272) (lf 7047028777) (lf 7047028777)) (lf 3227943))) (node (node (node (lf 112711552868493) (lf 3195253) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 117659824472116) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 698139315229851656) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706483601589) (lf 7674584201973245181964) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1252047979033059346) (lf 16912449603) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9224227824150015983770) (lf 756690502392545308) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1130534357884059662) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 7674737337554715590692) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10847144912193109418018) (lf 138548129792016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1646665) (lf 774711500119310376) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 972868789379727398) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 1062952877763625100) (lf 105563585773596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100948774286038799349235726) (lf 954868679756480558) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 1130534362850115672) (lf 16040960235) (lf 16040960235)) (lf 3391803)))) (node (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 3020234769) (lf 138549069316126) (lf 3020234769) (lf 3020234769)) (node (lf 5436416017) (lf 864790089736650804) (lf 5436416017) (lf 5436416017)) (node (lf 9298226494919463764140) (lf 1108015258960576620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 123158187999296) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 1071941932593037320) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440148023) (lf 7674674275065304383502) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302559) (lf 109955994992675) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 963856087936253980) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 1130493676490096662) (lf 16980353181) (lf 16980353181)) (node (lf 1040507) (lf 7969930279830390702118) (lf 1040507) (lf 1040507))) (node (node (lf 57728185999397) (lf 9371702673355143708688) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906183) (lf 7379517376979811090472) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 1130533261190987832) (lf 16443547813) (lf 16443547813)) (lf 3424531))) (node (node (node (lf 891803995751956616) (lf 3342681) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1482805) (lf 11543101484) (lf 1482805) (lf 1482805)) (node (lf 133055269994707) (lf 954868679756595264) (lf 133055269994707) (lf 133055269994707)) (node (lf 7449944145) (lf 7674584199774221926408) (lf 7449944145) (lf 7449944145))) (node (node (lf 9731940489) (lf 79170072240144) (lf 9731940489) (lf 9731940489)) (node (lf 106115288703145) (lf 14227767374) (lf 106115288703145) (lf 106115288703145)) (node (lf 136904298930389) (lf 891797947766325260) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310421719) (lf 7674584206371291693076) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15101075613) (lf 112155421147203) (lf 15101075613) (lf 15101075613)) (node (lf 1441187619047702584) (lf 86866653462558) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 1130537656955863062) (lf 14967038111) (lf 14967038111)) (node (lf 17114783983) (lf 9002947965552190685254) (lf 17114783983) (lf 17114783983))) (node (node (lf 828755251310133384) (lf 9297969740255699828752) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7181295691) (lf 810742494416715820) (lf 7181295691) (lf 7181295691)) (node (lf 16577847527) (lf 1071965573368102982) (lf 16577847527) (lf 16577847527)) (lf 3359007))) (node (node (node (lf 42333143932939) (lf 3260771) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322458773) (lf 639022) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 1008923970718318670) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 8707800026287440527368) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12080873621) (lf 12885450816) (lf 12080873621) (lf 12080873621)) (node (lf 1548443) (lf 139653010145376) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 747682759824424974) (lf 2056413) (lf 2056413)) (node (lf 66528440393785) (lf 9076843001849941131286) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88255274414891845003001860) (lf 94567664025616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 1116979577060179998) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843409) (lf 1130533259848810532) (lf 1843409) (lf 1843409)) (node (lf 139654889996480) (lf 9076870055333542608976) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 7315234829) (lf 963849490866487312) (lf 7315234829) (lf 7315234829)) (node (lf 14027432077) (lf 918833285130780718) (lf 14027432077) (lf 14027432077)) (node (lf 128108608430249) (lf 1130534362313244752) (lf 128108608430249) (lf 128108608430249)) (lf 3195179))) (node (node (node (lf 112161729937549) (lf 3252619) (lf 112161729937549) (lf 112161729937549)) (node (lf 93696104730989123407855638) (lf 139650057355316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 738675560167014408) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641205973) (lf 7969930265536739541004) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118209782210711) (lf 900805692213452828) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 9371702679952213475356) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 738675560972320788) (lf 6510321693) (lf 6510321693)) (node (lf 16712130745) (lf 8781541981979301953572) (lf 16712130745) (lf 16712130745))) (node (node (lf 15503646887) (lf 702640711941718032) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745223) (lf 819747494782418984) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 1062940781927301158) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 7449468943) (lf 117658213859356) (lf 7449468943) (lf 7449468943)) (node (lf 1712209) (lf 109956397858862) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1108004263844298840) (lf 1941613) (lf 1941613)) (lf 3522875)))) (node (node (node (node (lf 2483134469) (lf 3408207) (lf 2483134469) (lf 2483134469)) (node (lf 368657) (lf 98967321215016) (lf 368657) (lf 368657)) (node (lf 123709085556881) (lf 9298077846437966217268) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735119) (lf 1130538762373087342) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361898505) (lf 3506559) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542185) (lf 13422411848) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769429) (lf 1107970729612066824) (lf 66526963769429) (lf 66526963769429)) (node (lf 113039213253971786519593014) (lf 7969930266636251168782) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 86441664369572064459407374) (lf 100060793167926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 9298122869240100470812) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 1130504671606538262) (lf 8523620447) (lf 8523620447)) (node (lf 2056427) (lf 8781623047872106397734) (lf 2056427) (lf 2056427))) (node (node (lf 7046766601) (lf 774698305979777040) (lf 7046766601) (lf 7046766601)) (node (lf 15638077641) (lf 9371765736944066543656) (lf 15638077641) (lf 15638077641)) (node (lf 7047274567) (lf 1130538758749208632) (lf 7047274567) (lf 7047274567)) (lf 3277077))) (node (node (node (lf 9740205152083120300036) (lf 3490139) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 31339638464533) (lf 11543363628) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200349672429731860) (lf 1144024264971239496) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 893009) (lf 7674593206973476683784) (lf 893009) (lf 893009))) (node (node (lf 936828446616682632) (lf 1143993478645571600) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1116998273120780468) (lf 16912449614) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570696) (lf 1130522263121756172) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310323383) (lf 6125057705276382412822) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 123158188507292) (lf 116553870327875) (lf 123158188507292) (lf 123158188507292)) (node (lf 614467) (lf 1134993975837835294) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 1130494776941264932) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833121) (lf 9076861042636729712710) (lf 17114833121) (lf 17114833121))) (node (node (lf 1044936279962468488) (lf 864770298527350800) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 963864884029014060) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1130537660177088582) (lf 16577781927) (lf 16577781927)) (lf 3490079))) (node (node (node (lf 42334217707533) (lf 3211625) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002839869819446395028) (lf 16643981358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1144052852273938510) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528305913909) (lf 8781695088973470040072) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116560313417877) (lf 13690830915) (lf 116560313417877) (lf 116560313417877)) (node (lf 1564827) (lf 6198817663272125448220) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 891797947900542990) (lf 2056415) (lf 2056415)) (node (lf 66528306077785) (lf 7674593222366639472676) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 125355869667493) (lf 105562780467216) (lf 125355869667493) (lf 125355869667493)) (node (lf 12027736546106405347394) (lf 9371909846634584522782) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 843811) (lf 1130537657895387172) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 9076861052532334362712) (lf 3187075) (lf 3187075))) (node (node (lf 130303739125901) (lf 9298113855443775946768) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 100060793061422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835670185) (lf 1130538760359821392) (lf 136904835670185) (lf 136904835670185)) (lf 3359031))) (node (node (node (lf 43432789811215) (lf 3424633) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669463) (lf 12214452278) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 828747552714588168) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 6051198666989325418510) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237595) (lf 1144000075715338268) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 819740897712652316) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1130504671472320532) (lf 8389369933) (lf 8389369933)) (node (lf 16712114409) (lf 8560226089090658467876) (lf 16712114409) (lf 16712114409))) (node (node (lf 22542605918217) (lf 711647911196475408) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 92364211601448) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 1130537658029604902) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 91277957943849737030778894) (lf 92369580261406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523155985) (lf 117653516173358) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315497005) (lf 1071984265065775208) (lf 7315497005) (lf 7315497005)) (lf 3506497))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 4362461225) (lf 109961766567966) (lf 4362461225) (lf 4362461225)) (node (lf 53331750412305) (lf 1144031961552699438) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 1130538761970434152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43433863667727) (lf 3391869) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010591510958326464662) (lf 138550679928886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1130517864806744072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298276040563618382004) (lf 7674584203072756809742) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 33537050976269) (lf 86866653634590) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058205) (lf 9371810766343270563868) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 1130531059751780372) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 8560262117887677497380) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31338833174537) (lf 6641584550441164013584) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535098593320968) (lf 1144006672784932904) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16443580645) (lf 936849887965347896) (lf 16443580645) (lf 16443580645)) (lf 3178765))) (node (node (node (lf 1630345) (lf 3539285) (lf 1630345) (lf 1630345)) (node (lf 3691421747) (lf 11274928168) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 9150485880549023481910) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139654017663206) (lf 6789041405042750504968) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5435957257) (lf 79167924494352) (lf 5435957257) (lf 5435957257)) (node (lf 11511308769138242388008) (lf 13690847308) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 12691900407449987481672) (lf 698140415009931276) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905775538359) (lf 8781623034677966864398) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12953313437) (lf 963875879145463872) (lf 12953313437) (lf 12953313437)) (node (lf 12953575607) (lf 7379454321087469649950) (lf 12953575607) (lf 12953575607)) (node (lf 8523604047) (lf 1130522263792844822) (lf 8523604047) (lf 8523604047)) (node (lf 16980549869) (lf 8781587028970692018232) (lf 16980549869) (lf 16980549869))) (node (node (lf 101716168335497) (lf 79170072068112) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668971721) (lf 9150503887250951602216) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 972886379418288198) (lf 7986798663) (lf 7986798663)) (lf 3293463))) (node (node (node (lf 13490266249) (lf 3440993) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593222676) (lf 138550008840236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832836821) (lf 9298113888429124780108) (lf 14832836821) (lf 14832836821)) (node (lf 16577896691) (lf 7969822176946659196936) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 376867) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 139652204838996) (lf 516147) (lf 516147)) (node (lf 778323) (lf 1071941932861472780) (lf 778323) (lf 778323)) (node (lf 9372063017957968232630) (lf 8560027923010472411158) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 352291) (lf 1008922871206674499) (lf 352291) (lf 352291)) (node (lf 15369674957) (lf 900806792127774750) (lf 15369674957) (lf 15369674957)) (node (lf 1585320401323098192) (lf 936838892849070116) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16980582625) (lf 9076770976141740277840) (lf 16980582625) (lf 16980582625))) (node (node (lf 15772000427) (lf 7896107262643771342864) (lf 15772000427) (lf 15772000427)) (node (lf 14027432139) (lf 7896107278036934131756) (lf 14027432139) (lf 14027432139)) (node (lf 57731139051561) (lf 972891876976427088) (lf 57731139051561) (lf 57731139051561)) (lf 3309861))) (node (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 109963242962996) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 698134917183275016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641320629) (lf 7969633027961332547596) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832447049751) (lf 15033172003) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 9150296715071022415900) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1130531059349127182) (lf 2056395) (lf 2056395)) (node (lf 13872496543862660726840) (lf 7674674287159932289060) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10846928735012546469922) (lf 117657408552976) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 15503794375) (lf 6715389554328785485864) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 1130512369261789222) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 1062944631225090188) (lf 10469359644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232104501263) (lf 1135007169977434158) (lf 52232104501263) (lf 52232104501263)) (node (lf 1117020816129196200) (lf 1130533263338471512) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211577)))) (node (node (node (node (lf 548875) (lf 3424585) (lf 548875) (lf 548875)) (node (lf 532527) (lf 117658348077086) (lf 532527) (lf 532527)) (node (lf 53331750395921) (lf 819754093462863924) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135037413930598604) (lf 1130537662727225452) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671497359) (lf 3506557) (lf 10671497359) (lf 10671497359)) (node (lf 9076653869361651826838) (lf 12885540928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 1130531058946473992) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 8781388847497343172622) (lf 2023543) (lf 2023543))) (node (node (lf 10537312397) (lf 1144001175226966046) (lf 10537312397) (lf 10537312397)) (node (lf 16980091037) (lf 9298077833243826683932) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 1130537656821645332) (lf 14832803997) (lf 14832803997)) (node (lf 136904835801273) (lf 9076861023945032040484) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2751766537) (lf 756683907470262288) (lf 2751766537) (lf 2751766537)) (node (lf 13490512009) (lf 8264952085320225423400) (lf 13490512009) (lf 13490512009)) (node (lf 1941733) (lf 1044936279022436408) (lf 1941733) (lf 1941733)) (lf 3211535))) (node (node (node (lf 1368215) (lf 3490135) (lf 1368215) (lf 1368215)) (node (lf 16308936883) (lf 136350717116456) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 9298122883533751631926) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663206) (lf 7674521149379438624776) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9731956873) (lf 900799095143686160) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719529) (lf 136353133035596) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709622509769) (lf 1130494775330652172) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775440087) (lf 9076861011850404134926) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15101075615) (lf 918844280247222339) (lf 15101075615) (lf 15101075615)) (node (lf 17114325175) (lf 7895981169550786134046) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 1130533258909286422) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 9076861034940148318264) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128105521160357) (lf 1134986279256440848) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 9150593959243499175976) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1130531063107223622) (lf 16577798375) (lf 16577798375)) (lf 3473693))) (node (node (node (lf 80396297311661228071944203) (lf 3539297) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 101716973625493) (lf 12885426222) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482325) (lf 1117009263874179150) (lf 16443482325) (lf 16443482325)) (node (lf 9224480056519836713138) (lf 8560181037701221892104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 12214255651) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 139652339056726) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 698140415144149006) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 8560226081394077073430) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 85771570872336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15302557896) (lf 9298077834343338311710) (lf 15302557896) (lf 15302557896)) (node (lf 15101272273) (lf 1044925283906158628) (lf 15101272273) (lf 15101272273)) (node (lf 139654890193120) (lf 9076843033735778336848) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 4094009381) (lf 9298077826646756917264) (lf 4094009381) (lf 4094009381)) (node (lf 130305886871693) (lf 9298113870836938735660) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751456828358694338600) (lf 1062963871671484496) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260711))) (node (node (node (lf 112711552966797) (lf 3228021) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415315) (lf 1130484879457419272) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 7969732107153134878732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1252047979033116695) (lf 17046683683) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4362575925) (lf 7084306414808068325404) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 1107970730014720014) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554745) (lf 7969885242734605287460) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282306727) (lf 139647641436176) (lf 12282306727) (lf 12282306727)) (node (lf 48933703852103) (lf 7895981175048344272936) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 1130522264866586662) (lf 1990887) (lf 1990887)) (lf 3416479)) (node (node (lf 3154468879) (lf 112160655638556) (lf 3154468879) (lf 3154468879)) (node (lf 100949364644900102929465358) (lf 1116998268757737518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 1098997064589541464) (lf 15906726091) (lf 15906726091)) (lf 3440955)))) (node (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 368681) (lf 139648580960286) (lf 368681) (lf 368681)) (node (lf 6510223377) (lf 7896107282434980642868) (lf 6510223377) (lf 6510223377)) (node (lf 1957999) (lf 1130538762238869612) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 3408255) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136309) (lf 136352327729216) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 1130534357481406472) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975260759) (lf 7969822180245194080270) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960965571011592206) (lf 136347495456814) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 1134992876326469660) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976408625308) (lf 747682760361295894) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072827) (lf 8560226090190170095654) (lf 2072827) (lf 2072827))) (node (node (lf 57727112224777) (lf 774698303832293392) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125705) (lf 8264961092519480180776) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876133) (lf 1071957876786708536) (lf 1876133) (lf 1876133)) (lf 3178773))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 64325255864371) (lf 105564659515436) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 1116998268757852224) (lf 1744981) (lf 1744981)) (node (lf 909417) (lf 8560027915313891016712) (lf 909417) (lf 909417))) (node (node (lf 114908697043081) (lf 954842291477438480) (lf 114908697043081) (lf 114908697043081)) (node (lf 136902151184565) (lf 14362001486) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762026697) (lf 936833944040112140) (lf 136903762026697) (lf 136903762026697)) (node (lf 140204310421687) (lf 8560027921910960783380) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 15101075601) (lf 954875276826345539) (lf 15101075601) (lf 15101075601)) (node (lf 1581247) (lf 954849988058660894) (lf 1581247) (lf 1581247)) (node (lf 17114587295) (lf 1107970730551590934) (lf 17114587295) (lf 17114587295)) (node (lf 17114783967) (lf 9076734941847163109446) (lf 17114783967) (lf 17114783967))) (node (node (lf 1044936279962468516) (lf 7379517363785671557136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302214667) (lf 864785690750468140) (lf 5302214667) (lf 5302214667)) (node (lf 16040911047) (lf 1071965571220619334) (lf 16040911047) (lf 16040911047)) (lf 3408159))) (node (node (node (lf 15944059559941) (lf 3309923) (lf 15944059559941) (lf 15944059559941)) (node (lf 6936804533563976614036) (lf 14227767342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1135024762163740750) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 8781587002582412951560) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14228357269) (lf 13422362659) (lf 14228357269) (lf 14228357269)) (node (lf 2056381) (lf 138555109113976) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1130494775464869902) (lf 1810587) (lf 1810587)) (node (lf 66528440295513) (lf 9076861016248450646038) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99517413531813) (lf 9664053264) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 1144001175227056158) (lf 56630687948871) (lf 56630687948871)) (node (lf 843877) (lf 1071946881670430756) (lf 843877) (lf 843877)) (node (lf 139654621561024) (lf 9076897076931306881104) (lf 139654621561024) (lf 139654621561024))) (node (node (lf 59926403915789) (lf 1116971880478785552) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960662733) (lf 1116991671687872558) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899593) (lf 1098992668690514000) (lf 136904835899593) (lf 136904835899593)) (lf 3457327))) (node (node (node (lf 112161730035853) (lf 3277175) (lf 112161730035853) (lf 112161730035853)) (node (lf 93696104730988573316399126) (lf 105565330604086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 1130493675550572552) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641205941) (lf 8560226075896518934540) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429905047) (lf 918820090991370268) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 774704903049543708) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1130493676355878932) (lf 6241820749) (lf 6241820749)) (node (lf 136905775456473) (lf 9002902910864219226148) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 126456052383911) (lf 6198817656675055681552) (lf 126456052383911) (lf 126456052383911)) (node (lf 48933166964745) (lf 864783491727212584) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 1130533259983028262) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 25841409253391) (lf 123155772080156) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523156041) (lf 963880277192015918) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389501029) (lf 1130538760896692312) (lf 8389501029) (lf 8389501029)) (lf 3350935)))) (node (node (node (node (lf 2483200005) (lf 3457359) (lf 2483200005) (lf 2483200005)) (node (lf 4362412049) (lf 100066832859176) (lf 4362412049) (lf 4362412049)) (node (lf 123709085524113) (lf 1116991671688085556) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523735087) (lf 1130538762775740532) (lf 8523735087) (lf 8523735087))) (node (node (lf 5435957263) (lf 3539327) (lf 5435957263) (lf 5435957263)) (node (lf 66524816023605) (lf 117661166649416) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426865737) (lf 1130538755527983112) (lf 66526426865737) (lf 66526426865737)) (node (lf 113038991888536552793096246) (lf 8560226076996030562318) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10671546511) (lf 900825483422752832) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 9371909845535072895004) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 891797948437413910) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 9076861025044543668262) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999369) (lf 819734300642885648) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027399305) (lf 900812289685913640) (lf 14027399305) (lf 14027399305)) (node (lf 7047274535) (lf 936857584546742342) (lf 7047274535) (lf 7047274535)) (lf 3326229))) (node (node (node (lf 1188989886728839172) (lf 3539291) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 64325255864357) (lf 116559775957036) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 9150548940839411433544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 860241) (lf 7969741112153366380552) (lf 860241) (lf 860241))) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (node (lf 1116994424628740264) (lf 17046683726) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1117015867454554312) (lf 1044920335097200652) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 140204310192311) (lf 6789140491931134230550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 123158188507280) (lf 117653516173347) (lf 123158188507280) (lf 123158188507280)) (node (lf 680003) (lf 1144001175226794014) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 828752501791981604) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833089) (lf 8560262142076933308496) (lf 17114833089) (lf 17114833089))) (node (node (lf 1044936279962452104) (lf 7822284257551779889168) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 1144008871808188460) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 1107994370387132486) (lf 15503777959) (lf 15503777959)) (lf 3522847))) (node (node (node (lf 42333143932933) (lf 3260777) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002857884217955877012) (lf 16912449582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254295) (lf 9372062998708729348180) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329169461) (lf 9076842994153359736840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 639011) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 6346391615862070296604) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 936833944174329870) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 7969741127546529169444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125356406538405) (lf 109960827043856) (lf 125356406538405) (lf 125356406538405)) (node (lf 12027736550504451858498) (lf 9298275992726942973982) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 876611) (lf 1130538757407031332) (lf 876611) (lf 876611)) (node (lf 3195139) (lf 8781713156148537688168) (lf 3195139) (lf 3195139))) (node (node (lf 130304812884133) (lf 9371900831738748370960) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806791) (lf 954863182198259758) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117020816129425608) (lf 1044953871208480856) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408183))) (node (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968418983) (lf 116560447045686) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 1130504670667014152) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664330421) (lf 6051207674188580175886) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253979) (lf 86865915265054) (lf 253979) (lf 253979)) (node (lf 8389107741) (lf 85767141834780) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 1130512368053829652) (lf 6241755165) (lf 6241755165)) (node (lf 16712114393) (lf 8707800041680603316260) (lf 16712114393) (lf 16712114393))) (node (node (lf 57727112241189) (lf 9150296708473952649232) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 963862685005758504) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 1107976778201088038) (lf 7315693605) (lf 7315693605)) (lf 3260681)) (node (node (lf 3154485289) (lf 94568603549726) (lf 3154485289) (lf 3154485289)) (node (lf 53331750412361) (lf 123151745400878) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792233005) (lf 1130534363923857512) (lf 68726792233005) (lf 68726792233005)) (lf 3522881))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 3154452497) (lf 112160789856286) (lf 3154452497) (lf 3154452497)) (node (lf 5436465169) (lf 1144050653250650158) (lf 5436465169) (lf 5436465169)) (node (lf 139104127590573) (lf 1071986464089030764) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448981879765196810) (lf 3416479) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 9076653869361651925158) (lf 139650191573046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 972862740790706184) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9150688575524852891828) (lf 7969732108252646506510) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 51129237020685) (lf 963857187447791646) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091061) (lf 9371846795140289593372) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 1062934734143586324) (lf 15101304989) (lf 15101304989)) (node (lf 16712016089) (lf 9076770951952484466724) (lf 16712016089) (lf 16712016089))) (node (node (lf 57728185999399) (lf 7084306408210998558736) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027399367) (lf 6715425583125804515368) (lf 14027399367) (lf 14027399367)) (node (lf 1908965) (lf 1130517868027969592) (lf 1908965) (lf 1908965)) (lf 3195149))) (node (node (node (lf 1237135) (lf 3359063) (lf 1237135) (lf 1237135)) (node (lf 3691405331) (lf 116559507521576) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 1116992771199713334) (lf 1728595) (lf 1728595)) (node (lf 16040935654) (lf 7674485120582419595272) (lf 16040935654) (lf 16040935654))) (node (node (lf 10035389073414974177288) (lf 79169333870608) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106115288719541) (lf 116561923440716) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 738675560435449868) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204444672231) (lf 9002983963562884136974) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15100797085) (lf 1008911876090257472) (lf 15100797085) (lf 15100797085)) (node (lf 12953575583) (lf 7527028273677414498334) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 1044920335768289302) (lf 6375989279) (lf 6375989279)) (node (lf 9335178535360133824700) (lf 9002947957855609290808) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 128105521160359) (lf 954842291477266448) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311039013001) (lf 963862685006020648) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 1130522267014070342) (lf 7986798631) (lf 7986798631)) (lf 3326231))) (node (node (node (lf 110512261177481) (lf 3473761) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716973740197) (lf 139649520484396) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443449557) (lf 8265105227498765598796) (lf 16443449557) (lf 16443449557)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 548910) (lf 29139004465171) (lf 29139004465171)) (node (lf 516123) (lf 123159664394326) (lf 516123) (lf 516123)) (node (lf 778315) (lf 1130534357749841932) (lf 778315) (lf 778315)) (node (lf 9150697582724241866934) (lf 7674737329858134196246) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 417827) (lf 1135023662652096579) (lf 417827) (lf 417827)) (node (lf 125358554317000) (lf 7896107270340352737310) (lf 125358554317000) (lf 125358554317000)) (node (lf 15101321433) (lf 1130517866685792292) (lf 15101321433) (lf 15101321433)) (node (lf 16980582593) (lf 8707908152260916215888) (lf 16980582593) (lf 16980582593))) (node (node (lf 15704883371) (lf 918813494055895056) (lf 15704883371) (lf 15704883371)) (node (lf 130306155323595) (lf 963864884029276204) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121032777) (lf 1130522267685158992) (lf 8121032777) (lf 8121032777)) (lf 3162407))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508519) (lf 112162266251316) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1130480481410842632) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576213) (lf 8781289767206029213708) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1252030385236402194) (lf 15033172035) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 2056363) (lf 9297870667660967264284) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1062934733740933134) (lf 1663131) (lf 1663131)) (node (lf 13872496542763149099064) (lf 7969822192339821985828) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10847144907794660253730) (lf 123154966773776) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15503909063) (lf 7084324435803647606824) (lf 15503909063) (lf 15503909063)) (node (lf 1925349) (lf 936839992360697894) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 1062952877763674252) (lf 98966515908636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 61028197523471) (lf 1144014369366392878) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117020815994978472) (lf 1071975468972752984) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3277113)))) (node (node (node (node (lf 548883) (lf 3457353) (lf 548883) (lf 548883)) (node (lf 385041) (lf 123155906297886) (lf 385041) (lf 385041)) (node (lf 5436448785) (lf 7896026217641687826484) (lf 5436448785) (lf 5436448785)) (node (lf 1135037413930598572) (lf 1108015258624950299) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10604380303) (lf 3539325) (lf 10604380303) (lf 10604380303)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1062934733338279944) (lf 53332287348821) (lf 53332287348821)) (node (lf 69827109511255) (lf 9002749776382260445198) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14832345229) (lf 954857684640227372) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 9371864809538799108124) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1130538756333289492) (lf 16980353229) (lf 16980353229)) (node (lf 9187586568371679461560) (lf 7674674288259443916838) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7046766629) (lf 9150341744470226436112) (lf 7046766629) (lf 7046766629)) (node (lf 119311039013063) (lf 9297969753449839362088) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901)) (lf 3244303))) (node (node (node (lf 1630359) (lf 3178841) (lf 1630359) (lf 1630359)) (node (lf 16308953267) (lf 138549740404776) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 9371909859828724056118) (lf 16309199059) (lf 16309199059)) (node (lf 7449976937) (lf 8559964864919107715080) (lf 7449976937) (lf 7449976937))) (node (node (lf 114908697059465) (lf 918813493921603600) (lf 114908697059465) (lf 114908697059465)) (node (lf 136902151184567) (lf 138552156323916) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043081) (lf 828747552983023628) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775440055) (lf 9076897040647423164430) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12953297041) (lf 109956397858883) (lf 12953297041) (lf 12953297041)) (node (lf 17114325151) (lf 9371720695450234617886) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 1071941933532561430) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544365527102) (lf 7969930297422576746566) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128104447385737) (lf 1143993478645399568) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 9298275998224501112872) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863)) (lf 3490077))) (node (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 13422362670) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832803989) (lf 1135023662652096590) (lf 14832803989) (lf 14832803989)) (node (lf 2007157) (lf 7969930263337716285448) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 12214362166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 136354475212896) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130485979371716622) (lf 1810643) (lf 1810643)) (node (lf 66528440393833) (lf 9076734915458884042774) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274414894044227608610) (lf 86871082516496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15302557900) (lf 9371864810638310735902) (lf 15302557900) (lf 15302557900)) (node (lf 15101272273) (lf 1130531060825522212) (lf 15101272273) (lf 15101272273)) (node (lf 139654890193088) (lf 8781713142954398154832) (lf 139654890193088) (lf 139654890193088))) (node (node (lf 3020201997) (lf 9371864802941729341456) (lf 3020201997) (lf 3020201997)) (node (lf 14832771277) (lf 819754091852234798) (lf 14832771277) (lf 14832771277)) (node (lf 136904835915977) (lf 1130533262801600592) (lf 136904835915977) (lf 136904835915977)) (lf 3309863))) (node (node (node (lf 94568470151309) (lf 3342709) (lf 94568470151309) (lf 94568470151309)) (node (lf 65425170161703) (lf 136351522422836) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748119) (lf 698140414741495816) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028053) (lf 8560027917512914272268) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282224791) (lf 17046683715) (lf 12282224791) (lf 12282224791)) (node (lf 4362575901) (lf 756690504540028956) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 1130538755930636302) (lf 6510321741) (lf 6510321741)) (node (lf 16712130793) (lf 8560181053094384680996) (lf 16712130793) (lf 16712130793))) (node (node (lf 127005875314855) (lf 5829873768000938803216) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 9371720700947792756776) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 1044926383417786406) (lf 1990891) (lf 1990891)) (lf 3449251)) (node (node (lf 3154436111) (lf 10469621788) (lf 3154436111) (lf 3154436111)) (node (lf 100949364644900102929432590) (lf 1135012667535654958) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 1130537661385048152) (lf 16040943819) (lf 16040943819)) (lf 3473723)))) (node (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 4362444817) (lf 94569274638376) (lf 4362444817) (lf 4362444817)) (node (lf 123709085556937) (lf 9150485879449511854132) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735147) (lf 1130537662861443182) (lf 8523735147) (lf 8523735147))) (node (node (lf 44531361898509) (lf 3441023) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558569) (lf 138551351017536) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882121) (lf 1098963530357309448) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975031351) (lf 9002839848374808018958) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399830) (lf 138546787147822) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 9298113862040845713436) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 1130494776001740822) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 9002947947960004640806) (lf 2089211) (lf 2089211))) (node (node (lf 3825541129) (lf 7084324422609508073488) (lf 3825541129) (lf 3825541129)) (node (lf 128106595147913) (lf 9150404808059149271080) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 1130534360702631992) (lf 1892455) (lf 1892455)) (lf 3195157))) (node (node (node (lf 1188972292932182020) (lf 3391835) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 29140480991253) (lf 109962706092076) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 1135012667535769664) (lf 64327403610133) (lf 64327403610133)) (node (lf 909393) (lf 9002749773083725561864) (lf 909393) (lf 909393))) (node (node (lf 14026940557) (lf 963849490866397200) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280873) (lf 15033172046) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454570708) (lf 1130517865075179532) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 135805995245751) (lf 7969930269934786052116) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 105563720745104) (lf 1008918473160097859) (lf 105563720745104) (lf 105563720745104)) (node (lf 1581241) (lf 963857187447619614) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 1130538756467507222) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 8560262136579375169606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1044928033423917192) (lf 819734302253563920) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 900814488306303020) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1130534361642156102) (lf 16040911015) (lf 16040911015)) (lf 3440927))) (node (node (node (lf 24740957921293) (lf 3457381) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424759972) (lf 14362001454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 1144031961552699470) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867093) (lf 9076734907762302648328) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116560313417877) (lf 13422362691) (lf 116560313417877) (lf 116560313417877)) (node (lf 1564851) (lf 139654620758136) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 828747553117241358) (lf 1827027) (lf 1827027)) (node (lf 66528440295481) (lf 6789149506826970382372) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125905692598437) (lf 98965710602256) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 9150539910550412492830) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 827459) (lf 1130534359360454692) (lf 827459) (lf 827459)) (node (lf 138555109933248) (lf 8781695132953935151192) (lf 138555109933248) (lf 138555109933248))) (node (node (lf 95119232770189) (lf 1134986279256702992) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1135006070465789998) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899561) (lf 1130537660848177232) (lf 136904835899561) (lf 136904835899561)) (lf 3195187))) (node (node (node (lf 1171471) (lf 3309943) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 747682759421771784) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641074869) (lf 9076734909961325903884) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117659959279767) (lf 85767142006812) (lf 117659959279767) (lf 117659959279767)) (node (lf 8389107765) (lf 7895981168451274506268) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 1130494775867523092) (lf 8389369941) (lf 8389369941)) (node (lf 136905775456441) (lf 9076689887159191650340) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1384489) (lf 711647909048991760) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 900812289283047464) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 1071947981182058534) (lf 7852597349) (lf 7852597349)) (lf 3383707)) (node (node (lf 34637770711055) (lf 138548935098396) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412365) (lf 112155421147182) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501005) (lf 1062977065811017832) (lf 8389501005) (lf 8389501005)) (lf 3375425)))) (node (node (node (node (lf 1171593) (lf 3342675) (lf 1171593) (lf 1171593)) (node (lf 532521) (lf 105564391079976) (lf 532521) (lf 532521)) (node (lf 123159329734856) (lf 1135006070466002996) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449731119) (lf 5239505895649074839560) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 9663963152) (lf 1140957193) (lf 1140957193)) (node (lf 11511056563710617616424) (lf 123158724870216) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 66526963769417) (lf 698136016963354636) (lf 66526963769417) (lf 66526963769417)) (node (lf 113039213249465437307715638) (lf 8781587005880947834894) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12819095695) (lf 918839882200670272) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 9372062967922403770396) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 1130512368188047382) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050675347548) (lf 7969930289725995352120) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101716168335525) (lf 864770297587679248) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638143177) (lf 8265042157312772997160) (lf 15638143177) (lf 15638143177)) (node (lf 7986864231) (lf 936857582399258694) (lf 7986864231) (lf 7986864231)) (lf 3162391))) (node (node (node (lf 1188989886728896521) (lf 3318163) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64325255864341) (lf 117659287601196) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368595) (lf 9371909869724328706120) (lf 14564368595) (lf 14564368595)) (node (lf 1657385143260479568) (lf 8560036922513145774088) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5570207763) (lf 10603749406) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120780456) (lf 117661971955796) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778333) (lf 1130531059214909452) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 7305649325995941199894) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 123158188490896) (lf 117653516173379) (lf 123158188490896) (lf 123158188490896)) (node (lf 14295867593) (lf 7527082316872943042590) (lf 14295867593) (lf 14295867593)) (node (lf 1585320401457348696) (lf 1130504672546062372) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114800353) (lf 8707836094666878156880) (lf 17114800353) (lf 17114800353))) (node (node (lf 1400875) (lf 9298023783451228373008) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802504266) (lf 7379508371979579588652) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9076870068535266164902) (lf 1107994368239648838) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789))) (node (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424645268) (lf 17046683694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 9372081013107238862932) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434528969722038816768052) (lf 9076861008551869251592) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 30238650327059) (lf 639043) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466539) (lf 711654506118758428) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 1130517865209397262) (lf 1728715) (lf 1728715)) (node (lf 66528305946681) (lf 8560036937906308562980) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 125356406571173) (lf 112159850332176) (lf 125356406571173) (lf 125356406571173)) (node (lf 12027736550504854511682) (lf 9372080983420424912926) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 942147) (lf 828753601303609382) (lf 942147) (lf 942147)) (node (lf 3219847) (lf 9076861061328427384936) (lf 3219847) (lf 3219847))) (node (node (lf 130303739076749) (lf 86871887822876) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523106831) (lf 963870381587218478) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117020816129425576) (lf 1044953869060997208) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424567))) (node (node (node (lf 25840603750411) (lf 3187075) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968418967) (lf 117659958689846) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 891797947497889800) (lf 135804116066455) (lf 135804116066455)) (node (lf 134705544077493) (lf 6125057700878335901710) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1286299) (lf 864777994370547742) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 963856087935991836) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 936833944576983060) (lf 8389369885) (lf 8389369885)) (node (lf 16712114361) (lf 8781587017975575740452) (lf 16712114361) (lf 16712114361))) (node (node (lf 3825541159) (lf 9371657637358869921808) (lf 3825541159) (lf 3825541159)) (node (lf 57730333745161) (lf 1008898681950552104) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 1130538757541249062) (lf 7852564517) (lf 7852564517)) (lf 3293449)) (node (node (lf 4362461229) (lf 10603577374) (lf 4362461229) (lf 4362461229)) (node (lf 5436465225) (lf 136347495546926) (lf 5436465225) (lf 5436465225)) (node (lf 139104127639757) (lf 1099005862830047336) (lf 139104127639757) (lf 139104127639757)) (lf 3547567))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 385065) (lf 10603839518) (lf 385065) (lf 385065)) (node (lf 5436448841) (lf 7379517383576880857140) (lf 5436448841) (lf 5436448841)) (node (lf 130307497500845) (lf 1130534364192292972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961593105863934074890) (lf 3441021) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1130522262853320712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 8560027918612425900046) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164998020038606868) (lf 1116979577060089886) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12684992669) (lf 918820091125661724) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 1071941933398343700) (lf 14832804045) (lf 14832804045)) (node (lf 16712016057) (lf 8707908128071660404772) (lf 16712016057) (lf 16712016057))) (node (node (lf 57727112241161) (lf 7379454313390888255504) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270279) (lf 7084360464600666636328) (lf 14564270279) (lf 14564270279)) (node (lf 15638241445) (lf 972878684984377400) (lf 15638241445) (lf 15638241445)) (lf 3244301))) (node (node (node (lf 1368207) (lf 3408215) (lf 1368207) (lf 1368207)) (node (lf 92487031301390908245950482) (lf 117659019165736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 9298113876334496874550) (lf 5839167571) (lf 5839167571)) (node (lf 17047609578) (lf 7969633025762309292040) (lf 17047609578) (lf 17047609578))) (node (node (lf 9731956877) (lf 864770297789153296) (lf 9731956877) (lf 9731956877)) (node (lf 101717107974313) (lf 117661435084876) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441764553) (lf 1130493675819008012) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204444672215) (lf 9076770939857856561166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12953313425) (lf 1116998268757762112) (lf 12953313425) (lf 12953313425)) (node (lf 17114341567) (lf 9150341752166807830558) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 1130531059885998102) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 9076734934150581715000) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402121) (lf 963849490866225168) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 1116985074618318888) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 1044943975603830854) (lf 6912794663) (lf 6912794663)) (lf 3375389))) (node (node (node (lf 109962438246537) (lf 3490145) (lf 109962438246537) (lf 109962438246537)) (node (lf 99517816152213) (lf 12080021550) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368533) (lf 9371909871923351961676) (lf 14564368533) (lf 14564368533)) (node (lf 16577880243) (lf 7674737322161552801800) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509587) (lf 12080021539) (lf 46731190509587) (lf 46731190509587)) (node (lf 1007679) (lf 136353804124246) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 1130537656284774412) (lf 680011) (lf 680011)) (node (lf 9372063017957162926262) (lf 8560181045397803286550) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1351717) (lf 1135024762163740739) (lf 1351717) (lf 1351717)) (node (lf 14228750536) (lf 918821190637289502) (lf 14228750536) (lf 14228750536)) (node (lf 15101321425) (lf 972867689868099620) (lf 15101321425) (lf 15101321425)) (node (lf 16980385985) (lf 8781695128555888640080) (lf 16980385985) (lf 16980385985))) (node (node (lf 1417261) (lf 7822338300747308433424) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 1135001672419491884) (lf 15906480331) (lf 15906480331)) (node (lf 8121032745) (lf 1044949473161969744) (lf 8121032745) (lf 8121032745)) (lf 3211559))) (node (node (node (lf 112710479126669) (lf 3178869) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508503) (lf 12080234548) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 698136016694919176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 7305649320498383061004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1252047977422446610) (lf 16643981379) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 2056347) (lf 9371657643955939688476) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1071941932995690510) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16712130805) (lf 8560118002699601379364) (lf 16712130805) (lf 16712130805))) (node (node (lf 10847144912192706764834) (lf 136349106503696) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 126458200129735) (lf 7379472340983537303592) (lf 126458200129735) (lf 126458200129735)) (node (lf 1990885) (lf 1130517866820010022) (lf 1990885) (lf 1990885)) (lf 3326211)) (node (node (lf 8707709974640019669132) (lf 100066027552796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 918839882200645678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976939) (lf 1071975466825269336) (lf 7449976939) (lf 7449976939)) (lf 3359035)))) (node (node (node (node (lf 9518817198302440800260) (lf 3375437) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 4362444841) (lf 136350046027806) (lf 4362444841) (lf 4362444841)) (node (lf 6510223433) (lf 7527136372163099492404) (lf 6510223433) (lf 6510223433)) (node (lf 1067481769849749676) (lf 1108015261108060268) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 1130533257969762312) (lf 66526426882133) (lf 66526426882133)) (node (lf 69827109511223) (lf 9076536752677232869390) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414155484147122316) (lf 98959536537635) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 954848888547295260) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 738675561106538518) (lf 14832738461) (lf 14832738461)) (node (lf 1024123) (lf 8560118003799113007142) (lf 1024123) (lf 1024123))) (node (node (lf 31338833158153) (lf 9297915697060171284496) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 9371756729744811786280) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007269) (lf 1062950677531951160) (lf 2007269) (lf 2007269)) (lf 3457297))) (node (node (node (lf 1630375) (lf 3277145) (lf 1630375) (lf 1630375)) (node (lf 133053122248883) (lf 139649252048936) (lf 133053122248883) (lf 133053122248883)) (node (lf 16309215443) (lf 918839882334961728) (lf 16309215443) (lf 16309215443)) (node (lf 909421) (lf 6789140484234552836104) (lf 909421) (lf 909421))) (node (node (lf 14026940559) (lf 79170071978000) (lf 14026940559) (lf 14026940559)) (node (lf 136901614297257) (lf 139651667968076) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709622493385) (lf 1130504670935449612) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775308983) (lf 7305649324896429572116) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15100780689) (lf 1135017065582231619) (lf 15100780689) (lf 15100780689)) (node (lf 1581121) (lf 819741997224280094) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 1130534358420930582) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 8560226107782356140102) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128105521160329) (lf 7822230214356251344912) (lf 128105521160329) (lf 128105521160329)) (node (lf 5167996939) (lf 9372062974519473537064) (lf 5167996939) (lf 5167996939)) (node (lf 15638257831) (lf 1130533262130511942) (lf 15638257831) (lf 15638257831)) (lf 3522845))) (node (node (node (lf 15944059559947) (lf 3195235) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025301) (lf 13690830894) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 1144030862041055310) (lf 16443416725) (lf 16443416725)) (node (lf 68727597867123) (lf 8560226073697495678984) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117110136348821) (lf 12885426211) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548459) (lf 138553498501216) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 738675560569667598) (lf 1810635) (lf 1810635)) (node (lf 66528440393817) (lf 8560262110191096102934) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88255274378863047984037892) (lf 92368640737296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 963857187447881758) (lf 1630279) (lf 1630279)) (node (lf 1843417) (lf 1062939682415673380) (lf 1843417) (lf 1843417)) (node (lf 1144052860462039232) (lf 9076861048134287851600) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 7315234853) (lf 954842291477528592) (lf 7315234853) (lf 7315234853)) (node (lf 15906513101) (lf 864790088797028398) (lf 15906513101) (lf 15906513101)) (node (lf 136904835915945) (lf 1071971070926241872) (lf 136904835915945) (lf 136904835915945)) (lf 3326247))) (node (node (node (lf 112160656195725) (lf 3162487) (lf 112160656195725) (lf 112160656195725)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653084887) (lf 1130485978969063432) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104933028021) (lf 7674674273965792755724) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429708439) (lf 711654507528044572) (lf 14429708439) (lf 14429708439)) (node (lf 8389140541) (lf 9150341751067296202780) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 1130485979774369812) (lf 8389402717) (lf 8389402717)) (node (lf 16712130777) (lf 8707755005684329529380) (lf 16712130777) (lf 16712130777))) (node (node (lf 15503532199) (lf 6198808649475800924176) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453641) (lf 810740295393460264) (lf 44535120453641) (lf 44535120453641)) (node (lf 133056612319460) (lf 1130531060959739942) (lf 133056612319460) (lf 133056612319460)) (lf 3482023)) (node (node (lf 7449468967) (lf 116558702215196) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644899552838074382) (lf 1144019866924613678) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 1108004265991782488) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506491)))) (node (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 532525) (lf 11274666024) (lf 532525) (lf 532525)) (node (lf 114912724066449) (lf 9371846808334429126708) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523735143) (lf 1108016360619688046) (lf 8523735143) (lf 8523735143))) (node (node (lf 1140973577) (lf 3473791) (lf 1140973577) (lf 1140973577)) (node (lf 66524816023607) (lf 139650862661696) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287332425) (lf 1130537656016338952) (lf 53332287332425) (lf 53332287332425)) (node (lf 65427854778423) (lf 9076626824669780443150) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10551960982613777399822) (lf 864790088998453300) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 9371900838335818137628) (lf 4228309039) (lf 4228309039)) (node (lf 6510338127) (lf 828747553654112278) (lf 6510338127) (lf 6510338127)) (node (lf 2056435) (lf 8560262118987189125158) (lf 2056435) (lf 2056435))) (node (node (lf 7046897705) (lf 7527046280379342618640) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 9297978760649094119464) (lf 14564335817) (lf 14564335817)) (node (lf 7986815079) (lf 1130537659237564472) (lf 7986815079) (lf 7986815079)) (lf 3227925))) (node (node (node (lf 1188989885118226436) (lf 3440987) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 64324987412501) (lf 112161729380396) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262711230546) (lf 9298113881832055013440) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 893033) (lf 6789149491433807593480) (lf 893033) (lf 893033))) (node (node (lf 14026940553) (lf 1134986279256612880) (lf 14026940553) (lf 14026940553)) (node (lf 136902151184553) (lf 16643981390) (lf 136902151184553) (lf 136902151184553)) (node (lf 1117012018962530504) (lf 972862741059141644) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 140204310323415) (lf 9076861015148939018260) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 123155906789520) (lf 1135019264605519939) (lf 123155906789520) (lf 123155906789520)) (node (lf 581699) (lf 1116979577059917854) (lf 581699) (lf 581699)) (node (lf 53332555800657) (lf 747687708499165220) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114833145) (lf 9076843028238220197958) (lf 17114833145) (lf 17114833145))) (node (node (lf 8560118005452542083208) (lf 7379562399781945344016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15705145547) (lf 94563234857004) (lf 15705145547) (lf 15705145547)) (node (lf 16577781959) (lf 1098987168984891462) (lf 16577781959) (lf 16577781959)) (lf 3473695))) (node (node (node (lf 42333143965709) (lf 3178857) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424759956) (lf 15033172014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254343) (lf 1144050653250650190) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727597867061) (lf 8560262102494514708488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14228553877) (lf 13690830883) (lf 14228553877) (lf 14228553877)) (node (lf 1564843) (lf 139654889193596) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1130504671069667342) (lf 1827019) (lf 1827019)) (node (lf 66528440164409) (lf 7305658340891777351716) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 125906229502117) (lf 100065222246416) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512367419458) (lf 9298113863140357341214) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 843843) (lf 1098968479434702884) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 9076843038133824847960) (lf 3162371) (lf 3162371))) (node (node (lf 130303739125925) (lf 1143993478645661712) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906480269) (lf 900819985864507438) (lf 15906480269) (lf 15906480269)) (node (lf 128108474212521) (lf 1107999867945271376) (lf 128108474212521) (lf 128108474212521)) (lf 3391797))) (node (node (node (lf 25840603766799) (lf 3342711) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 112162400469046) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 1130494775062216712) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461525) (lf 9076861010750892507148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 1134992876326379548) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 9297933718055750565916) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 828747553519894548) (lf 6241820701) (lf 6241820701)) (node (lf 136905775325369) (lf 7969930278730879074340) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2751782949) (lf 7379409277394614468624) (lf 2751782949) (lf 2751782949)) (node (lf 57730333810761) (lf 918826688060964904) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258149) (lf 1130534359494672422) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 1135019264605519918) (lf 5436465229) (lf 5436465229)) (node (lf 8389500973) (lf 1130533264412213352) (lf 8389500973) (lf 8389500973)) (lf 3408193)))) (node (node (node (node (lf 1237129) (lf 3391829) (lf 1237129) (lf 1237129)) (node (lf 335889) (lf 109962437656616) (lf 335889) (lf 335889)) (node (lf 123159329734800) (lf 9372062981116543303732) (lf 123159329734800) (lf 123159329734800)) (node (lf 69826438094895) (lf 7674476113383164837896) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 44531361882121) (lf 9664225296) (lf 44531361882121) (lf 44531361882121)) (node (lf 11511308765289750364200) (lf 136352864600136) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12691900407449987498068) (lf 698139315498287116) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 140204444672243) (lf 9002947934765865107470) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8191210140077751713934) (lf 105558351306816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 6346436652957855711262) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 936833944711200790) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675216444) (lf 8560226100085774745656) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 92919941079177) (lf 900799095143514128) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270217) (lf 9150485872852442087464) (lf 14564270217) (lf 14564270217)) (node (lf 7449927751) (lf 1130517868967493702) (lf 7449927751) (lf 7449927751)) (lf 3211543))) (node (node (node (lf 11342585993) (lf 3375457) (lf 11342585993) (lf 11342585993)) (node (lf 64324987297813) (lf 123156845821996) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416787) (lf 9372062992111659581512) (lf 16443416787) (lf 16443416787)) (node (lf 7986913395) (lf 9002758780282980319240) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422740499) (lf 11274616867) (lf 3422740499) (lf 3422740499)) (node (lf 499739) (lf 136353669906516) (lf 499739) (lf 499739)) (node (lf 761939) (lf 1062934733606715404) (lf 761939) (lf 761939)) (node (lf 9372063017957968363734) (lf 7674584207470803320854) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 303139) (lf 138546787237955) (lf 303139) (lf 303139)) (node (lf 15369609417) (lf 7822230222052832739358) (lf 15369609417) (lf 15369609417)) (node (lf 1585320401457348688) (lf 891802896575283236) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114800321) (lf 8781623070961850581072) (lf 17114800321) (lf 17114800321))) (node (node (lf 3154485291) (lf 7527172381168909221904) (lf 3154485291) (lf 3154485291)) (node (lf 12249052440094493458444) (lf 864785691690139692) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1908841) (lf 1130538759688732742) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 85221278965768) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028083) (lf 6789041407241773760524) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 47830836371475) (lf 14227767363) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466523) (lf 711654508266242076) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 972862741193359374) (lf 2056403) (lf 2056403)) (node (lf 66527500640313) (lf 9002758795676143108132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1368103) (lf 9664315408) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 774711497971826728) (lf 127008023060679) (lf 127008023060679)) (node (lf 548899) (lf 1130504672680280102) (lf 548899) (lf 548899)) (node (lf 3227907) (lf 9076870070726705397868) (lf 3227907) (lf 3227907))) (node (node (lf 846771849111306380) (lf 92369446043676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028331806735) (lf 1008906378532012078) (lf 61028331806735) (lf 61028331806735)) (node (lf 1049465172316979368) (lf 1130531064315183192) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522871))) (node (node (node (lf 43432789794827) (lf 3219847) (lf 43432789794827) (lf 43432789794827)) (node (lf 135802505322663) (lf 123157516910646) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 1130512367248523272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040563618513108) (lf 6789140487533087719438) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302683) (lf 900806791725080606) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 1144000075715166236) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1130517865612050452) (lf 15101305045) (lf 15101305045)) (node (lf 136905641238745) (lf 9002947946860493013028) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2751782921) (lf 6346436645261274316816) (lf 2751782921) (lf 2751782921)) (node (lf 12101532535098593321030) (lf 1116985074618056744) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 13134604257418583777316) (lf 891813891691561016) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3326217)) (node (node (lf 3154485265) (lf 98966650126366) (lf 3154485265) (lf 3154485265)) (node (lf 44535523123217) (lf 139646433083438) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p32204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x213c2b050c7907a21d2437c87d10dd43162c285e0a1870cdc22c835b0ffe201443e88610eee1e8401b800301d143061c485dea04f169481350bf8bd2183a85ec3890bb542ee2f48624a173190c391867ea16f1bb478050b58c4a3bf2859c1410b4e059a858c20b14b142b600990aca15f16a431250ad9d6242ae2238585073a0d2a84ec14104c6059c84e87c4a15307b40b250a78d960cdc36b86dd007a3c0477f877f0efa16ac32187f3107a20243e6909f1db242841408ebf08b20d6c2cf90a59dfa428e3988626a1430cdc362903308a63bf42cf835aa13f0cdc0a085a702ce0d6c12f84530d89427643e87770079426e403907f02c9426608580d2a12f0cdc2d1845706b5425631f869aa12702ec072505184c61b6c11e8ff520a142462c7908f888a0d2a846c02b004a3b64741814100f60592845c777007542260859084a10f06dc50f5085888e034a841c54f096942062a784b8a0ff20f43e64fa18b621cc47d09032a0b715cc2e544718b623e84364446d88e211b4273400580563b640168ee90b4e00947418001000a001c0f6905b02ca04443e787f310120d6c229845701ea09e4780507d83de059283dce8320f3046c07a44d58e621b0a243c38b0695121624284d5090d41de2158482a0eb190c2c7856ea0e7163c2229004a0e3042c037506f84de4142836c015002239a2835c33706b6039c834d0491009419e2d1846106b54196821885d00760a2e41e877c85130a2416a828aa0c7160c37f85e0a0c3160c38085e0a0bf01240074ff7827e3fda82ec67f04561a0a828c14120a1416e0a081ed02ca021482cc7c920af21c43c650558282060c0b29053a03200ea828c59b02cd413e32186eb0d8941360a080bb04c6059c825c0e90f96412643087a084bb06bc1d3804684b309741668258a08f14c4241504587321a262c285da8d071a242b38682a08716642e550418b2605727a4c44109cd3c9632186809e3f3c9478f8f491e7540f6202903c9e3f3c9478f4f498dba3d2281fcf1f1e4618b4790503d80f6187474e4f3d9e7e3cec3168f3c9e831fcc42f414f827e00640e9814e9e4b3c947a086db1e393c9636f86d91e4940ee06782568d8f1c54389874e8d871b0c2b586c6a07313fc280834c8fe30b243fe87f0a06f22543eec87b0fb940d6348868d150940ce2d887310d8140c603781e8a05f1b0435f8281090140b607e806e90d3200443f8868a057408c814d0110079409e1328166a04b169c811c33706b1408619b835aa03f08a4174501d85a20b8c0ef501b8b6a15ba80cc6290eed40061b79000936307b44d149afa03226c432a89aea033195c32c89d8a02f10f480247bf80721efc43f8778a01f18a442b5001a002403c01c5015866e0d64809c03920231ffc807c87d0eed40361bd836d18fd402e2008413131540266cb82391a15401e21b8887104321ec4105005873e0d2a801c56f0e2e19142735001866e05043e287ff02ce1a441ad48838b5217723b5c8830ed6210429e487985da0cc23b6c76d10f10d5619b83549fff1ef47fec87d0ffd2e461328b909ff704fc0a74ff98b52176a7fbc2390aee006c0a84ff5853e1f1443e87e09fe703ec18e8083022d3fc633b86650add3fbe388868d0e513fb617c85fb0e413fae42388490ff13fa638985090cda1c927f3c4671f561ed27f2c0f90a7a10d40834fe38b2209340d4815a8ebb003c3ae875a9fc317b41db4fdf8a7e1cb47eec88f107d3f6e2c381a10bbd3f662bb814e9faf285c30f8a2e9fab04ec28281349fa708b41744fd18a0e0f627e7c6750e193f3611482849f97113c06b4f279f963c7478f86d31e4d3f2e7e58f3b0dae3d2a7e5c6df0daa3d0a3f1cfc30fc51d8e3b1882f09411cd638a87348fcb21843f24fc98856139a3cac87f0f293f1e6748ce709cd3f162c983489f8721fc3df4fc1823602323cdc25101ad1da63b4879a9f5b218441747b19f5a1ec27ddcfbb0f613efe1f48f7d8ede1eda3bac7750f611c76387871c90373df440d4fbd940204944f44817902e3eee448883e9f7304ac09889dc9f6f3ebc29f478790e21e1a7dac891102d1e6643087989f6720fc412c89110493ec63d488408edf1dbc40d47758eea20fc29f4faf9ef221027d6c891110120ae424882a9f571db44144fa994262a5c09189f69f4f1b9413286e09f4b195c17a871e8bcb16ac2ed45e38bc6158c2f24fa38ad63e862b686209f3f158c2b286209f3b1dc44454f9b8b621b02431c76f10c53e2617b8f889f33223c4404f978e22148c30c87289f270bcc7c94f958e260c2430487249ee71c3c7b94f938e1e13f432b871e9f233e141984f8f8fee1ea644287a89f1b054c18081de8faf22143eb4f8b818619342284f8989fa17dc3904f8781f213f40834f859ef21fda7c1c9c1010625da7c0c6911eff088c1384f7389fa1c7a426c58f069518a643e87c48c4f189c2b486288ff701e47b947738ee61fea3acc759109a15827bec865112d1f4e43287d29ef710ac2284f79910a220a7b9c7111ee53dde3fa8f7591221ec27b9c52501f61864190872d022e3dc644c87b990921ee2447c891111d3dbe02681e49edb0c040f04f6b911e22443fa47ad8a2e146c5a847718ee21eb27b4c4011ecf145c29f4f6581f213c417681068a8703ec28d8313022915062a184bd0a813d8e20084091881) (ReplayFast.packedGroup 6 0xda477c83731dee1c2c37986ff0b0a42ac1a58ee31e023bfc7588259095208f48258a691db211843c6c02b1d7d03ae0758e310f1a1f8477c478d9dd203ac71880211db2169c00e8e83003e3afc19b8ef91dc605f488587cf0fe620243c685a90b563bf478083e508c20d72004c0211db2007c75f8ee9000a0da477c858506920d2c1dc80088f1b03ac71880211db2007c75f8ee304c63ba42d3801d1d060cdc77c817d22161f3c3f9880910ee21c4780846106ba0f9477e878d0b063e7c77f87270c7e1b4434c48719df21e342c08efb0c5e3bf43988f9e8f1b00141b485db1df103ae774800506d23be46a28d4306e63bdc2c290ab06920d2c7588507087a03ac2ca85af0b5216ac76c8efd1e0205040bf81ef0f42059475f87c9004a21c4741878d012e0f9404380491cd20f242a2504b847a1b447fac183106309947fa90268f1321f43c447e1835e00141b485e31df11e8605d849e8a8b11b42a284e6893f09bc230904b216503ae0028ef90b0a0da42ed400982fa10cc2d3826308b2442c82687c70f9e1f143e58eb110fe1fcc43e8861089e1e1441887e10f423bfc07480eb0dba000c0048111093e0a8429a832f027604e404780b102020184734486d8f9e19743f9886c8fcf22443f382c8800b3be4002802f005a008c0148ed91d7e38c47418141214e1d6c365870b0dea1c0477b8f011dfe09bc2d2845b0c7e1a6c439887710c21fcc3e5877b0f4a05a407480eb000601dc01b50a7805e00a474180231c6200b485350ad8b5a0d9a854c5d50add429e76c8ee303063afc13180e68eb716b485e40e78282025c0f6803d2032058a002cef91dd2039c002801f00423afc76c875b0b4e1b2c38586f50e023bdc7808eff08b2425c31f8a6384de431a3adc0211db2007474181ed003e3afc2d38141035e0cdc3ad8ef708b20d6c403883d0f9a05a41378f0111a716ac862475b80423b6400e8e8303da007c75f85a7028206bc1d3825d011e02c4734875b1d6244040b4876784be0cd415e475b8176005c3b340059df2039c3838ef914c600947418ee90eb63b642d38e3101ce234c77b80251d0605fc04b800520a7414c83148d39dd242b446985a7213f1df441e87cd20c705040bf90a894c71d6c75f8ee91db2169c71880e7066e298c77b845906b6201c3ff883d10fa1f343bb90631dd2169c0a08e3102fe287c01d8165007a004c83681ff1d62434450a833d00d6034a831c33706b61ffc43e877702ea00ec01e8003002641b4047906b1d62044408590ed01a1298e7748e310eb63b6475f8a6302fe0e7450f4a63a15a169c0a0817521be00ec780877f0efa16ac3f9883d10121f340b2909f0ada07bc85a475b9c6200ac75f875b1dee009c74180e7034a16bc774809702e6097c13b90c31e011d6e07390ad004e3a0c0158ebf034a16bc7748097066e00dc3bf87f31012419c780827702e5039e77480e700423b642d38ee3003e3afc19b875b1dee116487b482f82fa442a3adc021003a0e9c76c8e8303da2932073cee31dd238c43ad8ef701ce3b640c190e71e021bb47718e310eb63bdc76c90551d7e0094741882f011e298c009906d1d624264085844f00de3bfc19e86dd153d415622c910c905f3b8c718875b1dee3b640c190a7036228aa073cee31c623ba43ad802b004e3afc74180e7012e3ba477b8e31221e42da073ce31004e3a0c04b8ee91c621d6c77b802b1d7e116477180e7002641b4758810b01a610cc2278eff0dba12844178861032a432a073cee91c621d6c77b802b1d7e11640138e831dc600dc07390550b5e439282ac02b1d7e05d40b590a7150242c44b380dd1526049c507475b9dc61d6c01580251db23a0c8568a638b4e07b482a475ba15a3b8c19b8ebf22223b643ad86cb0de61bfc7808eff0b46118413390670c7e431a3adc0271d063afc3ad8097088e034c1ce895b025e12ea3adc0271d0642b43ad88d3812e00da3cec59f07ca408a3adc3370ef21dfc3bb887f0fe621f43ad88090f3a419c780839d11a5039e3bb887d0f3a1dfc3f988090ef221fc3ad833706b6039c1ab855900fe003a469ceb10176009c74185af11a6298c00790630c8605ac3628a4d08a601f4073511581064052889c56d0c49443619b8183221944460c1803b2032442a887c267218544362d391032217098c8595109a0b2021a883d0270c7e1a6c86487cea20b1abc14450f784c643da531ceb11dc63bfc12c823d14c5417e35784848ecf169c0a08337009207b482f87670eca1d6c3f9883d10fe20243e6878b06b605a40718084a20741fc1ad51018b4e0cdc3e787f310120d6c22984b7888e12da87fc08721fb415c40150fb89ba135c23f50f982fa287a87bc35b100e20f43e6817d216543d60f68b74a1e716bc0d390c587424312878c87d0f3943be1318166a18f201c863869aa1db0ac409a50eb88ee09e407a50e984f20af2873d09720fe409e0a09026a1cb16142ee50e3817603a2870c10b0269437e19b826f20ce4376859907fa0fe201a86dc581071243661eb8348a1af027473480131d620f5c86850d58792139a85ec5852179434e2d3833704be09e48598ebf0f9e11643f9880906b515162a284b8a1a3023c83850cf8b5e1772866c62104ff1a7c2b7427b84f609fc174429d84620a72865c77b0079430e2d190c2a1931fcc43b484f90fe)) (q (ReplayFast.packedGroup 6 0x3b6450c8599066e0024381878d9d7e11643c6835a8e071e947808279000a0dc42cc833700121c0c41e880720960d6a3d2c009000a0dc42cc90970f1b201c41e87038f9a2a7c0a0818114560594022820d12cd127e774816714323ac424f86458de23c0224fc00506e2115c84b87ff10fa20b425084350dfa3bfa0b3c00502ce17140048ef7000a3ba48398eff1432428476c8eb10b32127c00f8ebf0176151478086f70f89151631f846104de1e9224fc0051dee3ba40b383691432428476c8eb102ea151475f80bb093e19122a2c009000a35146a187090c6e3bec2c59017200a0d2422183c70a89059e50c8ef721423b640028ee902ce1c0c75f878d0302420c0044a638b623a0a3c6c00502ea1e32381c6cb1dee00143818eff0d9a3c0413c847720511c0e00490731ded059e50c90a11db23ba48528ebf1dee059c38187c500091c0e0028599066e1bdc3818f011dfe18fc2308a6320cd1f160c08a2a82cf00240ba81671d7e437c78086f7073e2a7a0b3c175028200142cc8337215a3bfc2ba904310ae21f43e287ff02ce05941ad825f03da114c83d50ada0e6002250ccee914323bdc7718eb1000a16648508ed9030a429475f84592099429600f8008a0a3061482847a581d21a6c86487a494333ac47718009000a41cc77f823d04b216fc8508ed9030a06cc50c50a18042002284dca6921330d44533508d830a1b54813900f0b95420e1cf8a1e90031d74400508184ee41f62dc8172a0db1c24840504f9082207e442881e8efb0cdc3be4f498b7209dc827444d889a3d22819c14102cd3f7e0a0859b21dd3bf60a0879d03ee426a77cc5b121753a0e39886be9c63024401c4871a0663f7a417c10b01a120a62ba86d9208500267188009105200141be8199105e21c43e24e69805e06d242fc013007520a60028e310012122c2df8ee9075220a40da800503320df450f4829800a0df477c90971df91df622c835a80133bdc3be870900110aee0a0907c80131df415d8ef7001238c400281991dc620a423984751e023afc1338a1b005e4412414c2bb1dee38c442f8eb1070e00b47718005033220a475f485f85763bdc1c384470696158c1b3477d85763bdc0048e310efa0da442f84731e0200140cc8a2b0d9a3bfc2a784450975217e77b877d06d24202417c005005e00a476c847b1d0520a6002802f21223b648288efe8efb0aec77b80091c6200140cc8387143d12d623184c9105221ec41b447b8b36418a15dcef7057638c477484b50d9600141ba8199002641942ba847a896b3bdc7188ee9057600141ba81991d621bbc7808447213239a4836809d00721dfc3f9885f0efa11ee37d8efe86b3027401c42bb9c623ba400283750b320cdc004819905763b6423d8ee306b2114c1ad8807107a1f343b390b286b311ec7718ee9000a38c41ba8009033220bc75f84b51d62004c8508f0106b21df477f844521051df62ba86cd20850d6600283750b320cdc0cc885710ba21f441e87c50ffe1df41ac908d0071428619a90e8896b20bc75f847b1dc60aec76c8ee91c6200141ba85990332111c25a80d301ae093c77f857521423c04366904310ae21f43e29063004a3a0a850c12521d520be15d8ed91dd238c4002819906ea1e3686f86459e0218cc852447b9c6200240028199000a28ac36d86d51dfe3c042c78445217220ba15dc0051dd2166419b8e3106ea42b43c690a11dc63ba4718800506ea0cdc0048ef920ce3c042dc827705760af4361904f0d8a0bf42b386470c8a11ec12d50ad88a63be41ad50a19dd238c400490ad1d7e00141ba81991df228ac36d86d51dfe3c0432185b905024282856c00506ea0cdc77c90671dfb3c042dc80050c6e18cc77d8efd214f17a43988620a07317ac2734009800a16fc0dd8709000a16fc0da878d00120e1c00483691c6200142df81bb036a3ba419b85991df2419c1ad8f0108a609dc814447b800a166419b8ef906b6114c6a28d43088e12d41a6852b2072139c1e3882e801338c400285bf037606d4004825f214e11ea7a0cf410efd429e00283370b320dd477c906706b63c04825c45320531b0c3988fdf8c663bf277cc00506ea06643ff887190fa1ddc01d803d21ae20be31b8efa8013002423dc02f1dd100260028199066e0dd453a827705563c045438a4d20ce08248144005801220bc23d80051df221c437a8f010b4a050413787011dfe18fc365870b1dee116c34d887310c21f2c0b3800902fe008c7184877a03200d2438cef90eb60022417c02d1d7d1f8604b803488f700240178ed888f3141c22840058012008c3f08ed91dc6002400283691df238c40c18871005a3afc13184791e0216943828ef708b620bc8268eff1d621614227834a88f321c477c80090b5a00141b48d451a8616141a583490a0e21dc23c847b0d42139c7cfc3b50add21de0048ef9000a0da4856487190e2161477c487180121f8477c85ad000a0da40d885e0905f060c2d286d1220d1f86017800881d714647ef40099df23ba407586cb0fc238c400f8021003a3afc76c8e830282169c0048ee30e161bd43808ef71e023bfc22c826f0c7e1a6c43988610f9607b40b440098fc238c441780091ded20be3f08e3100423b6400f8ebf04c63ba42d380eb0d963be437986ff1e023bfc230863f0d3621cc43087cb105d1f860758ee9000a) (ReplayFast.packedGroup 6 0xf747de8a1e9d8739ac023808f17363ef476d8a9b1dca350c7ec880901c6127c0f681689cf3008c25b801f000a3f6c04d8e6b02ea27040588e7915363b0c76dc63b1db93b0e78380e31fb139e67768ed71cce166c0248eae9cd73af41ee8ec2912312dc54c488583da059225bc4b7110a008473e4885896e39ac0028885112239e4760c70b0bc539e625b80051cd6221401190ab1cf241cc7468e811cfe096411e909a9123007c25b8e7b000a39ac4428023215639e48398e8d1d02169c0ba81af1cfe096411e9099209922160118f72896f008425b487b8b4e07b4442475fa0ca021a37bc585069112de25b8f031cd512de0118e6b003e00147f78edb02823b947748047011e22447c48eeb01623b047de804903da060419b83dd010e415c40187c906ba05a423080e11e121d7c37b8017096e21ea775c047011e3b9477580049123011c76d8891011e3b94775c0b11dd53ba601180051db605d47744eeb9d8201247754ee99de601247748ec09de73b9404d8eeb87fa3aba772c59b0b4e3bb276dced706da3b72760ce6d06da399a757c1ed1d6539ae00280211cd63a14011836b1d0139ae002801f1dca008c4398ec10b0a06bc023808f016239ac024907b1d5e0dac1ee8edb1e0a169c0f68461010e43f41ae4eaf8b0a41ec7758ed703da3fdc77a905904de05a43e487cb20ae41243f6808721c63bc475785a92002178477986cb212941ee2d586f50bc13fde2ca85a50bc21bd477a4ee5800a007c0118ec11dca3fdc04d907b016239ac024908306d60f7476d81ed2212442a841c04901363b5c13181ed02c61f2482b83fd010d41ee04d908306d641ec76d50839dae41ee0f68952a0d31c142f14ebb9dae026c0f6899e9d733aec75c817d1df53b0e75c8ebd1d86060477d506797f2038c5ec4ed591223b9c0c08ed4a0cb415c3af505988b2116c77a504b8f761322817c349068e163c22850299002408a812c0bb002e405e024875c9de30f7c1ee8ef0a003113c4264e6b9cce0dac7354ff79dca3f7c1b5817d1db53fce299811e9dcb3b841b58ee49d833b041b58ebc9a8334fc6a084e69fdf3b0c1b68ebc9fdb3c0c7424fe58b02177a7efced702fa3b827edc3dd10fd3f666a1880320ae07b40444fbd9dda060476b4fb987ba2a627d2c49315353e560f6859b02c93e26773836d1dc13dce743836d1d013ba613c8ee89e0f43748124f038a9e1c1425c4ee38b523b8c2c085e90c42176c200873d15393c061ee81ed0092169c7594eff8c763a1a771cee31ccd3bf67428edb1df7169c0f68ef79d624092777c58b06913ba631d86391e0d3b8e0f18eef03a228d2379c5d50de61bfc325856e9db3350c2d381ed1d613afe1ee83db1d153ace043905902c921ce4398eeb06da3c0a758c8091d07127c0b24891832e05f476e4885a21205a243fc63b1dd921f612f80f490f73acc1b68eae801f1e64007487386ee0dac776486580fa1d72430c5a5200121562788fe490a716e481740e782fe039a428c37520c921260c1909c908f166c846483d8b3e3bf2414c371105120ee19b9066907304fc7ec48378e1e3fb241ac51f1fdd20ce7dc8fbc820f03e4083411781f6045a0a6c13f0299052e09f814a82a304fc0a8410981f2042208cc0fb0231045607d8114822703ec0894169828205a20b1c14102c505960a081648e5f1c44397472b8e221caa394c7110e5120763878f888ffb1c3c7d2471f8e1e1c7a1abc33706ad0d7619b835c8e431c3c390472d8e221cb23efc7fd0fbd1eee3fe87ba8f5f1ff43d747d190921f4240ac849108d1fce42488148eff1fcc3bf4765907a1d92403c83d100d1e8e41e87a28aff21942bf404b90ca012a409c86510252036432880c8f1f21943c740c190f60302405c87b10151e4644287908ec322143b04811910a20423eac8910fa91f6644887d88fdb2184439422790fe089a0e0c87f03811e1643f87848eaf21f43ab457f90aa15fa2b0c8530ac11fae4288560899320ec26447e9906e13223eac83309911f4641c84c88f2320d42644429903a10a2164c7eb05911e063f682c88ec31fa416442278faa089a0e0c7d1038103063c880c080971e04025400f8ec2003a3afc75f001d1d5e3ab800e8ecb1d940074d458ada18326a1c5a714330f7481148718b660d9a2bdc373212d053e2bd814e905b14947f947ff83223fda3f7c5af1fb5192e38b864a821f03f408745ef8e3217ba08fc0ff023d1c9638987248f9f0bec7b947c58a1a3e523d2c3d10691191616e82d70509001632280048f1b10ac23f4703846203420f4c7530cda1d420f1c1e3059e07a20b3c4c90592059c41c46458046002213cc58b21b1059e42487ee800b3ba4004800504f21b2c0b38ef706e21b7c36986d91dc63c0477f80210c863b64381818121a5127e3f987ce86b706147ef4279800a3ba40b38ef706e200242cc833704f20d6c852878c86b709e40028ee902ce3bdc1b88599066e127c8528ebf08b20d6c403883d0f9a00140c0906f0c89127e13c80051dd2059c77b83710b320cdc7718185214a3afc22c91031fbd09e600480211db1059e0b38447001240142c58efb0c6e00120b3c0051dd23ac450c8167093e1b2c36986d91e023bfc3218703000a0dc42cc833704be09e475f845921c641a41ad470390e2001224fc49f000a3ba40b383712142))) (q (q (ReplayFast.packedGroup 6 0x1f067af81a31cba28d473b87c11e0a3f6c7858175034639742c3815b1fbe06547954fdf86d205d40d18e5d02fe3c6c2d785e1055205ca7edc1a3031639723e0c7c11e72068c72e817f005e3c6a783c38906911f060d18e5d0f823bfc7554f0583323d7277fc1a31cba05fc77bc0271e351f0600880910f813ac63b39022946b068c72e8a3503163c2a747c1a31cba0da41b78efe946b068c72e8e8f1e5628d40bf8f1a9d1f068c0ca8e5c946b3d7c0d18e5d146a3d3c01780271e723aac1f28097016a257a51ac1750346397405181991eba161c0ad802f004e092c79c8eab1d6e0dbc00987c18f3a1d9e8088036834728d4747876702ea068c05880468ecf068c51a87c11e561d9c7ae80b104b91d9e0d18a350f823cac010801d1e363aac7ca87c71f8618ec7a783a50166011c0d48f0b07a20d1c0388447038e3adc00d8838835f1b2c75841a38f823cac73b876702ea06a40d781a31e163d7478d81cd0032166c41c87bd0c52221477b4767946a1d9c7a783a51e0302dc02347679cee1d9c05080230042007479c8f1b1e023aaa3b3ce77014228d43e08f2b0046008400e8f391e363aac1ee818100923d7443d870b0ecd1e0e3ab878300c502ae05580469d1f0e941d38f068f8328d4747828f00423c6c3e081ad003e3b4c144826320e642ac7b08eb704b208f452f47c19e0a3a3c3e086cb051e43cc00f8f1b05123b4c1318a1a9e0b05f47824eb18a9a12e2747cf5d1d1e3d7451a863b1e9e152c1d284208f83008478d8eb10b4e1f02758ceb11fb53afe00c81cd1ff53ac651a8ebf1e1615f47584ebf9d7e3d740108f1b02fa0a3c51a81ad003e3b4c14482631fbd3f6e75f8f5d00423c6c0be828f146a007c769828904c63e243e38fc31fb63c2c0d68fdf8e0a2e527edcebf1eba008478d817d146a41cc8558f611d6e08f400d81509fb3114c1ae4f8984c640ca75fc7c1146a0e7c75f836d1e9e02dc784c54b08413afe51a90731ec215d40108f1b0b3605f42e588570c523afa758d0731ec13a3e05b8e8a97f716440ad4a35804628d47858eb11eb23ce45fd8f5d06e23a3c0ba819f1e363c2476c8f889d1f3d6479c8bfb1eba0dc47478eb100423c6c784818121e92fee7478f39146a3c2c758808f1eb206b42c380211e36169c7ec836b1e9e3f1405680b308323aac73b85df03da01242d48f5f07ca021c5fd90570922200c1ae4fd99d623c247588f89146a3c2c0d685871d1e3ce4758808f01620f7473b80491cfa3d7c7dec5a90bbd3ee62c381589e1302ac7554e8f87420e6c7834a359d623e247478ed31e12051c7588f5907e202c473b81e3039a28d40228a14946b39dc0e6814703c628d2747ceb101623ee40a38f591cee078c0e68a351cee07340a381e301b63ac47ac838b0742011479c84851eba11640c68b6a946b3d3c7478a349f7302dc7584f89816e3d3a758c01f1d613dce10081649e1305dc0158f1a9e0f3a2c7ae4eb19d621f02779c3f512bd3bb61e88f4e9d633b4c00e8eab1dda39dc7ac834f090a3bcc7588f0580423c6a758c45903da169c7588f5d1e0a202424f888502ea011a782cefd1dff3d3c2c287a49d63169c1b881811d624082779cef31da6116475583dd0136274277ec45906d64082776ceed1def00747554ef58c663d7a779c39b1e9d3bc62c9815a9ddb024c7ac8eeb1da6008c75d8f389dd7008c2424ee585ae079276dc59302b11d8e3b18804900302ec0248017066e20043be4ebf86b6007c7694e8f86d61f060118f388f331e643e04e8d8aa21082745c63b1e9d1f6e2cd818702c908d63bc87771f8618a40a88ffb02ca40cc1788235037e0c5c3b087db04e13a260c3885e9d0f169c0f783db1ded3a1611880d486ab3afc1aa4e818b6a42ea73fc53d0f22210273ec79d03e243fa736c3dd12bd21fe1148252896f113c1a640898042022400284b710fe3a141d38efe90ff022473e8005096e3a3443f8e8106d218ec31c86351d0e3a247458ee30e0e1bb473f8e8f1cd705f4873487f872a3bfa044c4b7000a02241d08eda811312dc1d084b706d221fc0028d431012127c40190570b4e0f741a7809b03da3b64043808902d23b940c080491cd639b407180b112c53b96772808890ff001425b838b074221fa774c53502713b96088887d02d13b8e2d485810bb91ba62c185ab0dd21772770c32b05d13b5e29a81369d7f3eb44024ebd8faa1e9a746c4b7074212dc0ba8369000a3a347438edd1db20e2c7764ebb88b2258a26ac6f109a93a3631d80049cf7124c4b14e7984ce116c53e4a638c861b9c5314e678bd241d225bc021096d22462ba86db0b9512de25b801f000a39e40118e671cf639f474088911d7e16a475d8ebd20c23a3476b8ec11d093b5e2d38459204220143f685e30d961bd4747826f21293af673e90f91cfd3aee0118e811cfa169c73d8175035e39fc88587cd100e408422c8fec9ccf12dc0028fb9000a007c25b8e791cce011c0118ee11cf2008c00f8005096e399c5cd8fdf1d731c1c2f14e6782ea06bc73383dd1d722a6c22c8f031df9399e0118ebd1dae3aec04d81ed1cce3b8677880b11dc5399e0ba81af1dc2098c0b187c920ae021c02480b11ccd39e625b8e791cfa3a1c0c08a1f1cf206cc00f8e7b096e008c7408a9b08b241b47424ec3888e0d2a73cc4b7003e00140118e791d86) (ReplayFast.packedGroup 6 0x3aac3bb86290ece11ec7ae47678ef63eb43bb8ffd018239dc0d780371e363aac3e085a90b0a3d7c7a790b71a863ce41c4834b08660d9c22984a10d963fe2060c1af006e3c6c75581a31cba03047ae81870b361d9c8008f610aea22fc7ac837d0db238c47a085ca917f03047ae81af0ece40047b08575006e3c6c2cd81a31cba061c75580910092111c1a583470b260ee478588bf0f8e418a45fc1a31cba00443c28fc300c205440808e848ecf0da43b348658ad6444a3b3c0371e36068c72e8eab01823d742cd81870883427c71840c19d56068c72e8091002206bc01b8f1b21563d642208f390b4e0dcc06083991e9e1d9c45f40c1835e42ac7ac81a31cba110479c8373006e3c6c2d383370b0a1f042d48eab0122012400880c30282383470883490772177c0ba8e310ef21ddc3c2875d0c523ff4031806102ca42cc3be902105ee07cc0fa822508aa030416444418b0a06bc85587c10b520e241a5844110ca135c1b3802d090521960d7858507120d2c3e085a91c26383c22683670a5e189a36dc77721e218a43bc81411f12098c05d855702c62194849414b8472052a0d7ceb7034639740d78f2b006e3c6c0c180131d56025c01a87770c5207b444281630b4e098c36d8f38835f3adc0d78a191eb941b62c9834a943300dc78d81a31cba061c0098eab012e21dc7ca41af806e3c6c0d18e5d035e3c2c0bc80131d561f8401b8f1b034639740d78f0b02f2004c75587770c52025c44290610b4e3d8479c85830e021f041c48ff8835f3aac01b8f1b0346397404b817f0356161c00980350ef21ddc31488850b4e3ce451a8f59035e02ec36dc02d1da506be3ca81a31cba004c0ad8231049a033421a8f60806f068c72e8eab0f82025c0d78f5d14323cac856802b034a42847698f6120da3adc8308f0b0b0e1fbc44183690d961c2c01b8f590ef610d47d684a108b21b6a830c18b0afa08fc830506d835e3d7450c8f2b034a00ac3e085b5034639748528f0b0316161485585df0712289a50cc1af1eba3aac3e085b520da3c2c0158a191da541b60d18e5d032a06bc7ae87ef03420e741c4802b144f3d6479c84851da611645134a19834639740ca8585012e005450c823920da08ec75b87771ec242ac2278ffd1eb20d2c1b4838907323ce47a7845907ba0d5a850c583034a1c044414fcb8342056a50cc1a31cba065400a8097006a1de47e190591ec21ddc7fe81510296154c0e68e771ebe3d3c84a88bf86d20e2450c8f388db70e2479c41af805642840d18e5d1d56066404b86db1d6e004c01c8779035e3b4c05d894f117e23043ae863b00923d3c05a8e768db742840d781a31cba3aac04b8fcb0db6430c00a8ef11e15430e0d18e5d1d56025c0d790a11f961b6c0cc80390ef23f0c8618f0b219620bc73b50c3a142068c72e8eab012e06bc7e58ef10db73d842ba81a31cba06642df823121a21de47e190c302a23c2c1258a1f1e5618ec36d8f4f14562144386838d1e71430e7b081a31cba06642df80151e16092c50f8f2b0c761b6c7a78a2b072e1c32850c1a3218639727e5c1af034639740cc8eab012e423c78580150aee3f2c118906182a241843e1508f8b2209440ad41af835e4282761c3871d8506be0d18e5d03323aac04b83750b32434c7ac81af002a00447858e7721ae0f4474541af8b32068c72e837503323aac04b901507ba3d3c1cb81af0ae215d48478f60835f068c72e83750b323aac0cc809700721ddc7fe902108a640541ee8f4f072e0a2c42e81af2085434e0d18e5d06ea1664755809721a61ddc7fe877d00563b4a86bc1a31cba3f148648397088e3d3c75b83dd00264052869c17521a3068c01e8e5ca19715dc75f50c98b260d32863c369218b16142ef50c386ea428285cc56d0aca1a12718c0111c611e663cc8150a137068c0518e5c9deb0e143d240d1849603423e0c7c11dea3d72832c44f1eb220a47b047c1834639743e080a3013a3d3c73b8f5f8b0a0e643d247c1a0ca1f047af909b1e7242e474790bd0eee18a415d8ef6a17b068c72e8e77002200d285ccf5f21363ce42cf81a31cba1f042c290b91e3607bc74381651e9e1f341cc828b0f4a00e40088e76a173009c83250b7834639741bc90ab1eb13c1e2c28f068577168415d509b805241967af81a31cba3aac0f8809720ca18a47fe878921323c6c85b8087009239dc84d90a0a16f0f948505065a0ca3cac85681a31cba025c3e090b58eee00d2856c1a31cba00540098f0b1d6e42960d58587211b092c0ad50658346397404b87c11ebe419473b908d002a004c7858eb70b0e42ac7ac90a50eee00f41b483790f4a3d3a852c1a31cba18a47fe909921363c6c850c02f1e7142368328e770346397404b8f5f0f8241b43bc87771f8618a47fe90991e3616bc84d8f39211a1fbc785909da12a41647b0509b9d1e1e7284cc5a120c5416611d9058a12b160c37c85daa11b3d7c1c786351e9d420e3938752a0cb068c72e80971ebe07c43e08011009241b43bb878920ca021a836c1a3006a3972832c1a31cba025c3e08f5f07ca3ce401780351e361ddc2d0862920c541861458034a0b315f40a850498e023d827fbcffd0efa3f047694fef8b3e004404f83db20293fb61da85ee9fbf16b42ef4fdb84520a1a3f1c7e3053d1e663cc80cc9e0b1c2c1d185e2946b16b438583910bc1)) (q (ReplayFast.packedGroup 6 0x8ba08cc0e30e5e3dc408c50d384460a4c12050d189d6126429c50c7818610ea3c0c5190f0120de27c8836a18b0eb41e0448f884e123c23350c3904210ea7aec51f1eb9430632687cea17b0c543954f618a463d8285bc2f50cb61c7a37fc52106421a3437f87f2a15b14941908f60a143054c129509f8c361cb284ec1530361426e1148256a127135c1ec508b8b160d2a83cc7d1111541ae0b582828f57149c3d5506589ba0f62824c72104d709ac1de5037a06e1caa808c3ad07793fde2da81729ee7223c39648238f5e208a7b0c6190e593d76346872a9eb3149404181189e9f0bec27e85f10e413d060a98f2b1e731c8c0f04f2b82a6095278dc42b09013c2e32682569dff0eb41f54ed39116205429c4ebf80d2079275bcf7d07d53aae24985409d1f0c843958e8d9ee2045a73bc5b706cd397640d83e69c27187c3964e1191263de43fe4e0d8e5a206c1f54a1985ba0782415c4f50caa1c7a3f9c6550f9d1f8e7cc871e8fbb1f4444c47c3904210da3e0c6950e551eae18d87818d1e1caa3b3c3b3077d1bfe7cc872a8767204c3d542c990562262135c7f3111509a644488130781072e0ef81c98386182a0d7c0db0d160a1a0d1c3730b4e00ec808902081ab257c4a980831299012e2c290c0806f416411d87e2800700dc00180d500523ce402585a71e36069437f404b859206bc3ee8a19006e00a479c80d500061d9c03a81a31cba38347088e8d1da61efc37f81a51e3600ec09f83370ef21ddc7e186291ffa3fec85990232042072c0e4826b04d203843c0875d0766012a37fc03703461f740a38ebf00050b2637f8f2b0fba0b243e080d50b5215c42be90490bb51bfe0d787dd14321f0416480d50b521d9c0d18e5d00761de47e1909c835f1f7450c87c1006e0b240148f3901aa16a43b381a31cba3a3c1b9836f1eb23d3c822870b0dfe3cac7b090590f860a2c0d790bc8fbb1f0401b80291e7203542d481a31cba1f741b9836f1eb23d3c38290448fbb03540018f0b03563cac01b80291e72068478d85a714321d9c3ee87770c523ff47094a19806e00a479c80d50006068c72e8015002600448568f0b1d6e39dc79581a121563a3c78d8f5920aa3aaa164ca1901aa0e647a783690ece068c1648e5c9d5700947694a1981aa0e2479c87770c523ff41cc8f4f073a3d641b480030ece00dc7558f2b034a3c6c2d390b31dfa286277bc5a702c93aae06a87771ffa18a41c48f3900060da43b380371dee3c2c0d08eab1e353bde0d1828f000600dc0a38ebf804e06c2755c5a71c27442c8598a19a042286476947bf9d7e02743df4a1984be22fe229907881ab035479c8029006d0b2684d803c81ab068c72e8a190026004475b8e7701aa3d742cc81a31cba0dd401b82c91e161d9c42e828b007a426c7a780251c263b4a06ac2c91e16164c0d18e5d1eba0dd42cc88bf049603543b3844720c922fe1648f0b0b263d743b38f2b112222fa50cc1a31cba3d741ba80370fba1ddc3148a190fb63bda50cc1a31cba3d741ba87dd0eee3aac3148767006e009c78d910b1e563bfc50c808c9dff00dc045820b041a0cd44ac4eab9da63a3601280368fbb1d9c0d1803b1cb90b2600180370346051c01381b484e3005404e87bf2195000e01b802904e23a3400183971e9d000e0d18e5d01463ce477f8037004e3c6c2d38eab034639740018f0b002a1d9c01c87790eee3f0c3148f731ff509c679c8eff0f8200dc0138f1b0b4e3aac0d18e5d00063c2c00a87671c1a38447ac8f41011e00e43bc877705163f0c3148ffd10ba3fec0a890b302ca1df41788223062e06fc16487dd04e20a4c82c85cb1ec23d74776c5831dd93d067ac8f391d56068c72e80031e1600543b3908b006e009c78d85a71d563fda77fc0031e1615dc7ae87c10ae215f47b08eed8b521be42ee4e8d9d1a3d743e085a921893a360018f0b0aee18ec7a78eed011e3a32776ceab034639740018f0b002a00dc3b38987007202a43bc8e771f863afa755c037034639740148f3906ea3d743e085a9218d3a2e1258ef0943318ec0578f4e800728647ae8e8b0346397401b80291e7228647ae8375004e3c6c2d380251da61d9c70987cd2166000c01e87771ffa1df48108f5901c60e5c4c3808b1645000e01b80271e3600a479c85a7034639740128ed314323d741ba808f011a04447558eff000641ac22c8eec9dff068c72e83750b4e1d9c01d87771ffa1df4776c3971eb13aae01b80291e72068c72e876714323d741ba8a1e9c271d9c0d18e5d0516201c01d877d00223d6473b8a278b260e5c3d24a198f8200dc0138f1b00523ce40128ed30ece161c0ad823114323cac88582630f961f9414f86cb110528662c387c1110600dc01280290ece1c2c51347679dfe00da0d7c08f1e11030604280dd0eb900de0d780371e36068c72e8eab018239dc50c87671eb242ac2238f5d1c263c2c00a8f41212600e41b4837b1dda0d1a849c1a3012e39727a0c7771d0b18a423d4e13806e3c6c0d78a190ece3d6422380c11cee3aac2c990c91d860d2c1e88f3906d23b647a74a19835e00dc78d81a31cba05e40c181871e163cac8528f5c8ecf030473b81af1d56068c72e8a191eba3d7c7a78099216e1d9a50cc1a31cba3aac1be80970ecf1d9c86848bf9ec2094422780d582ba0d3403580d48ecf00dc78d81a31cba) (q (ReplayFast.packedGroup 6 0x136c27081690b5a06940f28c8d03a2264c05c838f0c5e3244312862706ce1594398819d0bb5069602f8c7d02d216b40d2838f21761c020d2c1690b02017c63e85ad005a176c2d684db09c20d9c376819d8e0a120a0b4c05f18fa322431b8c8d0c6632440a5c5b3217504fe1e781e480c34524644405f80ea450c0b4806100be2744642833718c6012417182d105be04fc0ce8593227a0e5c1a5909103ca111c12b815c827f00ac6368c6318e204fc4018c68827f00640e6813f02ea02ec3ab87bd2196052c64481a518f1018603089d1190a318c17182d101fe0f8c0ef8c71039a1e14782887b963e020c5b4478598c631c40e682d105c6077c03a9143190202e41ee899887c7017c03081f119223fdc0158c6d13a2321419b8c63009201d48a18785191216644018c690176005c1f18c8101720f741b688af2051200e07e90848f0b00ac17182d11f72453c0f243e393a2321463182e305a203f416f913d072e421484881e5191a31a464a81d11db631c412d8f0522a905a664080b91cd90186528805f07ca32442da8c6305c60b4485d81e5191a0744518405f93a232141a7833718c6012403a914301fa03fc63a80310282169c0f68b2b0172153440183e307c20f94648862710f603d412f81690f8e017c8428c6880bf1e141f88c5f01ee005c3ae8eaf00be01840e381d1039a0ee46468c710b1a42fa757c0bd020a1f5452b883f0a7521ee07f80fd0a9a04e463a80f308ee326419a873f18f205f41328b71037206c42c383a31ff1200e0f685a710f6021c12f905701ea200c7ec4b2b81fa03fc09b854d19020f744d149d189160d3c03a914309b613847578c75005631b424084591656320405c83dd13a12cae7578c75005631b422c848b09b613841a7848118c60b8c16880ff208a07c46488e8103ca32340e88b2b01062f128a7c5e90b6a0b6416f858122da3b8c80d86a3050d4116757904518e9428e853864aa08b00ac63684590916136c270834f0902411464883e517f141162da9045191242ec31b8c8ca08b122c26d84e1069e00ac2408c6d08b22fe463684590916136c270834f090241141cc8bf29d5f122c26984e102be07b47578175224206040be8c8918f2161c852815b18d2093464a8451086a294a757c1ed0b4e318c0249143110a3abc3e683dd07ca201c6408c91208a425c8518c98a08b122c1a78c6305c60b4426d84e106e20d4464485a90c4e411485d81e5191a07445dc86a708fd450e8c091430126025c6315143a302023c8a18c63193a453c0148027004a32c46548ca302fe460c656912f196e41561b99054a25f03f407f912ea30703f407f80d1034644bc65b41a388b2068a068c0fd002632940688c9ea287460404780fd01fe028404e91431901460600f8023003a460c8c291312302461a8c4c5a72099461e658809319b146168c28c9d0142336a8c2c093013632ca8c1cca30126332a8c0c01d2302007c26d84e10046120407e808f01fe04dc09a802108b21d04313912714a9460665b809319bd45fe8bf8b3500f62d3a8bfc07714a945f67c1899ea2f71544211513b8b160e6c89d4bb596ea084c5da51798c66330a8bbccb3039a00128bac4e509b6134c2708cb1039a35028b9cce103da35b2857c5e9215d45c669b911f1f2a352a8b7c17f0b4e40528abc58122ad341e6a98d93214a341a8b6c1a50de91c06640863519211bd62c082df09c217a4771856f0e021bd4325516b8072406415d487790ee0aea8b4c0fd01a1459e0ca8d8aa2cb32a46ba8d61229633428afd15f22c7082c1008994a2c303f407f8136a2bf264c10b899ca2bb167c80a4d3b8316065469d515b8552095a8acc7070bb9329600a80111949404e809857aa2af16a489a5155847e2d828a9c779006945463198db0a28f162c8a3514f81460274659514d81fa03fc057912ea297012404983e51cf9432e0c690caa29318ec6405147879e42fa8a2d1450b6a16c46bd51459c2e16e46ba40d984a203628a1c551026d45062c5913aa27f165c36985caa27b162c1cb913b879e0d2289cc54f066a04e289bc5810746176a89ac7050bb517861ce870b0bc10a7e12f829f0d961772899c0490126018a894c4e509a60f648948c809e0b05d40c4818d18f23c14644513181fa03fc05b912f8a9a04da896c37b0052369a895d12b1b360de46d0512b86de0dcc6e050f98a3643e2894c3bb146d4476894911d197d44a60e681d11a9d449e89381f103da35d2893c4e509b6134c2708cd103de3f1a892c3130661448e88f83a1224344840bb818b18e9448669b817f18e1447e88f818d030234da88fcd4b02ee35b288ec1cf19491d8e22b8763212d431602e810887670fd4276805d02120ecc862511b89de3e4439051198a621abc0788482a22f1c642f684e6a227146438880f909e21e42888c485091210ac25d50c589da4312887c6670cf215ba886c5190f023f7429e51098ad6158c342478186361e02883c4f100aa3ec429f510380f2100c08b91019f76150287fd001021d43f626e84d7090543e608b90f79f7614f202ac2f700aa042287ac325065a1d4a83cc70f20f143ce7f084e6a1df41741295079a0f21c82876cf790fe543ae27787fc8233149c19086950231430e8618886a1d3186c871c3210a4e1cb22e3c5c70dc93c2e0618f0aa1b313e439050d78c8e) (ReplayFast.packedGroup 6 0x1ddc7fe85e106ae280a2f0cb671db644721abc33702d60d5c3ae8559222a24421abc0dd01be2f5c041835689ab027c0178dad066e00ac694802719ca09dc646816300a2372c07f805d197e00440488e31009225dc45489870ef205ac3ae80dd1365027e13b8c8d00a2372c26a8ce5015e00a4012805d1a5232fc008809e89ab35c413b8c8d02c603fc0288dcb09aa34a40168dad0b4e110402e8cbf00220244718901512ee1ddc041862902c911060288dcb016a110465f44d59ae209dc646816300a2372c26a808f016a32fc0f685a3802238c402480850eed135613b8c8d02c601446e580ff00ba32fc00880911c6201243bb8f83010909de0b180ff00a2372c26d84e1003a0084011801f016e44c46728d711b5a34a46f084810b4e11643be8b451386202403b8e8282c701446e5817502c6068e7808c8c82c706646fa80511b963d7c0ba82e305a207940c58fb91a9d027e0288dcb1ae232346d6809f1bc2036c8a68030813f05fc2d381a31a5200948298ce4813305fc0f682630fc240640b1405d87a240b2028c09900a232fc02e82e305a20784058809e813317846728c8d013201746a780150316135401c82770ef21ddc6c78fc31ffa416470486db1b5a0f7480a879d06ae168c702845314c6383a36dc05d1a9e323400a818b0bc2339404c84d500721ddc3148277005e35c40d88f9503da2dd41c48df489ab1784672809900ba353c00a836906de0dec1bc8dad1bea37842c28ec30696341422290611c1109de13b8dad0c7637d4383875a84ef01746a7801503161784672809900721ddc7fe83dd1df640543ce83571ae2168c70284531c1e067613b84d481c303f407f9138813f03f4036405d80ba0674694405d81c236b404f805d1ae2036c2f08ce507ba026c07389b08bc3014465f80ff04bb029c046419d81c236b404f805d1ae2009400f8ce5191a05fc76c40e780ea0f740f6803100822fc2070c02d1a5200a46728023191a027c02e8d7101fe03840f6817f16422dd41b08b7b01c6039a070c09f00ba038431d8df481c334a46728d7105b20b7c1c481ab1b1e0a0c0f6826317ad027e02e8d7106d2027c646836f06f60de43c48dad1bea37846948029215642446728d050132004c0708175035600d436d8d8e81c3161c16882df146a095c0ad409f86d2014465f82d105be008c6d6836d06d637d46f081ad0b0e3ee437b90ab2122056c034825d04ad01763ab805d06de00bc6d6405d804e0084017802b19ca32346d683dd0132017404f85871f9616bc0ce80e11b1d06762c38d291b5a136c26984e1214a09342f08d051c1211446f0848108b210d462440e1832a288a04fcc8d1bea06646d68df50b32323404c83dd00a232fc1f88b9b202a0ea400990891a0902560cd803c80bb05d40d08df50b3240aa028c05d19ca2bec5db8095191a05fc4b88095191a027c02e8ce507e21e546fa801100721ddc7fe86290ef2057c0a084e509a601341ec80fd01fe00a40128dad1a52067419b85a7216640840d580e301c22c9456c80510eb91e5604a8c8d013e004401c87771ffa18a43bc879502be25c402e8ce507e21394269804d07b20b4407f85bf0b3640cc7e290c9005200942198dad075234a40ce902122d2111425980e301c2341470487251422283c32b80cc92e302546468d4f12e237d41bd819304e125c602e8ce512e22ede0138d7092e3353c57d8095191a05e44b84afb812a32340268f0692e3025464685850022027c02e8ce507e21394269804d07b200e43bb8ffd06920e241ce8dad1bc2169c77e80251a51025602e801d19c9017604a8c8d00ba0f740118dac80bb25c46b883f109ca134c02683d905c60b4407e81e503da2bec5fa805d176d25c604a87578042323204ac09500ea0fc427284d3009a0f6417182d101fa00cc3ab81e5017200bc4b88dac8eaf35c40bf804d0eae3c1e1f884e509a60f641b7837b1b5a3c1c6fa4757809202546b887571a5200447188eb38eee07b404247579ae21d5c3c48eb31c611e261b787889d671ddc7fe8d430f1300b46d641f783ee16841ef8eb28eaf05fc6b8408582821e24314816502c602142ab80dd0ead25c61ee8970a17f149c08b508586de44b283fcedb1a9d41166e782bb1ac940a66d88d2d1aea068c6f24fef89fa0bec3904d3381c61a546994fd982fe35d27bbcf7706613c165cd8b7501062c8a757cce106da3362736cc95138b0f7c1ee8db0933313f4390497192e2266402e89c4992b139426d84d309c2336c7e383db19b1318e1ee8b7896572cac6b081811b4d317e670818119a12cae62f8dc707ba2caa62fc1810c763592595d17314a12c7e0bf81991ad927463d7888d0e4122be07f897309ca136c26984e1131626040418cdb1f8e449c1ed802f19b11e168a1894e8e0305fc0ca8d5c87c70dbc7f7419d9ae234a46d68d8f1b96169c1b7884880bf017c63382d105c606740f2816918c632340e89128833b067402f8c67005231f40138c750b4e009463685810e0232440f7863507c632042d586ed0bba176c89b817506d2321415d907f0ef91c06857819c8deb16a437a419d80be319c0ce8c8887c731b463a8c7d09b60b6416f84e119320a342448461034b09bc5ee419d8c7632040b4c0ff015e0232007c00f0199017e02f8c7d005e31d40f6807505c600b4631914305a2))))) (q (q (q (ReplayFast.packedGroup 6 0xa4016802f01120d5c65d8d2519c235b48b985a286af0224017802d005208d40f9912713460d5c6688ce7193a004443b435781a20f7c3bb8e851ae908d666d8d1f19663594068801100923aca112d0bb00a1034601c8e3101a1059e028858d02b200a401791430066022407e816703e6449c4c08ae90172089411a42779f6e1c8211ac551070a1072112c60908322e045be84fd05f63da47d7872083eb0f3c7e241f3829601420d1c0b90f09059e0288029005e02245bc814b224d040e6b281ed19b50226028816701122c7c017817502ce02240fa858d0346056c1268b1f004e00ac26d84e10332369c6928ce1044a07cc8408df9091238040f88102844b369c2c682df09c20f946fc85e90b6a428c80d41f58332062c6a5408982ce02240ba805f1912039c0c68c7083e717a40b3817505be138458f81a30332062c6a5858d2036056c12690810c95068e0cc916682cf05d42c081f30b56059c2f490cd1dc5059e0ba81a301ce022402f816703ea06546c941f5811205d40d180e700be059c380802f04ee08d4013822507ca07d213bc1951afd08d61b487ee844b065466a41f58b3e02240ba81a301ce017c0b381f50022450c75841f5832a32b20b3c1f30b5605d40b341f383e602240ba81a301ce017c015802d004a1c0437a8fd9044a07d40bf8d60844b05fc66841f5804a00ac1f2912714a107ce0ba81a301ce022402f81f30b5e1c0407081f305b216bc26d85a90e6a07d40d181750b02039c0ad808900be1c0412690a509c23ee42698451066a1d343e290c883eb068c0ba80e70112017c2d787070e0107ce0ba816702ea068c073808900be0b6416f828702e61c020d1c08902ea44842d781a318e206240b38c788347022489081751a7616bc0b3c58122b1058e2c58d4706fa139426d84d309c200bc6a0802b0b32343c22c877d100a3eb40b1908b069a0f3c1d441638866113c25086d91aad041662d86191895039e2c681dd02b1022600f810502c60084401808902ea0e84023801d004602dc0b38d871b0633546ae8d7f06d6039a0b1c1050b0205d426d84e102c6008c80281a30952234c24441a3874e3c0a0b1c3a10112058c26d84e102ce0084011848103ea05f46b48d6108b216040ba81891a6e05640ee9143040e269a0b3c4db05b20b7c27080b70042008c1418481034607cc0b381f582fa344a0f9c17d1ad1068e0be8d6082cf116453e8a9b04c60dac6b24163874200846ae8d170282361c67b801d004633546bf85a7227609e46c18cad06d62002082c1050112362c010817d1ad904160448021032e06046ae40d987aa40b204fd067166102260ba80890042007c689818102ee349468790a51fc60362044c09f2276162c06d817509b6138400e80210046448c88f86f520f612240448177224e35946688d611af62714081c46117f1027e89d81750b1a027c0ac40f78b62189206cc4d309c20e848458ec108a1027e0ee801d0042450c0ba809f0dea3ae4893804112a5027e0118021003a2cac62f405d8dae1d8a028c0511b96027c65f80b500b9027e0288dcb013e0e6c64683991bea06640288dcb013e0e6c64683971bc203646828011070a36b419b83991bea16641b48c6101ee03f407f803b0ef21ddc3148ffd20421df4811851d08aa34a4012802b19ca35c4048804907c2050485981650eba08940fa81f3010611044b681050206059a06cc1631a9e01446e5809f0736323400883851b5a0e5c6f083991bea0da407e81a300760a2c42e88291c12113c06c41a38b2601446e5809f073632341cc8df502ea066c0ad824b1b1d058e0288dcb013e0e6c646801102c634141cc8df5032615dc1c28dad072e378407e81a31c1220a442c8fc30e0605420d1c1631a0a03f422780d282c701446e5809f073632341cc8df5032615dc1c28dad0b320e5c6f0836918c203dc42f88510eee1b6436f86d31ffa38246c78e0f20421df422982351e9235c204fc0511b96027c0b18d7103463394014801d004a36b46468d2906ea0dcc6fa8de11ebe16148559091197e0d2c6828e0904ee004421980bb1a9e05e42be823f0f31068e0b18d71013e01446e582e305a20b7c0d18d29003e00b46468dad06ea0dcc6fa8de11ebe42ac8488d051c1209dc6a781e704b608fc0f6911d176109de8558f5f05c60b4413b81e51db509de17182d105be06ac0f282572081068e0288dcb034609dc64680150022353c65f85930f4909de0d180511b960b8c1688277007e02cc65f81e5003241fa13bc0231b5a068c13b80db00a2372c26d84e100ba32fc00b8d0510060d5a13bc05104ee372a0d1c0511b96068c13bc08f00ba450a0d1c27701b601446e584db09c2068c01191311b5a0d5e6f084811d75068e64680511b9609dc02e8cbf0092068c0ba816306ae35c213bc1a302ea058c6b880511b9600fc6468277197e1356024835783da021213bcf5f0f4a164c0da41a380a2372c0d180511b9609dc047809100ba32fa042c085216909de0b18d7100a2372c17182d102fe07b44c080b503ca3b6c88e8b5e82c7027c0288dcb004e00bc0108ce51b5a32341ba83731bea37847af85850b5e42ac8488cbf1a0a382400880910bbe06848308d4e813f01446e582e305a203fc0b18277191a027c013802f005633946d68d2909aa023c05a81e5197e004471880490ef2) (ReplayFast.packedGroup 6 0x3f41d381c707ae01ca12ec1a101cd068e07f825d0b4a0d3c0b19015192a39b40d18d6482c7028c0b14225801216a411241f38b5207ca138c73104e10a7e0288009215e0a7a060c04901810a7e1ab8089228600e43bd87e50eee3ff43148779066e0144004858109ca136c26984e109aa15f42d7802b0bc2154c2ac859f19863f1c69687bf009211043ae81a11f9602ec0b98231053e341a2f0c0390eee3ff427284db09a6138480a90210bc23f1c69683dd08b2373c1d18de48bc30f6c1f28cdb19960e8c22c8cde89ab450c01c87771ffa18a4013802509aa169481085e107b60aec6b28d13074611646b445e1804e00941a7839d205116962cf85a71ae90d5e044914300721ddc31480090066014423d85a30b4a009c012904506ae3ff431480ff1aea34b42d390b32042038c50145a5869e450c07f80b922fa32544e045a380a20f84004457d869e45948938ef689ab45bc80a859f1ae911ee2c085e90b5215bc2ed862108370b7c270869f212a192a1f0c39922810e9e3bc87771f863ff481185530b3e3fec6a9435787b645720f9d0a704e1068e0af809700721ddc3148ffd057641146a18db0810b0aec0b285a51c2d0026028808500120da413c4169816a0362004c0850012022402880fd0b160f5c13c834d00e640b40e381dd011e352c00a81691ada00bc6d38027005600e46708d250ef21ddc7e18ffd1ff61e7441d857d1bf238048a2841a82d30054047803300721de43bb8fc30c523fec2a9857d20c637f467084450152038601483a8801300240f980e082c7025c66d4009810a014407081a3002a004c07b863b0066022402880fd07ae05a403981dd001233c42c5834d227a113c6a381631aae45c480788288347014407e81a3011e0f5c03741a38c76022402880fd00721de47e183d700e6068c0e3883902d1068e04480390eee18a43bc8fc300a217a401980fd09a6138403981c703ba20e400291710b6a162c1a6913d0c16058c7f8845081c30214070808f00a2028c31980d91b9d059e41c8fff2045038604281670112014407e80390ef23f0c31980e107ae20e40e3807282d30f5c07e80d100de01cc05481dd0009059e02880150c66038207bc4e501fa136c26984e1012a3502070c0fd012a354a068c0fd199e02561eb81dd00e5021604a802701ee0f840448095004e03dc028808501a2059c070801122f103868a1808900721ddc31487db03de02242cd9143004e00946969029109203846c94167a28632ec6b68df9002245aa068c1a301a20e9c6d340d186ea034207bc09502d201442f48095004a009c042808902ce0d5c6d38d6d1a4a437c07b8e0086af021404a8167004a450c04483570f9a0a2c40380390022004c6588ca3193e200c2cc877d196d0d5e0448085012a059c02885e9004a009c07b83571ac2346c8378dba86af02540128027011218ec6b28d1f21be375a0cec63b1b35059e8428dc706ea366a04ac08502ce02540ce8da684e30b7c27087230c95067666c8089196201440688e310eee18a47ca8d611d024542068c37b06ae366a04ac0852286022413883750b3211ec0158095002200e480a877705163ff442e819d01a218cc67340d18056332c309863b01a10676015805107ba0f940688e811a5903462cc902108a6057c028883b0efa45140ce80d11bca429c6f7419d82be45142cc808900a2373c6eb85e920ea374c448819d1b05034689e8050812b16641ba808900a2327465180950eee3ff4811877d07ba32dc89e8cb2812b034404a8cac88f716641ba808900a213540088c9d195211ec41e8ed90f9a330c65988070bd244f481080f7196e115c66444d5806600c42cc83752286022407f80390eee18a47fe902108a613542d18cd08bbf3be467544d586ea450c04480390eee3ff4314879d09a9168e43e90b289ab16640448375202a0f740288f9522ca35942f48625228a404c89e8d6884e3450c04480511976338400883a700721ddc31482711a4a00ac6b685a720c509c66708cbb2286021401980db006201441d3914b1bf216d40288011011200e43bb8ffd1076429c7004167810a450c0448051194a068c01c87791f86059c6d39175107234fa0b3c167006606d40b79143011232940288085034600e43bb8ffd09aa0894220827122f1135601981b502de00ac8a18089194a014404281a300721ddc7fe8d4b1976338469287bf229620ec2be8df91c02106e7338dfc834740740d18375074f0e9c1b78dc68347369c1bd8d9b228e45420b3d01d010a00cc044805101fe059c0d183a722ea336443d8b5e874f0dd41b9913d1bb5068e0449143010a32940d184e509b600cc0b3901d01fa134c27080390eee3ff41d3841b09aa11046a0441b93022ba45af8b750836105c17b8b7d07662dda26ad143194a00e43bc8fc30c3a080441c8df88883333c3ce8d52874f2da41008b78834700cc0b38051203a451a0b3c089034502160198089005e00a404281b5034601440a5c38522810216014802f228600cc0288167037202140a58089074e1104673863319c1110606887770c520f8423d90991bf10f866b686331ae90f561c281f4874f01441abc36903e90216019802f02ce06e4014802d228602e41ab808519c20dec66d4085811202141bd8d1f1966359400884d4810b32ec6928d6d22e60044024808486af)) (q (ReplayFast.packedGroup 6 0x1dc08b478985d2070c2b740e1803a03823c2c01d01311dee03c8525022d1de62538f1a8eaf14cc19687348e07033c08747018d6615ba37ac1c31fd91b6e1878f908d5b1dcc19846a58a42045a34fc313022d1786183806b03c9177e19482e88b4b038c29081148b470c04067806b021d167e2fa90d880ab13f402a4597903a13f47ce80548afb091c0f345598d461ab42b7455382a606ea272c50f21fd03ae38880ea89ab05fc43b44d385de446a25bc51722050ece17b83b288f70dcc809425d8cea0972226c31f213d00f62ba803c8883149c747442986023caa20dc37d1d110f8624e8fa4874f0cec2144227828a089a0e0c143038109fe17b827e846b149c11a41f7863607da06cc2fb01b10e3627a90b6809716b4025435783023e5204ac58d01290b7e2c784b685b30e8437b42cda15a3f747b4429f89da102429f427f89f64312138cfc504f2077a12ec229019e456a11ac3210e55089617d84fd0f523de40838f0b0f9d07de28f87c0816b13ec05a41f38a3214f20d1c51509e214f20ceccb9196e139a0b4cfe70229003e0248017001d059e29e81639fba1caa0aec2dd059a05060a981e082070c0450c825481ef0bbc41540d989fa0422068c44d2115030629a813a816b015c08440a98d4a09fa04cc32d1fe502560ee815c810b029c8384073823a0232030c5251f7e044a028c54b0e9500f62cb86cd0b9500e636c85ca80130f3c3054001800200e4030805f00a2002486d8c7c801300e40008085190200f46338009190a022402884db09c203fc1a783dd06d63b6463a802b18da120422c8b4f174a05ac039906680c300e40008061010b000401c805102d2017a039c1f103da32447408c74807b000401c805f00a200f405480d8807b000401c802918fa0024642802518da009c63a808900a232041b58e8721be324477c8c988073007402880090072008401f8023011200f46d08cdf1ad244ec0f68c631b8100f601c803d004200fc00f8023011e02dc26d84e1001212041b4808900a209e40398d9b0206347c22c8b7a80e70da4044805106d60ddc66c8cb11ac2369c024847b03ee36c201ec0390112010401f8a1e807300e404480510086253c8a183d7205900e600480392286008400e8953007a008c028917312b644ec081836d06ee368201ec0390046136c2708009003e1204010801d22860224028847b224e00f40d68980807b008c00e80212286449c04a899f134e268c1a89174801300f40118008807b0024000803d071a0e440304009800201cc02f8009016a44ba004c073000245240044073a26200240ce8089001244c4010801d09b6139400f805109a613840398cdb19a2332c1b68e8721be177c7e34073811201cc00491310042007c02880ff0132021413c914281330cdc044805106da359468f858b200a09e40a08f95088e32cc3e3902519f90216782803f22f900260048001191244c40048da7000232240448dc7004200740428eaf22e6026c1ee8b79007e268a039c39f00e50216010801d1ada3b64670407386d20024000808900a2017c63e8397190201cc1eb8c75205a3b640538c6680e7322463e859906d2022402880fd1902162c1eb834d00e6009c22381c703ba319c6348c7107ba006c0b34009873a01442c080090b5e44d2004c05122ae014404484db05b20b7c270803d003a007c8938039010a025401f8fe50bc616ac3858735050a12240044095a2860b8c1688993130206b40ef4085a28641a401f81ad1346267c1fe913122ed00f6000805104f2017a004c0ff16422e0c5bd8d3316e100060288001007a002404a80850b5e0da42c09134810b01440048001007a02541b4915700a2000401e8009010a02561f0912a810b0144000803d010a0da400480890b4609e48559143012a1f3414580350022004c64f4095857641141b78d60810b36c41b783731b9e44f46f2403d80020da40048033011201442d6802f007a450c01680290132449c2d180b9115e0d9c4d18095010a03046e783791bc9030601980b905b2450c16f82bb0f9a0a2c0608283133603441ef8d1f04c6360a068cccb04c63352060d1430356329401a4085a24e136c4d180951146229404482d905be11cc39a828d135a266c04287c70f92415c06884e509b6134c2708cc31f8e34b400880c081a318644d140959aca33441ef8d74807b00041b4803984f20142000c05100120f8400080d11b3600f40288009012a00e42d785810bd20f5c2b781f30c1500e600080d1012a014401c814701ed00e606880011ac2366c05180510012022469f801500721ddc31482bb215e36c2068c0950012436c02840998b5a42ea04ac0890002450c04a8d9b196600bc01680290022359468f823519b602646c14095a286014400485810066025406885ad005e00a405c899f224e17a4311856f08361d6a068c0010012014423d803c812b00040048051071242bc01ec6351b610006004808900a2058c008801307c200048a18c9f196642ac65b803d0eee3ff484b8cc90b5618d48538cc280030144004816307c2005400085810112025400280a307ae40b405380d11db20f7473e8d371aa616bc2f486210c1609c42b7409580a203f404a4163801201441f08225053e0d3c004808900a2068c12e802702c600e43bb8ffd06ae3254736879d1b9d0d5e044803900a2) (ReplayFast.packedGroup 6 0x20da73dc22501b20b747b74879862621e2454c0771151398e04b80930136387a70ec0a3014238726e5cdcb0a7d16ee2dd856e9c4f045c04d853e9c432b5424e8aa09c2f3884713809d1cc5373e1eb8dce8327385c4ad4179832605e47894211842238ec0518e269c77084474c4e119c22395c0c08e3a9c43024c04b8e20899f137426784509cdb0c14392416382c614fa733cf73107d393629e8fb308c9391628c90bc83f305dc0c58e3882c305840fc4e438a221c9271bc31501d538c601781b88e070c0c3814def9bde256a2efc0ff0bbd2fd65fa81950332363270bc49712c1271e27684eb138d384e7098195032e395a709ce4303323ca2708c17f03323c5a707c5850695383627784eb186d09ce81b82729c132a342468a8e9c0b2b042468ac8961313c427684eb16112be61128af884930c041244e01860a443c39241678a32059a630cc611c0206040cb8e369c03318471e817d1c8937f682e82589bf343bc12c4df581b636ea6f7c49d12cd2c2e27784f109da2c2a4e5c4ef09da272a6f2ce7b12cd1e261808788962b13bc27884eb162937863d4827e9baf3cb479d83751c99374e2c583449b9f162c1a64dcb9f7604526ddc51b21ee04525b2cb650926126455e4db18e2a08a47704dad8a2a14f26d0ca1f093a28aa5b2cac7091a2afa5a5c535027919c601280271891080e27784ed169507ee10181fa8423025c04d8e4c83f7084433881fb16c908465d98b73042226726c1c1f103da3c62101cd83040515ae2b585630cfd366e50784991411364e24c8a249b1f146c1898d8b8a7e3eec08b4d87863a43e20fdc1fb03fe2612621c4ef09da13ac6214c9d80ca04ea54fca8d09322a4a1f0c3e1158e124454f499384ae190c43dcc9d10f5086e104821b142d083e40a85408407080c4c9820f1301360e10a820904362d7a4bfc51508c5080e0fe820312fd19c610281fb1329198633086709aff00ac240499985f61ea47bc80d91332013469f4d7b889a3e642cf4d759f321c82401c80314fd35c62c8868084fb09f486b4d5d8a4601ec6ae47c7860e1f1a6b6c0f120bd05ee0bd8e4e996f0c6c65b43f99efa0fe26b4c53120ed359617787209ac31a84217847e85e316dc80141bf837e0bc43b04d5d8c3e0fe26abc58d1921354e18482e89a9f141c6a383d89a9716343054d2d8d4e34b26a3c33d0841350e28390d49a7f17c40f14ce785f6339a324c649045d34ee116828493630c544d8442d885a114265bc51f196d34de33687c49a0b3e1c3e780c31a0934ce6788f9d0719226e17d889311361ab667086ac87f30eb41fc83ea9a5b12a483b423791021e9c1798f87046e1f3a694c3151a4b0a6c1984d1f880a0f9a68dc6430d8128d61958a349a2f16b42b742418c9a0902689c61d07d531c61948c709a1f190c88486c09a0f17640dc4d058c9a3232670c2fb19c133f62c3815a8483051c1204cf78b0e078a678c2f309ee032c0834ceb861e0cc2673cc631f3a167a2d2c3190b491eae27e8e110f55339618d8f6099c31ea47bc8f87047a1f3a338c6710add337e5fd81e099b706340c58e4499b30c547b04cd58f0a06da668c0ed0131333e74c8e7101223932665c52706420452664c3050cf614243924cc3864242fa65fc5890c1926c64d8872c997714bc39a4c9f8606033c64f4cb9a1c60c842938e8c996f1a543974cb38ad21832658c507191932b62838fc8995310ac22884a704f132961648462994719ec42f4b2b86522caa64cc6750a16326264fcc9d02b2094a0d7c52706423dd444781ae993b094c2c8825696d30ca45b445df8452177a64cc0cf1919325644c872e992306cc01081ba991b12a47bd4c7d8a62047a63cc6a9050d31d67c287ce95f708a457d4c718a6203c408f4c6d8b6e1b02634c77111312fc62d48bf08a433e3c19841698a4205a2633c6270b791de62918e0c84930b7412481e0848b0c04122877898c70bec05a4c61832a06640bf8f0e98bf0bec7c347ef885e1a8433187ee92e30c84293897121c5312e38a874a989308a41414785803e1e123dfc2fb0f7d0f0620683c092db0bec27e896c8ef3075c1744733841a295a362c6c50e661de2622c08f026d2fd663d819719152fc62d58734976f1b7438f45a38a16168a5d8c5ab0d8110c621884e6974b148419081f701c625c23cac31d0f292de611486a905092dde0ab81028f2b186c3ca8f7121c52da6076906a969f10d438f4b458a3e1132595c6af15f703c414347038a161c0a574c4f907761c8256cd07d005e29f601584848f7f3e1c3e780c30f7d298e177871e946b1aec39a49d182a6078a4e2c40d1889270e17680b49367148c70949b18d5a226a4d3c361090925c67b88114835f08d40d7811492db1c84488cf9d01b1132e265909291a71c640e182e88ce70c040ab867304a91e5629387948f8f01ac3e348af809a3f42454c31d022d228e27e82fb1146041a452c077063a1a923efc7df1119228e7ce87ce90fb043403590f290f719fc12b48779ef2430242fc303207517a62f481e090930c0416e824703bd20e6067813c900b00ac013809890072b140718a0c90030b7416782548fdf08ac32547e1872e0f623edc301019e142c08781dd04b1015617c84fd13a201523e3c50f021d1f06073825a8f7f193412d47018d721c023ccc3b5038906d60a981b48f2b))) (q (q (ReplayFast.packedGroup 6 0x3fcc2d98dfb17c632f40ee8bd697c73fcc2d98dfb05ca0b4c02681e507aa18d46e4414b807a052c0dc4be18e2e1c5435f86c108a6097c5ef414b8296136416d82e109be161c5ee8ff30b9e16ac1428be10e261c543a5874d025603d25f0c1a908fd2f7e86e8f2a97bb1c6438b8d1690a315cc4284af98022004c65048858b261c5c38984450df619fa436c5ad037115ae38986cb0d9a02b46cb84450ad5217e741906c9077111433f46d39ace358c1ea8d728b4f36946f485458b663fca1aec6cb10a10a766ef8375190d052e01e817509b2137c0dc858702963fcc2ca85cf0b5216b4244829d193636646be8d351b7e41540d48df2853b0b6c1708283053a0d7438a8d631b6a09942d3435d8e2a0d7468a8d7704ce11842a2861b18590d7638a902704ca1f34403835d1a5e169e0f7854597c22f743468be486bb099438a846106ba30a4616904d0dae186468490ab1bd10a7616d82e10506357c68c8d811b2a09bc23086d283531c4c38a854f0e95052e38c87170b5615ba01ec19f035200f40a5801f053a008c2a282e105b60a0c38b84d90e2a137c24086c90b623f641b885a68ca736241b88d808a8b0da4836844720e60b8416d82830e2a1bbc3618f0b089f1c4c625429d803e052c01e83690352067c0d6817500460a7426c84df091241b48398433088e113c6cc8d7d1a6a34348288e1a889f0b4c17082571fce0b6c141844f1abe34646c08cf91b2e02ec3668544889f3f9c2278d151ac633d46bc826708c208f4606444f8daa09942278d3119de34742ba823d0c7e21b4859444f8daa0d6c3e587ed089e11846dc905119f5113e1328713209a30ac606869b0ca6342a14ec4d909be12247f382e105b60a0c1b4829d1b4a41b46c08d631a3a36fc1d2826308b641346148cfb089e1c32369c1ef17b9169e3198de888e31c4c38a874c874b1b4c36f8d98854318cc6e8429d86e20db431b8fb882cb1e940f2414b803e06b40cf8d6f004636ac2d381a91b1a00f40ba84d905b61c4c38a82e10506349c88582630f9a201c00e8ce3023e07b45978be317ca0c840a5832f02ca2f7c36384ef053a122c733816707ca0d7214ec4ef1bbe0dac78241658aa2153c6e48efd1bbd052e0d6819f1ade06a46c68d2704c60b6c0ba80231b560b84141910b0f961f9400e871519c607b45f284d9023e2cbc29383210e262f8c16981651bfe052c5f086570da219545e6872b17b6217c57c8892829705d40a541658e2e1c4c14e8d7102971b2c150403d835a0e9401e814b1b5500f61d281ad02ea00f431481a91b1a067c6b7883b1a4e3ff438a85a721663cac15d888504be059422984711bf5052e1d2814a97af18bc6fb483b8e321c547c482bb0b2a18ac6fd43a5807a18a40d481750e321c5400f83a50b360d5c41d801d199920ee7c4906f057636547f28d98874b067c17082db0352007c141803d1ffa1c5c38a8d1500463f9c6b1883b204235f422986c90b621e7400e8cd282cb06a40b2802519ad05960ba803d0c52409c0128cec815b1b543698d88807b215c0d4819f035a05d401e8d6f029636ac05690df003e349a056c1ad033e05d40d48857007a052c6d58e031ff602b42d88ff2815b35bc2d381650f9a201c7958d8d05b60b846fd883d1d0e338c6e480ad011a046c1418d2708b2098c6ef83a517ad3fee0d68e03033e35bc38c871503de3f946fd4ff38e321c5c2c9856e829706b40cf81a902953fb60f78a48829735bc6c6871909c61c5c17384d905b61344170859307160bc42b78e03050a16cc1328dfb03de2f5a01ec7190e2e00f42c9856f0b6618dc319863b1c0e052c6e84fcb8c6e35ca01ec03d1f953f9e2cc859b1ac53f962d886229fc71c54313403d8e321c5c2c9856f0b2a16c401e86371ae644ec7e3c63b1acd00f601e8fc70c6e18ec7f190e71b5e44ec6cf4fe3800644ec6ec4fc79b3244fc2b9863b1f8d00f67f18d891b3241cc01e8d969fc718dc4488fe30c763ee27f1c39f20e60d2470583cf0c7637527ecc6331b693f2e31986371c0e44ec7e4c63b1ba13f1e6c8913b1b093ee66f1913b1b893ede3ce863319d11e767fe862906ae35dc3ce8d629f4b10242fa827686bb11841ae4c958a4e0c7c416861f0f7232527ccc1f31fd633aa7cac61b01d53e4620980771f0d3e3e17c85f704ed3e1e28d84ef1b153e0e3d48f79102a21543e74f7b852e33aa7b9c30111a618927b7c22105411f2644291330f0e1f227a4c3b507b13d0600884d486b300440bf83589e57169c8104f298a3614fc7ee823482c714640b14f19881e104c4df4f1780d2078a785c4ff094a3dea783c4fd0a723ebc3e7460b8b16182c38c90389e0b146417783150a7e20fc420884b111e3de43b990bd0e3e0cc4345864d051e1c3277dc4990caa13e4213851521a2210440f84369cdb19bc7364ef789e2252a771cfdd0a813b8630186770e493b0e1908f5c9d830bac6924eb781063ada75dc515092614f275cc38d0cb6430a759c2f3020d2de618f816693670aa45bc42e3863e26ca12ec30304b90b4617180010be20b440f24eb185de41e2757c3011e811bce2e786f284ef13bc13b4e8f950e125c546452185da14825bbc58316ed399e28c8e670a793a3612a8e89a002094a290c52102113a1628c851b0a2a2d62741c44504ad361e03b8d869d0300ac2de4e7d9f3a) (ReplayFast.packedGroup 6 0x1bec389871500a1170e1068b748b83187430d8c3883df07bc5ba40b3808e0b9416980b287ab0da47e2836920da1c2c2e080390b0e05642e183d506d20b9416990ab0eb207d43bbc3d103c91d663ac8c7f1b3e0de46d2470b8b820da401c870b0bc51d663ac8c8306d6321a3acc36f06e63712385c5c100723bc437ec2d309a20b8426f867508a21c2c12b45c18dfa170c1ea8c8b1b560dcc1b7829d0b82372237ec3d50b86184437e8c7f06e2170464346fd87aa170c308837506fa17046d24611a01a320c1ba8d9e816702cc0f245c38b860f547f9801d0042007c38a86270c22367c375c6351b69184638a86270c22027c69086351a5d027e38a8627013e359c31a8d76813f136438a862705b6047c04f8cdd0c6a33a204fc7150c4e136416d82e109be07b43698dfb1ba216ac1ee828d0912027a369c1ed07ca2942308c36d0541170e1b480391e01170601c87c91db516ee1bb836b1b5511c66d28ddf06da3ee21eac47100460f52238c4710ae7166c01c8bd71db515ae433886b0eb21e1c005806288e30da41bd837d0ae611c40cc85ba88e300e43658edb1fe6170436a86cd0ad611c46ea87c91bd9170626c84d10e32138c173859305e200e476d8df30f9237622ddc34f00721c6427182e709b213442c98ef11fe641b41ae82f1046216cc21985bb0c6637a470c84451c2a18fc32e88670c5241bc0168d2e8b771b4c3168d768ae70d3c1b4871909c60b9c26c84d10ae2170c2b985c106ba0bc4369803905b60b84778906d0eee093433a8445050a36246f9826517290f567f985b319260da42cd8c8b0c62320c01c8edb0b260b9416983d502c9166e2c38bdc893f18dc6e6435d8e321c5c2dd42818c76322a0a5d06d088e3a0a004c7190e26416c31d86331ba200247034039807205bc7f940858c66365201ec7170e2a16e414086c8807300e424f8ff3007a358c2d98610807b00e424f8fc7007205d424f803d18ee166c6b58375069e3fcc2ca80850022004c6558cf507a20b7c6bc882910ae3ff42bd877d1afa34542d880251f6d021601c81750296127c01e8c770b3606ac38b84d10e26137c375808f013a025c6558cd307a201c404290c9036a07742288d731ae215cc1ae46eb807205d424f803d18ee166c6b58ff308f635f42d886118c6635da2cdc63b1ace0e5c0fa8fca89ab1c5c38a8c6c807300f401c849f0b260d5a238c7170e261baa1abc7190e2618ec31b8c830012323a125cc8306ee321a01cc14b093e0d5c3e6828b0c52215c01c83750496201c795845302ea0d6431b84711052331c308859a88e3127c27184d909a2137c23886fd09aa378c04a819c8dfb1b2c7f9834f093e052c0d58715054e054c30886c30d9a16f431d8003228e376226ac8bf0c7613522cdc0951c1513566e68095196911c624f814b02ea410c2ba863b1bda184445f8dd480730d5c3148857093e052c0ba8471007213547f9424b8e2e1c4c37e403987e21c5c38980390dfa1dda01cc7170e261bf42cd824b07aa07d46dc8da506d200e2125c24b070a169e31b8dae8497164c17282d309a2137c83687a508a207941254471893e052c7f984d508e222fa26ac63b1b3e16cc1504357893e052c0ba84d506f60df41ba85a706ae11c615a82b108e10d5e1ab883d117f1f24820483d9b3e00a466e47c985ca0b4c45f47778ae615d47058dd507aa36e22d3c2bb0b4d1bf612686fd1ae1135624f8175057613547f18fc88c23164c38c8713049a054c7058cc707ae1842375c24d1ae113560ba849f0b360d5c15d84d510ae217414583591fc618ae7fe859319d233145138ef51bd236d43be80251a5d13560ba82bb1fe6164c24f814b035600f438c84e30e2e0b9c26c84d10e2618dc26a85b105e2381c6da913d079e37a43088829036a38543758d7089ab18dc15d8ff30c5616cc26a462b9fe616f41ea8e0689ab3fcc38a8c66893f052c0d5803d02ea322c6b7849f09aa18ac7f985950b6616c46d58e0321be349c3bb87cd18511dde145880706b215ec65e8a271bbd18ae26a849f029606ac01e8c8b02ea16866b78dfb05761f341458359197a201c2d08593144e3bd46ef8dab0efa1ddc69344d5829606ac6e484d50a8b18d46fd424b8496410226ac14b0356372424f8d6f02ea13542a2862a8f430cd4363462b9fe606ac6d581750b62380c86f80251a4d13566b787190e2a338c3158ed90b6636aa24fc369029606ac01e8c8b1ade05d42c98ff320da3f142ca83b9093e00b46d5837306de377c6e484470f4a07d465e8af91bee07443e48be2893f3fcc2c9849f029606ac6b7871909c60b9c26c82db09a20b8469384d51b560bc42d9828d1c0637ec1378fec89ab0da483681ab007a322c0ba82e50e2e0b4c38a837306de377c6e48a27227a111c65e81e51a062be404e90410f420a9c26a8e031f3637ea24fc14b035635bc01e8c8b05ca0b4c15a849f1a4e20f48208bd71b560dcc1b78ddf1b9222fe513913d03c920f615a81ab02ea41045eb8dab21be1bc4701449f82960abc15a81ab007a322c0ba849e8eef35bc6fd883d17c5127e82086f11ade2f5c6d582e505a6380c24f8cbd03ca004404e847b1bbe44f46e4836f06b23b643bb8ce31ffa22fc795449f97ae36ac7f9859517ca289c6ef857b1012127c614d06317c52f966e4836f1db22f8e0128ce297af)) (q (ReplayFast.packedGroup 6 0xb942bd41f983f200122e4c18b02ee063471e45a1863603aa2cdcd7521c515ee00481e08aeb0c84733457385ee074408443b38bf20eca2b4c2ef0b3d151e17785151f4915162048f18896314ec409884489470d441f34487862611ee7f58330889f3784420444b87ea14fa21fc76f108a14ea21acfbb0a75107667888230875106e033870287c73e1489243dd8a1e019c08743db8616043a1cdc2fd0735095e182825687ab08a41958c78874b3b7c0bf8e34873708a41528256873308a4152832305050d7618f8e6686b30c540b3435790823de41c6434f865626ca1a2c40b0a7d0bc67ee8538857714a424042a382fa3c42107c20f11150a868278438850314bc27341f58a360c646e5414b8296317a0cdc229060242820c3ce7d04fd061618e8f90830713f41358fee82cb01e4661405780ae1d9a0a5cf9d1fdd04fe32680c3114504162b185690c1d02ce08580b100d902162d586ed0bb500ee17c85f709de1c8201cc6e70b121c8c79240138b9217145934011879e16241a2844b087e1c8c30585470839002638b871900720f542c98ef11fe608c4008814b0026371401d80851b0a002421980b31b92041480d82a0820b1c6427182e709b213446b38105090e0bc46418ff51bb104166b381971b3e439c3198dd90b623742059c013002202146c2814b1b8a3fcc1ea859b0b5616bc6cf8dd91cd6359a004c013002202146c2814b1b8a3fcc1ea80091b92166c2d580b28013004c00880851b0a052c6e28ff307aa00246e885b30b6202ce6cf805d1bb100260a58011002637140428d85007200ec7f985951de208c42c983d50e261c5430981970012216c3f28fad0546128c197809f8a6a1d42042c03b029600440098dc500723bc41188ff30b260f54126908d1baa33fc21a80851b9215d415085b30b62367c04f8dd8810b052c00880131b8a00e4778824d1baa164c8468cff086a134426f845120da00ec7f987150b5217340828dd08077052c00880131b8a3fcc01c8ef1010a36141268dd50db21b3c01d40858dae1b7c01dcdd90b563722009c0130d961544227401382ca00ec1c2801280770f3c4354013810a00ec009828100723bc40fa8ff31db60f5417282d301661ddc86440b3886619d4515819b030a31fc63b805d0b72326a01dc0391db600ec00980391de207d412682311fe6164c1ea871909c60b9c26c84d1016604fc2cd835d05e2322c6b78ff51c0504fe63f8dab07321f22059c0391db60b94169813f00260a047f983d5086605941cc8c8b00ba380c2d885b91ade060c2d04013850200e477881f5049a3fcc1ea808518f6004c6c6859b0b560e643e48d9920da10cc3b1408580723b6c01dc39b227602ca009c0391de207d4126859307aa31ec0098d8106ba0e146af906d030e19d45cf4013807207d48478ef1049a33e463d80130502164c1ea87190e2e02146cc857b0ec62024219877f2192106c01d83cf1abe1c2c80d862d1b29021601c81f51de209340428ff2850315440fa80391de20a0433a844e8503052c01c8ef103ea09346c4908f0e2e0b4c38982e120da432443d839b07320e141e883cf0d96321c6ef8da51bc62be40cd885083eb00e476d814b03ea164c84684d109be114486483d1079e289a0fac0391db60b9416981f5027f43241e8813e83eb052c7f980391de208c41ea843302ca0e641c281f51b1a36246cb8d810db215d404f8d99010b16c404241f59fe607d42dc85b102ca0e641cd83d517ea0a042d08c8a850305941cd839917ea3fcc0fa85b90b620e140a585950b260f5441e82810012224445f8dec8503215c31482811ac60aec6da42819fe616541ea88571ffa408c42e828b00721e741408d7706b218aa140c7151fad07d60b2838507320e6c01c8ef102963f3c0fa80ad17ea28aa0fac4d909be11fc6ff8ddf1b56380c36e8457158d059601c82d30b263b6c17281f502c9052e01c8ef105a60b841ab8281072e052a140c34f00220a046e4434f86ae00e477882d305c20e74855885e850300444428dd50aea0d5c0088d851fe60f543198dd10b6a16c46b388471bb102b605683a51be5039e6da8e1908ae37a2008c63b0021027e31f909710d21972008c011013e0e847f18544813f00440118ff300720f5414080e707e2007c00e8021013e3f8c1ed8d151a3205f45cd4281a0da004401180391de2164c846801d00423f8c1408d6f1b56338c3698dfa85031bf42f1401180223fcc31d857301cf36ac2d486ea80230d3c1f88ff300723bc42c987190e2e134426f80110b5e406c14083dd075241b40738bf5049a2e721eec2811fe6004438c87170b26406c2d7835717ea039e31d8639007237dc6fd80e707c632f2140c0111fe616bc14043578a9e1e82008cff30b2600441ab8635191616a464940118c723fcc1ea8039014618ec31a8fe31bf6381c6bb8bab0b56039c1ee8e19002245bc23d8861080237a41ce84b120d92f8e29a874a87bb3a1c66243db87ba0f6c6744bd789021b0a5d5c17f1aed2e768468450944f0b9416981e48f93360416d82e10b5616bc6df87c91ac522fe36c86df1b2d12ce31c8df6896312cc5cf84b1173912ce25984af175521ae38c87131a95219e4498f96907b18cc64948298302065c6af47a18e121e82403c7130e2a0cd42a887508f930a140c18b908e1736440cd8c8e80a3) (q (ReplayFast.packedGroup 6 0x5438b8719006e163c2b785950b96215c7fe90010b72006402890971b0208e467d4051834a366201bc0350aee127c00880ad003200540af85bf00121c6438b82d309b21c5417084df04aa01442c5856f0b2a16e42e5847f0e1a215c61d8b9f187e30547fe851f02da00dc3be8c2308ae0c6c111405180120b84169849f04aa00d42bb8011015a006400a85bf00a236446d78e0b0b32410c11d8857182a3ff4386877d1a564084229803c80a3002417082d3093e095401a8577002202b400c801500a200dc0e685992086216442b8fc31ffa053c3be805d105e32ba02ec23b005634c2028c00905c20b4c24f8255002a073c2bd8bbc803300540088035093e002427184d909a2137c6a48d890aee064402e8da5015a410c42c8fc30ffe34048008ded00a241640a68019033a09e40e78de2815b1c5c26c871509be1b2c42980ac80bb00bc0084015806a004400a802f0b7e369414e863708e100561be837106ee00bc63f8d9f2276169a008c0350b7e127c00482e505ce0b4c170882900ba06dc073824b03a207bc00a823f18e6325c2c7900100221e941298c6b191e31940f381d2847f002417284e305ce0b4c26c84d105c2137c1be8d491bda163c80080110f4a094c6808de303ce06740e9c23903a62d820f7cd8906fa31ea0e8cc7706fa35aa00ac00905c20b4c32682550b7e06dc41482db002a31cc643823b06e231fc016828318de098c5c24015801220a41be83751a92369400a90590f7a00b4314835b1a45063e4148a1e81cf127c01a88290b7e002402e908681670a44675405d806a16fc24f8009105206cc57c805d16ce08045da405d85b60b8400f8283001216fc0d9882909b2137c073805d0166008c24040b385c22be416d82830e321c5c26887130e2a137c36485630b620d2c1a4860d08a2201c27184d101660f62073c5bf09b21c4c38a84df015a120c073870d0e962e545d78ba90c761a542a88dd881cf137c26c848315f216fc004871905a61c4c1709001197e094c2fc80230ca6039c0e883d1096616ec43940e78e2a2d8c5b68b6b16c21a540d2405d89b21c5426f86e709aa2f5a028cd89047637b201bcdb90476360201ac035006e014424f81ef0b0a1c5c38c805d1f7a1bb43898bdd0ade2be40c78af909be136423f87170e32017438a89b3047e1d647af81d104de2db45af8b6b0c36039a137c0090316065469e423f93661c5c38c805d0e2a2ed43e485c1110907be24f858500121c6438b856f0b5e06c42f141cd8012073469e8d59047a33ca0e6d009047608fc67c418f8b02183201bc037006902de2c28ff880a31c140d4403785ca0b4c004849f006e077c38c84e309a21c4c02880b70b0a0b6430683d880a31c64271871709a21c4c38a804700a201762e790a880a3161416c860d0e9615441ec403789b20b6c17084df0162008402381750046007c00e8283006e12040c7805102162be4036405185b6136408f82e105060024028805d1a32344411c8cee80bb002402e81a51cf2340411c8d48834b00246ad82391a1901766cc8cd71b12357c22d81ed0349014600482e105a6094c16d828300a236646c48d5f1a32116c1378c0c80a30174028418f8dda21a202eca5f13fe038c53440519a2a348c69a86d7106100de38c84d905c2137c3798f030a9e21a48884035893e002401a8037004206ca01bc0091a9a36340c482d305c20144746803680a300246a6823b047237fc8008d02806b00246a68d8d03120b4c17081bb006a09546ff823b006f00246a68af916c2073c0e6886a806b00240dd8c8b1a9a36340c48051006a3724340802f1ade00dc4308e0280a300240dd8dab00a201740048d4d1b1a06246b788611c061b9c5f085b103de37ea01acc8b1b1a00bc01b8d6f1c06099401a4051991636ac1b9818e806b322c0048d4d1b1a062481387cd05161f2c3f2801500a2377c36b8f6f00691a061bc818f9bbe1bec41d40379ade00246a680151b1a063c38b82db0e2a0b8401685b71a4e0a0c13186c10d961b9c01b8dfe80bb00246c687190e2e0b4c38982e12002163c129856f0d021a1c2dc86fb0866380c02e8dde90d732f413c8df6900f18cc31b913b1c0d127e403849e90771c5c389858f1075092e125837b06fa37122ddc4b3039e16ec6f145f989a2137c817449f90d6127a259c5f91b99127e59184b3093e18ec259cb23096637220e8c00916ea07446a84b75839e07346604b2395f21c64389858b0c192be600482e505a6077c13c857a83a307446534a2796462e845ba883d173526ce649862f191d22fe0bb818b18ed221600482e505a6078426f84d908fe324c6f480e7110a0dcc5e148919122187430c8c029123315430d8bf8910b00246aa81cf1c0d21ae38987150e0e0cd43a648698e2e1c545d8486185b60b8434582851721217e2018f66864f0c9c65d42cf85ba0b3c129485d9c122a4242dc6431a7521461898dba908f030c7b2483d85c63dc4416482385da3dea404c68d21791e8620985408f3b0574117477f89e214fa139c4f10ec5088e11182728e170c8c3854779854a3f323bbc51908991d9e2098763863e3e521a2c51906891c2e1528fda8dfb0cd40dd46eb9daa06240c681771e1d1b7e7ee90d08db31ff42498ed28da73d343198f448c570c7c30f807b0ef1182e3b587208bf300240e780048af7) (ReplayFast.packedGroup 6 0xce43ea87f51102449436e8a628e9f1f747b047198a4a149c4a046f589fa13e447946db8bea3fba364c52511b91b1e2fa818289eb23a436388e70d92234407b86db11bd03de19d865509ea401c07b46db91a223a436d86f38442227a377c77b11b91b6e07d833b067204bc45d84fd11ba149475885f50bf11b263a088ed0d4704cc35146c78e92234439e88ed0a4e1b1619080fb0d8a13f445d812f0d451b16387833b06721f4475888990c5e1cb2351c8dd0ff6227a343c73d11d917e619e88d8859317e41648ec28cfb13d433e46818caa13d421b467d86760ce438786550f861fa2334c73911d9198e3d9882c8cbb14c478d462b85fa407a26cc32904520c0c07e825d019e1c0c0928123024218ac07681fb11a6198c0138171023e136432e4663865208a40fd88d3051a198c363865d8bbe197433e86690add198e11486470cc519b62dc8a4a8cc71ae43a742538e06033c1818c9f03aa094a32ec22904b6075476d465388062ae2323ccc90cf61f02315c229054e2da2314c7c7076d095e11482568c2316e4260862a8c1b169c05acfb10169182e19c833b0f2117e625f84bd0d1a118a2e5c2fb04ed170614b829314c116ee53682911525040e2e781531eda0fb408181c30cc615ba2dcc31f080616c630f80ea8b4f13b41a245998826441a2c4c5890bd615ba2cac4ed03e9163e40a8f6885c30c7c27782e08af713bc42f457788263e3a2b8c4ef1da60e322b5c7e31d85152e21584a5090510f62868724809301243af422d8d4608b414343cd8616390a1e1c3cd078610f427344f7849a2fea271c29b06a9137e3d98f751ef220fc26dcd650c7214fa1d2c609074a1f1201ec48d007902b600480ac89ab146440442398a1208e201bc4a5006d1346191877887ab0aa41ea43cb8a1a3b8200dc3cb003512ce30086f48943002469c449f801231ca23dc6c50d8111c607e887c883b16046ab4245801209121f6c58116ed0f8e2768a2106b613c41f183db15da1fec578873b04422baa1f1c21914290f6e3e2860900d61f1c1d2d08f03c50dd67558fdd1d850d6e2778a2c86ab11ec29e40e781ce20fa18dc3090c123afa173c7131aa502d617980b4847f0bac11f42e188263e5216dc0830c3a0fdc74e429585f60a54198424b8c9a092a169c2ef0db61c7a14ec2ef05360f8c3fe428b9f5e3aea142c4ef14c509be63a833084db145c29e426589320142130c4ef0a79092e0618f0a847f3dac694423b8a220f6a0c5c2f90bee103c13b41198c3e020c08c4177874a062c0bb8e3e847319b464642278a5e34b2111c6ed0bb907ce1fb8efe83e3103c20089c083df398c70e8e25013a39820f6c4db09c211fc2a7916083b7104c200895e83af10042048aa283a718243a541898312074c0cb81951c65074e0c48ee7033238ba0c4c18919b5074607182930d220c647bf41cf9eee04520e6c51d07fe06de1a883ec834b19ec3ed8cc8833b05947dd885e83231454028418f8d6e1ac42b7418d89e207ca0afc51b1151054628c84eb0ed60e320a7c7a91ef234120a6c7a91ef2317c7c5871e81cf3dd441640bf9d6e20b2057c4f701961072056c1d703b60ba2055c5ab0c8e15ba02ec0bf04c2089c3cf80e880a313ac29e400f98be003c06c403d884e145423240378a521e3201acdcf069a163c392401b8bd60eda00ac56b0cb9004600d8051093e00d400a85bf001206cc00880ab00521842008c01b015e3c24008401b8036014424f8035002a20a4008848b0b7e002416982db0e261c5417086ef0df60a1412a81b3006e00f402e8cd70a9e07b45c18b8116fa2dbc5b88b7309de0bd47cc405d80120b84169825500ba286a01ec00905c20b4c12a848b0e261c546af8d391af2334c11d854f170e2e345c78b6f17160c540f884ef1ccd00de16d80090b7e06cc17082d304aa0a144148749007a02b46af8d391af208ec5c5840f006d02b600482e105a60954389871500ba366466b826d03da2e0c5c08b7d09de18cc733405d801209946ad8e1b19da08ec0f68b6e807b002417082d304aa1c4c38a8b85172e2e645c982f50c6e00f2028c015006a16fc24f80090366127c01a8015031d00f627785190c15005601580350b7e127c004802103762fd400a84d905b61c54013811f144d0056010849f006a004401785bf00122fd40dd8611201a152c00d800905c20b4c37d8255006e00540e640378e261c545b78b8d171e2e2c18f84ef1f29006e0d480108033109c27a8eb8802b111c06b4011802200d424f8009032e063469e4011802200bc00c8015002200d42df849f00121c64271871709b2134426f80ad003635042cc803d046200dc2dc856f0ae2410c42b8ffd0efa00ac688403789be138c00484d909a2350401b87190e2e1c4c38a847f187630f4386858f20361a1c6aa843317e6128430f8354807b004400c801b09be138c00484d909a2350401b849f006a02b400a85bf05a60b8401e868b08fe30ec6098e890e1900f600880190036137c271800909b213446a08037093e005438c82d305c2356c2dc907504aa35fc60940378012114c22b84591ab600f4688401b893e00d400880ad002a002438c871705a6136438a82e109be15dc01b858f200215bc12985950b72172c23f88591f8601445c48c17182605440b6801b180e1a546864051806a15dc24f8011015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ae197871b00ae1d52133c8bb007a015c3b588ed04d6101c133873f1249099e38784ef04ce248c3d1851e84cf1cfc277870f06760ce4133877911f9099e39f86a709de1d5c3098267123d101e39f892884d7015c3e68949128e1a9c13584130f4220fc7da840712121d5c30987bd127d101e02b89490222101a135c77d062624fc02b8949080209ac48a47cd84421f343eec05711c91f3616487cd117a1a9c3ab861309de048445882678a2e100413347cd920a048445a47c98a2e24f23dec3370672145c1f347a386760ce43bcc0fb0a3639fa3b5c73711d91a662a0880b10850b2628d82c88d03205c2a043e9866e0ce428b83e889e7015c340894309e624d2340c4eb09da24ca203c313127e100c20342c981f60ce419d870f09de1e444208260807b015c47288bb007a13bc47482c911ce1cdc3a288ed0cd3234429188dc85930b2409082c9113e0a6611082988593015c472803d09d6237c27688d909de23a41858337117a0b24476873b0cd2232406783dd027519a602b88e5007a13bc4748337059223b439d88d106260a6c17583310ff2205475584b58802237214cc12311a100f602b88e5066e0cec01e868b053110fe45e8121113d00f602b88e5066e0cec01e829992fe3eac4218dac807b015c4728515007a23a414c88ed0e6e239c34888cd0e6e239c39d88d100ae23943d28681051e0a6c46f88c90452328a14cc05711ca145438884b511ce1d1446887c1117a04843794267866e0ce421f83e6807b00f4466805711ca145419d83370cd211940718267117a048c3de88d0807b00f4387805711ca145419d833904be0a643e4870f00ae23942ae800d0676155c19c811101ca048c3d1853d1cfe234443a8841057e1ef434c8f790da21c7a334c0570ed6239214cc0570ef2239201ec70f00ae239428a833b066e12d434a88e7119a0a6446f866911920c0c15487cd01b600f4413881f087210dc061864d21351f36114805711ca0a1c19487c111790a6602b88e5096a239c28a833b066e097446487cd11a214f43de883f05322094460846501b60a3c3edc16b05111f0619d83390f811f3602b88e50e1e145419d833902461f2645e87c181f639fa3d2c33b067214f43d2883f05820afc3ea47bd89de0bbc3d245238802148a145c4ef05161ff23d2c33b06720d5416282c71cfd0efe19c84ed08160efa3bec909024222da3bdc21712191de619b833b0a2a39323b5cfab108614f23a7c30b0a2200d411d82df069a162c1e646c98552095a258c6c911f90efe25883be8d93048445346c786760cdc4bf8fb303211a06275830b0a2210cc19d80511082207c21c8437018619340878dcf079912d625a82c50f91147e0918904896b1c4419d83370672147c34684b48a5b0cec34040578a5a015c46846a391ba1fec476468798be13f475e452d8ed604ac35188bc87ff208c46643ef97e2176a125cf790f52317c12587ce80af0fbc46a868707fe1b1c3be86cb0d9210ac27f805711b2122c29680ff11ba0fbc3a788ed0022139c1da834301de063c6b446c791ba0ff42a786870d960cdc2e285510d8d0ffe45e88dd07fe1de43a788ed0e7223a427e877a8a9714a42a5477d8936237a3bdc70f01f60cec19c87cd0a4a3ac2343c68711cd1d7e33d87c48d0f1a1c1f788d511ba1d3e1fe8522881b1ecc20646ef88b608d21ffc3ff0ddd1c6600884e68a47148c19b83390ebd0d9e1b386f58ac60d22206c40d1179101e4848407127d1bbe18984068d93238424a88e68cd30cec1c6865b200d10360b288dc880f01e43be418386220c4c47d40578306015c18986c911b9060e0c1866906721ef20c1c18307de04bc203418380ae04441dc818280af015c3d286ee880f101c20688aa8d930cdc19c83f70a461b247b046ef87de0ce447f84070dde1ef448446ef80ae23bc481812f0f82228202bc057117913ee388833b06721bba02bc05709f51bbe291874e89f704a444f426b81061df20c1c18311b209ac47b86ef0e7223e2135c8e90e7213ec38c826a8d8f3cec3ad8f2c89f71c44476426b89f603ec19d83390fa21f5444c880f0ef6438c476418387de1b1c37a82ef07de0ce40c188f111e6167c2fa840704d5060e1f781830bea1c3c49589310f9b03ec19d8337067214941fe8791103218bc1f3418381f60cec19c8eb10a4a24b44988339080e060a363c33911fe240447784070d8d1e3630c89b087df0fbc094878c8f7b0bbc27c87bc8f831f0439c890a8f830c543e047cb81e21aec6b44057881a015a334c66911d102be32c80ae8f930cec19b851f0d1a32947ae478d913e08843c647c384522caa3e0cf61103613d23dec5f520911e9609288ba8f1b234409583ef87de22f227ac523066e0ce430c8d1e87df13d439c83ee80af0ce44e184fb00ad1df619b83390a4a3efc08b43ef91da237485683390c320cdc29388970ede0fbc04188c48ef70ce4317863507791de645d812f113d1d7e3648cd88ddf149c19b833911ea0fdc85686c98c323972362c2ef224913d636488e909ea1d7c38780fb0d8a1de43af83130e7a239c37787588d8b23a447686c50ebd1de63d9860b09fa22ec09786f28ddf13f445d812f0dde227a3afc75f11a21dae3a088ec8ebf0c8429388d10e1e03ec19d8339026604c445d889f11ba13f4825877a8eb30bbc38780fb0676) (ReplayFast.packedGroup 6 0x18dc1de8062857f13cc21f86bb01e2101c49c418389e610fc26482bf03061a2c27487dd096213ec39b894489f7123436344b1857e1cdc4a342bf89d21f74258803d0e1e0afa0c1c43f007a1f7427880f906760ce43ab873703061c3c17d84f50faa20fc440853f0c721c8215fc7dd09e203e419d8339057e39fa27ac4b10fb9060e309803d0fba13c40c1893e89d313a439b88e889d313a401e82fb0e1e1f7427880f906760ce447085151cfe1f5424887a7107e220446a80d90a7e2ba42fc44e9887e132601e87dd09e21a9c3ab861303062372258c5150f9110fe00a88bc85931f7419b85c5081e1a641bf4057802a22f402b88e90e1e00f43ee84f101f2237428b860b1082112c02b88e9007a0bec3ee84f101f20ce419d870f11ba145c3e8888b0e4217c427482c909921ebc06c804d087e030c24587cf0c9a133c30588410a7e0fc47e8857b096113a63ee803d09e20cec19c805711d21c3c07c8e7f09b71f7414cc51711b9015e25b84e8802b00f43ee84f100ae00541dd87a2802b1f7428d803d09e203e419d83390532136c38782fb09921f4430587af111621043e7872110aa0054164892087771c3c474429985321c3c26d4299807a03e419c833b0fba13c428d87d111160eec14c864d0f9e136e02b88e887771f7428d8057018610fc4744299807a015c26d848b007a03e419c833b0fba13c428d87d11116015c14c85f11fde0eec49b833d08f224bc2158491128d0eee01e80f906720cec3ee84f10a361f4444585f11fde182c420805707750a6601e87dd09e2146c19c833b01f213243d78109009a122c267860b108214fc1f887d11116015c7e882991fde24dc1ddc44b127d0a6601e87dd09e2146c19c833b01f213243d781090c16210429f83bb11b1005601e80f906720cec3ee84f10a361f4444587cf0c16210429f84c90f5e04241dd81070ee61eec2af855d000e155c2aa855b06260a641988759002913ce25b88ec859312dc3ee82c905bd015e08884b7007a040402b813909d31cec47643bf877e1f7226dc2fb11d112de3ee803d096e13c407c84fb11b912de18f88c4802b08f42b98014873719d41cd44b1824e22b2243c6ab0d4215ba21fc03d01f20cec19c8686881b0cac3598734880f10ac29982a18d02026201ec03d0fb908e6298821581de047a01ec03d1175060e20082a0807b060c01e82150472237c27585190e22044407d860b08190f7e2d5823f0bb9085601e8183113e04b44688121062a146438888df117a13ac07d860b11261ecc420872d198614fc1ef88dc807b23b401e82150306101c47442bf857e237a203c73705bd08fe2c185810799060e10a8183047e1dac474423f8306085447487450cd1060e10a88e911ce00f410a840704d6060c24588c9087e22f409188d1062a08fc45e85190e561e0434588cd0a3e35a221fc8dd215a186420088970ede1ef2203c8e7077f124c470418391d223b4473849d09262354470873b04d6234446483e905d6060c45e851b224a1fe440a829f0bf1060e476873b03050ee604c80290cb90b7e46f849911cd0b2639f88ec857f123447042a19ed2205c3de4215842a13bc387833b067203ec28d87d5107e220426d851b0e1e13bc07d833906761f5441f82a1113e15ec46e42a1825a234214cc51b09de0c4c7134215917a048c0c1c1210de6234201ec8bb03061f7401e821509de1c443d1889f04730a6445e421589de1c4409087a3117900f601e88e103061f7445d8215024622f409687270d4622c42008ee32159085647481830fba146445d82150186234411c82bf05420ee4291840f080d0afe2a0883f111e336446e42398a320ce411c88d909da14e44208811077a17c416f83cc8473236428c871109da102c3e0843e842b22ec18581830fba1464388823b009a085415f891d07ba229c2098541107e3ed427a891e842b22ec3ee81830e4e015c11c821503d2099a10ac30b07ba1f1c11d85190676085429e8841103e0f5c1e6864d086e1dea11cc8bb0e9e060c3ee88bb04d608e416484ed0a4624c2164c1830fba14643d283e911cd08562758214857f13b41df87a30961085645984f30f8e085448642a1867613ac150805084d719f466482790e05060e02b818311c9099e11d851119520f320c1c26711ce060c27588df030613b446c82c9085622ec0c184e904ce00f413588e9057e0c2c38980fd00ae0f2c476852f09ce0ed40c78779096e04ec46880670e060fa446e88c908020bac2438540896f015c25b813a8ef314bc215832d01de047c340c029091112de09088bc857f1cec091890b025a22e420982bf1281060e01e88bb04ce09ac47488bb03061cec091890b025a22e43d182c7096e25020c1c18311a119f6288842b0cf6033c253845083070b2445d868111da060c3d285170cfa1e9428b851b0242240a0c1c28f052e233435d832b0ef23f6c45e81831be91a061f487a50a2e146c48188bb024219f611088b087d30a6c46442c9807a238215fc0790d020fa2135c8e111da1f74164843f0fba09ac3be88bd09de0afc3fe888b102a048c2bd891e857f0afc091852f0e2a03f448b892108561c0c48f804d0a2e0efc6a1891c8a5b145c48f42bf8a5a2084443882b057e19f428b8123123d1df64938123120d1de619686bb15f5147e07888bc880f24c449c833d1259)) (q (ReplayFast.packedGroup 6 0x14640f486110aae14fc41f8841111e3de436385b917d61ff45f641e9885607a4241868b1c8a08be44c8815045d086e024842b0a6a04ec29883070d9a12a47f484830c0a17fc24341e98a32122c29e883f1096223c3b986a30b7229647608a46812b14d409d804908561464298809500521974244821b09161a2c2ab853d16f221045f68f790ffa12a45f540958a6a04ec024850b085614c407e871309ce0edc2ff81e90799012602484eb09da2a92024c0950d9a1b2c229822f10823de441f888f0a320d1433483151c8a0b4c14c872d0b3a097c1778721050a08242bc85e70c7e243c024422f8b4e217c551421b89121b7c2404095812a086c31840958a6a04ec366809501de14c408f82d505ae189c11783cd0c0a17fc24383cd0bfe1814313864b0ade173c11dc36502de16f2117c6fb0cbe19ac3738723090a43f42f781d986ca15ba08ec5550799025608d811d012a1a741e6409581ae17fc28887130a6203f411d8629012a076427382e7004e0074217822f055e06c234ec6fb0dce17e60148484868b17e42ab83ff0d3a30c2169c2d30689192e217864a8dbf122c34583588d9b14d43a9468788061a1a363cc330f023082351c6a3183602cc61246a3862a3b043c08c0a81670bac059469d871a30d234dcad509322b0a34ccab709322ac22fccc4317da2f3c5f485f917cd1a1e2058aa28d0329641ff8ab68cdb082452e43458412291a169cc430cda0d1455682d314ed19a662186690cdb08245294669868a2a8c2dc8a4e868b0d1442082091ef20e3452d46318cda2a2a308c403081630ba14ccc1d17aa0a6460c460b8806102c62045f9871a3ebc1a242d38522196c169457b9fee41f41934567880215c216dc9a912f6272416d89d28abf10244e4455d87ea1b7c171452d8816145c296881721a107260ef81e30b0207222abcc0f179e119460845218a6a027409b451f89620cec39d8747013a258c2ab8ac50a4213c428f8aca8a43157c58d451f8ec62952268c2cf1e7209621c2c1531f1a078c3918800813b258c19d84b10ace02740988ac50a421cec11d813100d63a1426883850a3e3dd441f855c8a3f057c52a409d821612c4098856712c6155c8bf808d0bf22244313857b1cca108428f809d008638a22fcc4b10e760cea2bdc8910c4e3a721c2cb4909da0e122b9ce7101263a622aec55d0a7e13b46234567824612c22b0cb651589155e209855687f3080451e416580f214940b2861907f1157e57e83ff162115762d38aa6870b0e145ac455b902e07ca2abc40518a1155630285ff0add14b628b807b0a4718740f94521841a08645dc451f841a087c5bd43bd98c61ea41de44fb85e6042227ac5671a89133e40a885e896f12dc26744f389de14fc7d7883689d31ea473d44db9f261ec441644d38a361dd40af44d18826271219dc96304420cea25cc7171fa5012634d87ed0971001e0038048801f001c00744cf800e1582264c007109d12e600387ea896f001c3b24387800e1d7219dc96306762a3c0958a0b070e1d0456540639eea018a1e0c5f5078112d6326871c86770cec258c96304422a3a0dac80503690cee19d8ac488cb357440d82e2887f145c55943bd908215ea19dcac9077a0cec39f8a55087e2b1c4b18ce7154e0bec20984ef1566145c7b4807b0c3a172c15f883f108217c455e8fb50f520fac06c83ab009a353a227cd4f067a12e4267433b86762b221f0c33d07c10cee4b18a5506762b2a21fc12313e10cee277833a886f0bd47d243ff880618421f4c4f116310efe1148224877b2b144b18ac91416061452a43bb90020b3c326810b1a7e1c721c3c79514a90e163b38b34867716e455943398e1600ac26843378a4a1874041882d1efa07ca16fc2ff1b620a94380815710010b260f487c4857f20ac7d7826485330fd412bc61f1c6d06fe20086191c6d060e2008f8e81ef01f4064c7a91ef20322074c31d0802020c7c340e5846e06fa064c00705f613f462f81090b3e02ec00b878280c713f43d388810ae63fba02bc44f053d00f616b81ae802b001c32b8f931146222c05d80c90ee203a406c90170f3d00363d98893046a332c34580db0e15001e003800d077e001c24584f3087e00543e587dd001a015c01e84f111ba145c031853f10961dcc1ff88d080c712d43ee40158fba001c0c182de801b060c47340078306015c00389270416244a003c007007a1f7427880f906760ce400683bb1cfd003600384f3087e015c01e87dd09e2145c27a893f123e0bec07b8939057e24647bd8297061e1fdc3fc84d30a423de440a85f1009a15041f88ae912623f44005c343076a063c3bc40078fba0a640058007007a1f74278853d0f4a2104147829707d21ea4466884704ad002e02b87dd0a5a00f43ee84f101f20cec19c8e7f001600f43ee84f106760ce407c8e7f00ae0b2448d84f3066e00346d1839d072e36a46ce86cd0c6236f43988db2801b015c164891b09e6060c1c383850eb6370c6ee86310d9a379c3988df08017001c02b83371bd636dc1c382c91235001e02b88d10c9a00f43ee84f10676136c29e8841103e10dc19c80f91cfe0b043d481070212212c3b988430eda204441f8825058e005425b855d001a001c2ab83371046349406687930f2e43c4437878701ca119434e86e1007a1f74278800b000e0ce411082170c76) (ReplayFast.packedGroup 6 0xae23aec04905b21e5c3ae47a380921e5e02182b70bb21e8a3aec2d90092181c29a80430bb21d7216cc53508420b6402387c10c0e14d43f187970fca104c0fc47e5823604da3cbc2d9041a285a0fcc1f90f2e2b620fccc6103f21bb42c38fdf09091f8e19a80488fbb2ccc0fa8bda8fa3189c3e5ca17207a288a16cc2d9003a1f2a369c6d30f9b18bc31b8f468c97078c0ef857905ba192a3e5c2d90092181c29a801f0f4b04dc1998c7c85b30b6402486070a6a1f0438bc73f0f4a1bb42ea85cf0e2e10bc09b811b208d1f0602486070a6a1eee3d081368ebb1d7409b41cb8396078a16cc7bb05b21f023e4c15310023e323e0c5350c0e108c3dd87c10dda04dc08d85f88f87083424b47c180de07ba3decfc503611eee02485350c0e04dc3d0801d0f4b0adc3d1c02703711e8619282388ebb0c94298811f056e00ac0dc44358a3610d40af415194a6291c52e815114b5125e5298497149905f60be8e38830338e40c08e4e8c47445c311460780921cfc29a86070fde0acc313875d024601ac3e384b3011a212433984870ade0d9421087a103dd0d961b284ad05a63a0424247a186ca007c01084850e0a16f23cfcb290ec62c823cdca1709a627e2303c0490eba0cd4303865d095203cc8828797805e417a303c75d00921cfc31384b30246023419987c700d603f417f853501ae12a410d86e709ae353c3038629079e07ba3c9cfa30c4615e433547878a32284a3aec0490eba1cfc3bcc20d0ef11e0e03c8bfe8efb13bc2768bf68c9310bc324877b91a615ba3bcca5d13fa29440b28a4e8c53007c01184850c52121a3bac1b303621c14376801f1dd51dae01787050056417a3b2c02f0e0a1bb453e475d824601223acc07b00ee2d423a7ca8b0ff6280238ec2fb0e391cae04182a08e4310243b1471d91263e0c44c40e781ce3da238bc56f0df7189c25946f38b6e16ac1d4469d8e621a72373c42b08fe00b483b44c389860992353c50d1c011a76259818e841f1fcc24c820e8cd32c5419e8b0a8ccb12a410d8d688cbf307c62d8cf11639179e35d869c8b3b161c2ed43d39fe21c92186c9db0ec6269215cc3d309cd01260248b4a84c7146c28b8978823b3c441318f1c821f0ea42c2834c81a30c4c76040959c8205fc78640498a6a04ec29a804901a21b1c2f3810f012a09ac3aa40958d6e1ac435d853501de1d542ce82b9012a1cc42aa841f079a19dc08e847b071214d420f85a7207d04760f88085207d043e024877901a314d409d80d10a6a012408e810e860f234c0c7411d8f8e1d5408e80d6821f1d3c29a875501a30c3402486a70cbe12b4332852f0cd2122426e84cd0a6a108438a830701fa034408746df8a2e07ca32fc6a70d39179e02485e70cbe1b1e11384a90d4e14bc21586c1805a11fa150c51b1b15043e297810f099a0a847ea46a39cea39540488ea08cbf14d409d865f0092179c35380ef0d3b19a4242466d8d4e269a335c1c303c9197e29a813b01de012429a865f027619a601480988cbf179c25680490cbe199603583468cbf14bc353848909ba13342568715060e03f429a810f0842034606883468c5b393c729862d1ca1179e29a813b0092174c2f380950d0e14d420f80fd0e2a14bc288842b09ce09ac32f8471003628d42ce82b91e4618bc790465f812a03f438a852f0a2210ac273826b060e197c638859d057239bc74880910f0a390232fc32d0a5e046c7f08407076e28d4314d0d711a517fe2ff90b90799179e314865d0442179a32ec0d70f8d18fe07780988c5314d4314813a8c63296424c8a528c53088429a80490ba604742f3ca8d1512292c549852d15150476288852f060e01ac3e386090f8a03bc08e86790132070c014818f03d116762f3859c8c23122486b88d3076d16762ce8a728bcf16742f346018a8214f442f840b0a362d1a2f3ca810536297a146c0270519174e29a875483d31224242911109ba1f82024c04912d607a402485d309da25722e9c5d3009206fc4af45d3809225622ddc2a90f85169e779895c8aaf155c4b0459d8b8216ea2bec2dd0af90a36114828c8af3181c300856e8aaf12644b343c589de13ac4ec41e98a6a0f140f444498d7a10ee35a856e878b14d404f81e7868a1d4a08ec6090f8a1e6c0f340498a6a1d4c08e80490a6a1d441a2c66f0f89034606883d883bb21ec4c9842f0911047629a87530a6a012408e830d021604343a887ef0cde39b430285ff0aaa0774243836504b20b563848484855f195421d40e1869a1614070411d8a6a1d4c024830d0a6a04ec3a887ef0a6214443378e6d0c0a17fc2aa8487023a12b4384870522f60abc3138365004e16f2157c11f05aa10a4157411d8a2239b43f785550a620d9408e430d8a6a03bc09d42e789de13b45564049820214d409d8111009219b47d44291950a0a4453842d38b9a174c2b742af808e07ba14cc42f090504762428d610dce1aac08e42859ad2197433285b70d8200a463841e983d2027a024c535009207a43a8425f878a07ba117d1170965086e1a1848683d31f1c09d80d7012b1f1438987c70a1e14c407e842b0892139c1da80ef1fe20d9432e40498a6a04ec077804909da13bc10d8aac809314d409d80ef0a6a04ec2988095023e0c34024842b0a3207a425484830d1608bc39541e98436012429a813b0a62025408f830d18e2))) (q (q (ReplayFast.packedGroup 6 0xa424040e1823614c401cc10d00724442055c01b00921f8c12f853501c20296046810b014a03c40e586270966009c3348b690512175c05541cb81e21aec01382888217029425d810b0c4604da085c0f10bce10d2052c08d021600948b0833305fe14c409180d30396029411e874b0f8a0f048848d1b091219242eb8668847b14c419982ff100a07b40d885d10bae054c34e83248397072c3a587c50782343c2fc41cb8a6220140dc81b10ba2175c0a986490d3a120a085c4bb0215038629a865d003601243f1825f01c202348b0833305fe14c409180f100de05042e885d707ca12e40f290af0aaa28d43a540e18036023402487e30cba006c012853522c20ccc12f82ff0a62048c584806f083e1a1c070848b014a15040a08841108616fc2e885d70f521db40e5873b070a19242b8848906d21a2c37086e3047a196475989ee83971d2c0e581530c92122486b83068cef0b3c7c6465d84be14d425d801b0fc6042a311c1230119042e0868025090a00e601381b90b56167200dc01b00720cf401c810b0036012412f8535088f1f0421087bb0bde17fc22387c68bdf14bc0e984ca8073042c021865d18e2042c00d842b00920ccc3f1825f05fe14d42a28423003e17bc8b081370a1605ac62482890d761ad435e846f0e96188c2aa80390e4917be0b585ff05120a0c26b852f0d6a1af416e874b0c4e17ba32ec10b0036012429a865d0e76184429887788c234584284871308560ccc17f84e7003e1e94011826b0c2100e601c8677010a1b4a32fceef20021c9232ec10b003610ac024833304be0bfc29a874b0e2a14bc8b0801f0f4a008c285848909ce1ac41db85eb0f3a234a31ec66b0c4917fe00f80231e3509ee1c8874b0f8a03cc3ed86bd0df63fc2085c10b0a6a012400d87c11a8e07ba085c01b00921f8c12f853502160bfc13d80f30fd117be28485550e4a17bc7f8427b8022108c0f785ff0e9603cc81687db0a121ad435e85550b3a1c9413d81c31fe117fe2978a3502d61d72085c01b00921f8c12f85350bfe042a300c3ff140d17fe19982ff083e07bc81682e90e76189c8388509094e10ac22887230fba0ea42e88ff11a36070c87d85ee85d3129c215874b0e2a14bc36081b90362054c0ea82e90bfe1d6c78d45ff885609f43ad847e84cf27f411a8a5c8353278c06c8a5a8217006c02483330fc6097c29a916102161e94285812303520044215874b0a5e139c1db85650691042e21181ef0bfe1d2c11c81370216099c33b83488bff14bc01581b908d32fc42ce439798e21f0409b87c7070a035a1c8c6bb03bf03cc3ed401b8036010c234401b803611a41cb853500920e443e0801b06661f8c12f8e170d32077c39d869b04721fec6cd41df8f82458419982ff0e9614bc2ff87a50cba054c3e4855307da077c217867e8bff11cc11c813688e71f1c06b802b213911a600d843b8a6a10821f2c2dd038610ec14343918a6a107c00dc04904be14d41f28391003510d63a5884d0f890f060a984d083db14bc19982ff0dfa06e42a981550d3a05bc0f68324872312ec3e0865e814b0e44052439385120a1c0d08a18821b00bc3cb40a5872638c200dc3e504be14d425d801b02d603cc021803186c200c200dc681009a0f9412f853522c2122c3f1804900361e9409186870a8221143c7810d00660294149c20d13fa01e4528410d824604340d4c73b0ef10436085810d024606a429a84bb09160ccc17f874b08d205042e885d70526054c6fc429398861804421876d10823de440885bf0d0e14bc02686490912139c34583ab086a1b8437183c121d619641498c2687831be41e08a6e886b10d455f44698a5e11a42398471064d006e34083e504be1f8c024853522c2006c0374369961229c48868c09181611945e64141a1921bf200dc47708ea06a429a84bb0916048c086846d00860da417f863d00360edc0e181410bfd18f606d817508a614d43a583270c2600ac0dc81b10b7e054c34386831886150438488451086218c3b684350c7a19647988f151f4e2f7a31ec6f90c7a17d41068bd48d030f9412f85350976197e1cf81ee8ae3150442087a90d02197a21ac7ad086a15c456943e5809214d43f287c107c91fa61b0816b00610f961f2804303dd1f961f2804307ca0d841d485d706991f76017875b03710f96024853508260f943e087dc8f871f143a547c180d61eea1f2c4130fc605d422987c107ca1f7403787c302d603cc0858f1d1e5a3c4476491891d691f763e1857287cb1f743f187c10826097c00f8021090a1f0c7d08e991e7e3cb4764811d1b060f945ec47dd88261f0c71d47c184be00bc011879790da16723c1c1e30e4a0554010885b0d0916760dc859d03611d760dc81b10b0e3fe221acbd3086a2d02384c54110823de43ee8435167e2d543fe8b568df330645e8818516791b06297802f1afd0c963248488832b065403b8782832b2d4c03d8b3a82b715940ad417d85fe03fc29883250c921b042414095812a06540be460789c2192216cd06d0311097e30380490e8a0b642548b150e0a1c24256873f0a6a1be402387bb04be009c63046f980920b6438487050c0e14d43dd8669804e00740dc45b98f42012216cc60700921d1416c86690eba1cfc10f825e85cb1be42e6864a8573007c08f425f942e28bc2dc8a2283bf077c0f182e504be) (ReplayFast.packedGroup 6 0xc43f18085034e05cc31381b302a6008c3dd815d0f8e111c06b41a782e60bfc0d381ad212a1f143a586ed0f82192a0d3c1730c4e12cc0d981530f761f1c06b8447043612a4330870c82e71cfc29781730d6e0c9c2d9801f222105ce39f8173036605f62ed87c1054505ce17f815501c31a7419387c102e5021602487e3066600cc0dc853500620bfc3e080850b9e1d2c3e284e50f75021602487e3037206c40aa808502a6004c2ce87450e0a05f44a6895312be03a44b440338a5e06e439f8468806303840468031008600cc0b585450a6a108c018804900660aac191823b047e1abc35e86bb0e96189c2aa86d300661aec35e86af0026038423685350846176c84a81a6847f007c144423b8d6a34ea0e4c3690c4900c6019816b0061069e313804905fe00cc155832301c2004c29a85d50b021d2c16d83cd01e6127477b839303ba1a2c5bc81c88063012401982ab036206e40aa814101e600c20cfc19f0d6a15bc2aa866a833f34ec32283248283021407982888067038404687e3028200cc0cf81a7192107864e381dd0ec607220eec97513460b344d641c993ae25f419b89cc80670504021803282bb1aac2de41518b4e1d144e582630a7e20fc7ba894d12d60354661411d9f8a09c40f040338fc60504009804901c214d42118545066611b40199161026e007c0ae862702a21d2c6f78541023a211425d880d0c2211bc0e4823b0b7e0e0a0e4c1c91f8a06ca0e4c23f0bb5054600985450fc6012417f87450eea272c0aa81530c52122c254896b0ec605420aec0e10282007c29a801300921f8c2118545026e4584199802305fe1cfc2978def22223e8408e84bb08d6142c08583b711a617ac0ae90d6823b10d4764811d133505061dc83e5009214d420f802f028216bc01587650026169c0708263026e07243a581dd094e271c186895d12ce254c4af855d12d5077600984851a360f342f8895d04c613b429f8841102240444af41418282129c1d441c98a6a00bc20f802b02de07240aa81a105710726024873b0a5e1cfc38a80e10a6a04dc8b083330026098c3f182ff037607242df85d720e20ba413e8dfd03b90f961dc80e10062004c2d380db07ca25744a68307866e257a13ec53522c2012417f83330c0e004c2d3852f0e76272c29f88430eda0c1c193868b0d6209f423d855712ce26bc370430788e205ca13ec27d060d0ee600980e104c610ec3f1804905fe14d42218349083a05540dd9031047e0ee43a5446d937e267c4e0833712ed0ee629a80490fc6110c8b0802b005e004c297873b222205bc35883b9010a0fb44ae8969086e25521dcc33305fe1bf41dc815521ae1dea221c0490eca3f1437e443b8fc61ef221acd831d310f964d089750b2a266a070c5b9003a14d41f285b90fc601d400980e10aae169c2a0883f1f6a25744a9895f0c3a1b7a1f2c04900261cfc3a289cb0b4e25ac3b1895287c70a8c2ed43c18eb22ff403c8b36877b145c77f43b98562154a1d1ca79156e1e0455d4369838617a215cc3a9094e0d32142c7fb15310a062bc85e084bf1864528410b8e2a0a02037c41f0f8a0cd40378025003a009c63083a300521ba4242406f8246006e07787a48027087c1dc810b011a3f0403783f10026006c12f8535083e1d2c3e282b9094e0a1215cc2b906d10ee6085808d1f82004c1de84a707710ef6037804902160fc400d825f057215044208f7914560234091873b13be28b43f98a24870b12cc0c78326864b15540f2410b80920ccc037801b04be14d420f87c1047204dc3e383a50e960fc408542b99b2628aa037c06f0092007419a82b9004e076c04a42b9882601bc00d801304be023402481231f82007415c8029075208f487242b98916129c2a0883f1082223c7bc8a2b13be289419287f30e7628b2151c58119ed08f61af85ab09090856630802f0751065e1518f1c82e742ec31e411f890a0cfc34e406f843e01ba049ce91012639ba037c01b08260124199825f0a6a01bc3e085ef042a04dc3e3810b074a1d2a085c73b047901be00d841300de1e6c27683e3164901be0378049066602ae29882b880df012419a801b04be14d40f780ab0f8207bc29a8687039602540cb810b0b5e433c03781730aca08fc312874b0a5e28d2055c0490036104c0f7801304be14d48b087c1015608f439d87d081571f441998531023e048c20985350e2a1cec05583850f963f841de84a70a2611b21dec3a90b0a220a1c2c335039611d423e8e3b1e4e0c9c36b86dd1dda3d4a055cba7175a2bbc1de8ba2802710ec20980ab04be006c0098049004e0cd402380951b420da62a0883f111e0c92055c25f0036004c04680491f82009c19a80470bc6104c6308da106d2009c05543698bc614d425d84070d621adc39883690af21b4a1b4ceef0da50c9650b8777145d02ae2f38ec9023a286a009c01b008e14d4210804906660cd400d825f0bc6104c0e5810b032e02ac11c80128157012439d8413066a072c00d825f0bc6042c0cb81ef002214d48b087c1047a368404c8e3b08ee12ec1938fe1088611b2009c5c301560f8c00940ab8f3e02ac26986d51e522e0a11ec35b0f35072e74880971c81042e72780971d3502ae5bf84d3164d006e00d801d0a6a097c3f1801b021602aa08dc08d007314c408d833d0071042e04680e1885614c408d80e1094e)) (q (ReplayFast.packedGroup 6 0x1a0aec30909da14bc52883ad02ba28d435d832b02e6087450b415d94b214fc4258773107e29240ae8f7b01fa1444032821d0582285c3ea8f8d084a069c08540cd819a07244fe41dd9f4a145c59841c98416056a0d3c1c3076d056e52580cd02b505ce15381531f9a05b40e4415b95122a2c50084ed01e30c7439540e189e620dc2fd84c504d103360b980cd01c2056c5188a5101e2296a0adc0cd02b603840d381fd041204844a840cd82b6038406681a683a70c0402141a782ee13b428b844b10823de4105819393c61b6c52d40e181c2056c0d380cd0242064c5278aaf154607f41ff8996837325ac0ff8a44834f03840ad8193149e27ac5518aaf09e2095a0d0ca3104fe278a0cfc1fd1489064e27680e1032629440cbc7631575064e070815b09da145c225883f111e082c0c4ccd914b905f60fe8a3881c303840ad817784162942070c0e102e7056c0a8c20b149d03862768517089620fc7da815110961dcc070873702b6057610589e31492208c52c41518a6228d4638861302a1038609080e0819b048402440bd8e1e03e41d6851709da083c225883f10821f543d48f7901b2317c3fe87cf00b602f4066864f0ed20e9a0adca8909da2a2c525815b152e0c7c2d8415b94962a2c544851709da112c41f8fb50c3a07cc03a863e82ab0bc4171415180ea0ef20a0c5390c3a156a08fc9a30c36275a08dca59052e2922078c51709e50386009915f0026035e1108219041a2eca052c6f105a9025607886bb080d01be4d6897d0106275a021cf7901c100e62d6847e80630bfc11488d301e611247ed40219352020c4e9401d83860f4a00dc02f210209d42424013803600c400980490a6a0cd401c801d00de1d2c05280430042129c04a833d083d025610a8341219d010e29a874b014a0cd42f180471bde06247098fc5088a1f1200ec03900920ccc19a801b0062004c29a80950e96189c0528043008e0074253801f06c231f43d284850cfa0f6c1ef841f0b4e0b6c3758bfb1e3d010e02483350026318402185e2814b035c80583db1dee029204ac03900920ccc19a801b0062004c297873b0236025429785e317e20d042ee411b85fe26044c6898b131e0d6c7b480e9108225cc7bc812321d625bc4c180e19e9e13a206bc98113122644055c4ed0e4102566308047094e17fa01cc53500920ccc00d8031002600e4037874b0236009c11c406f85fe14bc2bd8a350d7616d401581c90c4a1c2c0ad40398026006c0248333006214d4037801d00721d2c055811a807301bc06b80390026006c2ab8361003e0e7c29a8095023e107a04ac049066a004c0cb811f0b4d01be06b80390a6a012419a801b0062004c63080e10e96046c03780950b4e1f140a08583004a17741ce823c828314d400d803101ae038400980490e961e8408dc535026e0f6c2d381e081c301241998335002614bc39d8c6117e217742c383ed0b06259c4d7817681af004c018894e8073004c00d85570a6a012419a80310bc6011c25d8e13129d00ce1af85cd02b9006e00d84a90062046c0198049066a004c018873f0e8a00e400d8535008600743dd80330036012439f801302460cf40a840438a6a0cf420f85a7012900e64c0899106b6402c3b140338a6a012419a801b09521d1439f80310026011c0f884210066025401581f880670d6c021401b806214d40198137007212b400d802f1ada2b6200dc0390a6a00cc09b853100920cd406b801d0035035e25680130062012439f894f0c4e14d463080d7012a107c1c784b31ac20b4a06bc0130062253c2008207134500e60248335002600c44a78535008e064c0f88421012a00e438282d88073384c3b58ad8806714d48b0804906660cd400980310e7e1d144a7862705fe048c01c81510f8e01ac01984ad01c2035c08dc02f15b203cc82f40d78dd6035c004824706c21fbc339815d0f11038637682d305ca1fbc67e4033878a0774131819303e21504019883f1eea223c416844d13ad02964c087631321021630d835c8087261c4c08991081e1d8a01cc6fb02a100ce4ba876312f900c601980430062012429a87a3003a023419a8039014900ce019801d008500ce0218031009214d4042802706660cd401981b10b3a1d2c0a987c502364422042c043004e012419a8043006214d40dc87050c461c5a021c0310086012415585350722021413d83970e95021615586af03bd010e042804300620214024853501c2050431384b302aa074c3a5817302de1a9a0b9c7bb0f8a1f1c0b78ff101ad055619a802f0eca12b437e8155067a121c3dd84730909050619a802f05fe00ac0f6816f0bae06840e4838481c300c404280490a6a0cd468381b1037205542e880e10c4e074c3a584b30f8a3fc468d87bb0a1a01ac2398389090a07a426b87e081c30bfc0704085810a05ac0428021010a00c429a814102e61d942d790950f8505ce0a080850062012400985350dfa05540b981d302fa07c421086d282fb0bfc2da87c10f2505ce01786270966121c0158485095241b20a0c0490fc6021401780310a6a1cfc01581ed02de05f2042c03100920bfc29a808506460aac6388141047e1f0409b86af0d7a1aec3c9850f03a61d2c2598e010f060f2c0cf4141836206e40aa8140810b1f8c01880490a6a02140b981a7043606b42e781d30f82078a10dc5350092) (q (ReplayFast.packedGroup 6 0x292a183c739000d0ae615c82e9861e292a15cc20b037308344ac419b841605961038a1c800f001c0b2873312c905960b2812d0335059600389f3000e066c5678aa919ce2594093805b941a295c19b8ab4800f066c099800700b604ac502405b92ba1d040dc8aae800f0594099805b02ca04cc09882b9000e278c160c7951295001e673800685730ae43a089f68573339c183895280b70cbc095883319ce2532003c5270bea0bec36d896d1af62204445805b11863dd444787711996330c856800718bd05963a08ad7155a04cc4b4812b1422059455c419b83362b3c54a82b905822ab452d83371571066e186819b052f082c52b419b861a066c0a840bb8176003a0cdc297061a0b54174819b05390cce14d8a468393195c14d81c8853b082c199419b85aa066c10b820b1461066e39e812f062613e4177859f11162234105821d0ee21dcc4f18a59142e041c198829d01860a3c0cd8a4685d30c3416a84f905de167c10582e9066704a44fe42e9911a1dcc105888b0ee20bbc10b821d0d8a0a3c5248a3105d2285c05989e30352291c083804d02a6030c33b432584422542187c22112a50c36548830d13d22a2427c86db1112204c2fa8a8b07ee4042186c12f05b325641068a4a852f0a5c16c8ad1152e0884097896a85b30a5c16c8acf025e0c340928a10861b25a43fd8ab885b30a5c080830d05b22a4441989590ff62a2a16cc2d9061b0a5c186812f15210c3614b820b05d304bc52b4297852e0b7e54b82ab8416297214bc2ab052d0b060948a1085570b0416c82ab15110b6616c82ef0442167c440888f19b2257a160c2c115222a244f486db11020b7c172c12914010b7e44790e914950b060a882ef0bea167c440888b0416223c3b88cd90582278c27c896d020e016c7ba808f13fa230c665800719850b6e06d854a85b308844ae42d584420b161058952858304a452b42b9844225a2155c95919ce27a2153cad7174a2a0a151c20b13f90a5e54a82958416296a146c151151109fe1a984b684a708a40ab830104a509f63548757069e16d411480ff06563dca0b4c3190d2205a213dc2a9077d09d6096809c84e31ee444c8cb681af035c8af426f993a1c0a134c30904d1069e21284e7034e07942f8901084d308a4469824684c70c042ef4257809214820f8c229019e1c0c65182a703e106c600f81b081e30fd4078424784520cac153824684a73de43d487be82af0c04195822901fe234c0ab870101da0a3404c42478852443c35c816d1f9900ae1958301045203f446982a505be1c2c0158fcc847f0a9c01f816b2139086e114832901fe0c04469821a847b19bc364421b855219cc2ac80ed1fb5080e38883ad0c323e5c7b083e708ba0b143c841fd8a2a145c62a41f9854a074a0eec217146d06e63fd8aa2802b3e4c4408f75199600546614195842e27ea0c3c12d13b9016628c82f10e51012602c8a4f0092004c02c895d03fe28da024c059149e061c02c8049032a049c25e84c11546100430e80bf169a1cec101419580b2012407081271409038618e81d701c1061e02c8049149e061c2788195107a281409189ea832b04b45834187863e2a8c30f81d701d503861508083154502f630f83fb01d501660eb81950372077405e805914b613b407040bd83ba06e405e81950092061c4d541dd837202f40098a30837301240ca80bd037207fc0dc8013148613b426981dd024627ea0f6ca41093228ea0eecce713c106e60dc8969030f061c279851b129a048c4a541b98026254205ec049025a02f40f681950092049c59c8add05f6077205ec049025a012405e873f03da065409384ed03721e1c29f41b989da21047bc8763037102f6024812d03da0654024812708a607e44ee8a11017a281a0fccb5b15c617d43d685ca83db01240ca81fd022201240fc873f03d907e6276851b0a7e20fc7ba882d032a012409681f905fa13b428d853f10823de455c8837043628e20fcc19509da07e210dc335008627b20fcc51b03f214fa0feca5b025a13b428d853f10823de436d89e283f320fc7ba882d022221047bc8ab903f21ff453341b995ce1b6c5ae4197949a127452c419583ae07f40ca81ed0092065400984ed024606e428c81970a7d06e60dc821a832f21043d4883f111e13b40d0819705c606e211ccabb14ba20b4509421b97fe2bfc1d98bba83fb06540fe81ed89da086c11c8197107e145c0f6423b9662186459d4239911e3dd410d8197105a0b8c509421b93fa085652882cd14b907f6093804883f32adc507882d14b1065639d804880df065403741f38c16157a0f8c3050c8d040e15a810283db13b4225401b80362b620f5c6390f9907a6180857c832312340c841838a2e060a0f0c2dd04a5077e191862a839f004c28f414f85f6053a0e4c2ed04dd05ce18981ce82b70c3c14a40cd89de0bbc1aa404983ae056c0e48049019a146c52784ed0a7e057641f805d911e0624528404982b60334024805d0a361df429f88411ef2293c2b48a5a80bb0124066815b08a60574173805d15590576024815b019a13b46c7808308a62ae402ec3130a3614fc41f8f75022a212c3b988411ef2363c07d870f05de1c7c36281eb0fe21904119805c809301240e48a4e809307240ad80cd0626146c07d82171462012439b84ed0a7e212c3b98a591d82057452340078176) (ReplayFast.packedGroup 6 0x40e081895314ba296428c84130246278c27891070a7e28c441f81cf111e05f441a410392a6296420981030092293c52a825109da145429c88411ef2048c0cdc73b0325040e52c8953082614d439d812314b6278c107859714a628c400981cf04a2145475585cb1e0e21042f8864d0f5206a40818c5e82df027c02e8a4a813f05bc093809f00ba29820b7c09f041a2552081c0c3009a113a06bc8410321027e04f805d0206035a0b2c20113c1040e0938103152604844f484f10a6a2a2c28b819b07ca2a3c13e816515120fd429d883f10863ed43b6861d0a461d541af820700ea2a1c50e8099008a05bc0a981b5100a29cc0d885bf0d220e9a0b2c1270206066c29a80690eaa18244e881648337049c1c14103824e14d41008a330206066a06bc09f01ae069400981230e7e0bf40e785150e760cd41068ef71bca14f442089690086252a03dc40300f60faa0d2c20d0402254206bc09f00ba06cc29a813d0a66035c3aa81a503d225645458a93151214b4546427d89262a4a0d9c09f04fa14d406b8103900a054c15a873703660ca4857810284fb01740b241b9937230d42bb8bbe82cf124c0b3409f80ba027c0dc8127024227a20dcc09f00ba06e4091820d1295091e01d895083cf12344f7409f848e017413e809f024e2a5c1718899102a225c3b788930c3e145c2788535080214e40f3804915122a3c1d6832c83cf079c1b4432da22611541f3409f848e049c04f421b95021fcc53d41f7843607dc539427d848e0174134c1271515096e0938a96848f091c278820d12d60c7c129c61f03b603aa123c4f1157606860ed8762831b1234561415d8922056e19e8aa080bb082c02e8a4682af18942d9847e80bb0b54105805d02ba056c08080ff0092094452a8a4f034620fc42088431096223c3d4876d0ee613540d08f651046297418080c314920cb4114825302ae234c52d887f04b6091c147864d0b8e285a0adc12102b6278a045c08b19a1056e27882ed02b606341f9825106ca210442587a90ee60424411804d04d209f43048a4902ae078a13ec50d060a14cc38a80ff14920ecc6d88799086109a618280ff0cf633243e285fd149207146d84251892629520c6c15b04a229520adc3e504d1017610582d500ba29640ad815d8242278a0adc04905da293c52a851502b629747d2873714b5056e52a851509e20c54204805702c628c410d835c81db07dc524405d85aa048410589e304160b5402e815d14b203b40c4873706ca212c3b98a5102b609f452d81831461056e402815a81db063407683d4831b201439b818d06ca212c3b98a5102b7292452d815b0306285c1f68a3086cb13c429e81a30a2e2fe20aec4f102ba0cbe7b48a50831b295419e849114990626529848d14a9017610582d507ca01740ae818c80bb01747b280c30c4e0cbc29a8a510796125c0c4850d0772180c2fe8a590fde121c1b2856e87970f2c19e81968313145c0c48a5b0e3a294a02ec05d0f4d0636278818d0a7a145c5ff4141880213b40a043f38d960cbc2e942698d9609a21f6c2b5213a02c415a813e87cb022c31f43df8a2a10fa1d2c5330e2a03fc005c00b19590dfe30e8c5684d30cbc36642518926068c41f888f09aa2972127c35106fd09162ab826b1bc9059e346816683d3144438980ff0c121f1403587c707b60ee4333867921ea07a412782510a661e244028bf119a908ae4e883a4834b0c1407f867b1992069441c84d90ea643d4122825b057a08ac3c2826887a7085c51843cd842e29121e5c67519610efe18e8f58877b17c4457407f80fe0322072c893111e03921b8cfd106863e7a194c7570dda1d5214ece4f1bae0dc47234269836a2fc42aa416f81fe0ca41348752807f04b41848153056213440698cc90cf610a4115803f0aaa05bc84e40ad861219ec66482550be200040564297852e1d1414e4297877a0a5c55a8a5705c622643dc8127105a28321ded083052f0a5c1de8ad0821710ac08543bd8e762a421dcce6d0ea506de1fe81b687672194206403d85ba00f21d3c28f0dc50e7e1c39152828b1ec42d24143828605143f3439d8cae0bd42b5439793ba038c4f343938d2a2a021c8c2f505f62792157c427055d0e3e30d859a870b195421390c68707082c1b4c20114650d7e28e83ad07e6128a1aeca490d2a2952199ca590d1a295208dc11b152d0c960b68a96829b0bec0a6430793c60b3e41e89ec827f054c7c687c9027e0b3a155cf75105a2a2a138c7f3001d016e2d2861b04e1001e0038a57000e016c106896480b70aac093805a8557001c14ec2971521016e003805b155100763808734800f001c3a3801c82fb186c12f401d803a05f40eeca330402292a0bec1dd042e28c4104895102fa0cdc09489fa851b085c192401d861a001c3a1828d000e0c1c00e8a97149605b4500812912b21194545416d9496046e41e8a8a803b007409782b8803b0ae400e82ab008a0a741ae828f04160ccc08d835f045242740e1842902da443a1afc28f0666046c1148eae86bb149c10589e314a20bb43c642798e9e2562124c24919bd047618486050b061c9200ec6f50a9e0c24281835d023a09e400e834686bb0c247e2865f03c61c8c2aa842d1ba50d6e1058a4c86a727a41a7ca8d019629821a0ca5304162a32199ca4b06662962186c19b142e0874525411b8236))))) (q (q (q (ReplayFast.packedGroup 6 0x594126c22f029a224a107c51b02ca2ac40f6c71d045d06c6277831d0a3643e429e8083048900c6024812d03da00c410a81a18e8a1d7c0d84031809204b40f681a1010609cc024806905a204b428d87450f8a1d7c304831b0cf2027c78b82d70a7a093441f888f00620e8a0f6c20f010609ac10a848b00921d140f681b113da224c215867b09e21ea423c80c3020e0bdc51c426b841e020c135427398b20554589426b84d613c41008af284d702141008bc8848b20fc447822f8eee2aea107c049063a146c08b87b91132068410a81ed80921d140d8833d0eee38820d8c699107a1a6a0d0c51b063a045c3dc88991eea20fc87c854109e2027c3bb833d081e2c120abc049025a023c39f852f03da01a416881a10362020c107848b02ae1a62107c9ed11b601f20d8c1a109de14bc39f8049063a43e424581b102af10ac283822f02ad06c618e84ef21f2039c34c41a1809214bc39d831d034210ac283822f02ae122c0d8820e82af10ac2978343031e055c193420f8a36045c7ba883f21f2150427884011625068639d873f034107b6024873b0e7e0c740f6842b0a0e0914135820f09de146c08b90f90f66122c0a689e084d70914024873f0e7607b4283842b0a3609ac041818b831609c619e8a9884d713bc18e851b022e43e43d9848b029a0592122c73b048a13c41008af6848b1cec10080e7178d07b618e8b15040207b487c820f810628e20d0cb15063a06840d8c0831571068687c82a108021a620cec01b005601740ce8535026e083c5f18c99036209140d0896a848b076c269419d8a6a04dc1358745041e146c0ce84c109d6091430e8401017d09164e78795189d067613882450d32067434d4271863a361c87c808300de047c2ba420f809214d409b91610a5e1c541078cad07921c0a107c73b0e7e083c27781b504af03a44af420f80260c7428d820f022e3dd441f825704022f2a12bc26515a500fe30e861b16a500ee00d802b00ba00fc11f873f0e8a284409682b314261ddc4498f7900760bf44fd804313b908fe106894c807f006c015805d047e00fc12b8187025a019450389fb14223da4420899902a6099e10389f884c30ac409f4257807e06ce5038183142100fe100803e82ab13c4042403f80921cec096803f067a1d7c0d98adb04e62cb201fc12d1b3605542788085165a00fc1038b2882ab1e1c56f8ae715c210042758154847f004c10089fa847b13b40788ab284570bec28d90f91b7614f47d880ba842b2ae441e8ad6836313bc27581b1107a3172107c08300ee275209dc4ef09e227d204fc4f109d62c5c41e8b0e80cb13bc2788ae48037006c09d802a80a313bc1f4401b8056082c00d403393ba27ec40e8a108037012402e802b00ca28041158627003614d410a809f0271006e00d820f09e22c0441e8b0280370c14337843d0c061fbc2fe856f090e3264028848b1d1e0b4c019870d056a006a115c7370d8e0856706820f81ce2a2a0f4c5f705f20e3a0dac41309a503263048f1680fb13c418e851b1b7643e429e807d10823de440e80c881db20b4200910080cb017401580ed00ca3ba20d9c401081e2d0a032c19b0706019409dc20b151d019609d820b00c906c627784eb189901960328703063a383454f90f901062a2a09dc30300920f74032813a80a309ac28d82ab107e01442a084011861066e1058a008277182411540bb8176041a015ca47027600ac02e874514b613bc4fe873f04290626518818314a104ee02e8535027201744fe802b0276066c52e81b1009229540c48ba504ba29220d8c05d0056066c52e8a4b0a6a027c52981a989d606960df8a50833704ec24589fd0a36292c29a873714b613bc17784df1f4a150c52780db013e06243368496827727f428d8a4b02761cdc52e819b0092293c52a84ed053e2e9442883591082292422f881f047a0974061843914a5066e4fe813b14960d141e9413b8a36292c1898a5b07a613bc1778261019a08847d28841051e254c527830d1ef2019c0a983bb1f19027e20d813a807b0bc4761402b80ba027c4fe802b007a2974096819393c613c406ec2cd14a100f602e809f13fa146c015812d007a293c14f88411ef2066a01ec03d032e0cf4318403d93c613c402e89fd0a36296404f82fd0a7a210401e8a4904520a94112873b14b500f6278805d13fa146c29e88411ef21ea446183191b7643e406e873b04e2296a015c03d04ae27f452c8953149e1454343829f09da0dd441f884114ba3dd47bc85a514921cec52d81a9032617d425a802a807b3b5c01e8a590362004c0e785a30f8e094428a81a5018614f4420881f14b60abc52941b193fa146c0d4c953146215dc52d41a589de13ac600403d94b214d409b803d02df33241eb8702807b03f44fe851b0e2618c45298051107e223c39d826714ba1a3c52482a5007a077a04fc05d01da027c0b780491496295452d8547149d05be29a809f0206292c0b789fd14b2296c529851b05de0afa0b7c5a30271027e0b78049149629544fe8a4f013e13b442880e307a60874524823f142d05be08180690c122744186410387a6292a076c05d0181027e229825114b1017602e809f01da049c52540ed813e291c0b7809f034a040c17e874514b6254c52e84ef0a32104c09189e30b2e14fc518883f1082073c447827b01d906960b7809f0e7e) (ReplayFast.packedGroup 6 0x1ee28b807a8367012454741b18a3a06da0d7c2dd049102fe29280be83430124553419d83ae001a0b4c31302d1032e1738006807b102401e40158f56005201ec51b092600f201fc03f04750066065801883230c8487c845b088105ae28c816a830f145424984e282df0d5c0c8416b862a0d520b4c321063a2fba067cc37019e2f0205ac40b0169059e0a78840817b0c7c05e40f189da03c20abcf75111e1bbc66540d5932a03544de40b5816a14fa02cc49300b105567668f4308b23cca0a1c619023d02be67887a91082126426180ae80b3100430c80588033123400c41379102222c7ba8771026d02ee3d480ba826f045405dcf750e1e03ec08b81430175041e1908166820b0bec3d48f79169e041a06ac1831371033e0c18c30813f14540b7407d80fa285410e8a3280fb085c1098a1c80cb13c427689ea80a314640fe404386de3cd201dc4cd20c900c681a839315a9006e76484611e59003e2e885d70add00061188000801b0804521400180ba00ac00d803100021cfc159851500ca023c3a2803b064608a4096813b008610cc04f831d001e085428a853d05fa039c14f8051001a09ec4f6405182ba2aba021c13b08a6010c02882fd00fa0034042827b03cd01f647589f7031a01f2028cad71c0a0212021c5151422284c4ee8a090e3a2d1201dc515025a04ec01d809f054e061c028849105f6033c19e8fa50085033e5508ba514e9027e09d8a1301561d8c502840f067a280a01dc03b0322123441f8187111e2d1450940658e7e0acc28a874500ca03541918229013e1e9c41f8191019e0e6c12e80c3027614fc0e28c5f036a252a06ac0650a2a055c1538f7509de20fc0ed853e80cb253450882e1142500ce0d989fa800300c400d802b00ba01940198000801f20fc4208f75035e1ea408a86a511d627dc56b80df001d000629a80010e9502b6249807c80030a9411482fd08a6035433d8cc904aa163419c80ad0002183c082856d0d7d02b61528229064602b206ac45306460a9406a812d026e2d940aa883f0322068c4f74155854a08a41918f75035e08e209bc12d02a903561148137013e20fc0c88169019e03540f881b081ab0b044fb40cf92c21e54561409f9eea06bc452896a80e30a4c06a403380ca00c400d85150056017439d8071013e00cc09d80cf02d605be75d829f155505ae18e82a504520bf428a883f10823dd408a882d01b60e6455c8225040e05ac4ef40cf80ba006c01880650e7600ac04f813b00e200cc067816f1f76077a0b7c02b003600c4032805d0e7601c404f8033019e10cc18e882d156e27b455c88db03d9033e18e82a504520bf42298b65162a36ec06d870b01a6264a04fc12d00e30a9411482fd0a2a06c441f88411eea01c404f831d033a229408a86a5038e22744b480f71295027e508822513b901c60d882a505fa03f40b78db10e06033c0f0887f02a601c404f819d907e21047ba8f79114a091c4b4416f854a08a417e851508a62d940ce883f10823dd440f816f063a229408a896712d20f144b080db055e1c2c061899282df283c4a68a11013e282450286871df5019602e802b003600c4032816e807700ec504416f82de04b40aa805109e2061c2498a81174a2b520c3c31d0a2a14f46dd883f01c6223c5a28a8482ab283c50989dd092605520b7c515026e055c7ba883f032200ec0b48051053e010c0b781a1038a13bc75d818512cd05a628a845309e2068c29f84131bc904de507894d1426104c2498ee31689019609b8031003600ac02e873b02d20b9c0c3831d00ca10cc09681f301c636ec0fa84931ec501960968064830f14545088a051f4a0bec0c341698062006c015805d025a00cc18e8065086607cc2d280e31eea20fc0d081df097e13bc29b816915a507ce4658a811506279c0f6c49309de08aa032c45316ca067458a8dbb10820e5c0718f7904362a0a019c12d141e019450889dd1d7621043d48f7901b200cc026826104cd07163298968826f017400d80310e7600ac09b81c5107e3dd40ab823e838b0b9c0d08ebb03e504de018801b0056017429a873b038a04da0efc51508a60f8429e41c5813e055c7ba883f0363076c0d0c5151d5614fc2778ad2833b064428a845316ca14f42778ac082af16940af8956813f1454507894d1422104c24984ef0aee15044fd88410b461f1c40f8385141100063898cc90be217f40e2800103bd00c6018801b0056017429a809f027103b650085a514e5027e29a826f0336082c229853510ba03b4545405b842e28ea028c9f700b6279a021ca77174a2aba01dca7b174a2b0a018c3830055006e015805d003600c401d81cf1416146c04f8043159210242fa85cb02ad010e04f8a0b05fa2a9c13a805101ce0684588819d056631543bb80431125067613a8051033a021456541a184ea014407381cf011e1cfc0d0819d18a624ec03e40438086314a0d0c2751621027e505809f066e2aca04fc1cf025a2a9c39d875f0342027c076808518a9055e09689f080770174015801b0062282c01d84f10402055a0cec53507c215820abc0e7178900ee290812d04022bd2018c01b007606740158049025a055c01884ef0362122c074820f03da10ac283824d13d907b628d81ed05fa1a64159826a83db07b44f6426b961e313c021889321d1083e074848b09de0124107842b0a0e)) (q (ReplayFast.packedGroup 6 0x30410b89e1015e28ea060c0690c121f1485c91090c4a1d5c32186850b22078a04fca8d015e27a204cceab10961dcc7608311061d019e00682b880b7003429a8139013202140608195007a016c03384010159019e03a803d00b603443fc88150536146c175817301b6019c2a0820b091600f412881970a5e41dc20b86b70d62027c1b8405b8a3603443fc881504ca016a060c099054601d4042803d0f8a1934304830b00ce0f74061809905360bac06887f70fae090c0a381e2817f100401e80ad881e09c204cc00d14022a2c5258401017d021600680c080eb14d4006875480c700345a540339dd2003639d8033024e0034009803300c61cfc02e820d0389018e019805d001a1cfc00980c5067500ce0068033025a004c031802b0e7e0712031c00d006604b4009833b0a2a000403184ef00ea061420989ff0db21cfc5074075825a095c4a64063801a00cc0968013067628444b488a508263dd441f8eab0e7e2b4a019c13b0066018c39f802b14b243ac445858f14a1018e29a8c4500660004006873f0276018c0e7803d00d201d44ff80e914cd01d603a8a0f01d22ada03ad0eb1102222c7ba88151ed2281c7b4803d0a360c7408a853f0a7a045c06d83f1081e122c03a80b90d3202142978f1b07162a62042c33d1535018e03189e513fe231c0568a6c80c704ec04c40338276296c50880e7157100360068123001a00cc03189e31462165c093895280c700340938063041a2542031c033030602142cb895e806700345218219024e25a2006c73f0066039418e800d09de03840318085025a076c03882a081c3000407d40638066039400680f109de146c0708d330092018c0c58ab081f7039c53340f181d228e2031c063105903960c48a5a81c307141fc80998132039c507828b142103164b4828b12cd02ae4fe820513f1027e30185fd031d02160b289e28103169453c882d1491006626383e6802f017409080ab010a027c00b8019024e2a3200bc09f015609a404284ef007a023c2008f69108221143d4880d01b2317c00b80c5067a049c4678a4b150e18742488351040e0384040838081c312440d8881704d9027e04f80ab810a14540558019091a159c4f640ab810a02ac065c20b14a502ae17a84ef0a2a00f40bb840104163da413b8845101a18dc19e8a4d0922093a04fc12713d101662298058810b0484042808b052a049c54a408b8e6e00f4229808b07c22d92045c73b013e27a427882f3034621043d487d709f6292c026803d0e762a4c1c1860903c61f1404581470c9a434c539409f83da13c40d188410f521f5c27d804d05d600f41058a59053603ec10b82c3146218240f182410f89021609081270d9a021454a8ad7027606fc55c4085807a021454b89f7013e12440ad818c813f00f40d188410f5233c45618d370799021601e8453010a124404f8e09067a2a1a04fc1ed09e2082c0d24085813e27a427880851495027e18a81ed09e2068c733883f04be223c3bb408781f21c3c0724057864a280201ec087149e021c01e80cb01c2015a043c001007a021c02b851b013e29bc7d2812d0721027e01e80570a3607c407884371571026655b828b1571019602b8065007a146c0248001028229a2032c00100ca299453880ab0055019601e80570a3602640438057007a146c0f98065025a077a032c057007a032c04780ab11ae2ab430d90e903d225c444980f7032100f6043873b010e01943a2803c80cb01240ce403d807a021c02b8107025a019201ec05709da00f404f80f1048900f62768a5d007a2962083caaf020e2aaa043c0871496021c544805701e22a2a043c087041600aa043c08700ae146c0fa408780ae01240438a55047a0682043c0570002021c0158a6501e2299a043c15105d6015c189808709da061c39b90b0810f015c0ab805702d2021a0abcaaf14ba03c455d408783ce054405584ed03c2015c28d808f0056230c17582cd08120a7c10b82a101d6058c41f8841108a18bc30a86170c663dd40ab8543010e05aa02bc0490002015c0d38a05141627fc28a8437142206cc39d8a128367069c50280491416145414f8841107e3ed4447840909da080c50341a7824e015a04cc099155d050602481410341015e02b89fd0336015e0908056833b078456540578a6a015c09c4141886e2b2204cc43715ad015e0db809903ba0264024805707f2295202bc1ed013214541c18a4f00ae28c204cc06503ae067454481b30002145421b8a950e6e2a4c204853f107e1f64525814100ea026406d81a7062e17047c041a7811629ca0cec2eb00ca01241ef819d0a7e21043d481ed01f20424678804d034e07d20fec20b14a907d610581f3949e07c621b8a5a834f01241ef819d0a7e212c3b98841102220fc39b820b149e0c2402483df0a661c5407f8a5914a2294c76083ad0a120b1c0d387d483db082c4f141d785be075c0f3ca890156292a0f0c04914aa02ac0d041df93d6278c05589f683af01940ce820b14ba05f471b41c594aa296c1458a5880b329745288a59066601620a0ca8b04fa05020e0c20b152d06de000805d13fd052617988410d5a212a07dc2f309e2061a05dc0bb0fed0206040839e81bf3b047c290ea817f039c30e84c1017d021e38880fb08be037c3498791075e021c3c581c109920e1c3b08149046615fa082c4fd0209) (ReplayFast.packedGroup 6 0x10e1d4804300c503a628384fd05f61ea47bc814d02123fbc26e83bc80c70d6c54380630256018c50180f101d20a144ad40f18e822a82075d0ed0f6503a609980628067085c3fa87f71eea149418980330d3d02ee09480fa802b02ec00a40e583d203c2068c00100b5010e07280e9008603ac7244003800618bc0684115894205fc24f41078a06000207dc127013103de034800681e3186c8748971197203dc44940eb81d20db472b4005800a05e40bd8e3881d30394021837706d6392a021c37b06f2010a073c18f1ced039614e8dd706fa0dcc79740e1952a298432d8a8c803b0cac00e40df83fa2a3a06ec45708b23b4206dca170416287206bcbfd0c32301206ad08b068e213421e40998132082c04f40d18c723d42067c419000d03365f883e28197003402d40c58ac632ca060c219014502fe04f8083015102f6034813e817713f41ce40b583d61b4c31a863b1eb502ce76e817f1c6502be8368f168003000414b40ad8002200a054c0011419028e0008a3e813f000452b409980022a4204ac00114d5022e00088e2810b00045624081800229fa03fc00115a101ee00089f280eb0004567406580022b32031c001153901760008a2880b700044b2405980022ad2024c3210a4e092c44987b3046a045434582da803314743978895112e3eac3b7801908c5001e0008006807b0b2c772403380fe0452015c31309fa0bb443c817301761fd200bc3d1068d004e0e5809b0146388a006c0010e65002e19e89608003003400b80010056048c0058a5d0a32049c00981cf007900ae000800d149629440058a5d037e13c44f181210571005e02d80490002005c28a800d00ba002c29a862714ba278c015895304be076c27880330b42016429f8a490e8a0ab44208a5b19c2351c791405b8002048c024c001002e0034174403d946216644f1402b801a000402e89e30056294a009c953001b0034009803d07fe27b42788766807b00f4009800d0002049c18f8ef704a6257a01ec00d0092000402e800d0026082c1188a8b12b227a4171803d09e2224c05e87a9150e3acc19e835280270004091800d002601261ff82091515004e00081230002004c09081cf22c5004e000801704162562006c00b001a0144005825b00010036009800b00020174024800d13ee34cc56185070622037c0a48ad500b62b2c0ae81a280b7000402e82f50462002c215814f09521fdc88c829106610126005801315ae012402d8a97033e002c29a82c880b70004093800b00a308344b54049801600344fb8ad70002017456180af15aa1d140e04013801a0004009805c8057016c67840138026002c032804913ee2abc4b580510169004e00584f109da2c32006c00100160034104812112d50036080811100163ea2000c00113fa00340008013063e00ac4ee84f1140e187c20080ea805704b40cd400d80c60006000800d005613bc06e402b801a00040098a5b032600ac28d803d025a292c175807514a6097c10b89b114620a6c69b8a5880eb04b40d48a4a801b0034000c01300ea01ec000883d09e200f405687628003000441e877714ce2ac46348cf080f701d4278800b01ce2aea03ac07b00ea0b3a03dc075001627da03ac013041604b4005811a806700ac527860d13c5004e019801300ea18044fe40758026018e0058a1280672534009c01300c61fec0198a5080c70034019c0130066057c3dc889907fe002c11740338026057c3db876f00ee146c0da84130982344c0058aba8027254c009851b063a113444c87b900e2045a009c00b12d5003652e800b801600ac105800b001a0004530400b80ea00cc0058063007a005c03d80131a66032c28384ef0416294452a81671ed1004e03a801303d901ee045807480c7004c03140758026003429a813d002600344f480330016005c5478737152a34cc03d8a8c80d71a5c25b40338066004e04281210026002c03580750d8e07f203ac095002613bc065838d11162054105832e80d7025438d8075002601ac10580e480d7004c1518085007a002c28a84ef00260c4c26f8081022a0cac35480db01320a3c144828700d605c416e828081330c4c28a84ef007a0bac066912509221fe419e858f153101d603a80958026022e0058737052902160098221058a004a03ac16f0196004a035c32b0459004e0098121001a01d45008a8b01d2292a009c00b010a01ac009807b81de089a009c00b0e6e01ac009800d01aa38340678075071a222c2678a8a80eb002c39b809880d7003400587370962145403581b901aa100c04c8f8f146501ae006800b010a1cdc2588515011601d429a806b012a104c04c84ef05ea14fc13b883f0be23ed46a783ab076a0d0c05487570c262a2c03d8a4a8133003454a40958a2a14d44de899d137213bc17a861d08023da413b883f0be23ed46a783ab07ce0d4404f4075801a12c40058737001a01d4006809502de08345f44095801a08345f6408b951210dc54a4075937a05bc4dd400b80160034033d0b11525016e3d480d6801701d402d80670132002c01e8121011602543fc8815074a02fc4f883df0efd0256090808b01663b041888a55012a2922005c067013200f402d8075024214cc07f800d0e2a022c0058a8e813f0cf44db4099813e0a340e781db0131027e00682d880cf016c03a8231001a019c01e8121013e))) (q (q (ReplayFast.packedGroup 6 0x27f452d802b8626149417684fd039200ac0838bb6808b002c099807503da27a200ac00b025e04cc094807d002a011410e80da802b002c013800713d228045458a95002a0cf404c8a8d15261fcc4408f75011f20b4525407d801604cc03e80458016011400d800700ca04cc081800b0832010c0348029017101ee10b8a92806700cc31a863b1eaa048472c403381da00cc7898f471e82393a019c6331e7e0474729401d8a92002a00dc00b003616a404580070832140485786250bda01ec1ec401b8016001c0328129003a022c20c808f00ae14ac39e8739025e1a2406080bf0b5a0cac019801b01ea1b9c707401b890a037c00d820b0285022e099800a803b002c00380570a561cf40948133025e023c39c8103067e12cc00e803304162a2c4f48a01152a2a4c19e882d01d60d02019ca511186296452589fd13c6296c52482ef0065015e0058141026604a4045820b00ad022e0058129026627f45258217146200540138a5a80f7001c034810280eb04bc00540658a9e002a02ec63b0035016e2a6800a80b3002c2a780c900150066098800a801b008c00f80a48017003406880cb01420034068807500f6022c032801900b602547c988811eea002c0548059105a027a02dc07b001a034403a800700b6017415880bd0146080404f405d80ba081c04f403380663dea045c07b001600340688075011602a404c84fd01ca027a050c00d0141032e3a880f70ea901ae28e827f00d6118a060c5850bc9020604080c11b8e047464040c18242043464440818102321205fc58507dd020e4da8083133500ae292802a815b03c479a40a7843a04f2043cea70da23a92042c9110fe502066e0811b1bb501fe4388e770e6901562b28343076d006609c800b81f6032a000c0010256002c503874102820064099895e80331e54528400b800204cc000812b0262001c02a874706761d2403f894d1296259c4b486ff0016006203fc001025604c43a480070e8e0cec30c87fb13ba283c50888351126225c7bc876f0fe62824038833d014d01560a48001810e0204000807500fe028c04285f700aa02a4060805b025a01ec0a28fee80ab17dc09180bb00f6015402d4087800201d402c808705fa0a9411480cb025a049c03d809f01520894331408780b201fc0008075010a0254043809900ca195c04f814d025a049c03d80a9017e1f3c18e8108810f025403f80a3000201d4056809f063e07fc02d812d010e01ea056c05905c6027a000c07f014600040a3407f80fe045c03a407f85fe016404280070e1e02b403f80cb025a01a403d80f905f60464040809f05c60c7c449888f1ef23fbc2f881e5037a1d840fc82370129046603f809f0232049c05440ad81961c9c04c806505fe0164042812d01f601ec054814f010202b40a880951f261f7c0e8415181f602a418c800700d2027c05f861d077e1ecc3db8f790fa63fbc2f881e513a206f40b0805c829f03ec054812d00f6027c0a78095054a074c331414f813e03ec054812d09b601ea08ac8bf02290536060805a82931d040a041038706040a04cc1410e7a02640a041478432016a0a0c2df00a301fc099805114b9026e09b806312bd025e04b809b1ca9006e0aa801b08b6115c76240ed9ce2387c08e8e72819b033436b86cf1d29033675686dd1d2d02be2948cac802b0c8405780cd0266005444d817d21c503360978306815f04bc18380cd015e0bec190852702fa26c4396828f03a6224a066c13302d902be533883d148d005600a8a9302820b9200ac54f000e009c54a812f13d2195c6998a8d1f26221c3b688811eea233c0948a010686005454b852b015e2a3c34e86e6815f001c034833d01ae14ac20c81290d9603b408f832b015e1b94066828f1e4e050e0318a8a8283044439e8056815f01a429584190e621acc35c84b3003a15e419f8371015d04fe06b8f3a8033047c078806306421a3430c8018827b04f44c28207133904f610f820d16e5018e1fe80628277126c03141378822018a090c37900c5047e24a8062823b0df4031411b86f6018a086c37700c5035e2e28062819f035c067410789fa04da07bc73d01331cfc04c40dd8d420a6206bc0dd1d9e11847ab40d58b56088a067cec71e6a116c79b40c98aa2010a053c1cd00c500f619e8006806b050c08f861d135900861e0802112f5009e00080cf004e000409d8739000e182478b8627016a0e8408d403181ae186c1bf4027828204fc01380f70171009e000813d020e1ce409d80a7019200d40a380d50c120c6c3e283d9007a189c01282dd03864424013828320ea00c206ac107069a432408e81ba806b041c1848069006903260538107027a0c2406a80c9021a0d3486480350c0a078a086c001020e1ce409d86090f8a01a41ec803d0c4e009409086710de600c687e80308193041c0a98553023a03241a640a7814e1d7c00340a7821a029c0a3cef103c61824003410d814e000439c813d0276001c304831b067a132c01e862705ba0434013802505063c6c361803181be00c4001413d827a1f14003413d827a05062a78000827b03dc09e413f8266000209ec0b90052010c39181e3035613da09dc7430001048616883090e261c8c0f1803d035e16445fd86670f11046e0d685e2822f000406541098f621a92078c35100c50286096805a8127024c04d80a11cbd) (ReplayFast.packedGroup 6 0x4fa002c10102220012006c08f0282012c52840098d96000e010807d00522a4c014802100fa2a2c0148021013e01f401a8041000e002419e80d300220d3c3f78003001a176450e400d80ce019400f800d00850046033833d004201f400888a318be1e9c44780990086038467282a914e50046033802100fa2a52004c00701fe004400480af076a03bc33240098012001c020809f00fa019c0698043951a2a54699804914c228cc2dd87ef0086000c0a98a1c808702645468a9514e634cc6728a61112621dc12c40418222031201ac0290042044406280670082008403e8029152a01f40038099006a224c02c403580ca00d2020c02100520444062802100fa00a4020806715290106010807d01be00a402b80d918be0104021834f09fa012438780f90a3a233c5198a8d0602109c063805d112622547bc827b0f2204147d58fef0f9e29cc1d885f30ca201aa02ec09900b30b8c525405780921c6c010807d01be00a43d387af111e22343e78099146607dc0704035803603a2010c0290069007e03d801f0041007600e87188047024c0114055803a02fa029c137004501462b98022809f1fec011404b8f2a008a024c5970045005600a8072808f40f40114043809e008a020c053004500fe03c8022807700742734037880a008a01ac035003200dc00a8279013100de01a8019152500d6002803500ae283a01ac057156e00ce011808f0ff60502018c01d06861c546568087076a010c07386e68053005416a4023804600a2017c01d01ae02fc08f807f015900a600a802912b100b600e87150172035c05f807f01e2018c6d383c31e5d00a6047801500ae259c000801500fa050404a8019129625a44a6895f215a224c7bc8049002a252c4b087f312d1009600a808d00e23aa2011c0150589005e00a8070801b00241b080a480130054383800900ca006c0218047056e0034258801f0de200da006c7070012019400d800d0085002e00a808c8013006c00a80650e0e008c004802f0016147c0168871005239dc00b83d701360244019401780ca005404d8f3d0c5a028c22d811d1d95002e032870700460152004c0230e0e0024378800b20da39a2007c0150571002e06180650dcd002600d80570186019400480db0192000a004c01500ca1c1c0238054800b005409a4003843e00540048001001e0194002807b001616140ba801700ae0cd406a80f30005003e005817500ae178a005c00b000a0162005c00f001601f401a400f8176002e0058015000200d2005c06502ea0014012800b011e022c00f84850d16087c028895f129a32544a9400b808200fc002817500620cfc09a801f090a002c01d8ef900960f6c259800e809705d40fd403f82ea02c487081350f8e07ea01bc05d019d00c600a807b008d009600a8046802f03542424009843a2562002c01700f60094004838b005e0012012c389002d00260ba8edb006e075403483d7002e0e240188ef11d160cfc004804b004a017c3e38175007e03dc313405f811e189a025c07b0b6602d201fc0c1057900de0ba8edb002e0cfc03d8363004e15bc2bc8f488063008c0178c60804b15bc2598158802f05d4025801502ea008c0178115002e17c41e783c70b16022401b8ef102b241b43af857900ca02bc2db8e11004a00b419d8097006100de01780230009005e00b801b0169005e0178175004600dc2b283430b2600142d980170c42078c04781fa806f21c4061802f004604541a580cd195a02f458f80811dea017a01ac175014d00c6789817f03010096708810d03320602002c0050b9218ec0594021805a010a009c0750139003e34e84870e99000e0548003072a007c24240038152030c04a808f01160e2401b847f090a1614217867f003201f4012810f000607bc01a805100e232e44a64003811e189c03683d70966003c001805100e232e4055894c800700c401a803f010601dc313806f0042000c3478013165d021e05e808680ab015402140c9805a037204bc121012e043422d8e2c812303b43518ccf0192116c0488e2a819b0ed40ec40cb81160232060c2630269028e04b8f4b023a395204bc10d0242396a02ac6f7068e0d9c008842b0186028c04084e700aa0d22043c0c30bfd020e06680871d25004e0108083012e004c36b82108073030c34480c10071032674d811d1c49002e15d800a815f02bc00540498092002a01bc03700150316419800a818714a400540bd894a002a05cc4af001502a6255800a814713fc00540a18e72002a04fc125001502563a3800a811f1d04005407d8256002a03dc4150015019e3a1800a80af1d2400540458a0a002a013c5010015006e2a8800a802b002c00a80570e4e04cc04c80270036035c03d401b8016009c02b8727013204cc03d800b004e011400380570266005400d841900ce2a2c031800b1b8e071c00385010e72153c54a8f3b0bee04ec08f8f4502962a3454780c509ea030c085842b0b121142033c217004f002c0998015004e018c015c1771515009e00a802701ae002c02b8727013204cc03340278016015c39380990266019c005801b000e1064094804500ae04cc00a802713f628e451987390a9e290c79d813b0055009e005801b000e1064094804502660054013854f1e7604ec03e8a0115162a5454680e90f66023a03ec015027601141058a51004e)) (q (ReplayFast.packedGroup 4 0x2c03e8001140e004401c80b70856023c50481410276186400b8ea28023000c002807d140e035c04781410c32189c012400b80fa002a006c00500fa001c5038037001a0044504833d0006002427080070002035c01c83d11b8d0036002807d001a2824008c04d000a000c00c89dd012a0214508400d800e0cf4000842b000e009c1e4801c800b00340028010801b00cc006401180520084008808f13d100460108011003e000c0098019001a00fc2928111002a03d401581130f6a0d0400d8fab0d16123a00ac0090006004c006832b002a019401740158142001c00c802900f6005200fc009000600440098021001a007c1958007005a0cf4017401f8022004c010801901fa011408880f50056007c00dc003001a00dc0148a730d22006c766402b81c600a4539401f80061a2c38a800d007e149408987b51f56007c01d842508ce00f408f401f8756007c006803f006e018200fc00d007a03c2008c021003e006400d8011005202840038019002b0cfc001800906822a5432a800d006e00fc088800b14963a7c02388650cfd0046001801b00ca004409d8340802300240068037007e3a64008801500a9007e0108007067a002421580bd01fa00e400f4021801a013c0a0401f803600c2006c00d13da0064015400d801a0012008c00300a6) (q (ReplayFast.packedGroup 1 0x189c02389fc80030014001800700320034005807d13ba000403d808f012a0cd450381411422008c01b833d00a2282408286d710cd000600280030012) (ReplayFast.packedGroup 0 0x1e01f4065808f0002016c03e8005140e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32204 : (runProg 6 (evenMask 217) (s32204,get4 s32204 0) p32204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h67 h76 h80 h87 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32204 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4926 u12 12) u76 76),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u56 Z2038 56),(R Z5570 u87 87),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2770,Z6666,Z2770,Z2770⟩⟩,⟨⟨Z316,Z3873,Z316,Z316⟩,⟨Z1406,(R (R Z4999 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2237,Z5998,Z2237,Z2237⟩,⟨Z2994,Z7086,Z2994,Z2994⟩⟩,⟨⟨Z671,Z4219,Z671,Z671⟩,⟨(R u93 Z1531 93),(R Z5140 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z6208,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3093,Z7544,Z3093,Z3093⟩⟩,⟨⟨(R u24 Z996 24),(R Z4785 u87 87),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1840 u34 34),(R Z5338 u87 87),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2549 113),Z6500,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3366⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3710,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z4943 u12 12) u76 76),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5655 u103 103),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6724,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z369 24),Z3983,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1438 u12 12),(R (R Z5020 u12 12) u76 76),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R Z2266 u12 12),Z6036,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3028,Z7150,Z3028,Z3028⟩⟩,⟨⟨(R u80 Z805 80),Z4527,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1569 29),(R Z5194 u87 87),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z6264,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3182 u64 64),Z7707,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1019,(R Z4817 u87 87),Z1019,Z1019⟩,⟨(R u98 Z1860 98),Z5381,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2588 49),Z6574,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3759,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1329,(R (R Z4963 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u98 Z2171 98),(R Z5793 u103 103),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u49 Z2902 49),Z6831,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z429,(R (R Z4059 u12 12) u76 76),Z429,Z429⟩,⟨(R u29 Z1472 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z6084,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3047,Z7313,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4647 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u98 Z1752 98),Z5244,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6368,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3300 128),Z7800,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z1065,(R Z4860 u103 103),Z1065,Z1065⟩,⟨Z1948,Z5457,Z1948,Z1948⟩,⟨Z2642,Z6602,Z2642,Z2642⟩,Z3493⟩⟩,⟨⟨⟨Z269,Z3823,Z269,Z269⟩,⟨Z1363,(R (R Z4980 u12 12) u76 76),Z1363,Z1363⟩,⟨Z2209,Z5935,Z2209,Z2209⟩,⟨Z2975,Z6893,Z2975,Z2975⟩⟩,⟨⟨Z528,(R (R Z4099 u12 12) u76 76),Z528,Z528⟩,⟨(R u93 Z1495 93),Z5066,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6146,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3073 u64 64),Z7513,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z941,(R (R Z4744 u12 12) u76 76),Z941,Z941⟩,⟨(R u67 Z1800 67),Z5314,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u49 Z2505 49),Z6414,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3323,Z7846,Z3323,Z3323⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4906 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1990,(R Z5529 u87 87),Z1990,Z1990⟩,⟨Z2678,Z6634,Z2678,Z2678⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1209 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u56 Z2044 56),Z5589,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2780,Z6678,Z2780,Z2780⟩⟩,⟨⟨(R Z325 u3 3),Z3877,(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1410,(R (R Z5003 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨Z2998,Z7090,Z2998,Z2998⟩⟩,⟨⟨(R Z695 u16 16),Z4247,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),Z5158,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z6220,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3097 128),Z7555,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u24 Z1000 24),Z4790,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u98 Z1847 98),Z5342,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2553 113),Z6508,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3719,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u93 Z1281 93),(R (R Z4947 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2107,Z5695,Z2107,Z2107⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z6744,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z383,Z4009,Z383,Z383⟩,⟨Z1443,(R (R Z5024 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2271,Z6050,Z2271,Z2271⟩,⟨Z3032,Z7159,Z3032,Z3032⟩⟩,⟨⟨(R u80 Z812 80),Z4547,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1591 93),Z5207,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z6274,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3232 u64 64),Z7712,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1029,(R Z4823 u87 87),Z1029,Z1029⟩,⟨Z1869,Z5405,Z1869,Z1869⟩,⟨(R u113 Z2602 113),Z6579,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,(R (R (R Z4967 u12 12) u76 76) u87 87),Z1342,Z1342⟩,⟨Z2178,(R Z5817 u103 103),Z2178,Z2178⟩,⟨(R u113 Z2939 113),Z6849,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z476,(R (R Z4071 u12 12) u76 76),Z476,Z476⟩,⟨(R u29 Z1483 29),(R (R Z5045 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6094,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3051,Z7370,Z3051,Z3051⟩⟩,⟨⟨Z903,Z4703,Z903,Z903⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5279,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6376,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3309 128),Z7805,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨(R u24 Z1096 24),Z4873,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u98 Z1957 98),(R Z5487 u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u56 Z2647 56),Z6608,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3501⟩⟩,⟨⟨⟨Z289,Z3843,Z289,Z289⟩,⟨Z1374,(R (R Z4985 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2217,Z5962,Z2217,Z2217⟩,⟨Z2982,Z6951,Z2982,Z2982⟩⟩,⟨⟨(R (R Z536 u3 3) u12 12),(R (R Z4115 u12 12) u76 76),(R (R Z536 u3 3) u12 12),(R (R Z536 u3 3) u12 12)⟩,⟨(R u93 Z1499 93),(R Z5074 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6156,Z2329,Z2329⟩,⟨Z3080,Z7531,Z3080,Z3080⟩⟩,⟨⟨(R Z962 u3 3),(R (R Z4749 u12 12) u76 76),(R Z962 u3 3),(R Z962 u3 3)⟩,⟨Z1818,(R Z5319 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z6422,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3328⟩,⟨⟨(R Z1147 u88 88),(R (R Z4910 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1999,(R Z5535 u87 87),Z1999,Z1999⟩,⟨(R u113 Z2708 113),Z6640,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1213 24),(R (R Z4935 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u56 Z2049 56),(R Z5600 u103 103),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2785,Z6683,Z2785,Z2785⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨Z1414,(R (R Z5007 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2247,Z6014,Z2247,Z2247⟩,⟨Z3009,Z7120,Z3009,Z3009⟩⟩,⟨⟨Z724,(R Z4381 u87 87),Z724,Z724⟩,⟨(R u29 Z1555 29),(R Z5166 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z6240,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7605,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1004,Z4798,Z1004,Z1004⟩,⟨Z1852,Z5353,Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z6516,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3405⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3732,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1307,(R (R (R Z4952 u12 12) u76 76) u87 87),Z1307,Z1307⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z5725 u103 103),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u56 Z2846 56),Z6798,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4019 u103 103),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1450,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1450,Z1450⟩,⟨Z2280,Z6066,Z2280,Z2280⟩,⟨Z3037,Z7207,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z819 80),(R Z4591 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5227 u87 87) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),Z6284,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 Z3242 128),Z7773,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z1036 u88 88),Z4836,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1885 45),(R Z5418 u87 87),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2612 113),Z6586,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3460⟩⟩,⟨⟨⟨Z256,Z3771,Z256,Z256⟩,⟨Z1353,(R (R (R (R Z4971 u12 12) u76 76) u87 87) u103 103),Z1353,Z1353⟩,⟨Z2185,(R Z5823 u103 103),Z2185,Z2185⟩,⟨Z2952,Z6858,Z2952,Z2952⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R (R Z4079 u12 12) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6118,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3056,Z7386,Z3056,Z3056⟩⟩,⟨⟨Z907,(R (R Z4736 u12 12) u76 76),Z907,Z907⟩,⟨Z1770,(R Z5289 u103 103),Z1770,Z1770⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6384,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7813,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R u24 Z1111 24),(R Z4877 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u98 Z1963 98),(R Z5512 u87 87),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2664,Z6616,Z2664,Z2664⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3854,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1383,(R (R Z4990 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨Z2986,Z7009,Z2986,Z2986⟩⟩,⟨⟨Z557,Z4151,Z557,Z557⟩,⟨(R u29 Z1505 29),Z5087,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6178,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3085 128),Z7535,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u67 Z982 67),(R Z4760 u103 103),(R u67 Z982 67),(R u67 Z982 67)⟩,⟨Z1826,(R Z5328 u87 87),Z1826,Z1826⟩,⟨Z2522,Z6430,Z2522,Z2522⟩,Z3337⟩,⟨⟨(R u24 Z1158 24),(R (R Z4915 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2030,(R (R Z5543 u87 87) u103 103),Z2030,Z2030⟩,⟨Z2734,Z6647,Z2734,Z2734⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z4939 u12 12) u76 76),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2071,Z5623,Z2071,Z2071⟩,⟨(R u56 Z2795 56),Z6696,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,⟨Z1424,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1424,Z1424⟩,⟨Z2254,Z6022,Z2254,Z2254⟩,⟨Z3021,Z7145,Z3021,Z3021⟩⟩,⟨⟨Z750,(R Z4483 u103 103),Z750,Z750⟩,⟨(R u29 Z1565 29),Z5181,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),Z6252,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7614,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4805 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u98 Z1856 98),Z5362,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2578 49),Z6528,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3417⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3739,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1321,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1321,Z1321⟩,⟨(R Z2158 u34 34),(R Z5767 u103 103),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6810,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4047,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1462 u76 76),(R (R (R Z5034 u12 12) u76 76) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2293 u76 76),Z6076,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3043,Z7307,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4623 u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5233 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2456 u64 64),Z6352,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u128 Z3293 128),Z7789,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4851 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1924,(R Z5425 u87 87),Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z6592,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩⟩,⟨⟨⟨Z263,Z3794,Z263,Z263⟩,⟨Z1357,(R (R (R Z4976 u12 12) u76 76) u87 87),Z1357,Z1357⟩,⟨Z2198,(R Z5837 u103 103),Z2198,Z2198⟩,⟨Z2962,Z6870,Z2962,Z2962⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z4087 u12 12) u76 76),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u93 Z1491 93),Z5057,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6134,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3066,Z7493,Z3066,Z3066⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z4740 u12 12) u76 76),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R Z1788 u3 3),Z5302,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u49 Z2498 49),Z6392,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3318,Z7825,Z3318,Z3318⟩⟩,⟨⟨Z1131,Z4887,Z1131,Z1131⟩,⟨Z1974,(R (R Z5524 u87 87) u103 103),Z1974,Z1974⟩,⟨Z2674,Z6624,Z2674,Z2674⟩,Z3572⟩⟩,⟨⟨⟨Z309,Z3860,Z309,Z309⟩,⟨Z1396,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1396,Z1396⟩,⟨Z2229,Z5986,Z2229,Z2229⟩,⟨Z2990,Z7039,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4187,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5103 u87 87),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6192,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3089 128),Z7540,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z992,(R Z4776 u103 103),Z992,Z992⟩,⟨Z1836,(R (R Z5332 u87 87) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2527 49),Z6440,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3352⟩,⟨⟨Z1174,(R (R Z4921 u12 12) u76 76),Z1174,Z1174⟩,⟨Z2034,(R (R Z5560 u87 87) u103 103),Z2034,Z2034⟩,⟨(R u56 Z2750 56),Z6658,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1206 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2039,(R Z5576 u87 87),Z2039,Z2039⟩,⟨Z2777,Z6668,Z2777,Z2777⟩⟩,⟨⟨Z320,Z3874,Z320,Z320⟩,⟨Z1407,(R (R Z5000 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2238,Z6000,Z2238,Z2238⟩,⟨Z2995,Z7087,Z2995,Z2995⟩⟩,⟨⟨Z688,(R Z4223 u103 103),Z688,Z688⟩,⟨(R u93 Z1532 93),Z5147,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z6212,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3094,Z7546,Z3094,Z3094⟩⟩,⟨⟨Z997,Z4786,Z997,Z997⟩,⟨(R Z1844 u34 34),(R Z5339 u87 87),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2550 113),Z6502,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3715,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u29 Z1255 29),(R (R (R Z4944 u12 12) u76 76) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2082 u120 120),Z5669,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z2835 u87 87) u120 120),Z6737,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u24 Z372 24),(R Z3993 u87 87),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1439 u12 12),(R (R (R Z5021 u12 12) u76 76) u103 103),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R Z2268 u12 12),Z6038,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3029,Z7154,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z806 80),Z4531,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1580 93),Z5198,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2396 45),Z6268,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3195 128),Z7708,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z1023,(R (R Z4818 u87 87) u103 103),Z1023,Z1023⟩,⟨Z1861,Z5387,Z1861,Z1861⟩,⟨(R u49 Z2589 49),Z6575,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3428⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3760,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1333,(R (R Z4964 u12 12) u76 76),Z1333,Z1333⟩,⟨(R u98 Z2173 98),Z5800,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u113 Z2921 113),Z6832,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,(R (R (R Z4065 u12 12) u76 76) u87 87),Z459,Z459⟩,⟨(R u29 Z1473 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2302 45),Z6086,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3048,Z7314,Z3048,Z3048⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4655,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u98 Z1755 98),(R Z5269 u103 103),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6370,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u128 Z3302 128),Z7801,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4862,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1951 98),Z5467,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2644,Z6603,Z2644,Z2644⟩,Z3495⟩⟩,⟨⟨⟨Z270,Z3829,Z270,Z270⟩,⟨Z1368,(R (R Z4981 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨Z2976,Z6894,Z2976,Z2976⟩⟩,⟨⟨Z531,(R (R Z4101 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1496 93),Z5070,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6148,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3077 u64 64),Z7514,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z957 u3 3),(R (R Z4745 u12 12) u76 76),(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u67 Z1801 67),Z5315,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u113 Z2506 113),Z6416,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3324⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z4907 u12 12) u76 76) u87 87),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1995,(R Z5530 u87 87),Z1995,Z1995⟩,⟨(R Z2679 u120 120),Z6636,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3654,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4931 u12 12) u76 76),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2045,(R Z5590 u103 103),Z2045,Z2045⟩,⟨(R Z2781 u120 120),Z6680,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u67 Z331 67),Z3878,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1411,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1411,Z1411⟩,⟨Z2242,Z6008,Z2242,Z2242⟩,⟨Z2999,Z7091,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z708 80),Z4251,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1536 93),Z5163,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),Z6224,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3098,Z7559,Z3098,Z3098⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4791 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u98 Z1848 98),Z5347,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6510,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3722,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u93 Z1287 93),(R (R Z4949 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z5696,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2839 u87 87) u103 103),Z6771,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u80 Z384 80),Z4011,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1444,(R (R Z5026 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2273,Z6052,Z2273,Z2273⟩,⟨Z3033,Z7165,Z3033,Z3033⟩⟩,⟨⟨(R u80 Z813 80),Z4555,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1592 93),Z5216,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z6276,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3234 u64 64),Z7725,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1030,(R Z4824 u87 87),Z1030,Z1030⟩,⟨Z1871,Z5409,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z6580,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3455⟩⟩,⟨⟨⟨Z218,Z3764,Z218,Z218⟩,⟨Z1347,(R (R (R Z4968 u12 12) u76 76) u87 87),Z1347,Z1347⟩,⟨(R u98 Z2179 98),(R Z5820 u103 103),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2942,Z6850,Z2942,Z2942⟩⟩,⟨⟨Z478,(R (R Z4073 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1484 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6106,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,Z7371,Z3052,Z3052⟩⟩,⟨⟨Z904,(R (R Z4733 u12 12) u76 76),Z904,Z904⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5283,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u128 Z2478 128),Z6378,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 (R Z3311 u120 120) 128),Z7806,(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩,⟨⟨(R u24 Z1106 24),Z4874,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1960,Z5492,Z1960,Z1960⟩,⟨Z2652,Z6610,Z2652,Z2652⟩,Z3503⟩⟩,⟨⟨⟨Z293,Z3845,Z293,Z293⟩,⟨Z1377,(R (R Z4986 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2218,Z5964,Z2218,Z2218⟩,⟨Z2983,Z6952,Z2983,Z2983⟩⟩,⟨⟨(R (R Z537 u3 3) u12 12),(R (R Z4117 u12 12) u76 76),(R (R Z537 u3 3) u12 12),(R (R Z537 u3 3) u12 12)⟩,⟨(R u29 Z1501 29),Z5077,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6162,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3082,Z7532,Z3082,Z3082⟩⟩,⟨⟨(R u67 Z970 67),(R (R Z4750 u12 12) u76 76),(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1823,Z5321,Z1823,Z1823⟩,⟨(R u113 Z2512 113),Z6424,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3331⟩,⟨⟨(R u24 Z1151 24),(R (R Z4912 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2001,(R Z5539 u87 87),Z2001,Z2001⟩,⟨(R u113 Z2713 113),Z6643,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4936 u12 12) u76 76),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u56 Z2050 56),Z5611,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2787,Z6684,Z2787,Z2787⟩⟩,⟨⟨(R u24 Z356 24),Z3882,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1417,(R (R Z5009 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2248,Z6016,Z2248,Z2248⟩,⟨Z3011,Z7121,Z3011,Z3011⟩⟩,⟨⟨(R Z746 u16 16),(R Z4411 u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5170 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2381,Z6242,Z2381,Z2381⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7606,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1005,(R Z4799 u87 87),Z1005,Z1005⟩,⟨Z1853,Z5358,Z1853,Z1853⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6518,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3412⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z1311,(R (R Z4955 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2136,(R Z5729 u103 103),Z2136,Z2136⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6800,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z392,Z4023,Z392,Z392⟩,⟨Z1452,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1452,Z1452⟩,⟨Z2282,Z6070,Z2282,Z2282⟩,⟨Z3038,Z7209,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z823 80),Z4595,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5228 u87 87),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 Z2424 109),Z6286,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u128 Z3243 128),Z7774,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R Z1037 u88 88),Z4839,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1886 45),(R Z5420 u87 87),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2613 113),Z6587,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3462⟩⟩,⟨⟨⟨Z258,Z3773,Z258,Z258⟩,⟨Z1354,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1354,Z1354⟩,⟨Z2189,(R Z5826 u103 103),Z2189,Z2189⟩,⟨Z2953,Z6859,Z2953,Z2953⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),(R (R Z4081 u12 12) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5054 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6120,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3060,Z7390,Z3060,Z3060⟩⟩,⟨⟨Z920,(R (R (R Z4737 u12 12) u76 76) u87 87),Z920,Z920⟩,⟨Z1782,(R Z5291 u103 103),Z1782,Z1782⟩,⟨(R u49 Z2490 49),Z6386,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R Z3315 u120 120) 128),Z7815,(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩,⟨⟨Z1114,(R Z4880 u103 103),Z1114,Z1114⟩,⟨Z1964,(R Z5518 u87 87),Z1964,Z1964⟩,⟨Z2668,Z6618,Z2668,Z2668⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3855,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1386,(R (R Z4991 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2223,Z5976,Z2223,Z2223⟩,⟨Z2987,Z7010,Z2987,Z2987⟩⟩,⟨⟨(R u67 Z558 67),Z4155,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u29 Z1506 29),(R Z5094 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6180,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3086,Z7536,Z3086,Z3086⟩⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z4768,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1827,(R Z5329 u87 87),Z1827,Z1827⟩,⟨(R u49 Z2523 49),Z6432,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3339⟩,⟨⟨Z1160,(R (R Z4916 u12 12) u76 76),Z1160,Z1160⟩,⟨Z2031,(R Z5545 u87 87),Z2031,Z2031⟩,⟨(R u56 Z2745 56),Z6648,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3684,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1218 24),(R (R Z4940 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2074,(R Z5629 u103 103),Z2074,Z2074⟩,⟨(R u56 Z2796 56),Z6704,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u24 Z363 24),Z3886,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1426,(R (R Z5015 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2256,Z6024,Z2256,Z2256⟩,⟨Z3023,Z7146,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z755 80),Z4515,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),Z5182,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),Z6258,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,Z7625,Z3158,Z3158⟩⟩,⟨⟨Z1009,(R Z4814 u87 87),Z1009,Z1009⟩,⟨(R u98 Z1857 98),(R Z5374 u103 103),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2579 49),Z6570,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3420⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z3741,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1322,(R (R Z4959 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2159,Z5776,Z2159,Z2159⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6811,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4051 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1463 u76 76),(R (R (R Z5035 u12 12) u76 76) u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2294 u76 76),Z6078,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3044,Z7309,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z4625 u103 103),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5234 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2457 u16 16),Z6358,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3294 128),Z7797,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z1041 u88 88),Z4852,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1940,(R Z5430 u87 87),Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z6594,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩⟩,⟨⟨⟨Z265,Z3797,Z265,Z265⟩,⟨Z1358,(R (R (R Z4977 u12 12) u76 76) u87 87),Z1358,Z1358⟩,⟨Z2199,Z5851,Z2199,Z2199⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨Z512,(R (R (R Z4089 u12 12) u76 76) u103 103),Z512,Z512⟩,⟨(R u93 Z1492 93),Z5058,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6138,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,Z7494,Z3067,Z3067⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z4741 u12 12) u76 76),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R Z1789 u3 3),Z5310,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u49 Z2500 49),Z6396,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3319,Z7833,Z3319,Z3319⟩⟩,⟨⟨Z1139,Z4888,Z1139,Z1139⟩,⟨Z1983,(R Z5525 u87 87),Z1983,Z1983⟩,⟨(R Z2675 u120 120),Z6630,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3574⟩⟩,⟨⟨⟨Z310,Z3861,Z310,Z310⟩,⟨Z1401,(R (R Z4995 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2232,Z5988,Z2232,Z2232⟩,⟨Z2991,Z7054,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4199 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1510 29),(R (R Z5107 u87 87) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6200,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3090 128),Z7541,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z993,Z4781,Z993,Z993⟩,⟨Z1837,(R Z5334 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z6442,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3355⟩,⟨⟨(R u24 Z1202 24),(R (R Z4922 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2035,(R (R Z5561 u87 87) u103 103),Z2035,Z2035⟩,⟨Z2754,Z6660,Z2754,Z2754⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1207 24),(R (R Z4928 u12 12) u76 76),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u56 Z2040 56),(R Z5585 u87 87),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2778,Z6674,Z2778,Z2778⟩⟩,⟨⟨(R Z321 u3 3),Z3875,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1408,(R (R Z5001 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2239,Z6002,Z2239,Z2239⟩,⟨Z2996,Z7088,Z2996,Z2996⟩⟩,⟨⟨Z689,Z4231,Z689,Z689⟩,⟨(R u93 Z1533 93),Z5156,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z6214,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3095 128),Z7550,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z998,Z4788,Z998,Z998⟩,⟨(R u98 Z1845 98),Z5340,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6504,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3716,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u29 Z1266 29),(R (R Z4945 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,(R Z5684 u103 103),Z2083,Z2083⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6740,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z3995 u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1440,(R (R Z5022 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2269,Z6046,Z2269,Z2269⟩,⟨Z3030,Z7155,Z3030,Z3030⟩⟩,⟨⟨(R u80 Z807 80),Z4535,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1582 93),Z5199,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),Z6270,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3209,Z7709,Z3209,Z3209⟩⟩,⟨⟨Z1024,(R Z4819 u87 87),Z1024,Z1024⟩,⟨Z1862,(R Z5391 u103 103),Z1862,Z1862⟩,⟨(R u49 Z2590 49),Z6576,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3430⟩⟩,⟨⟨⟨Z186,Z3761,Z186,Z186⟩,⟨Z1335,(R (R Z4965 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u98 Z2176 98),Z5802,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u113 Z2933 113),Z6833,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,(R (R (R Z4067 u12 12) u76 76) u87 87),Z465,Z465⟩,⟨(R u29 Z1475 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),Z6088,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3049,Z7362,Z3049,Z3049⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4667,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5271,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u80 Z2468 80),Z6372,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u128 Z3303 128),Z7803,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u87 87),(R Z4868 u103 103),(R (R (R Z1091 u69 69) u81 81) u87 87),(R (R (R Z1091 u69 69) u81 81) u87 87)⟩,⟨Z1953,(R Z5482 u103 103),Z1953,Z1953⟩,⟨(R u56 Z2645 56),Z6604,(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3498⟩⟩,⟨⟨⟨Z287,Z3830,Z287,Z287⟩,⟨Z1369,(R (R Z4982 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2211,Z5956,Z2211,Z2211⟩,⟨Z2978,Z6897,Z2978,Z2978⟩⟩,⟨⟨(R (R Z533 u3 3) u12 12),(R (R Z4103 u12 12) u76 76),(R (R Z533 u3 3) u12 12),(R (R Z533 u3 3) u12 12)⟩,⟨(R u93 Z1497 93),Z5071,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6150,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3078 u64 64),Z7515,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z959 u3 3),(R (R Z4746 u12 12) u76 76),(R Z959 u3 3),(R Z959 u3 3)⟩,⟨(R u67 Z1811 67),Z5316,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u113 Z2507 113),Z6418,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨(R Z1145 u88 88),(R (R Z4908 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1996,(R Z5531 u87 87),Z1996,Z1996⟩,⟨(R Z2680 u120 120),Z6638,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z4932 u12 12) u76 76),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u56 Z2046 56),Z5592,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z2782 u120 120),Z6681,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u87 87) u103 103),Z3879,(R (R (R Z350 u69 69) u87 87) u103 103),(R (R (R Z350 u69 69) u87 87) u103 103)⟩,⟨Z1412,(R (R Z5005 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2243,Z6010,Z2243,Z2243⟩,⟨Z3005,Z7092,Z3005,Z3005⟩⟩,⟨⟨(R u80 Z712 80),Z4343,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1553,Z5164,Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6228,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3102,Z7580,Z3102,Z3102⟩⟩,⟨⟨(R u24 Z1002 24),Z4796,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1849,Z5350,Z1849,Z1849⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3725,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u93 Z1293 93),(R (R Z4950 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5697,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2841 56),Z6773,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z386,Z4015,Z386,Z386⟩,⟨Z1446,(R (R Z5027 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2276,Z6058,Z2276,Z2276⟩,⟨Z3034,Z7170,Z3034,Z3034⟩⟩,⟨⟨(R u80 Z817 80),(R Z4559 u103 103),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1595 93),Z5221,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),Z6278,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3235 u64 64),Z7769,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1031,(R Z4825 u87 87),Z1031,Z1031⟩,⟨(R u45 Z1873 45),Z5415,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3456⟩⟩,⟨⟨⟨Z247,Z3765,Z247,Z247⟩,⟨Z1348,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1348,Z1348⟩,⟨(R u98 Z2180 98),(R Z5821 u103 103),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2946,Z6856,Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4075 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5048 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6108,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3054,Z7375,Z3054,Z3054⟩⟩,⟨⟨Z905,(R (R Z4734 u12 12) u76 76),Z905,Z905⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5284,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u80 Z2479 80),Z6380,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u128 (R Z3312 u120 120) 128),Z7808,(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩,⟨⟨(R u24 Z1107 24),Z4875,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u98 Z1961 98),(R Z5509 u87 87),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2662,Z6612,Z2662,Z2662⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3849,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1378,(R (R Z4988 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2219,Z5966,Z2219,Z2219⟩,⟨Z2984,Z6953,Z2984,Z2984⟩⟩,⟨⟨(R u67 Z555 67),(R (R Z4119 u12 12) u76 76),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u29 Z1503 29),(R Z5080 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6164,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3083 128),Z7533,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z971,Z4751,Z971,Z971⟩,⟨Z1824,Z5326,Z1824,Z1824⟩,⟨(R u113 Z2515 113),Z6426,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3333⟩,⟨⟨(R u24 Z1154 24),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2002,(R Z5540 u87 87),Z2002,Z2002⟩,⟨(R u113 Z2719 113),Z6644,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1215 24),(R (R Z4937 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2067,Z5614,Z2067,Z2067⟩,⟨(R u56 Z2789 56),Z6692,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z357,Z3883,Z357,Z357⟩,⟨Z1418,(R (R Z5010 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2250,Z6018,Z2250,Z2250⟩,⟨Z3018,Z7125,Z3018,Z3018⟩⟩,⟨⟨(R Z747 u16 16),(R Z4415 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5176,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z6244,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7609,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z1006 24),Z4802,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1854,Z5360,Z1854,Z1854⟩,⟨Z2575,Z6520,Z2575,Z2575⟩,Z3413⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3735,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1315,(R (R Z4956 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2152,(R Z5730 u103 103),Z2152,Z2152⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6803,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u80 Z394 80),Z4027,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1454,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1454,Z1454⟩,⟨(R Z2291 u76 76),Z6072,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3041,Z7265,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4603,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5229 u87 87),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2435,Z6288,Z2435,Z2435⟩,⟨Z3263,Z7776,Z3263,Z3263⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4841 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5421 u87 87),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),Z6588,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3463⟩⟩,⟨⟨⟨Z261,Z3780,Z261,Z261⟩,⟨Z1355,(R (R (R Z4973 u12 12) u76 76) u87 87),Z1355,Z1355⟩,⟨Z2191,(R Z5827 u103 103),Z2191,Z2191⟩,⟨Z2958,Z6861,Z2958,Z2958⟩⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R (R Z4083 u12 12) u76 76),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5055 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6126,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3061,Z7490,Z3061,Z3061⟩⟩,⟨⟨Z922,(R (R Z4738 u12 12) u76 76),Z922,Z922⟩,⟨Z1786,Z5295,Z1786,Z1786⟩,⟨(R u49 Z2493 49),Z6388,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 (R Z3316 u120 120) 128),Z7819,(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩,⟨⟨Z1127,(R Z4881 u103 103),Z1127,Z1127⟩,⟨Z1966,(R Z5519 u87 87),Z1966,Z1966⟩,⟨Z2669,Z6620,Z2669,Z2669⟩,Z3555⟩⟩,⟨⟨⟨Z300,Z3856,Z300,Z300⟩,⟨Z1394,(R (R Z4992 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨Z2988,Z7014,Z2988,Z2988⟩⟩,⟨⟨(R (R Z561 u73 73) u76 76),(R Z4159 u103 103),(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,⟨(R u29 Z1507 29),Z5096,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6184,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3087,Z7537,Z3087,Z3087⟩⟩,⟨⟨Z989,(R Z4770 u87 87),Z989,Z989⟩,⟨Z1828,(R Z5330 u87 87),Z1828,Z1828⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3341⟩,⟨⟨Z1165,(R (R Z4919 u12 12) u76 76),Z1165,Z1165⟩,⟨Z2032,(R (R Z5551 u87 87) u103 103),Z2032,Z2032⟩,⟨(R u56 Z2748 56),Z6654,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3706,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4941 u12 12) u76 76),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5630 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2797 56),Z6713,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z3973 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1434 u12 12),(R (R Z5016 u12 12) u76 76),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2259,Z6030,Z2259,Z2259⟩,⟨Z3025,Z7148,Z3025,Z3025⟩⟩,⟨⟨(R u80 Z758 80),Z4519,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),Z5191,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),Z6260,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3179 u64 64),Z7705,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1017,(R Z4815 u87 87),Z1017,Z1017⟩,⟨(R u98 Z1858 98),Z5377,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2586 49),Z6571,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3422⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3756,(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1323,(R (R Z4960 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u98 Z2164 98),Z5778,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6812,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4055 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1464 u76 76),(R (R Z5036 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2297 45),Z6080,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,Z7311,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R Z4627 u103 103),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u98 Z1749 98),Z5238,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6360,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3296 128),Z7798,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z1042,Z4857,Z1042,Z1042⟩,⟨(R Z1945 u34 34),Z5433,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2626,Z6595,Z2626,Z2626⟩,Z3488⟩⟩,⟨⟨⟨Z267,Z3799,Z267,Z267⟩,⟨Z1359,(R (R (R Z4978 u12 12) u76 76) u87 87),Z1359,Z1359⟩,⟨Z2203,Z5852,Z2203,Z2203⟩,⟨Z2970,Z6876,Z2970,Z2970⟩⟩,⟨⟨Z524,(R (R (R Z4091 u12 12) u76 76) u103 103),Z524,Z524⟩,⟨(R u93 Z1493 93),(R Z5059 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6140,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3068,Z7495,Z3068,Z3068⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z4742 u12 12) u76 76),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1791 u3 3),Z5312,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u49 Z2502 49),Z6406,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3320,Z7835,Z3320,Z3320⟩⟩,⟨⟨Z1140,(R (R Z4904 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1984,(R Z5526 u87 87),Z1984,Z1984⟩,⟨(R Z2676 u120 120),Z6631,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3575⟩⟩,⟨⟨⟨Z314,Z3866,Z314,Z314⟩,⟨Z1402,(R (R Z4996 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2235,Z5994,Z2235,Z2235⟩,⟨Z2992,Z7082,Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4211,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5109 u87 87),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z6202,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 Z3091 128),Z7542,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u24 Z994 24),Z4783,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1838,(R Z5335 u87 87),Z1838,Z1838⟩,⟨(R u49 Z2531 49),Z6444,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3357⟩,⟨⟨(R u24 Z1203 24),(R (R (R Z4923 u12 12) u76 76) u87 87),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u56 Z2036 56),(R (R Z5563 u87 87) u103 103),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2768,Z6662,Z2768,Z2768⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 Z2042 56),Z5588,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2779,Z6676,Z2779,Z2779⟩⟩,⟨⟨(R Z323 u3 3),Z3876,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1409,(R (R Z5002 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2240,Z6004,Z2240,Z2240⟩,⟨Z2997,Z7089,Z2997,Z2997⟩⟩,⟨⟨(R Z694 u16 16),Z4243,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5157 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z6218,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3096 128),Z7552,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z999,Z4789,Z999,Z999⟩,⟨(R u98 Z1846 98),Z5341,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2552 113),Z6506,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3718,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1278,(R (R Z4946 u12 12) u76 76),Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z5691,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z6741,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨(R u80 Z381 80),Z4007,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1441,(R (R Z5023 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2270,Z6048,Z2270,Z2270⟩,⟨Z3031,Z7156,Z3031,Z3031⟩⟩,⟨⟨(R u80 Z811 80),Z4543,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1583 93),Z5205,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),Z6272,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,Z7710,Z3211,Z3211⟩⟩,⟨⟨Z1025,(R Z4820 u87 87),Z1025,Z1025⟩,⟨Z1864,(R Z5394 u103 103),Z1864,Z1864⟩,⟨(R u49 Z2591 49),Z6578,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3451⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z3762,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,⟨Z1341,(R (R (R Z4966 u12 12) u76 76) u87 87),Z1341,Z1341⟩,⟨(R u98 Z2177 98),Z5806,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u113 Z2934 113),Z6848,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z466,(R (R Z4069 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1476 29),(R (R Z5044 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),Z6092,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3050,Z7364,Z3050,Z3050⟩⟩,⟨⟨Z883,Z4687,Z883,Z883⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z5277 u103 103),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u128 Z2469 128),Z6374,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3306 128),Z7804,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z1095,Z4869,Z1095,Z1095⟩,⟨(R u98 Z1956 98),(R Z5486 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u56 Z2646 56),Z6606,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3500⟩⟩,⟨⟨⟨Z288,Z3842,Z288,Z288⟩,⟨Z1370,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1370,Z1370⟩,⟨Z2212,Z5958,Z2212,Z2212⟩,⟨Z2979,Z6950,Z2979,Z2979⟩⟩,⟨⟨(R (R Z534 u3 3) u12 12),(R (R Z4111 u12 12) u76 76),(R (R Z534 u3 3) u12 12),(R (R Z534 u3 3) u12 12)⟩,⟨(R u93 Z1498 93),Z5072,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6154,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3079 128),Z7516,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R Z960 u3 3),(R (R Z4748 u12 12) u76 76),(R Z960 u3 3),(R Z960 u3 3)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5317,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2508 113),Z6420,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3327⟩,⟨⟨Z1146,(R (R Z4909 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1998,(R Z5533 u87 87),Z1998,Z1998⟩,⟨(R u49 Z2682 49),Z6639,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3671,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u24 Z1212 24),(R (R Z4934 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u56 Z2047 56),Z5599,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2783 u120 120),Z6682,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨Z1413,(R (R Z5006 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2245,Z6012,Z2245,Z2245⟩,⟨Z3006,Z7093,Z3006,Z3006⟩⟩,⟨⟨Z722,(R Z4369 u87 87),Z722,Z722⟩,⟨(R u29 Z1554 29),(R Z5165 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z6238,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7582,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1003,Z4797,Z1003,Z1003⟩,⟨Z1850,Z5351,Z1850,Z1850⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6514,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3729,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R Z4951 u12 12) u76 76),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u109 Z2121 109),(R Z5717 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6795,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4017 u103 103),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1448,(R (R Z5028 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2279,Z6060,Z2279,Z2279⟩,⟨Z3035,Z7206,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z818 80),Z4583,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1606,(R Z5223 u87 87),Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z6280,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,Z7770,Z3237,Z3237⟩⟩,⟨⟨Z1035,Z4831,Z1035,Z1035⟩,⟨(R u45 Z1880 45),Z5416,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2605 113),Z6584,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3458⟩⟩,⟨⟨⟨Z249,Z3767,Z249,Z249⟩,⟨Z1349,(R (R (R Z4970 u12 12) u76 76) u87 87),Z1349,Z1349⟩,⟨(R u98 Z2182 98),(R Z5822 u103 103),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2947,Z6857,Z2947,Z2947⟩⟩,⟨⟨Z504,(R (R Z4077 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1486 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6114,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3055,Z7377,Z3055,Z3055⟩⟩,⟨⟨Z906,(R (R Z4735 u12 12) u76 76),Z906,Z906⟩,⟨Z1765,(R Z5286 u103 103),Z1765,Z1765⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6382,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨(R u128 Z3313 128),Z7810,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4876 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u98 Z1962 98),(R Z5510 u87 87),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2663,Z6614,Z2663,Z2663⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3850,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1380,(R (R Z4989 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2221,Z5968,Z2221,Z2221⟩,⟨Z2985,Z6984,Z2985,Z2985⟩⟩,⟨⟨(R u67 Z556 67),Z4123,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u29 Z1504 29),Z5085,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z6172,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3084 128),Z7534,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u67 Z972 67),Z4752,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1825,(R Z5327 u87 87),Z1825,Z1825⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6428,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3335⟩,⟨⟨(R u24 Z1155 24),(R (R Z4914 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2003,(R Z5541 u87 87),Z2003,Z2003⟩,⟨Z2731,Z6646,Z2731,Z2731⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R (R Z4938 u12 12) u76 76) u87 87),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2069,Z5616,Z2069,Z2069⟩,⟨(R u56 Z2792 56),Z6694,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u24 Z359 24),Z3884,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1420,(R (R Z5011 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2253,Z6020,Z2253,Z2253⟩,⟨Z3019,Z7126,Z3019,Z3019⟩⟩,⟨⟨(R Z748 u16 16),Z4427,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5177,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2384 45),Z6250,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7612,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z1007 24),Z4804,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u98 Z1855 98),Z5361,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u49 Z2577 49),Z6524,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3737,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1317,(R (R Z4957 u12 12) u76 76),Z1317,Z1317⟩,⟨(R Z2157 u34 34),Z5736,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6807,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u80 Z397 80),Z4043,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1457,(R (R (R Z5033 u12 12) u76 76) u103 103),Z1457,Z1457⟩,⟨(R Z2292 u76 76),Z6074,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3042,Z7285,Z3042,Z3042⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4615,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5232 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2446,Z6350,Z2446,Z2446⟩,⟨(R u128 Z3291 128),Z7785,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z1039,Z4849,Z1039,Z1039⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R Z5423 u87 87) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z6591,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3464⟩⟩,⟨⟨⟨Z262,Z3793,Z262,Z262⟩,⟨Z1356,(R (R (R Z4974 u12 12) u76 76) u87 87),Z1356,Z1356⟩,⟨Z2197,(R Z5836 u103 103),Z2197,Z2197⟩,⟨Z2959,Z6863,Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z4085 u12 12) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6128,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3062,Z7492,Z3062,Z3062⟩⟩,⟨⟨Z927,(R (R Z4739 u12 12) u76 76),Z927,Z927⟩,⟨(R Z1787 u3 3),Z5296,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u49 Z2497 49),Z6390,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3317,Z7821,Z3317,Z3317⟩⟩,⟨⟨Z1128,(R Z4882 u103 103),Z1128,Z1128⟩,⟨(R u98 Z1969 98),(R Z5522 u87 87),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2670,Z6622,Z2670,Z2670⟩,Z3564⟩⟩,⟨⟨⟨Z308,Z3857,Z308,Z308⟩,⟨Z1395,(R (R Z4993 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2225,Z5980,Z2225,Z2225⟩,⟨Z2989,Z7029,Z2989,Z2989⟩⟩,⟨⟨Z618,Z4183,Z618,Z618⟩,⟨(R u29 Z1508 29),Z5100,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6190,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3088,Z7539,Z3088,Z3088⟩⟩,⟨⟨(R u24 Z990 24),Z4774,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1835,(R Z5331 u87 87),Z1835,Z1835⟩,⟨(R u49 Z2526 49),Z6436,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩,⟨⟨Z1167,(R (R Z4920 u12 12) u76 76),Z1167,Z1167⟩,⟨(R u56 Z2033 56),(R Z5557 u87 87),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2749 56),Z6656,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3708,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z4942 u12 12) u76 76),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5651,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2807,Z6723,Z2807,Z2807⟩⟩,⟨⟨Z366,(R (R Z3975 u12 12) u76 76),Z366,Z366⟩,⟨(R Z1437 u12 12),(R (R Z5018 u12 12) u76 76),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2265 u12 12),Z6034,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3026,Z7149,Z3026,Z3026⟩⟩,⟨⟨Z776,(R Z4523 u103 103),Z776,Z776⟩,⟨(R u29 Z1568 29),Z5193,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z6262,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3181 u64 64),Z7706,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1018,(R Z4816 u87 87),Z1018,Z1018⟩,⟨(R u98 Z1859 98),Z5379,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2587 49),Z6572,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3758,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1327,(R (R Z4961 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u98 Z2170 98),Z5787,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u49 Z2895 49),Z6815,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4057 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1471 29),(R (R Z5039 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),Z6082,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3046,Z7312,Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4643 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1750 98),Z5240,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6366,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3297 128),Z7799,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z4859,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1946 u34 34),(R Z5456 u103 103),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2628,Z6596,Z2628,Z2628⟩,Z3489⟩⟩,⟨⟨⟨Z268,Z3800,Z268,Z268⟩,⟨Z1360,(R (R Z4979 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2205,Z5875,Z2205,Z2205⟩,⟨Z2973,Z6890,Z2973,Z2973⟩⟩,⟨⟨Z525,(R (R Z4095 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1494 93),(R Z5065 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6142,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3072,Z7498,Z3072,Z3072⟩⟩,⟨⟨Z936,(R (R (R Z4743 u12 12) u76 76) u103 103),Z936,Z936⟩,⟨Z1799,(R Z5313 u87 87),Z1799,Z1799⟩,⟨(R u49 Z2504 49),Z6408,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3321,Z7844,Z3321,Z3321⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z4905 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1987,(R Z5527 u87 87),Z1987,Z1987⟩,⟨(R Z2677 u120 120),Z6632,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3579⟩⟩,⟨⟨⟨Z315,Z3868,Z315,Z315⟩,⟨Z1404,(R (R Z4997 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2236,Z5996,Z2236,Z2236⟩,⟨Z2993,Z7084,Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4215,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5114 u87 87),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6204,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3092,Z7543,Z3092,Z3092⟩⟩,⟨⟨(R u24 Z995 24),Z4784,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1839 u34 34),(R Z5337 u87 87),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R Z2548 u34 34),Z6498,(R Z2548 u34 34),(R Z2548 u34 34)⟩,Z3359⟩,⟨⟨(R u24 Z1204 24),(R (R Z4924 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2037,(R (R Z5565 u87 87) u103 103),Z2037,Z2037⟩,⟨Z2769,Z6664,Z2769,Z2769⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32204 ok32204)
