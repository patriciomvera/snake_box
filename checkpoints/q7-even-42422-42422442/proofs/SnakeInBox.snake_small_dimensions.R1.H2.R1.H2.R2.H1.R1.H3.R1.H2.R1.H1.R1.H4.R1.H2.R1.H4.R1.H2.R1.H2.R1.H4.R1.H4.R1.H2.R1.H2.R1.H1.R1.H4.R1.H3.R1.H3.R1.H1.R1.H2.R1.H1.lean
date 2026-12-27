import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 108860778348552) (lf 57349)) (node (lf 303139) (lf 98967322124340) (lf 1071947979370119206) (lf 303139)) (node (lf 12953575599) (lf 1008906378532012056) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 1098963530625744908) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9739988966106397196292) (lf 3195205) (lf 891820487754678284) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 864791188510081078) (lf 1071971073811923024) (lf 15772016811)) (node (lf 1679437) (lf 8265006121918684200988) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 90170355744804) (lf 16577781927) (lf 16577781927))) (node (node (lf 783705509597364358) (lf 3277175) (lf 108861583654932) (lf 783705509597364358)) (node (lf 1482805) (lf 774698303697911824) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 7822284272944942678060) (lf 1744981) (lf 1744981)) (node (lf 15973843152) (lf 1130522266074546232) (lf 15973843152) (lf 15973843152))) (node (node (lf 47832447000599) (lf 94562496643096) (lf 1044943975268286486) (lf 47832447000599)) (node (lf 1405154423445291032) (lf 963849490866438160) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 48934106505241) (lf 9298122889031309770816) (lf 48934106505241) (lf 48934106505241)) (node (lf 135256306679992) (lf 138004279591016) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1335435) (lf 3227941) (lf 1044943974328762376) (lf 1335435)) (node (lf 99517413499013) (lf 139651064332414) (lf 134153707094064) (lf 99517413499013)) (node (lf 12953567420) (lf 954875276826345496) (lf 12953567420) (lf 12953567420)) (node (lf 1990885) (lf 936833944174329870) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3539279) (lf 9076861010750892507148) (lf 13624254603)) (node (lf 130303739125925) (lf 963877535526600768) (lf 134153707192436) (lf 130303739125925)) (node (lf 121510062301381) (lf 1008900885806055468) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908905) (lf 828753601303609382) (lf 1908905) (lf 1908905))) (node (node (lf 26939175837705) (lf 3473791) (lf 8707745989688981749780) (lf 26939175837705)) (node (lf 101716973625493) (lf 6715317483540607893520) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 7084369475098456277038) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724904574675183108148) (lf 1071964473856475204) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1677910025) (lf 112155286855704) (lf 9076897045045469675542) (lf 1677910025)) (node (lf 1564861) (lf 954848888546885656) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 698139315229851656) (lf 680011) (lf 680011)) (node (lf 114852675792889672658288700) (lf 5460866824533992112136) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 1062924287440945160) (lf 10000343173)) (node (lf 100616656707719) (lf 1144008874291871788) (lf 972886383511928888) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 783718704608559132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 108862054236180) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720907) (lf 3359067) (lf 828740405352136718) (lf 86321394720907)) (node (lf 25841409253391) (lf 139646433034307) (lf 9076870070726705397868) (lf 25841409253391)) (node (lf 183625824469066) (lf 1008906383364194358) (lf 183625824469066) (lf 183625824469066)) (node (lf 139104127639725) (lf 1107976778201088038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114358941221000) (lf 774698305241579536) (lf 8707836061681529323540) (lf 114358941221000)) (node (lf 65424767508519) (lf 1008898685172187152) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 7896071253637961613364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 138004682817646) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 139651063988248) (lf 1062958374717325348) (lf 1286299)) (node (lf 1548349) (lf 139649252048920) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1130522262853320712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555360443547838) (lf 639585922467348488) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2617434119) (lf 3506487) (lf 891795198986862604) (lf 2617434119)) (node (lf 128105521160357) (lf 1135002771931029550) (lf 1107994373138595908) (lf 128105521160357)) (node (lf 48933703852101) (lf 8264916049926136627228) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 882790749182656534) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 9076861011850404134926) (lf 7527046280383705464964)) (node (lf 35737416622097) (lf 1135023667417153620) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027432081) (lf 1008923975550238806) (lf 14027432081) (lf 14027432081)) (node (lf 8523735087) (lf 138004547862576) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840614172431630340) (lf 954842291477438480) (lf 936831191234248726) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 7084360451406527102992) (lf 135801968418983) (lf 135801968418983)) (node (lf 118211661586583) (lf 9371954895824997842998) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 1044953871208480856) (lf 16577650871) (lf 16577650871))) (node (node (lf 237585) (lf 918841536836894748) (lf 891820489499508774) (lf 237585)) (node (lf 12685058205) (lf 963865983540641816) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 747682759690207244) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 7674521149379438624776) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548871) (lf 3326231) (lf 891813890416377864) (lf 548871)) (node (lf 1400995) (lf 107215269986368) (lf 1044936275599491120) (lf 1400995)) (node (lf 17114325167) (lf 918839882200645656) (lf 17114325167) (lf 17114325167)) (node (lf 123709958062288) (lf 137998105575436) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9740205143287027277830) (lf 3342661) (lf 882782501369053196) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 954863182198366262) (lf 1044953874094162008) (lf 26941055131661)) (node (lf 59928551661581) (lf 954848888547246108) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760200) (lf 138001998184484) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1187857) (lf 3219847) (lf 81372450783252) (lf 1187857)) (node (lf 64325255864357) (lf 864770297587499024) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 918828887084433452) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913395) (lf 101165472677944) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 98966985670680) (lf 1107994370051588118) (lf 118209782145171)) (node (lf 12416639157) (lf 9298077826646756917264) (lf 12416639157) (lf 12416639157)) (node (lf 53332287234073) (lf 9372081002112122585152) (lf 53332287234073) (lf 53332287234073)) (node (lf 134155989614776) (lf 1130537662727225452) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 1107994369112064008) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 878297596391964716) (lf 118755846455344) (lf 8412490009117514285188)) (node (lf 614467) (lf 1144026463994478616) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 1130531059349127182) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888523) (lf 3391829) (lf 7674521152677973508110) (lf 24740957888523)) (node (lf 846771849111306380) (lf 1008913531800387648) (lf 9076861048134287851600) (lf 846771849111306380)) (node (lf 130306960629957) (lf 918829992770109486) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 138001998200870) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288473609) (lf 3244417) (lf 882786899415564308) (lf 3288473609)) (node (lf 134702322458773) (lf 7822122127965194256400) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237829) (lf 864786790799114286) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664576213) (lf 1130538759554515012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48929945346057) (lf 116561319460888) (lf 747687706687225892) (lf 48929945346057)) (node (lf 2056381) (lf 1144000075715018776) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 738675560167014408) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 891789701160206344) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 7231763265011608305676) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 878307492130979886) (lf 8560226100085774745656) (lf 6715398561535624495238)) (node (lf 117111747289221) (lf 918826693429919772) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 1044920335634071572) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 3490139) (lf 882783600880680974) (lf 112710479093899)) (node (lf 91277957943850287122169894) (lf 1008918477656555596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 183625824419854) (lf 1008911880922333248) (lf 183625824419854) (lf 183625824419854)) (node (lf 16980484301) (lf 101165472088112) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 878297594512916496) (lf 9076861015148939018260) (lf 12013707411)) (node (lf 65424633159703) (lf 7084324422609508073488) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 7822338320538517733428) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 13288824960) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1946329101) (lf 878296495806578716) (lf 8560226089090658467876) (lf 1946329101)) (node (lf 8389140541) (lf 918828887084204056) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 1130533257969762312) (lf 8389402717) (lf 8389402717)) (node (lf 70927023841345) (lf 891794099206782984) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 747674507178983436) (lf 13355786375)) (node (lf 1044936279962468516) (lf 819754099167117364) (lf 936856483223175236) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 7084360458003596869660) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 936833944711200790) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3342697) (lf 7231799298206673846292) (lf 1171471)) (node (lf 1369121227842879504) (lf 1135024762163740739) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839167571) (lf 6641611587432091074604) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 138005084799024) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670533) (lf 1008885487811190800) (lf 891813891355901974) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 7084369458605781860368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 1008911876090298432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372058511608756486326) (lf 1071975468972752984) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 532505) (lf 963856087936163868) (lf 972886382303969318) (lf 532505)) (node (lf 16980091037) (lf 819754091852234776) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 882790748511567884) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 8781325793804024987656) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 8707691939896383438856) (lf 1204357)) (node (lf 10773348923200854310916) (lf 116559507521603) (lf 936856480001851440) (lf 10773348923200854310916)) (node (lf 4362543153) (lf 1135012667535654936) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 747682759824424974) (lf 827427) (lf 827427))) (node (node (lf 79174032212100) (lf 3391821) (lf 1062958373106712588) (lf 79174032212100)) (node (lf 26941055082509) (lf 105557948653632) (lf 1062977068696698984) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 8265060165114212745244) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 197919140266056) (lf 1044925283906158628) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 44531361898509) (lf 3441021) (lf 7969822183543728963604) (lf 44531361898509)) (node (lf 93091568025198314593337380) (lf 963849490866044944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 9298077842039919706156) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 936856485035114564) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959222418) (lf 100060054863896) (lf 8707800033984021921814) (lf 117659959222418)) (node (lf 106115288703145) (lf 92369445945368) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691792317210304249880) (lf 8265105231896812109908) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089211) (lf 138004548026476) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 8781587002582412951560) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 94568939323436) (lf 129750962896944) (lf 10846928735012479320070)) (node (lf 1663171) (lf 1144030862041055256) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 137998239793166) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3359063) (lf 891802895702589454) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 1144019866924638272) (lf 8781713147352444665944) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 98967321378868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1130522264866586662) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 89619861536784) (lf 1062958373643583508) (lf 114908697059469)) (node (lf 9002839869819446395028) (lf 774711504548495376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 1144009971320029230) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549845) (lf 138002669551696) (lf 16980549845) (lf 16980549845))) (node (node (lf 5972893717) (lf 123156241842200) (lf 7674674287159932289060) (lf 5972893717)) (node (lf 2056383) (lf 100066832859160) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 137997836484616) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 8707493781512778776584) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3375413) (lf 5534689831825006821388) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 918829992434565166) (lf 1062950675720011832) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 6420241642551826022428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 1130534358286712852) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293082253) (lf 3408225) (lf 1062958373240930318) (lf 95118293082253)) (node (lf 855780147877691534) (lf 1144026463994478659) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436448785) (lf 117659019165768) (lf 5436448785) (lf 5436448785)) (node (lf 139104127590573) (lf 16845946928) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 864780748316999696) (lf 7674584207470803320854) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9297933711458680799248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1540295949653041174) (lf 9371954894725486215220) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 17114783987) (lf 1044949473161969744) (lf 17114783987) (lf 17114783987))) (node (node (lf 846763051944411276) (lf 810733699330375708) (lf 9076734923155465437220) (lf 846763051944411276)) (node (lf 4094009373) (lf 1135001672419213336) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 1107970729612066824) (lf 8389369933) (lf 8389369933)) (node (lf 1729453183732547648) (lf 8707529810309797806088) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 882782497342357516) (lf 11208417415)) (node (lf 1044936279962452104) (lf 107214463893556) (lf 8781713136357328388164) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 7896017197248293535772) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1130531059885998102) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154239499) (lf 3342701) (lf 8559964871516177481748) (lf 3154239499)) (node (lf 7717953587) (lf 1144037461594194016) (lf 7717953587) (lf 7717953587)) (node (lf 102158438002440724053245970) (lf 7527082324569524437036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144045712696983726) (lf 16845373488) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087519248530) (lf 1143993478645571600) (lf 891820488425766934) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 7527136352371890192400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 8265060184905422045248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577798361) (lf 1062977065811017832) (lf 16577798361) (lf 16577798361))) (node (node (lf 794689) (lf 1134996726765027356) (lf 8707800042780114944038) (lf 794689)) (node (lf 8523358271) (lf 963869282075574296) (lf 8523358271) (lf 8523358271)) (node (lf 139653010940118) (lf 936833944040112140) (lf 139653010940118) (lf 139653010940118)) (node (lf 3227913) (lf 7674584199774221926408) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 8707745983091911983112) (lf 1204359)) (node (lf 125905692598437) (lf 123158389915744) (lf 114362497499184) (lf 125905692598437)) (node (lf 96718788228421268288241712) (lf 117653516124184) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942115) (lf 882790748645785614) (lf 942115) (lf 942115))) (node (node (lf 92368641532036) (lf 3359055) (lf 8560262104693537964044) (lf 92368641532036)) (node (lf 59927477723173) (lf 954868685058244672) (lf 1071986466974711916) (lf 59927477723173)) (node (lf 114912724082829) (lf 810742502201393196) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257833) (lf 90170356400164) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473615) (lf 3359103) (lf 891820488291549204) (lf 3288473615)) (node (lf 101716973740197) (lf 756690508969115664) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 7084360467899201519662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415221) (lf 1044942876092203076) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1677910037) (lf 10939334680) (lf 9076770944255903072278) (lf 1677910037)) (node (lf 864792845495992488) (lf 819740897712504856) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101272277) (lf 127553751703656) (lf 15101272277) (lf 15101272277)) (node (lf 70926889558125) (lf 138004682244206) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 972852294893371400) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 963864884029186092) (lf 8560172056890246201400) (lf 88859811120685952352403462)) (node (lf 55530505183301) (lf 1135030259721961496) (lf 55530505183301) (lf 55530505183301)) (node (lf 8929278100447367282850) (lf 1130494775867523092) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80999653353768227677749252) (lf 3490135) (lf 936826793187737614) (lf 80999653353768227677749252)) (node (lf 61026184060971) (lf 116553870278723) (lf 1071975467160813656) (lf 61026184060971)) (node (lf 8707854109071898083468) (lf 864791195288076342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484331) (lf 1130533259983028262) (lf 16980484331) (lf 16980484331))) (node (node (lf 936828446616682632) (lf 702640711203520528) (lf 8707800032884510294036) (lf 936828446616682632)) (node (lf 31339772796967) (lf 92368640999440) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 9371954891426951331886) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 138004280164456) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410057) (lf 138546787147800) (lf 8707745998485074772004) (lf 3825410057)) (node (lf 1400987) (lf 116559507521560) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 138001997955080) (lf 2056403) (lf 2056403)) (node (lf 14093889002893577404478) (lf 891790800671850504) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 891794099475218444) (lf 1543577607)) (node (lf 101716168335497) (lf 963865983540813870) (lf 972886384317235268) (lf 101716168335497)) (node (lf 117661100425350) (lf 774704902646890524) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676933) (lf 747682760361295894) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3195235) (lf 8707836058382994440206) (lf 112710479093893)) (node (lf 1071961176664227982) (lf 1008922875703066708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388905489) (lf 963882481718313036) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523735147) (lf 138003205521456) (lf 8523735147) (lf 8523735147))) (node (node (lf 29139004497941) (lf 79169669586960) (lf 747680010105831446) (lf 29139004497941)) (node (lf 101717107859607) (lf 783705504831881232) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 7896125297933001785398) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 1130534362313244752) (lf 17114783959) (lf 17114783959))) (node (node (lf 8117414155484147122316) (lf 89620667236380) (lf 9076861023945032040484) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 864786790262095896) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 698136016963354636) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 675614714117668872) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1044912086343614476) (lf 1122313)) (node (lf 11745468587) (lf 1008905279020490804) (lf 1098986069808808004) (lf 11745468587)) (node (lf 630859) (lf 864776895194464284) (lf 630859) (lf 630859)) (node (lf 16577847527) (lf 1130534358420930582) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387275) (lf 3195253) (lf 9076473705580984451092) (lf 96216999387275)) (node (lf 12282388627) (lf 1144052852273938499) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 9371756731943835041836) (lf 16309215443) (lf 16309215443)) (node (lf 15906709713) (lf 138001998348344) (lf 15906709713) (lf 15906709713))) (node (node (lf 1677910035) (lf 107212852920344) (lf 8707745990788493377558) (lf 1677910035)) (node (lf 31339772813337) (lf 9298023783451228373008) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106603593) (lf 8265096213702441074752) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580601) (lf 1099005862830047336) (lf 16443580601) (lf 16443580601))) (node (node (lf 4362313745) (lf 94569275613228) (lf 8781623047872106397734) (lf 4362313745)) (node (lf 516143) (lf 100060390408216) (lf 516143) (lf 516143)) (node (lf 8657838169) (lf 1130531059214909452) (lf 8657838169) (lf 8657838169)) (node (lf 3178765) (lf 7969741112153366380552) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 936823494652854280) (lf 155653)) (node (lf 319523) (lf 100066833752118) (lf 882806686598234160) (lf 319523)) (node (lf 17114341567) (lf 1135007169977434136) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 1130537656284774412) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 7969876222341210996748) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 100066497462326) (lf 1098992671576195152) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 9298023790048298139676) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 828752501791981604) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667176464522) (lf 3342711) (lf 936830091722620948) (lf 95667176464522)) (node (lf 64325255864371) (lf 783705503086870544) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369477) (lf 7896071249239915102252) (lf 48933972369477) (lf 48933972369477)) (node (lf 15973810384) (lf 1044936279022436408) (lf 15973810384) (lf 15973810384))) (node (node (lf 3691175955) (lf 107213926793240) (lf 1062958373777801238) (lf 3691175955)) (node (lf 1405158271937331224) (lf 1008885487811231760) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 53332287332425) (lf 9371909865326282195008) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306548920) (lf 1071986464089030764) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 1597579) (lf 3260709) (lf 1062958372838277128) (lf 1597579)) (node (lf 125906229502117) (lf 783720896249823267) (lf 13288603696) (lf 125906229502117)) (node (lf 12953567416) (lf 963882476215304216) (lf 12953567416) (lf 12953567416)) (node (lf 1876163) (lf 1130517865209397262) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3244369) (lf 1062926486464200716) (lf 13624270987)) (node (lf 130303739125901) (lf 1008911876090232867) (lf 8707836094666878156880) (lf 130303739125901)) (node (lf 130306155323589) (lf 819750800967778350) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 882796796832153638) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 3506559) (lf 8781532965983954173972) (lf 44531361882121)) (node (lf 134702591025317) (lf 7084252365015470014480) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 7896026214343152943150) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549875) (lf 1130534361507938372) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825410071) (lf 112163272884248) (lf 1098960781041369110) (lf 3825410071)) (node (lf 1548467) (lf 963856087935844376) (lf 1548467) (lf 1548467)) (node (lf 1558312547454173258) (lf 1130484879457419272) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 114852675792889672121417788) (lf 5534653800828964536328) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 1071931486695702536) (lf 11074084997)) (node (lf 127005875314855) (lf 1144008871808360492) (lf 1044943977549987896) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 810740302372831260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 138001998053396) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3391835) (lf 891820487888896014) (lf 95117487743115)) (node (lf 34637770711055) (lf 139651063988296) (lf 9076897092324469669996) (lf 34637770711055)) (node (lf 183623811153934) (lf 105564391145536) (lf 183623811153934) (lf 183623811153934)) (node (lf 16980484325) (lf 1130538757541249062) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 783705503086960656) (lf 972858891963138068) (lf 1204243)) (node (lf 65424767508503) (lf 1144006673993547792) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 8265006135112823734324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826975260759) (lf 134153707413620) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269907) (lf 92369916755996) (lf 1098987171736354852) (lf 1269907)) (node (lf 4362575925) (lf 819749693805658136) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1044920334828765192) (lf 1810525) (lf 1810525)) (node (lf 1148555359906676926) (lf 5534689829625983565832) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 7231862344203410636812) (lf 9597689991)) (node (lf 128104447385737) (lf 1144009971319816227) (lf 108864805535812) (lf 128104447385737)) (node (lf 57729796874309) (lf 9297933718055750565916) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1130511268676403222) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582794) (lf 3228009) (lf 1071934785230585870) (lf 7527046286980976582794)) (node (lf 35737416605713) (lf 1144030862041055299) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206673) (lf 1135030262674980960) (lf 15101206673) (lf 15101206673)) (node (lf 17114718443) (lf 130852286480432) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626131) (lf 954870333050617872) (lf 1044917583901753366) (lf 99516339626131)) (node (lf 105015642742935) (lf 810727102596153360) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 918839882200711232) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 1130531064315183192) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 532509) (lf 954852741669879836) (lf 7969876236634862157862) (lf 532509)) (node (lf 16980091061) (lf 1008901980485435416) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 85221546786828) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 7969669054559328321544) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 7674674271766769500168) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 11275624520) (lf 1062950674377408560) (lf 1466531)) (node (lf 1144019871287656622) (lf 954868679756480536) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123709823844560) (lf 698139315632504846) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9740205143287027277828) (lf 3424585) (lf 936857583540109324) (lf 9740205143287027277828)) (node (lf 59926672416811) (lf 1008906383028650038) (lf 1062968272603676760) (lf 59926672416811)) (node (lf 100344827939109294114947140) (lf 1008892084880998428) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 197919140266084) (lf 936838892849070116) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9346855575561) (lf 3375485) (lf 7231952420594004721684) (lf 9346855575561)) (node (lf 64325255864341) (lf 79169669234704) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 954857684640268332) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 138001058365496) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145159) (lf 98960543219736) (lf 108861718528022) (lf 118209782145159)) (node (lf 106115288719529) (lf 9371864802941729341456) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691792317210438565960) (lf 1135030259721961544) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1024123) (lf 1108015261108060268) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3211559) (lf 108860779003912) (lf 1089541)) (node (lf 8412526037914533249156) (lf 810742495423397932) (lf 1062977062656868400) (lf 8412526037914533249156)) (node (lf 680003) (lf 963886874261880856) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1062934733740933134) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3424597) (lf 7969669057857863204878) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 1135012670153392192) (lf 1071971069114302544) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 1008901985317683246) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 936839992360697894) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 3342721) (lf 936857584076980244) (lf 5435957257)) (node (lf 6936804533563976614036) (lf 8264843985735028801552) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 8265006131814288850990) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576181) (lf 107762542444612) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846103) (lf 117653516083224) (lf 108862657396772) (lf 48932092846103)) (node (lf 1564851) (lf 94569274638360) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 747682759421771784) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 7674476113383164837896) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 891790800940285964) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 95668450951214) (lf 936849886153408568) (lf 8486322024707362447522)) (node (lf 1026937276964839618) (lf 954855490448949276) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852564517) (lf 1130531059751780372) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 3539291) (lf 936857583674327054) (lf 86321394720901)) (node (lf 91277957943850287122169870) (lf 1008918473160097859) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1135012670488936512) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 107762541953072) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 810737552788455440) (lf 1098959681529741332) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 774698305577123856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1540295949653041234) (lf 7896161325630509187124) (lf 1540295949653041234) (lf 1540295949653041234)) (node (lf 13798732086116386390102) (lf 16845947008) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10478164998020038557708) (lf 783715955829489692) (lf 8707800041680603316260) (lf 10478164998020038557708)) (node (lf 4094074925) (lf 954857684640038936) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1071941932593037320) (lf 6241820749) (lf 6241820749)) (node (lf 70927023611969) (lf 7674512142180183867400) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 891803995080015884) (lf 10134610055)) (node (lf 1044928033423917192) (lf 864790095440904244) (lf 8707836088069808390212) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 810733699665920028) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 1130517865746268182) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154255887) (lf 3195245) (lf 891795199523733524) (lf 3154255887)) (node (lf 1369129474381430800) (lf 1144031961552699459) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5704933395) (lf 7527055302971760164908) (lf 5704933395) (lf 5704933395)) (node (lf 17114718383) (lf 135250333057072) (lf 17114718383) (lf 17114718383))) (node (node (lf 117110136348821) (lf 1134986279256612880) (lf 7674674279463350894614) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 819734301850910736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 1135012667535720512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896681) (lf 1130534362850115672) (lf 16577896681) (lf 16577896681))) (node (node (lf 794649) (lf 1008895937198424092) (lf 1044943976342028326) (lf 794649)) (node (lf 1564735) (lf 864790088797028376) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1130511268005314572) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 9076473698983914684424) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 8781478916191355863048) (lf 1335429)) (node (lf 10773348927598900822020) (lf 116561320149076) (lf 1062957271447273520) (lf 10773348927598900822020)) (node (lf 70922862534705) (lf 1144019866924613656) (lf 70922862534705) (lf 70922862534705)) (node (lf 843843) (lf 85221681004558) (lf 843843) (lf 843843))) (node (node (lf 756683911430455428) (lf 3440973) (lf 1098987170125742092) (lf 756683911430455428)) (node (lf 59926672416805) (lf 107215269199936) (lf 1099005865715728488) (lf 59926672416805)) (node (lf 100344827939107644646129676) (lf 7896161312436369653788) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 197919140249672) (lf 1062939682415673380) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1140973577) (lf 3473789) (lf 8560117993903508357140) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 1008885487810838544) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 9371864818334892130348) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 972885282054144068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 105564055535640) (lf 9002947939163911618582) (lf 963870385950048390)) (node (lf 12953526453) (lf 774704900767711256) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509781) (lf 9298167936022699835476) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 1130537662861443182) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 936823497874341896) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 107213927022636) (lf 130850474541104) (lf 10847144912193109418018)) (node (lf 1728707) (lf 1008923970718318616) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 698140415546802196) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 3408215) (lf 7674584203072756809742) (lf 42334217707533)) (node (lf 1062952877763625100) (lf 1144021520621748288) (lf 9003074076237361938520) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 918833291304992820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 1044926383417786406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 79169333690384) (lf 1071965572898340884) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 783718703803252752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 8265060175009817395246) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549813) (lf 118760544624728) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759285257) (lf 123151745310744) (lf 828752499980042276) (lf 31337759285257)) (node (lf 1466539) (lf 105564391079960) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 882790748243132424) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 630578723212591112) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 666609713886167052) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 918829986596020270) (lf 1071957874974769208) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 6641602571436743295004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1098963531162615828) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479126669) (lf 3490145) (lf 108861181657102) (lf 112710479126669)) (node (lf 1071961176664260774) (lf 963886879429279828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510223433) (lf 123156577386568) (lf 6510223433) (lf 6510223433)) (node (lf 139104127393965) (lf 114359611818032) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15944596496403) (lf 864770297789153296) (lf 738672810851074070) (lf 15944596496403)) (node (lf 93696104730988573316399126) (lf 9371720687753653223440) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 7896071254737473241142) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 1130531063778312272) (lf 16577880279) (lf 16577880279))) (node (node (lf 990878240020267148) (lf 819744752848519196) (lf 936838891037130788) (lf 990878240020267148)) (node (lf 8389107757) (lf 1144008871808172056) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1130538755527983112) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 8781316786604770230280) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 108861046784012) (lf 13355901063)) (node (lf 1400875) (lf 954862087988478004) (lf 9076861041537218084932) (lf 1400875)) (node (lf 57730333745161) (lf 8264952078723155656732) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 1062934734277804054) (lf 16577798375) (lf 16577798375))) (node (node (lf 122891) (lf 3285391) (lf 8707538824106122330132) (lf 122891)) (node (lf 12282405043) (lf 1144037459110920259) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 7822230229749414133804) (lf 14430150867) (lf 14430150867)) (node (lf 16040960233) (lf 882806692436803640) (lf 16040960233) (lf 16040960233))) (node (node (lf 954862087049461892) (lf 1144021517400522768) (lf 7674728322658879438870) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 7822284257551779889168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 9298077853035035983936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 1130533264412213352) (lf 16577798329) (lf 16577798329))) (node (node (lf 1946361873) (lf 1134992876326379548) (lf 936839990548758566) (lf 1946361873)) (node (lf 4228309039) (lf 1008905279020367896) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 972862741059141644) (lf 1843297) (lf 1843297)) (node (lf 3260681) (lf 8707601867903835865096) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 882780302345797640) (lf 1335431)) (node (lf 99517145063557) (lf 138549740724348) (lf 118760544075824) (lf 99517145063557)) (node (lf 106115624304824) (lf 123151745351704) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 882783600545136654) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3408207) (lf 8707836057283482812428) (lf 1006739467)) (node (lf 59926403915789) (lf 954868679756505152) (lf 1108015263993741420) (lf 59926403915789)) (node (lf 130305886871749) (lf 864785697729937452) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908965) (lf 137999716188196) (lf 1908965) (lf 1908965))) (node (node (lf 5435957263) (lf 3383707) (lf 7674728321559367811092) (lf 5435957263)) (node (lf 99517816152213) (lf 6346382602065745772560) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974708232082422267924) (lf 810743595270570030) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329300565) (lf 1130531062973005892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13745439023113) (lf 4832387096) (lf 972859991474765846) (lf 13745439023113)) (node (lf 516147) (lf 864776894657298456) (lf 516147) (lf 516147)) (node (lf 123159866687700) (lf 698134917183275016) (lf 123159866687700) (lf 123159866687700)) (node (lf 70926889492541) (lf 138005084897396) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 8707908112678497615880) (lf 4630683653)) (node (lf 100617059377319) (lf 1008900885470511148) (lf 8707746009480191049784) (lf 100617059377319)) (node (lf 42336097181701) (lf 1144037459110920216) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 85222083657748) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3539287) (lf 972855590743572494) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 117653516124227) (lf 9003074085033454960744) (lf 26941189316623)) (node (lf 7449747531) (lf 100066833006646) (lf 7449747531) (lf 7449747531)) (node (lf 15906726093) (lf 1071947981182058534) (lf 15906726093) (lf 15906726093))) (node (node (lf 936828446616682632) (lf 878287698908119056) (lf 9002947938064399990804) (lf 936828446616682632)) (node (lf 31339772796951) (lf 918826692624613392) (lf 31339772796951) (lf 31339772796951)) (node (lf 8117540287063797563540) (lf 8264961099116549947444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 129755660902508) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972893705) (lf 138551552344088) (lf 936857585150722084) (lf 5972893705)) (node (lf 2056363) (lf 117659019165720) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 936833943771676680) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 7674485120582419595272) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 7969660049559096819724) (lf 2617319431)) (node (lf 128105521160359) (lf 1008901984982138926) (lf 1044943978355294276) (lf 128105521160359)) (node (lf 126457193447558) (lf 7527046286976412385308) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676901) (lf 1130494776001740822) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 3309923) (lf 8781623034677966864398) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 1008922871206674499) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632368042000) (lf 1008918477992099916) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 69826438324271) (lf 127553751547952) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190542357) (lf 107212047974416) (lf 828744798566744086) (lf 46731190542357)) (node (lf 135802102669479) (lf 7527055287578597376016) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 8265060179407863906358) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783927) (lf 1130537660848177232) (lf 17114783927) (lf 17114783927))) (node (node (lf 188431) (lf 85766739353628) (lf 972868784883105830) (lf 188431)) (node (lf 12953559197) (lf 95662343831576) (lf 12953559197) (lf 12953559197)) (node (lf 16980386013) (lf 698139315498287116) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 6789077433839769534472) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852209159) (lf 3522881) (lf 1062926485121531916) (lf 40133852209159)) (node (lf 11611234443) (lf 1135006073083625524) (lf 972891882009591888) (lf 11611234443)) (node (lf 15772262603) (lf 7527136358968959959068) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 82471963025430) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387271) (lf 3277173) (lf 675621316556144660) (lf 96216999387271)) (node (lf 16308953267) (lf 1144052856904466556) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 7527091331768779194412) (lf 14430134419) (lf 14430134419)) (node (lf 130857723298000) (lf 936849887965347896) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1677910023) (lf 11275624472) (lf 882787998927192086) (lf 1677910023)) (node (lf 35737953558553) (lf 9371810759746200797200) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 9298113881832055013440) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443449529) (lf 1130537662458789992) (lf 16443449529) (lf 16443449529))) (node (node (lf 4362280977) (lf 107213927809068) (lf 972868787567788070) (lf 4362280977)) (node (lf 8523341871) (lf 918834384642424856) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976316444752) (lf 1062934733606715404) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3195149) (lf 8707610875103090622472) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3162391) (lf 74775381016584) (lf 548869)) (node (lf 1351843) (lf 107214598897718) (lf 108863999639600) (lf 1351843)) (node (lf 12819292335) (lf 1144014369366392856) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 1107970729880502284) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9740205138888510980100) (lf 3260741) (lf 8560172032700990390284) (lf 9740205138888510980100)) (node (lf 1417261) (lf 107214598111286) (lf 1107999870830952528) (lf 1417261)) (node (lf 44535388872717) (lf 9371810766343270563868) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 882795697320525860) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95667176464518) (lf 3449251) (lf 1071938082557001748) (lf 95667176464518)) (node (lf 64324987412517) (lf 810727101253746704) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610195) (lf 8265006130714777223212) (lf 64327403610195) (lf 64327403610195)) (node (lf 15839592656) (lf 1130531062167699512) (lf 15839592656) (lf 15839592656))) (node (node (lf 5838921751) (lf 95668450738200) (lf 1071965573032558614) (lf 5838921751)) (node (lf 106115288719541) (lf 1134986279256653840) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 9298167925027583557696) (lf 53332287332377) (lf 53332287332377)) (node (lf 1108019664322756792) (lf 1130534364192292972) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1071965572093034504) (lf 1335443)) (node (lf 125906229436549) (lf 783720904101576748) (lf 114357799878704) (lf 125906229436549)) (node (lf 12953551032) (lf 1008918473160097816) (lf 12953551032) (lf 12953551032)) (node (lf 1876131) (lf 972862741193359374) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 6124994650483552600078) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 1008911880586788928) (lf 972891877311971408) (lf 130304812884133)) (node (lf 114912724033677) (lf 864786797241565230) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 1130511269750145062) (lf 16040960235) (lf 16040960235))) (node (node (lf 3288473613) (lf 3539327) (lf 9002893894868871446548) (lf 3288473613)) (node (lf 134702591025301) (lf 702640711539064848) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 8264961095818015064110) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 1130537660042870852) (lf 16443662549) (lf 16443662549))) (node (node (lf 5972893719) (lf 116559171977240) (lf 891803996690628644) (lf 5972893719)) (node (lf 1548459) (lf 1008892084880637976) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 698140414741495816) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 6124949611188743929864) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221568645) (lf 3522863) (lf 1098953084459974664) (lf 13221568645)) (node (lf 100617059360903) (lf 864786796906020910) (lf 1062958376059502648) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 864783497901375516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 936833944576983060) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787531) (lf 3440987) (lf 7674728318260832927758) (lf 112709673787531)) (node (lf 61026049777679) (lf 954875276826345539) (lf 1099008060041363564) (lf 61026049777679)) (node (lf 1504262754050588686) (lf 918839888374759488) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 15906676941) (lf 91269868027942) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 783715955024183312) (lf 8707908119275567382548) (lf 1543675923)) (node (lf 30239992635415) (lf 6420241635954756255760) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 9371810779537410097204) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 138005085470836) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1269899) (lf 774708756574732316) (lf 108862658052132) (lf 1269899)) (node (lf 4362575917) (lf 864785690750451736) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1130531058946473992) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 6789068426640514777096) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 3178809) (lf 891802895568371724) (lf 10134560903)) (node (lf 128105521160329) (lf 1144009973803499566) (lf 8707800059272789360708) (lf 128105521160329)) (node (lf 44535120437257) (lf 9371720694350722990108) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 108862054252566) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980775231620) (lf 3260777) (lf 675621311187435540) (lf 7527046286980775231620)) (node (lf 11215908654132681342992) (lf 1008923970718318659) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159329734800) (lf 1144037461929738336) (lf 123159329734800) (lf 123159329734800)) (node (lf 16040943791) (lf 138004682096688) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525670547) (lf 963849490866397200) (lf 1071939182068629526) (lf 117108525670547)) (node (lf 135802505322663) (lf 7527082309176361648144) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 954868679756546112) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310323383) (lf 1062968269717995608) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 794653) (lf 954848888547205148) (lf 882796795020214310) (lf 794653)) (node (lf 12684992669) (lf 1135002771930857496) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 137998104920076) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 8559964864919107715080) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 7969822176946659196936) (lf 1106053)) (node (lf 1351717) (lf 13087604808) (lf 101163660148784) (lf 1351717)) (node (lf 1581121) (lf 963875879145439256) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 698140415144149006) (lf 843877) (lf 843877))) (node (node (lf 92918464454791) (lf 3457353) (lf 972886380559138828) (lf 92918464454791)) (node (lf 24741897609229) (lf 1008913531129298998) (lf 1071975471858434136) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 1134992876326420508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059760200) (lf 1130517866685792292) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1140973581) (lf 3391869) (lf 891813891221684244) (lf 1140973581)) (node (lf 64324987297813) (lf 918813493921251344) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 7822338316140471222316) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 108864805756996) (lf 16443662547) (lf 16443662547))) (node (node (lf 100065692762246) (lf 107214463729688) (lf 7969930271034297679894) (lf 100065692762246)) (node (lf 12953526455) (lf 9371900831738748370960) (lf 12953526455) (lf 12953526455)) (node (lf 12691760790363645214744) (lf 9298167931624653324364) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 1108015258960576620) (lf 1040507) (lf 1040507)))) (node (node (node (lf 872488965) (lf 3227943) (lf 8560226073697495678984) (lf 872488965)) (node (lf 8412526040113556504708) (lf 819749701120606252) (lf 127551939608624) (lf 8412526040113556504708)) (node (lf 1614019) (lf 1008922871206674456) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 1071941932995690510) (lf 1892515) (lf 1892515))) (node (node (lf 42334217674763) (lf 3473749) (lf 8781325797102559870990) (lf 42334217674763)) (node (lf 1062944631225090188) (lf 1135012667535679552) (lf 1098992666878574672) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1144009974139043886) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1130517866820010022) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 10939334723) (lf 972886381096009748) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 9297861653864642740240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 9371810776238875213870) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 138001863671876) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1677893641) (lf 117660831105048) (lf 936838887815643172) (lf 1677893641)) (node (lf 1564843) (lf 95668786282520) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1130494775062216712) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 7969624018563054534664) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 7674485122781442850828) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 107214061240366) (lf 972878683172438072) (lf 8486285992611741450374)) (node (lf 954875284410613892) (lf 963862689703706652) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778560549) (lf 1062934734143586324) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3318163) (lf 972886380693356558) (lf 95117487743109)) (node (lf 91277957943849737030778894) (lf 1135019264605519939) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436448841) (lf 1144019869743693888) (lf 5436448841) (lf 5436448841)) (node (lf 15906480301) (lf 138001863180336) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 810727102260609040) (lf 7231862349700968775702) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 7527046280379342618640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1540279456911474710) (lf 8265096207105371308084) (lf 1540279456911474710) (lf 1540279456911474710)) (node (lf 13798732086116386390070) (lf 972891879123910736) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 103914386137229) (lf 878297595318222876) (lf 8781587017975575740452) (lf 103914386137229)) (node (lf 4094074909) (lf 963864884028997656) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 1130534357481406472) (lf 8389369941) (lf 8389369941)) (node (lf 70926889394241) (lf 7969660047360073564168) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 8707610877302113878028) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 864790088998453300) (lf 972885280242204740) (lf 8560118005452542083208)) (node (lf 57730333810761) (lf 7527082315773431414812) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 972862741730230294) (lf 7449927719) (lf 7449927719))) (node (node (lf 139279) (lf 3244397) (lf 7674521155976508391444) (lf 139279)) (node (lf 1369129474381414416) (lf 1135030259721961539) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7718232147) (lf 8264925065921484406828) (lf 7718232147) (lf 7718232147)) (node (lf 140203773485231) (lf 138005219033136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810733704834072708) (lf 1135014318145765392) (lf 8781478923887937257494) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 7527091316375616405520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1144019866924679232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896665) (lf 1130538760896692312) (lf 16577896665) (lf 16577896665))) (node (node (lf 532497) (lf 1008892084880957468) (lf 1062958374851543078) (lf 532497)) (node (lf 4362592303) (lf 98960878764056) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 108862054170636) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 675614719486377992) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 828737106817253384) (lf 1597573)) (node (lf 99517413531813) (lf 117660831776854) (lf 1098986069003108400) (lf 99517413531813)) (node (lf 8657575993) (lf 112155286896664) (lf 8657575993) (lf 8657575993)) (node (lf 942187) (lf 137998239137806) (lf 942187) (lf 942187))) (node (node (lf 92368171745412) (lf 3457357) (lf 108861047439372) (lf 92368171745412)) (node (lf 33538393350157) (lf 918839882200670272) (lf 1108013064970485864) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 8265096193911231774748) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908967) (lf 1071946881670430756) (lf 1908967) (lf 1908967))) (node (node (lf 26939175854089) (lf 3506557) (lf 8707691946493453205524) (lf 26939175854089)) (node (lf 93091568025196665124454420) (lf 1134986279256260624) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632900) (lf 9298167914032467279916) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 972885279906660420) (lf 2007157) (lf 2007157))) (node (node (lf 117659959222406) (lf 105557613084696) (lf 936831194455736342) (lf 117659959222406)) (node (lf 12416622761) (lf 783712100156669976) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 9371954912317672259668) (lf 14564384981) (lf 14564384981)) (node (lf 2056427) (lf 1108016360619688046) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 8707836055084459556872) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 918828892922937388) (lf 891820490707468344) (lf 10847144907794593103878)) (node (lf 1613893) (lf 1135024762163740696) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 738675560972320788) (lf 1990851) (lf 1990851))) (node (node (lf 42334217674757) (lf 3424599) (lf 7969741115451901263886) (lf 42334217674757)) (node (lf 1433647) (lf 112155286896707) (lf 9076861052532334362712) (lf 1433647)) (node (lf 8707854109071898132620) (lf 954862088324022324) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 1130531060959739942) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114908697043081) (lf 107212047581200) (lf 1098987170662613012) (lf 114908697043081)) (node (lf 9002857885867424645268) (lf 819747500822282256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 8265096203806836424750) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 138003206422616) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945329673) (lf 123158389325848) (lf 891820489365291044) (lf 48929945329673)) (node (lf 1466523) (lf 11274879000) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 1130511267736879112) (lf 1826971) (lf 1826971)) (node (lf 70927023792239) (lf 6051171642093026263048) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1105927) (lf 3424565) (lf 6789068428839538032652) (lf 1105927)) (node (lf 92919941079177) (lf 918841538044854318) (lf 1098979472739041336) (lf 92919941079177)) (node (lf 127008023044231) (lf 6715389547731715719196) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 137998642446356) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 3514795) (lf 8560226076996030562318) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 963886874261880899) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436416017) (lf 139649252048968) (lf 5436416017) (lf 5436416017)) (node (lf 9298226494919463764140) (lf 138002668585008) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004465171) (lf 878307490117713936) (lf 747680004737122326) (lf 29139004465171)) (node (lf 135802102669491) (lf 6715398548333900709904) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 8265006136212335362102) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 1062963871671484496) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651873428) (lf 864776894858919964) (lf 972867688056160292) (lf 990895282651873428)) (node (lf 8389107741) (lf 810743593928343576) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 85221279006728) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 9076464691784659927048) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 936825693676109836) (lf 13356032135)) (node (lf 3154485291) (lf 954862082686738484) (lf 1062957272789778500) (lf 3154485291)) (node (lf 12101460473106039078920) (lf 819740898920677404) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15638257863) (lf 1130533258909286422) (lf 15638257863) (lf 15638257863))) (node (node (lf 122887) (lf 3482023) (lf 8781325800401094754324) (lf 122887)) (node (lf 12148170899) (lf 1144037463741677664) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 8264952087519248678956) (lf 16309199059) (lf 16309199059)) (node (lf 16040960209) (lf 1130511270958104632) (lf 16040960209) (lf 16040960209))) (node (node (lf 954862087519248516) (lf 89620666875928) (lf 7969876227838769135638) (lf 954862087519248516)) (node (lf 1515577) (lf 7896071233846752313360) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9371864829330008408128) (lf 1777753) (lf 1777753)) (node (lf 16577667257) (lf 1071984265065775208) (lf 16577667257) (lf 16577667257))) (node (node (lf 4362313753) (lf 1144003926019784732) (lf 8560262118987189125158) (lf 4362313753)) (node (lf 516151) (lf 1144013269854748696) (lf 516151) (lf 516151)) (node (lf 70925010280529) (lf 1130522263121756172) (lf 70925010280529) (lf 70925010280529)) (node (lf 3293449) (lf 738665114269679624) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 936857583271673864) (lf 1597575)) (node (lf 125906229469349) (lf 138551552704636) (lf 127556637229104) (lf 125906229469349)) (node (lf 106115624304824) (lf 138546787188760) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 108862054187022) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3457359) (lf 972854493916626956) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 954870336271843392) (lf 129755660681324) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 94569274867756) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241449) (lf 91269867372582) (lf 15638241449) (lf 15638241449))) (node (node (lf 44533509398543) (lf 3408255) (lf 7969876226739257507860) (lf 44533509398543)) (node (lf 134702322573461) (lf 6420169578360718196752) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726246480931749908) (lf 7527082325669036064814) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329300533) (lf 1062957274601717828) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 31337759301653) (lf 13086818328) (lf 8707908120375079010326) (lf 31337759301653)) (node (lf 417835) (lf 85766739034136) (lf 417835) (lf 417835)) (node (lf 761939) (lf 698136016694919176) (lf 761939) (lf 761939)) (node (lf 114852675792889672658419804) (lf 138005219115126) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 9003074032256896827400) (lf 4630814725)) (node (lf 96218610196615) (lf 1008900880973979692) (lf 882806690624864312) (lf 96218610196615)) (node (lf 97926681115943860034904130) (lf 1144052852273938456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 137998641790996) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3211609) (lf 78073915899918) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 138546787188803) (lf 9076861061328427384936) (lf 61026184060967)) (node (lf 7449747471) (lf 918834390816620598) (lf 7449747471) (lf 7449747471)) (node (lf 15906726061) (lf 1130534359494672422) (lf 15906726061) (lf 15906726061))) (node (node (lf 114358941237388) (lf 92369916657680) (lf 936830094944108564) (lf 114358941237388)) (node (lf 34638441930775) (lf 954855489643642896) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834406036) (lf 864790089333997620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 138004548599916) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5973155865) (lf 139648916504600) (lf 972886382169751588) (lf 5973155865)) (node (lf 2056347) (lf 123156577386520) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 1130517864806744072) (lf 2056395) (lf 2056395)) (node (lf 1148555360443678942) (lf 8559928836122088685576) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 8559955859918876213260) (lf 1543626759)) (node (lf 128104447402121) (lf 1008901980485607470) (lf 1062958376864809028) (lf 128104447402121)) (node (lf 1035945575395639430) (lf 7822194192156302082076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 85222217875478) (lf 16443547845) (lf 16443547845))) (node (node (lf 6346382602072256233604) (lf 3342691) (lf 972855593428254734) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 1008922877850550356) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206733) (lf 1144026466813460556) (lf 15101206733) (lf 15101206733)) (node (lf 8523735143) (lf 138004279394352) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801155093) (lf 918813493921603600) (lf 882787994900496406) (lf 46732801155093)) (node (lf 135802102669463) (lf 7895990169053459496976) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 8265096208204882935862) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 114359612211280) (lf 16577781975) (lf 16577781975))) (node (node (lf 157234323701774) (lf 107212853280796) (lf 91268055433254) (lf 157234323701774)) (node (lf 16980123837) (lf 918829986595848216) (lf 16980123837) (lf 16980123837)) (node (lf 15101304989) (lf 698140415009931276) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 7231799291609604079624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209157) (lf 3547567) (lf 891813890684813324) (lf 40133852209157)) (node (lf 15772000427) (lf 1144013269854871604) (lf 1044949476047650896) (lf 15772000427)) (node (lf 13758980235) (lf 7822284264148849655836) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 137998776664086) (lf 16040911015) (lf 16040911015))) (node (node (lf 783705509597364358) (lf 3162487) (lf 891802896105242644) (lf 783705509597364358)) (node (lf 16308920467) (lf 702640708586242064) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 8264961094718503436332) (lf 16309182611) (lf 16309182611)) (node (lf 15973843176) (lf 1130517868027969592) (lf 15973843176) (lf 15973843176))) (node (node (lf 3691192343) (lf 11274838040) (lf 936857584211197974) (lf 3691192343)) (node (lf 35737953542169) (lf 918813493921644560) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348809) (lf 9371900858127027437632) (lf 53332287348809) (lf 53332287348809)) (node (lf 15638143161) (lf 1108013062084804712) (lf 15638143161) (lf 15638143161))) (node (node (lf 6509764625) (lf 95668787241006) (lf 8707908129171172032550) (lf 6509764625)) (node (lf 1040447) (lf 954863182198259736) (lf 1040447) (lf 1040447)) (node (lf 123710025179345) (lf 1071941932861472780) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244301) (lf 9002758780282980319240) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 7231952413996934955016) (lf 90119)) (node (lf 1368227) (lf 105564391891008) (lf 936849882931986480) (lf 1368227)) (node (lf 17114325175) (lf 105557948629016) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 85221547442188) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 9740205143286557491204) (lf 3293509) (lf 8707745985290935238668) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 918834390481076278) (lf 114362497892432) (lf 26941055131685)) (node (lf 59928820162573) (lf 918820090991411228) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 108862658273316) (lf 1908841) (lf 1908841))) (node (node (lf 95667109314694) (lf 3187075) (lf 1107966880112836628) (lf 95667109314694)) (node (lf 31339638464533) (lf 819734300642705424) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135158341) (lf 9298023798844391161900) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 1062950677531951160) (lf 1990771) (lf 1990771))) (node (node (lf 84023517546404981246148614) (lf 107214061027352) (lf 1098987170796830742) (lf 84023517546404981246148614)) (node (lf 101717107974313) (lf 1143993478645612560) (lf 101717107974313) (lf 101717107974313)) (node (lf 48933972287513) (lf 9371954901322555981888) (lf 48933972287513) (lf 48933972287513)) (node (lf 135255501242552) (lf 1099008061853302892) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1597587) (lf 3326245) (lf 1098987169857306632) (lf 1597587)) (node (lf 8412526040113757855906) (lf 783720897659125804) (lf 1071975465952673840) (lf 8412526040113757855906)) (node (lf 565315) (lf 1135019264605519896) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1044920335231418382) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3375445) (lf 675618012652552206) (lf 1155085)) (node (lf 130303739076749) (lf 1008911876090257472) (lf 8707908152260916215888) (lf 130303739076749)) (node (lf 130306155323533) (lf 95668786495534) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 108862792491046) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398541) (lf 3178881) (lf 9076680871163843870740) (lf 44533509398541)) (node (lf 103915996881045) (lf 7526974222785304559632) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 9371765740242601426990) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662517) (lf 1107993270875504708) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301641) (lf 116553870237720) (lf 7674593222366639472676) (lf 31337759301641)) (node (lf 1548443) (lf 1134992876326060056) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 1130485978969063432) (lf 1810643) (lf 1810643)) (node (lf 139104664527037) (lf 630578717843881992) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 639588116121894924) (lf 10000375941)) (node (lf 127005875364007) (lf 864786790463569966) (lf 108864000229432) (lf 127005875364007)) (node (lf 125908377247941) (lf 92369446305820) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 972862741596012564) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049483) (lf 3473755) (lf 7969876223440722624526) (lf 95118293049483)) (node (lf 91276186993368266130636814) (lf 963882476215304259) (lf 1108015259296120940) (lf 91276186993368266130636814)) (node (lf 183625824469006) (lf 954868685393788992) (lf 183625824469006) (lf 183625824469006)) (node (lf 15906676909) (lf 137999850405926) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 783705504496336912) (lf 1044916486001197076) (lf 10134659219)) (node (lf 65424633258007) (lf 6641602564839673528336) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254295) (lf 954862082686779444) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162423) (lf 138005219688566) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1286173) (lf 774704902311346204) (lf 7969930278730879074340) (lf 1286173)) (node (lf 4362575901) (lf 94562832187416) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 1062934733338279944) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841377) (lf 7231790284410349322248) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208302727) (lf 3211577) (lf 7674584201973245181964) (lf 11208302727)) (node (lf 828755251310133384) (lf 1144009971319988270) (lf 8781587035567761784900) (lf 828755251310133384)) (node (lf 57730333745221) (lf 7084333436405832597532) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 138001998069782) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980976582788) (lf 3309929) (lf 6789077440436839301140) (lf 7527046286980976582788)) (node (lf 1369129474381430828) (lf 1008923977362178134) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728595) (lf 1144052855092527228) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 134150821412912) (lf 17114718439) (lf 17114718439))) (node (node (lf 99516339626117) (lf 963877532305375248) (lf 82471962411030) (lf 99516339626117)) (node (lf 135801968320663) (lf 7822230214356251344912) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 963875879145504832) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 1130533263338471512) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 204817) (lf 963859940924637212) (lf 936857585284939814) (lf 204817)) (node (lf 16980091053) (lf 1144009971319816216) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 828747552983023628) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 8707538817509052563464) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 8560117987306438590472) (lf 1138821)) (node (lf 10773132750418740527108) (lf 116559508168788) (lf 108864805044272) (lf 10773132750418740527108)) (node (lf 8657575999) (lf 1008911876090232856) (lf 8657575999) (lf 8657575999)) (node (lf 942181) (lf 738675560569667598) (lf 942181) (lf 942181))) (node (node (lf 92918464454789) (lf 3375437) (lf 1044943974597197836) (lf 92918464454789)) (node (lf 59926403964965) (lf 1144014371850010678) (lf 118760544403544) (lf 59926403964965)) (node (lf 100344827885064449117683724) (lf 7822338307344378200092) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621353597059760200) (lf 972867689868099620) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 26939175854093) (lf 3416479) (lf 7674674278363839266836) (lf 26939175854093)) (node (lf 93089501971846011145191444) (lf 954842291477086224) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 8265060173910305767468) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 138001998446660) (lf 16443662515) (lf 16443662515))) (node (node (lf 117657878806662) (lf 100066497314840) (lf 8560226081394077073430) (lf 117657878806662)) (node (lf 12416639145) (lf 9372080975723843518480) (lf 12416639145) (lf 12416639145)) (node (lf 12691792317210438467608) (lf 9371954907919625748556) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 1130538762238869612) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 8707800026287440527368) (lf 1409359877)) (node (lf 1368103) (lf 878307491996762156) (lf 1108015258624950320) (lf 1368103)) (node (lf 1630403) (lf 1135023662652096536) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130534357884059662) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3490133) (lf 9076473702282449567758) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 1135014321366990912) (lf 8707908156658962727000) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 819754099502661684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 972868789379727398) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 79167186206736) (lf 1044943975134068756) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 9371648630159615164432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 1135002771931070510) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549861) (lf 114362498113616) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 123151745048600) (lf 891813892295426084) (lf 3825410069)) (node (lf 1564827) (lf 98967321215000) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 85221278351368) (lf 1827027) (lf 1827027)) (node (lf 1139548160517701820) (lf 8559919828922833928200) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13221666949) (lf 3326257) (lf 8707502790911056789516) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 918829986595848227) (lf 9076861034940148318264) (lf 8486322021408760414342)) (node (lf 1026932878448541828) (lf 1008898685977493532) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 1071941933398343700) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 3375457) (lf 1044943974731415566) (lf 112709673787525)) (node (lf 131403384938639) (lf 1144026466477916236) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223437) (lf 112161460944968) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 13288824880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 819744752043212816) (lf 891802896239460374) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 7822194185559232315408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419557713788950) (lf 9371900851529957670964) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13798700558169410289718) (lf 1130522267685158992) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 121506572181645) (lf 810737553593761820) (lf 9002947946860493013028) (lf 121506572181645)) (node (lf 8389107765) (lf 1008900880973791256) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 1130537656016338952) (lf 6241820701) (lf 6241820701)) (node (lf 1729453183866765376) (lf 8559955857719852957704) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 828739301008605196) (lf 13355835527)) (node (lf 1044936279962468488) (lf 98966985834548) (lf 8707908145663846449220) (lf 1044936279962468488)) (node (lf 48933703852041) (lf 7822230220953321111580) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 1044920335768289302) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154255887) (lf 3309933) (lf 7969669061156398088212) (lf 3154255887)) (node (lf 3691421747) (lf 1135030264486920288) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 7084360466799689891884) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 10402922544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954848892909928580) (lf 1144003925214478352) (lf 828744803398647830) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 864770298124697616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 7896125303430559924288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896633) (lf 138003205849176) (lf 16577896633) (lf 16577896633))) (node (node (lf 794641) (lf 1008913529384468508) (lf 108862792269862) (lf 794641)) (node (lf 532543) (lf 918833285130780696) (lf 532543) (lf 532543)) (node (lf 17114587351) (lf 138001997987852) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 891802895299936264) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 891820487486242824) (lf 1138823)) (node (lf 95119098552453) (lf 123156577935456) (lf 107760730013744) (lf 95119098552453)) (node (lf 8657575985) (lf 116553870278680) (lf 8657575985) (lf 8657575985)) (node (lf 942147) (lf 828747553117241358) (lf 942147) (lf 942147))) (node (node (lf 92368641532038) (lf 3490125) (lf 936825696897597452) (lf 92368641532038)) (node (lf 59926672416781) (lf 918841539252813888) (lf 127556637425768) (lf 59926672416781)) (node (lf 114912724082885) (lf 783720904437121068) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257833) (lf 1098968479434702884) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361898505) (lf 3539325) (lf 828743703887020052) (lf 44531361898505)) (node (lf 93091568025198314593222676) (lf 1143993478645219344) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 9371954890327439704108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415253) (lf 1130522266879852612) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 963870385950048390) (lf 107215269134360) (lf 8707836062781040951318) (lf 963870385950048390)) (node (lf 12953526441) (lf 810733698323546136) (lf 12953526441) (lf 12953526441)) (node (lf 15101272279) (lf 9372081019704308629600) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 1130538762373087342) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 9076770936559321677832) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 918841537910636588) (lf 7674728341350577111096) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 1144031961552699416) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 747682760227078164) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3473751) (lf 747675612059320334) (lf 42334217805837)) (node (lf 26941189349415) (lf 112163272884296) (lf 1062968267906056280) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 1008905283852566580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944442740780) (lf 1062940781927301158) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 79724123619464) (lf 734172510832263184) (lf 8560226080294565445652) (lf 79724123619464)) (node (lf 1499191) (lf 864783497096069136) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 9298167915131978907694) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 127556637646952) (lf 16443547829) (lf 16443547829))) (node (node (lf 48932092846101) (lf 138549404860440) (lf 7674728330355460833316) (lf 48932092846101)) (node (lf 2056371) (lf 112161460944920) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 108862054137864) (lf 1728715) (lf 1728715)) (node (lf 14093889002893577470014) (lf 639585917098639368) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 1006706695) (lf 3473717) (lf 7231790286609372577804) (lf 1006706695)) (node (lf 128104447402149) (lf 954858784151855150) (lf 936857587298205764) (lf 128104447402149)) (node (lf 126458200121538) (lf 7084324429206577840156) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443613413) (lf 738675561106538518) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3162467) (lf 936826796409225230) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 963886881576763476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 954875282463555660) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 118757658394672) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 89619861930000) (lf 8781397859094644441110) (lf 46731190509587)) (node (lf 135802505339063) (lf 7084333429808762830864) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 963870381587365942) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783975) (lf 1071971070926241872) (lf 17114783975) (lf 17114783975))) (node (node (lf 990895282651873420) (lf 878307490923020316) (lf 8707908128071660404772) (lf 990895282651873420)) (node (lf 12953559221) (lf 819750793317302296) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 137997837139976) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 666607520231620616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 972854491231944716) (lf 7305658333200028598407)) (node (lf 7181017131) (lf 1008905283517022260) (lf 1071964472044535876) (lf 7181017131)) (node (lf 1663051) (lf 7527091322972686172188) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1071941933532561430) (lf 15638257831) (lf 15638257831))) (node (node (lf 385039) (lf 3178869) (lf 9002686729286012026900) (lf 385039)) (node (lf 16308936883) (lf 1144052854756982908) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 9297969755648862617644) (lf 14295916691) (lf 14295916691)) (node (lf 16040927441) (lf 108864000450616) (lf 16040927441) (lf 16040927441))) (node (node (lf 1237015) (lf 85766403489816) (lf 8560172038198548529174) (lf 1237015)) (node (lf 35737953558581) (lf 8265006115321614434320) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 7896161332227578953792) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443580633) (lf 1130534363923857512) (lf 16443580633) (lf 16443580633))) (node (node (lf 6509797401) (lf 1144000075715338268) (lf 8707836071577133973542) (lf 6509797401)) (node (lf 8523341879) (lf 864791188308672536) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 1044920335097200652) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 891803994811580424) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 972886380290703368) (lf 1204363)) (node (lf 125905424130181) (lf 139649252352126) (lf 129755660517424) (lf 125905424130181)) (node (lf 106115624304824) (lf 139646433034264) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 138001998004238) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3490127) (lf 8707908114877520871436) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 963875879145463872) (lf 130855172309102) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 918828893258481708) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241449) (lf 137999849750566) (lf 15638241449) (lf 15638241449))) (node (node (lf 1140957193) (lf 3441023) (lf 8560172037099036901396) (lf 1140957193)) (node (lf 103916265447589) (lf 6641530507245635469328) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 8264952088618760306734) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329169461) (lf 1130533261996294212) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346069) (lf 112161125400600) (lf 9076861016248450646038) (lf 48929945346069)) (node (lf 11585104751533025017898) (lf 918820090991050776) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761931) (lf 1130481580922486792) (lf 761931) (lf 761931)) (node (lf 114852675792889672658419772) (lf 5239505895649074839560) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 9076861008551869251592) (lf 9463472261)) (node (lf 127005338443943) (lf 1135001672419401772) (lf 936857586492899384) (lf 127005338443943)) (node (lf 97926090784102505085681668) (lf 774711505353801756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 882790749048438804) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136398098436) (lf 3277145) (lf 891813890819031054) (lf 81000834017453136398098436)) (node (lf 61026184060943) (lf 138551552344136) (lf 1062977063999078504) (lf 61026184060943)) (node (lf 7449698319) (lf 963870387090407478) (lf 7449698319) (lf 7449698319)) (node (lf 139104127639757) (lf 1130537658029604902) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114358941237384) (lf 774708755769425936) (lf 8560262109091584475156) (lf 114358941237384)) (node (lf 31339772698647) (lf 963862688898400272) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 7822284277342989189172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298262528114529304756) (lf 130855172530286) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48932092846089) (lf 139646432993304) (lf 1044943976207810596) (lf 48932092846089)) (node (lf 9224227824150015983770) (lf 138549740404760) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 972862740790706184) (lf 1663131) (lf 1663131)) (node (lf 1148555360443678910) (lf 8707502788712033533960) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 675616913140924428) (lf 2617368583)) (node (lf 101716168319113) (lf 1135002774548742190) (lf 1098987173883838532) (lf 101716168319113)) (node (lf 1035945575395639430) (lf 7895981168451274506268) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 137998776008726) (lf 16443547813) (lf 16443547813))) (node (node (lf 7526974222789667537028) (lf 3178857) (lf 8707908115977032499214) (lf 7526974222789667537028)) (node (lf 26941189365777) (lf 1135023662652096579) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085556881) (lf 1008922876038611028) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438291503) (lf 129752774836272) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801187861) (lf 918841536031588368) (lf 108861717872662) (lf 46732801187861)) (node (lf 100617327796375) (lf 9371729694952907980816) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 8265105215404137693238) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 138002668978256) (lf 16577781943) (lf 16577781943))) (node (node (lf 237593) (lf 918820090991370268) (lf 828753599491670054) (lf 237593)) (node (lf 12685058221) (lf 954858784151683096) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 738675560435449868) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 891795198718427144) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 828739305840508940) (lf 40133852274697)) (node (lf 11745452171) (lf 864791194952532022) (lf 1062963874557165648) (lf 11745452171)) (node (lf 1053954476615417994) (lf 7896071240443822080028) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577781959) (lf 747687708499165220) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174434898054) (lf 3252619) (lf 7674584206371291693076) (lf 79174434898054)) (node (lf 8929043885775664726162) (lf 92368640606224) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 864785691287486508) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130857723298000) (lf 972878684984377400) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5838675991) (lf 94568939094040) (lf 972886381230227478) (lf 5838675991)) (node (lf 1405158271937331252) (lf 954842291477479440) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348761) (lf 8265105220901695832128) (lf 53332287348761) (lf 53332287348761)) (node (lf 135256306680024) (lf 1130538761970434152) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 6510092313) (lf 107214062026798) (lf 9076861025044543668262) (lf 6510092313)) (node (lf 12953575607) (lf 963870381587218456) (lf 12953575607) (lf 12953575607)) (node (lf 123709890961617) (lf 1130534357749841932) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293453) (lf 747672313524437000) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p35744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x512e385865d0c7151262868442a88f197429693b491af10b446b5445885e4cae03a932aa88706840435441869250d2a1fc87511d21a2aa1ec031005a419aa1dc8cd0fe950e6032809486e319fc034845c86df0dbc1d58370a86f00fc09793f8a72f08049cb5435840650b2a19c7c10de150c6008800d031950be006818ea85b19a40308236a85710bc22b5429840605140ce833f046e061ca13c82f284b23cc403542380de116a19ac7590eb60642198c33507460cc2a10c5d70bd6180a98dc0752635507e2ac8456a83b0f241e183c519ed339ea0e87cd0f96339aa0ecce30f9233920cac5ab0b4a101c3e04191832a00640c8541b8eb64db2a0cc14702d9505e00f80c925c550561d483a10f85504e489883991ea20e2a08c1d3028e4b8aa07c27505955036330822c86af149c2e0435586ae0d541df540b83ce07b44c95409880a0da2a03c147031d501637084c528072244487889aa803079c0f78be2a5bb0b2c3c692dca7ff06f40d8910ea7fb21d44744211840200d414d8210a7f7051c0b953f9813a03829fbc09d00514fae0b293eaa7eb100499853f3872e02629f6c1ef27d9182e1d283ad0841182630585a50c1124964928873873e21f443953f1869a247c42fc90510bd4fbe216865d08a6178c29b81d4a7db079c0f08ba4a7d7178c0ea53e983de079c0f68c0e83af07040eb53e7872e106a9f2c1ed03ce07845cd53e3838a070406f53e189ea1c4a47cc90911f14f7e04e80fea7bb082413d8028a7b70d0411b53d98802106a9ebc01b0c714f56216844f001e11fa9e9c82311f723cc47d4fbd82363ef29e8c3a707720aa29e7c04f02dd4f36103867d0c714f2e10181a1069202049e4c237278f04143f64555829a155427f53c580c604f29e1c085103f207c9e0c9090fdd212e47f884aa77f1a3411a93bd820a237a9ddc907108d4ee62388db8a76f2444455c90511554ed621693b3808a11429d8c6390f261c442e053af809e11429d6c3ed08314eae2138440a75316b42df84b0a74f0d0465d53a5840208429d1cc7903d22e723cfc78b0f3d4e860328090a1cf06b40d081b921cd4e7e0f18b088f3b1e2c3ce539d962206145834e339c6636940cc8da09c6706b40d08e328e1b1e4c386539b884e19042318440a7331ff4410470d8e1a17029cbc3070c8600e410953958c82119c3475393870220a44838864a723051c0b740e788f2171c24640e381c6003c073538f8f2217bc3b387c08e771cec39486388b3f0f4c35987a2892b17b49c4448f891e167c24a538d8b8a160c2fd538b8f1e178439887b0a7131e4420187c28f5f1f9440a4425884a2e940fc8c0e884b07cc0fd8c80884717943d741758f1e1eb43d7870b0cae18e20b8c171002205d204cc4250742108a04bc099001a025a9c3c065012d4e16027844ca707007c00c80fea7031fbc3ecc00b0fb21f5a9bfc6ab08fd4df6050849901c14dde0399376a6f71e443a887c10b5e1c4a9bcc919119d4dde21785670cfe117a9bac4090f894dce329844aa6e3081c1ac825b049d4dbe3218210904f10bc413536d880e1efa299c55908b9149629285330b814dae3328690a6d31d3c307868ea6cf0bec1df53658bbe12d29b1c7390f094d86179836aa6bf013c0b948bf809e14dc0b94867a69a219a3eec7dd117e16329aec14703251f163c887c4a6b72394434c8f310d14d2e217934aa6b310b4102805100514d5e27985c0a6a34d44347535584f20aa2400c90910014d4e7178e2d0b814d469a688e0a69f1984028844e910f2334443534d9212207a9a5c55b08b14d2633a9342904f156c22e47e38fc6209a052c1c501494d1e47988bea68b10bc22c5343885e116a9a0c68305a54cfe2179338a67b0e9416b533b89864b863f38816913b4b8444e53398d06116a99bc681049d09461038250a66b051c0c652cb8bba4b2a999c16902ca00a2998c27905ad4cbe217845ea65b10bc995c68308bd4c660e09318a653081c3418250a64f0f6c21047fd91fe1ff2992c3dd08414c8e1cb8bc0a62f070498b489992362262401c8f3100523b647f88eca6431764258492991fe24a298fc78f0f5d4c764848880a6371a0c12748b1923622c23f3c7e7113920de48788369173235445c47e58fca22d2430c8b911aa2182985c1c126154c662f3931787b6075a98ac887119a2092989c3d925f122f6440890911794b362f392cca61717a498547bf8f221efa988c68f261f220448488e0a61b071407f530b87d2075a984c855120a2442983c27905a54c1605386b125f14c0e48c890aa6030f6420d52ff86e60ecc16d52fd81b2075a97dc20904160efa97cc279055d4bde10a83df0551214e4878852a5eb10c421985c0a5e70bbc18952f189d2153a977c42f0cf64bb6039845aa5d70bcc974c27907be0efa973c90d10f14b9697281f503f62c92972cb0b03f22e72971c1d703a60f840b948d78cba114243dc81d020b241c41441038206005c08247eb8fd621ea422c7eb10891f563ea88d70c354b7696e87b8a5c323d449052df85964b76490884191ea210241ec91b10794b6e0a38028a5b313cc29e490d921e2432408c91b10214b5e491881991aa206248cc91b12314b561c892d387ae106a968c3df05554b3e48c891b10ed4b360e080db25970f940eb47e98fd220320eac1c103a94b2635783b90b81) (ReplayFast.packedGroup 6 0x1d3a1b8c5450a8e0dc48e854dd8d06474c228535b88260e0c9ad8692a9b700ec38654d980d2535e33d9342a9ab01a499f54d3885e15641b8547f8cb251fa975c40525d52036406839f29a3235443854cb860205caa62c451000618fc32091cf288e46daa52c06704b24f22a46c875106551de2d38568a8a311f425a4441806e02cc22053bf84060af49df5449808a50e2344c63f0d114dd62f79374a83f1a9431c541780764e54987870ca66f4ef43474367840e0d9c99b53f78bce505a9e4c20728ed4da6384874f120223cc472868aa67319fca0f460f8e9e183c34548a9921e22a2386c4270c8251220a6c70d0b82053427f43578a6a0d5a22bc66708ad4cae2138442a393080c11b4ff1840619a4a4648bf82160212228c4512359115e474890326d111467f8845108ae46ec45f91510ace06ec00191d10cce11cc8e488750fee52928e4d4cb000522fe00184730352529400184730fee21d447488bf0c1a1a4a45fc6910005117e02c845d100e52b222bc0031fe2114423991bb08ae4caca6991c922a24c6c8d3866908be20cc4148875120e23a43f6845d21fe051c9ca868f236e18fc8e78325117d4c6e10394d0a393534c001847303524c6c8d3845f239220a222fc0030cd210bca6b933908bd4c6e103931b06b647442a38bbaa65746ec21780030d0e4cac135445d805e06d4043445788a23fc48d881bf00061a1c13891bb085e11cc66893c922a201cc9fb845d21fe1a0c01791a700b6115a9e4c42f000611cc2a3805923a219fc22e807500de469c8598669022a4f229fbcff1000611442398a0b141a051c0948b39027e0504035804727ed11467f88003238e53148dd842f08a21dd43bd94d323a2473c333863f0e121a2c46f8907105223f4a6b933908ba15142ad874f22a20cdc1a4949f234d4ce6341867b234e47343fac20328a111468dd842f238e53147f891b108a215642ad91d122a2069c1a18bb12672150a228d1b11fe206e48dd91c71fe2114487f87f5085e5354039845c8feb000c34387f4a9ab00bc8d8842f00061a1c8a8805908ae11ac8db94d508ba1fd633d870288af10bc00180870fee1fd443a88cd11d220c49b594d7239a19ec22e4451a376471ca628ff1085e000c5da846b236e14bc02784510c3a115aa6bc00300ea01bc8d394cf21655356001807528ba469ca2f91cea9a7016ca698207234d22d62d188b5120a2312a69c05b00b2469c8a894d186b24c6aa67c66928c9533632086650d19532e4748690a993048404254c791ce23343fa94a4a8ef1a04a3b54c580061a1c13594c3a89e46ea9fec7f727fa1a3299cc07526714bb69fe87f6a393241c3f694a4800746ec8e48675085e000c97654ad828a067c0c34003a95a018400191c90ee64744337820306921de48e787090efa471c2a3874f120223cc4178236a9834f1c040547d8ac651f2a5ec8330c3621d446e548780e6521a291c5230b814bb69769150a95b47248dd8675085e52f48d3542980c250a2a38c67523a710bc8e94003a376472433a842f0006474e034845a800753048d391b123763fc4a38807322a20cfc0d3800323a2016c0458829120e21948e98382800751c400d800d1fe247248dd8675085e000c7468e8b0ee2471c23491b70ca6114422785df295a157c2b187530b8211ec31c54ada37610bca5691c8a98347248dd94bf8cea10bca5ec07508b5472e8e5906691d7242447554bb808a097404a54b9808a02529c9c3412726022aa5bc2970c8a1224a4554b5a7760ba2a59c2b505d152461019490a8e720a4483886528e552c60208094a95f194c43553af8bda181a435c52f275d202648d886b073d201e40388f30fe5000e8e4947100aa46ec03a807300d201bc8d391511fe242cc10194af0efa1dcc3bc91c723a2473c0d483490cde151c384874f1202240c4798875105e1fcc4048239030e000c0758082a95f01cc0348075234e3fc48d8805500de42cc8a881a7067e52a48d654ad8cea115aa55c69f0c7152a61018115057602249e38230a94f100c210546584065192a52c1290111528e2898cb4a9430104048549f840e4c6aa3dc74f28f620ca2a1c76106dd14fe29f85a70a85527604c8c06a9371a8404a51cb852e472aa4cc42d08a1525e2f181d2a92b16dc2d88568a9270ecc1685491846a0bac9ddd3bb1051523e1d282d0900b241c402548d867e08daa3fc42d28fd022e101808a995b0af4656548b8d461ad2a44c145030d521e33a8826a90b13dc2e054838c5618b40145481885e193ca3fc04b095a113a255c4ab093a1702a3ec55f0b8114ce21786730a650d963a8863886c30d841b283bea8f721d448148d99212236430d424f840e093aa3cc90711f94f6e101805b011719bc9ed408981120004045547786b6093aa3ac4270066110aa39c4110705474e8e9841323594ebe21693aea8e347249a491baa8df0a041df53c1a7822202a36c033276551ae101866f069208da9b8c67726e151a6216865308a14f2610181a7067e4f240445467828e43faa32c2bb0469518e15a8106a8c30c041c0543fa87e20caa2fc33f06164e4ca1a545d801a007432e852d08a1516e1928172a8b316c425754578c7a1a3aa2ac6790ed2514e31786f0a8a30af411a53b3884e192428584428ae310bc9d9456f8ade16bc2b8544f80ea4cfaa26c4f30ad9)) (q (ReplayFast.packedGroup 6 0xeb4157400b8ffa002aa76c661045153aea6b92c0a9d351c494d54e7a95e49caa72d3492535538e9a694e191c21a2aa6fc0450121200e4018822a9970dd41b7833f197d469601e932b04261404a6544b98cd24692259c4b30b5212e2a4bc03b292d537636686fea9b70b3c295c67d04a10e0e16791cc835706ac1c145238a56148a988c64126210a8e3918638813f0a8c354809ea9a3051c9af54cf850218e2a62c5470e9d530e29b8452a95b1ab404fc09f0505525e286843ea8cf176c3d45311a6224ca2a2dc0611fe1512e1928538a86b175c29d542d871e06428d2d1a526e5508e4738690a8434c744709394a65300dc99454178c924caa858c17f02fa355a48dc91b273642c2a0ac52f2931504632088f4a81b51fc38253e18ca6113a9e5c5b10c0d4efe0828230a29f0f6c0ea4693840e19f4127802905f2053a348c6930c1a1a4248dd39b1236453a9dec53711ad4e6e0349344a72701a4487538f88fa0292744ce871d12170297fc40525fd453e0ed914ea70b47243ef8830a35f12149d5491b80ca246c008818ea34b4ef49b7491b80ca246c9a291a5012a09948d751a580ca469404a537fa6de190401d88e1263a4caa8d2c065268a246c04891af04b204249a291ab216246fc8d2866900be0aeca48841723894dce02f94cea6e319a411a536f8c821a329a7c67b265d4cde46f868aa65312149cd53018f121c2c3c350fd8cb2113a34fc69f0ee21ddc3898638923750e4032891b268a46ac2088375293a06bca0390fca3870304014491ba60209740018065268a246c1ba91ab237e104423191b5288e470ca0390fd066206bc185809917d54c061ba92fd8d4209a2971c5dd03a5246e48d91bca59716bc29e52c9a91a08d28e6c67d0499472e31e868aa38f303c0f18ba4923711b48df490f8cea4cba484c0f10fb1053697a814c920f01649e5490580c64d0a480c1c1282123fe0e092e291eb19a49df4441884e1102479c6690d21237602d939291b71e549644443885a110a46ac057299d234e02d9464919b10b4a2548cb84024dba2cfc78b0b3d039e26780e69193179c97e47a58f161e92107c201041d084e1008212887b109c21e443f884e10fa222c427088908e610182388463080c1184235840608d2119c20304651eee3c687ba8f6f1e343db47a18f161e823d1c78b0f451ee63c687b890fb119ca6d486390fa218a40dc87d1035203e43e880e90e3235443848af91aa234a44fc8d5115d225e46a889e90eb235444b47e190ea1f82427c875109d1fde43a87f68fbf23343ef47ff919a1ffa44ac8f51129223647a888c911724144454855920a2152437c90f10dd1f6e48787da9123243c44848a59236229242dc91b10b5231e4798900914723fc45147fb92121fea3e9c9070fa5186e46e861a918b236c30d45a39196168a461c8c50b45230646385a2914b23042d148719192168a437c8c30b4513c645284f0873f21c41cf486d90de0e7a3edc86d073d002e3ed800a8fa71f4c00547df8fbe002a3f0c7e1001546ee0e09496a36f19eca1551b18b2650828d6c42f2845469e102940ca1ff1e4c9f042118c8e08422aac4330aa942ce2f694149d1b10c49bf44238f1e108a745c42d270923a62009300910301cc9a54847885a4dca419c073104d20a60e092ca829f070c0a747138f261c4a141c20905051ef63c887bc8f831e443e047c38f221f0a126c2070499092e103824a88ff10c423f41d1838207420e9c1c103a507660e081d8845b0814116422b840a08aa113c205044d08a610282288493081c124444d885a1132229c42d08a51abe3ca86ae8f5b1e3c3d647ab8f1e1eaa3d4c78f0f510bfe10582fe89ff10cc27f47b18f1e1ec2227c42d089d112e216844a86cf01c41b3456580e24dc222dc407271d116603a932888a310b49a74443894a113a1b8c3b3075a0daa001c00323750ace2798568800753748d382b3085e11441b8806508b2116c2ad85610aca18b430e867b238e47340de91b1000619a4217845106e2019441490b3106646dc2339395282e238487f89090082051c4408443005120ce159842f08a20dc40328e8b1d1a011422785710bbe170423e81b128ce00a2159c45106e2019499f842f08a20dc40328003234e19a422c845b0ab615842b2861d0cf6471c99b91b1106646dc2338bb5282e0e3c159483388a210bc00186871d163a340228571089e177c2e0849b0dfd20a62288371000619a4101842f00ca3a2c746805f058a08d4419882910ea241c4748847272a46dc0228571089e02442ef81090b8246b424e849b23960ba299bc371085e114403284590ab6471c00191a70cd21a1c1ba9337008a01048db90ff284f119ca0b533784d202528e7c5e302e5454612c931aa0cf0194a0348bd8c8208de3348203266e08da159d33521fd0ab615683a505650dc6a61915106e2469a2c8d3b3117a1642221c4510082000c3208427003e0274833803708864ecc280945b239d4746334868c91fb168c1cf94d111911f5e0308203295a509ca16470d88ce1c321b8c451237601a41b8834923a2183e33f934286e346ec3eb91c706e2114403480030cd250d4419887511d2240c9a180030cfe183c8e847d788a246ec001866929a647441a487d686e310bc1b884508faf5314a1f94348c33238446f8909120e1f5c47e800b0c32) (q (ReplayFast.packedGroup 6 0xcc0434f8fa876508a45fc6430cca4d44a904803a7fa1fe60168057117d00063fc80008943094c98d40019006467c2508001214206ac81f8f8f00aa016c08f91ff01124a6ca9b92c18ab64cb27c7c4a1035640fc00090a1005a047c0424803894206ac81f8001214200b402c94430ff3128496087f92aae4af2294c051293112863fc92bd27aa467c25091d90c8614a2250c1ab207e4f548cf8059000242843fc92bd08e24aa494d8473256a11ac93994fb005a3e3c7c5866108a2014424b84a12932155c2979149033602049a287ed020a200a9eac7f9257a06ac81f929b08e6220495a4529800242840d5903f29f600b402c852903420202294c1ab207e1fe495e846b24e611cc95a929b08e24aa400090a1005a3e3c7c587ef0fda4d3408282131006531c2948557092e4d0c30e862727a914a6250852908963a2c32e9149061a4b0a401c7f9257a4b0403a806f1005531e9a2929a900747fca9690e08aaf155c2a985c080031fe495e81ab207e0004238847308d64aa494d92b524e6012c252844308a2113431d861d0cba4764280852f10664b0c0189149233e0c340cd81451006084a000d2c10ff24af433281ab207e00048ec86432a4a48bca63868caa4b4a6c0d5903f0376068495a8881233d000600081ab207e555487080572a4a044c0425525aaaa438496087f9257a1994a1d88e726de1a34939863b08865492aaad29b00de4f7caaa914925821fe495e81ab207e04240d680892aaf50ec473936aaaab01241028001253610bc96087f9257a19940d5903f2aae438404e806f0052051c8cf80592ab20214a1d88e72aba4dbc34692730c7e5554961555da536555c870955b80de4f7aaacc1ab207e04a491755578092000491781ab207e015c96087f9257a199415f8115010a1fc4a1d884b11ce0ba49b7868d050a49cc31f91a706524b0aa96c2c526e10006a96929b035640fc019927300624764330844325524b0425e90e1013a01bc08082b500024b043fc936b2579000600087f9257a237c0829371267e47faa96d2c10ff24af494d81ab207e00cc939803123b2198422192a9005e4524015866502125554961863f0d1a12f447390e128760274037808926b20684a9655558cc214dc194845301aa08b2aa9c52f1d1555463308442aa9f194c22147f98ff24a6aaa6c04f2779110e0258442aa971244aa2c8951181539e0d5903f08de1194a7392b48ff354e43fc552d828e467aa95c1870a8a4cba3fac66d0fe91fe691792c1035640fc870954b2a8a493caa681ab207e48bc08a80570fda1fe404280812a9e428404d952b229254b494d552baa9e42840d5903f2aa249cc234952b25355546aa68653009e551c22791d909020a4405e554f835640fc94d952d2292011caa89273295e4ad423786532a9d554694d81ab207e11a4a95d2b5290e54aaaa6c1ab207e00ac018802f23b24524aa3c2610caa0c841155545835640fc91781152582551c8509545005600c4019802f23b249cc8a48655295e4ad40df954d0fda0224237954f88864aa2aa6c1ab207e552e082954923fe52fc94d55498cda234aaa0c3092a81551e0d5903f005a55160d5903f245e045402b92c12a8a4a6c8cf9349034e01d404091ff0fda19b408288d2aa8b4a6caa1c073269154ce336802d021654caaa0c64b042554fe0dd8086a35f19348d7553d88f61abaa9dc2f306d954e633a91ac90cf219c1c0480390060582a9bc1bb256954d6336805b022e54ce1629531810a4f1c11a552f8ef24b0aa96c1ab207e066c0da919f290e4ad2a95c1a1233d54a60da877d2569549e341824caa4b12f495454e98ab646da0d5c1ab29d24af2a90c03505224e92a75c04304c650e2a6ac061067e47220d5d22f29aa47fc0d58669253601a4a90868b11be0414a758061233e548e2ad939aaa4306ac320863f24e6511c96154eb8cd208d415e94eaaa3f13a4a8ec5192a3722ac46155198cc61a2aa8bc65f04555456033804304aa0252a89c2f3080a0db2a88c5a50ad9543e30e9342aa0f0f7c97c41aba53601a40d5950723b2543602180948357541c8ec81ab02124ad4917825504be098c8ff924f257a543423692a90266438420894f0aa1b48bc94d80690356541c8ec8263257a09548ff869111be04149b990e10266535c37f550b80c60252a84c65504515396a72919eaa0f06aca8381332536018ca6b93490dfd541e0d58109245e4384a72919f00ca54249548135214200d4148929b26924af4465881d10420414425937305da47fc2089506aa1353948cf90e100ca12f4a75929aaa0f454492755058b5e180a0d5c1ab2535540e0e48b1aaa03143499541ab8356019495a922f2a0600ac0228043008200fc93991d92292428428682912a02119ca7f5503a74206aaa80d349257953f62808172a9e3017c15d8669292106ae8cf81ab29cb076c87054d5a9aa4a6a7f8c4a5255106ae0d590a100c64f7a0d5d19f256a48bca7890e129fa539412f825504c6493c8ff92bd00c23fc419f882f10d210440d554e5a9f6018c053922f23b20ab41488b4b29ca537c93954ff8c9a4e9498a932aa9fb018c053922f01260114021927323b20ab414894e5024a2d2aa72c46729ca4af2a7dc125245d53e6127824d04564bac11454f78cc208aaa7ac1790fa553ce5c0817f161553c60ed919ea9df) (ReplayFast.packedGroup 6 0x565c60e959b8bb65666365931eab2f0f6421083ff17f20eb404c95970b32305aacbc37507b20e4cac28bec97070f6460d81e5173a03440e88b830841527648a88af0bf52e0e1ec840d075a0abc15486c7009a5274190959896d707a40ef81eb28262dac5c19597191603440e8809908420eb415782a90d8e0c840269599872e08aaacbc09909c610841d6959501a202641cb8c46ab2b04f40a082a900c654be12f950ca5c31b3406a82ae970f03dc0ee4b83a74656542ee8d68970301cc99a4b6b83ce077c59281eb1706504c2ee92cd16fa07a45b78b81294e2e1c1fe86070842132c20083ff08f22d645b580f70dc205f4a9750afa5c213125c0c5ed0bd62e1ca798b812b222dac0c88749084210040818b5901ee1b848569455215d5656a0993a32846564c60381e716dd564e0f681e91615504e1ec83e527474e8c0f181df180d21b6a09829c859321b442082c8924b1e343a482ef124956461ff838d083d563e1ee956aab1b19fca15558b81ee1e3437084c5113622843f3886f10362484ac4c1dd0a921eeaac3c4792afd561617783cf0e3e057c189885910aa1fa448881cb0f4a029c35882aeab071b843dc5581830a4cee99d81dcaa5f54bc2625309a6120c4aabfc7b9113a1312abec43508a2123405382acaaf710d40a8853aaaf317b4ab0557782d60752abac393013155ce39987acaae322ac28a448f816e123aab7c5eb0b2e1812ab6c7310f59249649287baaad71004210556988020b5aab3c5dd229d55963a487b6aabf0bbc404480b8bd6557a247c4372ac6202c24755638796172c05b815f039555862cc85d70c09557e2c98604aa5f4b840ee55018cee092a422c8451141202e44a880a917322e449154e98cfe474aa73c8751229539623f85c0a9b71acc2cf80b72953244c44a8490a84703440eb54178a7a14e4a0ac04f21f9476602691d8a5a70ffc1c292d2a7830e3404c53bd84760b429b7c5dd262d4b6e2ee81d6a58f01cc9a252c38c9a548295ec0f716054ad632a80430451219eaa0830910cd4aa602b811501014a6e03592daa4e7051c9ac524faa4204849e1522f82920bfa356c6ad077d47fe03694daa3b3052c0b6519f806204849e194faa1c30b3c08350a1823e02220b0c2cb108221b2000c00102c23fc494d503f8bda1f027f8c06f29ad1c36017845d27821c327c6c141167520d628994168a6b1f9c460438380da0e0a161c8090357214418941618a6a06ac81f90e100ae0b0c939803329d20214a1d88e71f1a05849b792bc82c306ac81f90e100ae14d41619273006653a404281610fde4c7441a4f8d82c214d40d5903f21c2015c1619273006653a404287ef263a508c8ff8669257a20d60d5903f00661df43bc92b527664b0a3f9c669272905869278535035640fc8708057284647fc0dc8161233e0cfc7c64161a53606ac81f924f03723fc40b081470a6a438402b82c324e600cca7480850fe64d1c03981930a8a156c95a88350b1d3fc60d5903f249e06e429a90e100ae508c8ff83371f1b52a491748358bf24b1a2c6c3db083514d60d5903f058649cc23592bd253611a495a948729c9143e0c187d885870584a1191ff035640fc87080571f1a14d4850858d256a52bc29792bd2552476401882c30a1e02142388ff11d150b0e32180310cd2015c3f787ed269a0414465821311aa4dc48e482ef07960b041618809106a0a7a954c161009e163495a86612829163629a90a102c243840d5903f277a4af4aa792a9022e539c2c653bd835640fc8708473022616362c681ab207e200e0dd80888b1b508c8ff81ab207e43843f681050b1a4af446a922e8b1b1fcc9a38535214205840278001035640fc33886532a9e4aa4a73929b293214049a4942b00e615148cf81a90b1914d60b0804f284647fc87081ab207e14d495e8669277a4b0c31f9501256a11cc40155018a6a4af40b0804f277a4b0c31f942323fe19a40d5903f21c2042c04d852f29321134330848123b254bc4159500aa5f06ac81f802d0ff64d3405d8213038e54a61808170aa03234c9174535a536194c0b094af000219c402794990a4e14d42d89349285601cc2b6453582c2194c02794990a6a113c00080a70dee12d2a6ac02f08d254028a4c049045124263f681050fde080ca6a833f028a184c484823090030c1c107416182c24aa48a480010dee20020b0d149035640fc0b0924f036600bc8708057022e02043f8884b245e508c8ff90e105760bac20992c682c345240b08801a57a200491754e98a1e4382294c6610a512006a1191ff035640fc01790e100ae000408a9373106250ec040819b036a467c95a94e9253505860d5903f2a5206ac81f816123b200bc8708057245e0454aae952e82c30584917450f8356044c81f4161835640fca9490e1284647fc0d5903f022a098432a802f00ae02043f787ed020a5194309929b0efa4ad40b081452a86467a0b0c801035640fc017942323fe080c87080570fb2026c850804904560c0419181610a1e4b0aaaec64b061a020440f8212aa8f0134aa351a58c9a4692aacc3bf0e1f1c3c17f555780e20d641275555809a197c194822aaa6f22cc2a5552580961132a11d423253553ee3219520a98f19840288452a8870284746542380ea000433e9342a7fb3e3c04253d590960ba29a8c283077d1ab63568282a637)))) (q (q (ReplayFast.packedGroup 6 0x424a985647845208143118028946f0e9c1dc82af139128d60e181c5146a28dc0145645ac8a121c2418de8ac8b37c42448f109393070c0e081c5138b271401489c903be260a4e2c1c1138a077c4bf564382664c32b20c1c3038a58f4014862d26863ceab1fc13301f958f62178f3aac77377c10296329453070c0e28a29144a00a2b1cc2931bbd58ceb198028ac6f04249865635838a070c9ac8de90056010c0268d9b1bb611ac9bf868d0a26239c700943b0cbe58d40d98de704a6089ab1ac1c501124aa408480ff1bb158ce2178dec844f0c8c11356318dd24d0ab17c6bb0d8a18e2b16c6590cae14e2b0dc3e90bd2586c98f87230e79583698580472bfd0ca61949614ab2709fc16b53a3885a10c42574d6d8b8e575a39ec6c30d7218e2395c72b0e7a18e25b5c27501de2daa6b2d30b0bd20fa40ea804708a64fbc36187b0983b130c60ac7e7116d2dae16f83fb0dc24b7206cc65d2a9a526406c81d8924b0794591487188ca40222cfc5e310e10336492961f18360334ac995c90b3d21c6398961a8b3f03340f48925274621c4aff8c1d2b26587c60d92e301a630545b58bc7078a305c2ee81d507c22fb438f95e71226225448586b30ba21e2c053960d0b3d306611d82d490e3054406681e9182e564c49293a32c3e306c6b2859f819a07a4ac989252746587c60d85dd182a11e45b58bc72ade306427484e30b96177430386090bda15d460f878d10e2229448a88a70a321c54b0d8c1d0f92167a6b2c5dd09be034c3038d638b623592066c9252746587c60d85dd180e079c5b780cd1ac6137c06992e31acf181c30485b10b32359625a84b1009e56f267fc5cd0e3e1e949db9626819b2494b0f8c1b2746177460381e716de033467f8d6d2c36359cae48d649acf35ac2e884790f1a301cab78d6702fe13a42bd886f2c5722cc2a65625811a04fa67fc9252c3e306c2f68c0703ce2dbc9d185dd2ba1033649293a3019a0f84b0f8c1b0bba55dc6b28c0703ce2dbc96d80d31ac6172c0ea81510e2a2dac67f87331ad60f4caf389111156589c6b38d3d8b2e567a066c925180e079c5b7961f1836138c38a8925180e079c5b793a32c3e306c2ee96291ace34f46b5930b2bfe1cc4b0080d302a235946b68d6309d215ec3c685cb019934f6492961f18362dac67f8d3d0796301c0f3962516dd58a62f585970c05589e274857b0a31589638a959f0aea16642cb87771aca359c382815d0b9a13a43588cbb0f49588e2e894a92bcd58862cc8608ac3f07ac0f88c06983735a40f48c1aabff17a4aff560f878a0b74b07561d8bd2586e1f487acac3322ac28f561789c212caaf2c5e92bc9585632f822cac27102416cc7590bde1f0216ac2d9075a0b52b08c5c7293a167ab07c275053d583623c88a50a12124ab05c4e9114958163759604ac13122491e560784760dc4169560588121f0ab01c0d3261558062ed93aeabff0fa40ea55fd87d24c2c2538422abf303dcae7c6e1059556be06981d2ab5304c416b51a18e92468296fc5db263d4b5e37092df0f75092e340824a829f13ec0a750f787ba176cad487ac99ab0f7498f4bf987fa1d245fc4cd184ea03dc1654cbbab9e2442646c3fd0f71211632d8228901f0b2c42284c487a30f44ab1871f101e245caf3471182961c4427f4c7586b201c499a4bf9830a1eec96b81dc976b0e4c20f4b0b8eb61f02492c099124a0f6c1eb8bb507ba0e345fc8c75173a30740f281e118362c2cacf85970b321dec0c88c19182e05c40c2871f2b5d31d65fc8bb503ce077c0f5817d164a322c646959f0b2e16643bd819102e232240ae871f21ed2fe65fc81df18e92ed65f681df18d5249649281eb01320e5c5da4925abf2249404c839719a52496ac8956b16d6026421094a707260e5c1f58b3909c6567c2cb877d0e061b5c64e8cb119aa32ec6538cd104ea0f2c49255fb9032210aafcd5912ad62dac08481e703c22f1c5ed8bf918362e7407582df0bba55bc0818c190322061485355f787b65642afac4dd0bb24eba405c5d7101557ce1ed815103a157c611d82d2abdf197c32d87b0a633034c98c55ed8d92108aaf5c3dd294d57a62f083dd2ad9579e35985d10f4957961f4931eabc717442cf439d873a0a1c18855e18e3e56caaefc65f0f095776375941aabb71a8413855d982a2145aaebc479092157562ee95d38bda57462718606ab9f22ac28c55cd848a5022ae5c6c70d7a18e2ae4c5992b3d571e26f94e48f430f3c38f87a08a9f22e42a755c589d2033628c88a708f22292061c0cd0185566e1f3959a8187030c01455c3842a099aae0c7e7098956fe2d884b4ab7b1964a4c55bb82ee0dbaadcd4e7091556de23c848aab6b17b430255b3879e4c243d055af82be43daa09c5dd03a92e0e375840905a601b416b4b6b97062dac60394132b2556b61f295aea827504c5c18b6b2b5a56bc9d155b1848a03ec16855af8bba508aad6cc0703e2306aad5c65b045556a620185ed083e1dbc3e055a787b2529aad2c3d92ad5568e068930aab4303440e8559f89c61822ac2c5d52b09567623c84c4ab2f018c0834b8387b22daca538c1f07fa2e0c58581e103de2e7460d92cd0bba3054210840107fe03b423c84d117b62fe437084c51142206c0ee81852ade30625c1c3d916d62e0c04c84e3084218241d692e12b2a30540688b9d0ba6) (ReplayFast.packedGroup 6 0x3cda0a9c82528764282055c0f1146a33c472985bf0b5a12d468986472a422094a1d88210ffa23b440e820102420a5c03c802b074e0ee41578d0d010202ac09d8ff11e5e3d0c24386b70f323d22055c02b03822d3458d8941090e5914055804f0fa6054c7224d0d800e015c05e84871a19394e37b80f09a27191ca9088210ffa048414b802b1a2602f4003924f0dee048414b8079074e0ee415785bf0b5a12d45a6813b1fe21ddc723cf2f08de3cca689c02b21c2013c24384810c8e5484412943b108e14b437b8e451e9a06d49548d0d9c423fc47974cf181e2048414b8a3500560e9c1dc82af0b7e070c2d681c51a2652ac74b9359009a086c13084b71ca633c42448ef31d4638fc0d9805b01021fb4082808b0ed63c9a678c1c118b633c42d685bb1c8e057c68687770a75391e71f87771a1211a47234e538b5a16fc25b83a7038216ec3d8854121c233c462d8d111a1a1c7c0af8e529d2f0a5c03c83a707720abc2d685bb04ce1de43d88e971d3212042448e850efa013c29e88469d331bdc2df85ad096a3a6468854ab852e03c41d383b9055e16fc2d694ab0dee12d40018487193d3a663cc8e98a9570a5c07883a707720abc2df81c30b5a07149ac84b72955540e2898d0ca957327c870c6f72c893a0e2098c9a9a27048414b807901e20e9c1dc82af1a260e0c59886f70275344e07882571a2607148704d1381e2048414b80790dee0e9c1dc82af0b7e16b425a813b0006121c5a64ceb91de221c9d54a2ba69a2122078c3b9075e03c416982d7056a28d40158ceb2c7228ac32393a51042212c17483b9075e58dc16b4ceb87720ebc07882d305ae0714675810901fd33ae15a81c503864d647418d1319d63cfa741cceb1bd9344e14b82e9109223aca5b8f0d19d71a0c8d64a2b8b7e16d42d685bb2c9e5972078ca35074e0ee41578d132c7203c46758a2b295636a40908e832cb639fa741cd1319d652ac5158da902420e9c1dc82af146a03c4b1c95032c9e0944b2f825b1d0659843f8884b08220bb2b30c02b0b7e16d42d685bb2cc24aa470795391d1159860df81a71d1e395ca438e86acbf00ac6d481212c9e09c474883591cae0164b2f8085010211ac0cd8e85009e38d2b2fc5bf0b6a16b42dd87f110965954707965da35a3a22b27c6831d0d540e0e28c97057e041c70754ab945633ac1d383b9055e28d468980f12c720714108882110965954a5581071b3952ae51583a707720abc51a8d1301e258e4108882111da212cb2a94b719d60714a5581071c3152ae0909639146a013c0e28107074e0ee415781c11c1604dca814a2b99d60e9c1dc82af146a344c07896390b5a16d42df85bb11b600ac6ef8d9b0c8e4e9440e81052c9e28ac6f08cf980b61fd2515c6a31bbe191c01593a5269a2384412943b103a20141008013002a59746fb867704b609446f38a2b1bd2109c67c87d50e0e52aa67cc66b1c0a37b429995391be637640df92a89457379c6ef8201002600541d383b5009e194c6ed832b0c720c1c3838a2b19d21f5433586df1c0a1d8c67c565d8cca1a3423584731bd237b46f9804f25824cb422c8ddb1bba151419b965980b2066ca44564f874e0ee415781c52c9e325a675c3a707720abc51a8d1301e258e46758ddf0c8e0114351802b03824e9441088ed10961ad4b22963f1bb20afc62881e105d158fe0e2963e99d716b42df8a35008a12dc1d383b9055e344c07886a32c720714675864704222084476884b296e1ad4b2296552c7e3862b2ac2bf021e0ba2675c045038a3a142448ceb193e0afc04780fd1c1d03c6b1c8e950c8e37f40158211104220943fe943b110e03c4022804f1b96393cb29c5bf0b6a16b42dd81c5035a4aa4b1ac10726a503c66fe802b0b7e07042d684b71e4212246758c5b275611140788dcb0082393c0ad8bc881e316fc2da85ad0b76048423580bd1e7e3dd4078953926a5344e51a83a707720abc2df81c3038216b40e29359009a12dc6898f211bfa393c24482971c6f072462d4d138b5a16fc0e281c326b212dc51a804d008600ac1d383b9055e38dc6898de91b36376c32296531bc2093433186772c6a37da689c1c5052e59542448ceb1a26041cb254d1399d616d41d7824d0d021f143708d12acab0a5cb2a8ea3049a1a0c7865655857a325a71bc04d008607140e193590056086cb2a82971c6e36cc71f81212cb23a8cb2dc2bd0cda016c17493bb046959660e281c326b2094c12b8ef31e3206cc332965928ae4bb48505659875e0ed42398f0d1e26116499686831066595e2ac836c9c6f0a5c0e084890c8a52dc6758c5b19e223bc15e8887275611140af8e371b42095c2358e48acab013402181c503864d640158de91b36376c32296531bc2095c6fb86652c69594e0e282bd0cda016c11a882b10624c74a1d94d51be6041c6ec92a91bda066c4408ddcaca358f4014564f857e041c6ec5639ac9e58e46fd564f85220a5c749564bac960afc15d8ebaac9716fc2da85ad0b76384415e9352946f07140834a35874e0ee415785bf038616b40e28a371dbe378cb258a35096e10b4014862d2c9b4d0c7674a359d020a6c0e181c5146a1224765842d00521894227564b8386071410296498052591e2178eceac833a8c15d8e18ac77070c0e29646946f59040e181c5146e0a4c14b963aaa630714083930d056a)) (q (ReplayFast.packedGroup 6 0x11cc2338daf0fbb011476546458cd231d46f1868f11c2239c98e943b0bea36bc0d490a088bb397476d845d008a0104a5285f51d9638ec775888508ce14340cf85470fb9117676786831db600ac72e85750b6a16ec6d784730352117476586450ada4cba322d0a10fde4c749d9876f1dcd117602c847318ea00ac028804f1d0238ec22e87ef28764d344738213061a3b9c637876f1dd517d602280411d9621f471d4053844e3b6c67c8c7500a600ac76b8de301560ee41d385ad019a34446d7846b08e23b2c7698ecf00a2013c25182a91d0238ec225852d0bea084c412943b0c8a189c3d686d49a23011476584631d9e34447098cf303b63972688d6431da533ce0e1855b031d31d632086431d9601447404c6f8cce1a3a51ac22105511106028804f1d024e5c71d405399f200ac76b82271db6378c05583b9074e18ec30e86590cb6195c76582a91d023b9c6378daf00a611ac2208501265622243fb87e32a823b2408f808500b6016451a44419db636bc2358e81038231d422088252a52084a220c1c12876221c9d58441010a016476788331cb9110622080b1187d31d66d78e81038209c41358c7502e239741808213104a50ec0d090a098df3b9c7408ecb074e07042d683b50b76010471d85410666144c1868cb518de33cc04780af16cd33e63d8964c99ef1964567c4a3089d17d6297852d1c760c34773422783860714113964901561be42fa8ed70772081c11380ab0c9e378c2df85b5075e16b47698cf71d9612c424286f31dc60b4c3e18a510dc22b3a67bc2051d020e9c0e083b5295e38eca4c852d1dce0ccc18681c9139d29a61a08a688beb15d405583a7038216d41d785ad0df23bbc3008ed30bea27ac21081e315491ec60e181c529051ade31386d4844f02ac37987b11dae089c7658de30d6e36bc23488071da6121467b8e3b036a3444a4b4cf7824611a4015804d1d0246bc44487f7214202140df81a900b63b2451ace5d18ea3a72403c6f901551ade05586f9044e3b2c3d88ed7008238ec28685bb0b5a14ec0218de31da64ea424286b719ad1ec61138ecb005602ac6f187b1008201346d78e81100e219e37c8ed2900f048c23291af1d9e2224a4387f71cba016404247b181561bcc1138ee31c763b2c1d385b5075e16b41da85bb0eee1dc43be8ee70a823bbc3e18eeb1d920cbc28987b50616353a35bce811c760ee41d383af076a0714047825d04ca0b4c764832b01fa0c1c709811116c9089e01580ab1bc60144022804f1d0236bc71d82270d6e1be476981230f623a743bb86a10efa3b9c1278ec9066e06cc43347b19d9e016ca43890f0a6639742a28eeb033605147c38349100e061a35bc6751d9d089e0228daf0df23b5c769815388de0332055ca3501563b7c6f182271d96054c028804f1c76011401586b71d020844412943b1b5e1ec47678645906646b432247b19db63a04108934d11c2191ca8c46b780a2378c02783a707720abc7408edf053638ec1d385ad076a1ddc3d88ee706663bbc186879919ed191672e8e1302163e1a0a9c0451b5e3b5c0a984730d6d054e0228daf009e38ec76b81b500a23a040a98210844f02ac6f18edf146a1914244822705363a04021804d1b5e38ec67c8ed708d206d4a6a8d1191121fdc8504cf9808636bc0158cf9275622243fb804d1c76010c6d781c32142066c72e818f0ab63b3a67cc46b0d6f3a6476d42278b5a16fc21a84b70156378c76f8489146a0e9c1dc82af0d6e010c0268daf1c76089c76481b31791089e67c865f044e09846898eda99f338ec21a85ad0b763b9c2a095028d6f16b42df8435096e02ac6f18edf091228d401583a707720abc74086b700a63e2c67c83250f623b9c68887991ddd3e2e2448c9f04e23a669a48ece99f3122432281c102e2140422288890fc6084235bc1c118b601040e48e3a815702ac35b8f3a917f049c2428b4c8e1b2d2c62c80b11a111adea6b80ab146a1adc6e380431d2658e474c8f1d1bf63e0c96180cd1042212c9a48f7108c63d54b2a96431c551ade0558a351d323c740158f491ee211ac3868f3b0d6e3e0ca6691ad11be1a0c0828cf91d6d1ade51b82cf0d6e3ada386c0ab146a3a6478e802b1bf622fc749804d1e923dc423586411c9a38ac02b87f90e1a1fb4a1d8f65020a239c9b98eb70d1a199c7c58f3b0ab24cb245fc8bf1ee23d269a48f3a917f4b0c412943b024211ac3fc8085117e38ac02d8f83146e0b3c75b4e999bf600ac0288045009e58e47498dc71c9a048474c8f491eca3e1c73981c3031e156c79d4f8780b2066c0404f49836a428495484731c563ceca9c8f709d3337ec3f7934d274a53ec400864b1ee23c1c3bc8f869ca7535c78640f18136043c05e40ab874e0ee41578a3501e202ac72994d71b6d394e6868297038201140208e531c7e04940e48b1b011e30fa729c5ad0b7e011425b8041052e122471b8e529d2f19f4b18824c9ca7535c7204e37838238da055c0f101563436a6b8dec815703c451a83a707720abc055802b29ae048414b8f371a1a1fbc415884905d20ad4729804f1c8228dc70e937325523a9c0cd81b30cfa094473283591ded394e2df85ad096e3c342448d1388d63422686c63d0b7e070c2da85ad0b76071498e934d04223a249ac8f0d091211ac9d54cf19f1e1fe235bc05b0cd254c2243c4711fe2) (q (ReplayFast.packedGroup 6 0x1214232868309423c0c0d984410fde4c74a4b88271ec1051602c81450336020c3f688052a5502ee029805d090e4d246fb8dc3149e11747a88f1908ca12140e281c3085e081c014802b02ea3a4405d85bf0b5a12c468440bb838a070c2178207005201347248285042e549c15a80bb109a0ba2005c053149e01749a48dc308ba3d446fb81c5038610bc2438207005200ac05585bf038216b400584b11e3212140ba8e91009a392410083830276072459342018d4a196c9e683a70b5a085c36a87230f5905d6232860c801702ac352805d269237dc0e281c3085e121c10380290d06293c02983b9074e16b432c9359279a0aa474882010522002c36a8175076a16ec74c400b809e39246e1845d1bee00ac0e0848108923fc409d8e27169e2c6c4a08057013603c40ab800a9d331c8c3894e539de606fc7894e4f810a4f1c3fa4dd19d561194751487d80b653043fa47ff9eae119479040bb805a50ec3ff8887010a022421f800702b602ea306d2c3262a46ba243d349149e017402983b903860e9c0e28df71b863d44759802d0242016c6e88f7510fa3c649ac82a91d2209ac1488b310276121c927860d2a6121f602d8121005a121423280850fde1fb498e810527561834469823510fa389a6e8c05b024200b40e181c5057a1fd44168831109650ec17480850522119474893591e31293e02e8053149e201c6fb8f751b863744727933f1d66016c3fa882b269a4d0c3d8804f009a3c649618e909c9f374402e88071b86014c6fb8121149e3dd41dc81c3074e0ebc0e28cf905ae389c15f8e4f26b20aa47488291026e2d12727c05300ba201c6e18dd1149e33e46fb8e271eea392478c8e4f267e3aca727c4270136015c01682032a661fd4234882b1ec21f6444081451cdd382e09b8b329ba301744038f369a9f070c0e0804d064205b251bc2d3146d347601680331bd1344e6748d119a0a079462b4ce98822105c7844c75a73202f2531c87b0469293e37a80aa944f3c342348f32944700c40168dde88af535c79b4329809a0ca202ec0ab00ba1bd422b4729a9ae36dc2358e5288af02ac02e86a5019a014c1dc81c3074e0ed42dd81c50bea10b432c93590552115c6cd8da91b760a4401a94fb08da049c4108db71b7e1ff433d8ff1269e367409d855901e224fc240863908961b54394871288af0e9c1dc81c5038603342fa935905520174029847308e211747a68df1287a000c7978201052253ec7f8934f103a209409d8e210ab650ec4a0809b00ae39a4a7a92a880bb03340e181c500ba115c9ac85f58bea11ac2388f108beb36ec2318db288af01740668053038a115c6cd8dcb1b5236ec14894fb024e2084425965505d2367415a814101f9115e0e181c508e611ac238845d1e223d346f8943d1eae000c797842d052253ec4108825109650ec17482bd1d56081c96080291cd2013c7c38e4480bb033402980ab07720e9c02e82a914c611cc2358a231be6377c6f48ded006219642519415089633e46ed852d08ae376470080572aba066c2fa4a2387720ebc016861919f20b5c5118e951e4253ec2519415104a393ca1d9652944733e45278a231d1e289c7124a4f9d0a289c70c4a2399f20e9c1da865919ee128c027844b0a5a0ccc5118e351c16289e14894fb14565952511c3b9075e33e416b8121005a1a1c0e08a230522383c04d8057057e28c405b8d1d144e056463a4a3194623102513c0b702aa293c52987d8944704840168d110ff64d34a7d8e0f0136015c15f80b91446289c67481550fb13446090802d0fde21247c3965505d23834960964a8c3316fc2da85ad0b763a2430c8f3e94c701740298d9b1b9636a430cc6650c86538ca7d405d819a070c0e2935914c6366c6e58db30cca119c6db8dbf19f236740e281c3040a10bc014804d1b42026c9ac8db3006e1904213933911024d149a18dd11b4a1514341805d028a36ac34583490c31298e0e281c326b2081402983b90b6a0ebc239846b1e2637a47908f0d005a04842178029009a38fc67c82d71c32026c02b82bf0f863cac217933911023c9c73087b51f0e05145338a63270133e61dc83af038a041c9a091ac98eb1fbc0404a31a67e09aa496c52d089521f615a8a368fe733cc73047dd8c5e1b522faccf31bb9117609681211be1115e08a81211bb1110604490a1025a37c2113c6a52799014e0558de3044e3b6c02984571d9211746d7802d08e606fc85087ef28764c749a688e72c8e1104765864127661fcc9ca8c6f1dce3a7433186651dd6195c3858207283e3b8a220c1c3038a4d642208e810052190c103868f0cd23a7222ec2271db6014c05580cd08ce1f7467c445780a6089c76d80ab038611740c7818d066e0d641ae8e9d1dd6115c43e8c75046e31bc02d88e11b5e4c742fa44578b7615d42da8569085e3bac33485450386071467c8029040a3a04321823708ae017ca468e1328c608ca22ec0530386071472e845d146210b44968029040e3a72518c575038616b42dd81c51d9628c471d853b0a1a067c4d489a5005128c60e181c10b5a16ec0b7944b02d924b672e82271db619a4055805308ba33e46f183b903860e9c0e2842d26b200a41548e81006a018410181c1133224b44ec8a31015205e40be938499f3119c23686459d9633dc769445d9cba014c1138edb1bc6117474e864510fb) (ReplayFast.packedGroup 6 0x16b4003800b040e110425880530772070c1d381c1038a10fc02e8df11ea212ec217952700520ad402182a9000653ec61f8c9f104202c49ea44bb9e5e0176003800b040e110405581c3038a12ec32d804304561ec4014824f085e4b4c284805d085e3c32284c5bf0b5a12c40e089e103c62a5a25dc053000e002c0ab843f040e11041dc83a705524cfc2df85ad096212866f68f0d090a34242318f36887f0a14250843f07991286021963a887f081c220820f087e118c243cdf705223a4221fc2070882083c0e181c5067a10bc014802b008210fc1488e911d2a1994988443f8382377c6fb8dfd1bb61934332937f299a23849a6821302be311a0abc0070016014c1dc83af04ba19dc12682d7120a055c14292b506790f366f882910005083e1078de884031d841b64157838a0ee41d7800b0cee001c12e824d05ae16d410380ab049e241407f85ad0882014c35883a7038216ec210860702ae080421f8779071214e43d69595079a50740f18c5318ba317c5c98c6308bf057467f43cd99de315c5e28d031a02341c1e6815919fd10fe32781c119d210fc3aa845f155207944eb445f838218e435e8d10887f070c1d783b5031e0db2100c5ad0b761ddca5885410b35055e1d383af0842001c02983b9038216d42dd87610ad215cc3be94eb0552344a005c00b0512002c986800b00a6001c10083a707720aa40ab8ff1067b16fc2da85ad0b7637b41488e8882af07044e480411fe2023c72080bb1bd9002e100800b000e014c055843f02ae592c379833d006a0a4422e94fb104220943fe888708be4ca4b20445f8cb20114227848101e23874022835a88bb389c15d8eb2867b39fc15d8e0e82af014c21f83af07720b441d382010552055c3168a2505224d0c74341578016014c21f8127075e0ee416880070b7e070c2d681c5088212c40ab833d005111060e181c5085a0114014443f875e0ee4168800b000e014c6f68de11bb2047415d833d06b71ec49a1433d8b7e16b402284b1067a2d6c2668b58867b023c65384cd19510cee5be8b25016e2d2a14ac1df13850a261dc83af146d083e1488e848403002c0e281c326b216fc2d684b1040a001c0218157005105d64da81df13dd055e21781c11bda3c3424289e103be268a005c00703860714797842f001602fe10280430051002e05f8df100a64c34710810f001502fe6f8800700a60ee40e183a7038207141548003052202fc4e24145838607144fc89fb005102fe0e08041011e391405dc1c9187d02a617482eb1eba0a14148841300063bec021825f2c75002e7558df1000e014c1dc81c3074e0ebc0e282d11c420aec4a489450052010c154800305222d12003ca4f00163cbc054800b000e3c3402ec4851bd9001e05480bb028a13340298a4f08ba01740058f37015616fc1dc81c30b6a0ebc2d685bb038a10b49ac86f31bda3a2479f8291017e12f4424884d1c3a1fec9a6943b020e083c042844105a6001c10380b9005205640278e40828b070c0e28a2326b23472054c0a90177002c6db40a98156014c02e8a4f00163cdc2df81c30b6a16b42dd81c508ba02a42328e471bda3c34a5793591c823a2414880bb017e1bcc79f40bf838a595417494631c3902ee0168849109a1fec9a6943b017a02fc107800702b20202054c00b1bda014c005802d017605d478680a901760e9c1dc820d0552342421683a7077208341548053149e11740e181c5028a00a40a0893e828b0e9c1dc820d0552014c0168a4f08ba002c0e0804f089231646858e4102b6057c044881f041d02ee00585bf0b6a16b42dd8e89015200b40298a4f08ba02ac02e800b1e6e16fc0e185ad038a4d642588ccf04ae3a9c02d80850fde1fb43fd810501e21fd412b86f30b7e0ee42da83af0b5a16ec0e282d32c6902a60a287ed020a1fbc0298291005a293c055805d00163cdc0ab931d05220a142df81c3038216b40e28e8726b212c478686f3084e4eac79f86110c921fd47a18ea70652095c7208c49015202ea0abc053149e117402e800b1e6e16fc0e185ad038a016c7538e8726b2095c2588f8c828b014c1488285149e117402e800b1e6e051402d80591d4e3a1c73282572c7615940268ef71c8206cc044414580a600b4527845d010902ee98e87d902ae10fa005ca4f00ba014c05583b903860e9c0e2842f090e081c014802b269237dc6e18f5108ba002c32c9359009e0aa47488e49052202ec0a282011ec206d422087ef0fe24d34425880105d23c0c15a8459066e0d641ad8e6f1efa151c22f4201838a070c21782070052013c72492c11cde066c5e34145890207140e1842f040e00a40278e4926b23a441d383b508de135c996844b1ec214b42c98f7906660c3467a40bb9bee07140e193591d220a4421782070052013c724845d1ea200ac05d846f1ec24b0473781451f0d02ee6fb81c503864d647488291085e081c014804f1c92117401580bb1cde4b047b081b5088205163f787fb039202fa05dc683028a3e1c19b87f104a2212ca59400b80a6017452793491ea2002c7ba8dc308ba36646fb81c5038610bc2438207005200ac3418f1908ca12140ba8e91009a392405d82950512080473780590336051404183370fde527c98e8253087e3c0c288850909760cf419d88fc840307140e1842f040e00a40158df71ea205d4748804d1c92))))) (q (q (q (ReplayFast.packedGroup 6 0x271402a89c91b8e11c4232846f128a3cec7b88f1d1eca39cc03794af28ba38ac7268117005e272c1308f8712123c1a4e5c655074e0ed43be832f045527264e280691e7527163e98dfb009208140e181c52ca102fe4e28dc700ce58f405f49c5819a070c0e284651e763c7403a93588fa71f4c71580a7015625260378f3a817f070c0e280be8fa71f4c6e384bd1f06536479d47d3814e1f4c00380751e751f4e05384bd1f061f4c26585bf0b5a12d4238846508de3cec7b88f1d1eca194c2278847001a16549a747d38136015c75b87d31ce600b43fc87ed03060aec76f494588e211bc79d8f71290e3d923e9c4bd1f064bbc79d41838406041411a82310c26060c3e9493f801a041a482ccc903c6313a47ec1df165522fe0d0887c909b01a470e482788d611cc789481f81ee329a403ce1d100312f479f47f19c223aec25e8eaa8fb316040bf8e6c8c1b002c0e08b190c1a16d42d686068c230ee41d782d7166603dc709964b00ea3872306c1e516811446a7d8a2b05d1142615e94b50fe9051600381451b3a12ee0378db689430cfc651444188a2128c1574145800e0514038805c828b03a46d783b9075e36ac16882bb0016070409b850880bb076c6d240538eb215a2005c0070016378c08f810d1b5e018c709400b8252049408c8d9b00c63762003c0ab028a1b340a280ab000e002c05d805d00a6070c0e28441040a196c021822d005210bc25081251bd912861d792d509c2070449d81e312a911060558007001602ec02e8053074e07041d784a1024a110414885110976010471a81c915fa07a42108b22897712ec0294511811e12ee3d89343067911060e181c1038a110404789c48883070422044a18016001c02984bb2c7e376428881190941144600584e1028912ee1dc83af1a1a0b5c67c8dec894302ac003800b00a658fc6ec84a1057e1bd46fe44a1838214220a2c0ab000e002c05d805d00a60ee41d381c1028a010c020808f05521bd4250963f097637f46ec82bf0232142658181df163912ee0e0812509760a44220c441160112ee09281c11d2a383c71a82bf03922c72250c00b01560e9c1dc8007028a010c15486f5017601740478053075e0b5c1698cf904b237b420d8125067a07045a481e3163511060ef8b1a887f3c3479b84671e650516055800b0df210fc0e281c3028a00a421780ab000e002c05d805d00a60e9c1d784410dea128412c8255083a0cf46748a2e89430ee40e083af05a658fcb2589cd145202dc52a4441887e07140e18145005202ac003800b0176017402983b9074e0a141548255088210bc79b4441885e0ee41d786f505a658fc7538e1d1e7e4dcc9dd9654887f07140e19633028b02ac003800b0176014c1dc83a7038216d41d78205040e0aa437a86f90f860b4cb1f964b1452292c53289cb14a2083c05b8df71bfa381c23387b51bda37cca698e04817719640228ace81530aec4fe405d80ba002c00380530b7e0ee41d381c10b6a16b42dd80a9008601041548145041e02ec6ef8e35024a072458c81331c1e03340ed84671cae3a246798e8e8177001c05483a70772010c15481450082014c05d82911bb502ee1d383b9000e02a402182a900a6070405d8de9012e0174005800700a60ee41d781331bb203342338ded1be6535c6798dfd05ae377415f8199175905160e08c3f03be2eaa05dc291017502a604a800680bb02a402e8df700a60ee41d3820500260aa47488291028902a600580ab0dea01746fb800700a602a422083b9075e0b5c21f44418016590c003443f80ba549c79b40a99eea0ee41d78eb305a60af40e181c1038a31044ff802900820724724405d900e002e055805d087e002c3798f508017001c0058207087e070c0e280a9008612ea054c43f1be2014c005805d08820e0c710810f0cfa093415a8007000653ec410884b01511106003800b040e110421f8df10b7e16b425880530772070c1d381c504b2095415483cd094212ee014842f1e5d12860018efb074e07041da8041011e39141958e37060e314c0588b46887f16fc2d680070016081c22084b100a60ee40e183a703820ed40e2843f024e128412e825904aa0aa425d842f00520104047832b06761424231820f1c7e2c6c5808159168d142678c8e91052222fa25dcf370b7e16d42d685bb1e1a4ca444487e329f63a22250c0070016081c22084a10a1212ec286c4631e1912ee284800b000e081c2208f0d038a070c0058207097600a4029805d070610fc09385bf0b5a001c22084b1090a04f44af44bb8a12014c250800b000e081c220843f07720e9c02182a909764ca444487e329f63a1a284c00b1d2e017225dc043041e3272250c0ab001616fc2d68007040e1104258805d0de6014c21f83b903860e9c0e28f19090a3cdc2178029008601041548e911c920a4471b443f80ba02ac21f86f31bed10fe005843f000e081c0e181c50942010cb1944a1840e11046f4846303860714b198207088237a40208ddb09424f24702866726fe144c2868e010ef637ca250c0411bb6377c1d383b51bce0cac1838cb0887f001c0058207088237a412e8df702af118c066405d80a6001c005805d04aa4cfc19e85bf00a6001c00585ad040e1104258815700ba0e9c1dc8255055210fc99f84a0887f37c47888f571ea2000c96186650c82538a02ec1570b7e) (ReplayFast.packedGroup 6 0x12f47904645885e060c4e6860d019a02aca3f86451ba21ffc43e886708ca12f470c4867834239a2402c0e5050a0ba2243c031006607040e28cf71a3a3a1425384868ff300749eb450f8136143a322c0ab0df20552306cecf030602ac30687f91dae11bc23486448ff31834433806f00e639742178183139a3a7402d81550cea02ac0e181c10de63b8c3fc8831287620140058de3005a3e1c71d816f0b2a50aa402d481100a3b2a306c86700de384c2178183139a3a7402d815501561bcc77195330ff2378c418860d287654d40428ed3021227ba433c1550156001ca408ecb019a20162328866830702ac0aa8183100a0332413c1e517352016006800700961be43f9cf0d08ca3cba394c7f5046a19bc7ca46198c322c140ad8b1e8c33057c0ae8afc88af00349a44183801a4d240aac07901560ee40e083af03060334a3f88d508ae11c423585f5104e186478688d3001a00ac02380490e5238fc7428f2119f20b5c3218e1900ae045415f8a310fe6020443e87ef0fda3a8c9a688050d064cb422c82131066151419b8155030e39823f9c19b0fe5234e21780ab038207144e689ef01ca3a8c0988285054e19a470c8e8511a600c443d88ca88af03340c180ab28fe235403c83b903820ebc0e28f190066119479b8f51085e129c22b89cd175627bc0728eb302620a9c168845d04d61bd46208f7503be21f222bc4691ec23cdc01983b9075e00340238c3f08ae39247ba8cf91c4e0b5c02b8c49010221f43f68eb3100a1a0c99684591066151419b94891cdd31260cd8cf31cdd311e1028049005130fe0848115261a389a5d5c109025a27bc7a846898cb2110a306c1c1038a183230cc4a7095a3c42306c02b006600c47658e81095a121e15380e48307001c0c1860d00da3a9c003860d00da1a240558183090e18645d5802d1bd92eae0038055001602143f6810526e23cfc15e8ece8c33001c02a800b1db637dc7598f75005a393a243c4870c323cda344c0ab000e060c02a800b0dea3cdc6f68f2f005a11c49fe460d8306183479b8e1d1bda02ac678861988e23cbc2358bc71e1918360c1800700aa002c0558a23090e02143f7934d1e6e3b3c19e88cb1d0d121e7678f371bda11c479786f50c31083e37a80aa8307001c03c807500de060c135860d00f2001c03a818304d60ebc03783b905a2015400680ab0dea33dc1078eb31cfe3a746f084871d45083e0038055041e3b8c7ba8e951bfa3c84243c46b233d083e51193d1000e015400587f9106250ec0428689058a325c46a820f08d6121a46acedb08d63b2a3fcc66d0fea08d41628e128307001c037807500e60154005807901562eac13781830dea2f1c3fc8ee31d963a747098edb1bc611aca9947f9987e1fe47168e271c22504470c47f98ff21fb4a1d810511ce311c46a95491ee9311e7598ebb299a3a8a61fc0ab178e34743448c3f08d63a8c7308d4f11aa38fc418943b1f0d30fe3448d1d1bee39bc759845d187d1a26713846b1c31060e03c800700ea2eac137806f00e60154006800b0d1203340c18e2708e238820c1c0790156311c23885f508e639a46f88eab2b7a3d34016809b057614bc0c18e450fda3e1a623cdf71cde3acc22e802d187f026c0c187ed1a9e3e1c7244a4b805a21f23fcc0890ff2292a344c00700de01d4039801b01563a747098edb1bc639747698669005a11c4a9a87f91dc61fbc3f6943b0d4a19ec98e810511ce4ca4a208ecb1dd623343448ee69757001c037800b00f230fc76d8c4702762eac3084c479bc6001c0378e1300ea3a7402a80790156311ca998bab1dc5311e2358bc71d9530fe00383af00de0ee403a82d1001601e45d5964b1c152f1e25184509757001c03780ab0dea183609d860c969f3aac15d8e20968f0e240c84a2580922892567c10d1b35298e4038dba94ab12f46e54a51808e04e2527c77b0f59292e0d08ddc946f4cfc6d54a298226047c6ec4a258cb60a9c11449ef894e4f8a4f0c12f000d27169f289c49397003401f8006938b4e7c57e494980c63b4c4008e12925b01a476740ab815624b44a48e2a925b02ac0ed8e7300e63cea484c77d065d241e3378906817f0aec0d3833f25524f1c11840ab817e02aa45fc65d125902fe7a48f71017e3d541dc81c3074e07040e288bf026a371c066846b1e3a4d6402584a5139522fe7a48f71017e3d5445f8f1d121200fc6e3894588d60332484cf491ee202fc7aa8f3b29ae3e0c332842f117e3c7432081c3038207143d880dd139a00a48d682851d6e08147158e9300be0b1401e8908917f012c25293e28fa704d401f8092817f3cec4a287d31bf6012c05f806906b502fe45f80bf0fa637ec26583b9074e0aac09f89c4939b070c0e2820700ea00a24a2c0bf099616b42df84af117e1f4c6fd8945027e0ee41d381c1038a00fc4e5c2ab01c9251626585ad0b7e12bc78e88bf1c5602fc74987d31bf627149f18285007e371c08b846500ae193401e93c32749242653193a4917f3b7c05f8e930fa637ec26583b903860e9c0e282ab12122714084812f1b8e00c479d806f139600a41038eb7019a25147f88e73117e3e0a4e5c0bf0fa637ec26583b9074e0aac4e2812f1b8e012c78e89c988ca03324e2c5bf038216b40e280e301ba012c2574909838216b40e280152746039205fc0cd017e3adc3e98dfb0092)) (q (ReplayFast.packedGroup 6 0x201613192b4900301448d347ff88121bbc11f93068fe71144a3f82a88fe3075cb0680e08fb307540eb809d26651ec60b481d88e530ff43db46d384765022344c7550ebe58ba336c5ed080e1f02322c5d909ba180206cc44b0bce0362308c16b0e7214f2306c23d04d2099c379806305a917d611f86e9260d126e350849a8b7f15dc97845bb880a4ef2287c7330f5514361d683a10d9a0aba25dc04f06ae56f225cc5e703ad12a63698422894f102437587be86cb1d5c1b2449b81a20f9410a839525ee09c41d9808d011e0cac0b193dc890f0854138433986720b1a1cdc049054e08b21a8c49b09521702113c657044d0d3e1a8839b069d11762748c1d0a99115e0a4870e887f016c9b843cda63a4d348d243b5809e530a1adc06729750cf6032935c846f070c0e28c46841f077c0f58b2a83070c341094155801a4d0a0a2c33f046d01760358106801702ac0aa800b030636741078dbb076a002c0aa8db700ba05540058dbf041e36ec6e1846d1b5e060c6ce811d028a02ac0e081c5085e0cf44e68dab057612e49b98db3105a12b44258804867b36fc6dd8dc308da36bc0a2800d009636cc25c8a36841f02ac37c833d02aa002c02e8dbf028a02ac6e1820f1b9619946db842f139a1a240238db3284e368219ec1550016060c6ce805d1b7e02ac6d5805f1b5605146d786890dea36cc6e5833d0df2370a19ec64108ce23d20c1c155001612ec0aa800b028a4f7c02e8155001636fc0a285b50b5a04c46dd86030bee060c6d984610199060e0e181c1038a10b4025802913d6077c4d8400b8016060c03189e08307002c02e80ab077207041d780cd030601a4033808d05a20cf421a843f0de624b4b258bad03be310219ec0ab00ba03340c180691e660ebc1dc80ab00ba002c066818300ce0b44046806500d20cf405d8ecb1c323a8c73082bb034a2eb219ecf2f015611b470e8f370de620020c1c9cb000e1ec4243947f26863ccc79784611e19002e0c1800700d23b3c02e8183000e002c1d780670772018c168835b067a01a42da85bb00ca15ac055845d079a53cc72c82bb1c190f3621f80bb0b7e11b4799435b80d216d42dd80650ad62d645ae87d916050cf60c18007075e019c1dc806305a2002c05586f3125a592c19e826316650cf6003806900c60ebc03383b905a2592c19e850e830702ac4e583cc80bb01740c1806913960d6a02ec18302aa01746e1953902aa02ac02e8dc30df236ec6ce83b58de6295202ec155076a0514055947f019a17d40988d9d021236bc0c1845729e236ac341883300b9115e20b8dd4876b03340aa8145015651fc6d7818303820ed46e185f5094e27bc071800d0056012414294d719f236a44658dcb1b3a208415f811927a90ed60a284570799060e0aa8db7030602ac30683b5000e51fc066850d1e5d0ed630689cb030602ac1dc83a7075e0ed4033806305a23b3c7538f2f1c3a4dcc15d811d105a1844425850d05d21964a2393b528fe0a1419e852f045208b412f832e8c23207c04680f716b118364e580ab090e001c306806503b63992306c0631099060e0c18f368b7f2d3c769450f80160ee41d38b451666098c1544487826a27ba144c03d0c9a4e920c1c69501561bcc0aa8183000e0a2424383cd007e36da144cecf05120ee41d782d3000e070c1d381c51b6e592c01f84210a1e09946748a45149200a2287c1c3038a27f44ff8028890f36dc00383b9075e04bc12e82d70499060e05586f30df205540068183079a121c033806d14c5121e24389491b5d121e1dc83af05a636dc031964b074e0ebc04684210efa33a465243cd8382071406e86cd01bd060e05586f3075e1be40aa83b9028a018c03382d1278a143a0aac0ab076a16ec0aa8183019a0f342df8487040e19dc37c87f3085a43f4ade962f0a5a1dc438944878156055437980ab030603341e684870b7f289c67b8e46890f02ac06683cd1e7e0ee41d782d30c1a055403c84870fe651fca57800700160154287813b00d61844418943b0b7e00b40178dda8c231fd475345bf9c823e1c732450f8206201c79744878156060c1e68f3f0c1a0554243850f1d4e21f40dc877d1ded143e08489ef00150f36066860d0306055403c80ab077216d41d785bb085e19d44e68645000e002c02a807300de0b44379964b0ffe04ec308942b0fe20f342b6850f1eae11bc7b4450f80f204ec1d783b905a2002c1da877306d22d5428784bd1cd20cfc77d450f9c1a0cfc70b43cdac961fc44a18947075e0ed42ac837316aa1ca441588312876143c336850904c2288c1e68081097a05f4706450f8b7e16d42d685bb1bfa4d4c73b802d0a1d19b63368ce929211ffe2178183139a1914003806f0c1a02ac0aa83af07720b44379964b00e603342da83b519ee1ffc7518e591d7611a475787710efa1f141b98ec11d8a3a841a187b51a4d1ffe0aa860d019a10bc0c189cd0c8a002c003807300de02ac1d783b905a21bcc67b84870cea1ffcb2580550b6a16ec43388d30ee615b4a1548d391a611a47908e5310f9234e73680bf1dfd219e0058079074e0ebc3be841d026e33a45ab47ff9c3238447168e0d08d221f40d38e250efa385a322c1830c1a02ac3228109025a04544f78e2100de4c32322c1552a7202ac0aa86f3030602aca3f81550ffe550c32247ff815600cc2438f111c32) (q (ReplayFast.packedGroup 6 0x2cd61bd8b349eeb3dd45994c9785c60b8464b4f798d660f4cb114f7585ba2cc27b8c5e311a53da60c281dc9c771c9471d4e618bc239827b2c5e31bf93d86157804d2b553d760ef8bce9eaf178439d87ac9eab4c0c3d14f5185de3b3a7a6c64f0cae1e027a4c3db294d3d0e121826e99e333cc6784f3f8bc6075a1b8c38f04760dc42dd4f3b80d6063a79bc65b04593cce1ed8ea699e705f467946ad803e0be43564f2f998232dc1bb8cc89b8f085c6e34dab9b564302795c00f001a03fa793c5ef0f853c863688f1d8e5e1eaa740c0ef1d013c662f085389e27195c39f4f1187920ddc3d092e727593c360c28e568f63178c1f280d70f61385e1fb8e169d1f05647474f07814e4c2a781c3dd2b213bfe16291dc9df70f0c1894ef787921e8a779d3091d953bbe3a0877e9dd702ec1354ee78ea61d74ae54ee39c56375215bc2b706953b7e2ca873e9db719fc9d84ed782ba589a703c27505be381a769c3f507fa3582767c27507961f6a60dc6cd18351166177837908b13a063708e809d970f3c3d24ec98c3a196c1284ec58c52514a760c81310a60c4a75dc00f003e05ca41bc5f10b810c16aff960d02e50a7641b87db060a0a72254c3e709513ade10c82ac8d2f1a7434b4eb38d4209ba73bc7591ced0d361bc834c9d5f0f647534eab87e6557a753c40327cd3a8e3658e370f553a8617d836a86230bbc18844fd89fa1c4a74ec3f71c2e1d240c093f09d2f3a5c093812d1f653a5e84b812120653a5639f87809d27007c06f4e918e3e17340ae95b2862b1c5418a4e8f82ba32526efcddf0d693a26102820704d13a1e3b087869d0b1784ab64e8188f213442624e7f8302395a73bc595289939ce1ec84209cdf1b243d446cf8bca1b3a72cc2691cb209ba736c6d705b51b3e36784238e5e1ea2151c5e508461eb435f86cf054539a633a86389ccb0e8c1b64e618e621ea272ec5bb07661b4a72cc0432c29395e1fb874927e2250a729c7150f013916154865b1c89393e13c92f905560124726c6550455392617d8e478e4a43fa722c043045538fe02894f69c771cd431c4e37855e0aac02495169c6b008400980de91b7236c3fc4c4187c62ed2376c6ed188138b6006816e80db0b5c169806d27bd38ae00b800d01c1370e6e18cc89c4f0f5c9ec44bd897a1ee2064c27f01924e3a712c5811afd38863e48d16844b059c11283309a0f1f246834e1d80e20b5270cc23f05a9385e3a487ba8e4f0bcc39b8727169d384e3ca946e9bc30b5c168867d049d37662ef935699633784b0e411182223764085811720e9291627d85c088af23241f081c10bce115c5228cb1163d153e3a489430af613a40c0854e82d71ce42f1816a9c23383c8a4832a9617101c5854e0f8656197c1974e0d8cd21a2a705c0730325381e1fd80ef0dc2134423c880e82d705ac6fe4e0590320e7a700c32d0cb633a2128c26904e2019c1284dfd8b2a4b626fdc3fb01de573a6f8c6a10e090ce640988170fb6210419c4ded8cae194437d4de78dce1efa35dc6e30d7534060638d010051378619295fe9bbf23b44714ddd80c6019c1684ddb8d961bf2677c4f90ea61c9c6774dd99f6e411c09190b882233edc7d3811120051a5e34b86389bab00fc0484dab9b5641fa18dc31b077d08861ef822102ce0caa6e8c067049d14ae033852a9b97142c91e4dc781ae0aa26d7c57b25e111660be834c849705dc1b942498496116412480710add088e179822325d61e4c6d74dc3977a0dec6604dbfa7a61c826ddc7332c3936ce074822f05a936be17992eb080a1e545a746bb8d7654f26d5c10b202936a6365850e9b4b1b341564da184760daa6cdc6a10e05366635086fc9adb082c41d4d5f84f2102437584a7193e1a049834d4f8b4a56fa68ec79504fa0efa111c3df04461cdc1964d1389aa130a686c6a1042a09a217ac1c305ea4ba2685d1f3232a0cfc9254d07abc6539c61f4d0184d2019c1384cff80e2093267cc16302ce00a261fc5d10d6630fa67ac3df07660c6c1544ca987660e941dc8ca899e706146194cf1980205fc6af4cef85ee1c4a674c32d065e01341144ccf85ee1c9c9bd4c1d8eb24dd241dc2f500511d9639b8780853f0b7c13a83d30ba21acc059829f107621d460e47638eca1d8a658c1630051327e1698c9f05ad32760ea8c9d03ad32a697d94cf077d329e0249508993f01b41274c9d808e0382624c3bf25f609f431c4c4784460ab2229c04b08a50c6618c83be98831bbc31c47638ec618e23ecc5e30fb130fe0598c1d89a2575a14fc6b3053d306e1f280db055d2eae37586fc96bb090c13448c987c223225a7c639168a091c1b54b458eaa1d7c31c429f81660a7a10ec21d04d12c7e1f081d4960b1b94374863894c70fd4ac040bf80b602fa52ac66928ad2926b0f8c1a873b0f2c1ce48bd88ce22f2522c00f27ed036632e80d88c23178c308420f83ce083a51bc63f18dd060e325818288bf0f3c22f4a3181f65892511c4cf1ad927be0178f8693c3016ca9649cd807a53fa4e5c05f28c913c621584f092930674a2f494387ee5592287c3e30a1d24b603487d291eb01cc67947a18b9a1e8241ac46928d900ee01d883491ab0f4caf348d387ca508a464c5e32aed219e2ed95b4909b10bc99c4457838223221cdc65b07350c7618e8456876b19741da481f80a253b2403c3dd25bd) (ReplayFast.packedGroup 6 0x43e34d844f0106049c087846f037e02f425184ad0de64a1c9128e97212e4aaca5f802d10fa47ca05ec69b2932113c2ef80830ee61dac05e954f0dee138424b811d244642540908afe823b1a6c339958d26921d4c2af856311b502f694380bd244a1c049bb94bf1fe2465468591f30702435c02c886505764efa087d02b297e3ffc9bb8fed00c21a6ca4c844f0bbe401408784a329021bcc3668fb31d2e410c422850905223fd2087cfff010640149bb8fed067e018434d9041021e3fc437b8fc12066185415d811d046220b442582e9050a0a4c6538ff4821f40147ff87012086110ca9c84e1057a3ecc7e082d5021e2cca222c0d30965049e09386730ee211148e99263251e118494386f70fa604d4911806300ce434c16a91ef057604645994445824e1dac3b8848324c64a3c95090950c9211842858037250e1be437b9223253a4a7ca5b8489088a23ba241c67323a5049e34d842d2932113c2418097024e1fdc24e412789c2177c34d86730d9a12d438082ad08f60814093449d8ed64a8434d8673089e025c2709499085a020c40285270612192c84a80350bbe1404aa0882311f61c84383809500361fe4b17847b0969120e34d844f0906127429344838d36113c241869b089e12b40418773013216443fb84db25391fde03480948b2351c49114527a8e2471226dc2930822326a24ec8050907035404b412786ca3934a8386f0817b0c0411592ac81071a6c3b98771249a049c041848308de492c92384430dee4ddca5f80bd20fe4834929916f23be00b480140838ee6020c241d01528e2491a1a8c0630121020e3b992470ee6049c3398083017a553c9258117235a430205ec0792a7236aa041c773024e1dc43b58483249a45bc0d484db27c2120402c869b06a2492c2218cf72a7241fc92890c1005a026c04187ef0ff602f414b920c86a31dc4339876b0ee61a6c0938483249a45bc0d484db27c2132c2c894991e123c2c1a8849d0fee0d5a1a8c1270d361dc43b58773090649348b781a909b6526433993e10b22149c2ef8f091e1618541a887f78ac650aa30ac69b0ce612d4ac6934908f61d4c3fc4591a49a45bc0d484db2932177c6fe942a89b7495402780510662445c8d9830d17d9120e3b99377248d10f601694c8824f1dcc0939015241a04a43b9923d0ee249343b59255024e405441a88890fee00cc8d1808500b2491c9bb916e86cf016c04241278ee648343b98771249a24b492585f70ed61dcc3b8924d1b96495491e8649234624b4925836720fe121421e88831146049c26d43678ee624b492591a30ed648f43b8924d007e120c92886a124aa18548d9803d276622243f1887f020a0d9c8ef86f324a61fd492380612726159c8a9436786ce45bc2fb81a50b2118561318a2489071dcc496924b23461dac92a923d0c921dc49268dcb090610f4441888511da23ec67586b50c2a1c8418089cd2366098c72649cd8ed61dcc3b8924d1b9648f48d189cd19d70a141498805236524b68d187730ed6495491e86490d421be437b925124a633ac496907e99d7122401b8ceb296d24b64969246a3471dcc91e8771249a19cc9a05153a34645bc8a9803d2a814d4e9479377293e466c19f91fa9b97372c92a534188d240548e99246a67f175c29c533987b63cfa996c5d72a0a14e295bd2b7258911164438444a55b000c956830924954ca6a228761293d164628585909c5b006471652b7a56e142c93a53158bae14e42d78604a6230f743d553098bba076296cc5d70b264b6273fc2ef1cfd4c0e3648e60a5f70f74af652f188121efa974c67528551afe35f953c99771e8438f8cbaa5cf0ff40ee52dfa43a11ac9074d0d872a3432790c3e71e413da61fa8f6889fb0fecac141838072060a17ec2fd09f94b561dc800b0d620e9c15751db8062000a6b6c3fd2b151a7e0bb94ca8d331a6434f433387c233e46b68332989b2e442bf8c4ca1b707940f58978a1771d842b450b583ca07ac5c84f8d865a55341954f759eea42d486d82bd21753dd67ba8f8d23b53e2e0f88f8aa5830e841b652b5802e00340724ad78afa160c56b4fab82220454087811d1f554aa620583bea49f04b40938f9ea44f01cc99751f98d0618e21e3c4ad078d46be633901ea34f16dc2d4853ca34b007c00880e08e5b052c0b7420f8be6083a17bc2f70e59319e944846b24b12b862e485c515c10b8e29484b285c30b8c62b82e118a10b8e17182df18cd467e228844b1d16197419851498ca219541964b4d969a2dc2850d0a1089932166428d7501622dea87ed0fd181615fc6bb50fd8b0a15dc606420fa7da083c0f28afca1c307ac58b50b983de07ac57f50a187c2059c02581d0a0eb179425747dd8c421f72823c5e7095d400e0d4887c84cf08141334fb7889e004c31c40cf819e00a2684c6250c661b5235bc61d0d6d1cb639690fe994b58b436a4c4987be3122631c1f118c5099e103826698c70794622482783e207ac41344538cb2112a1e3c65908a50f162448d08863f0f1c1e283c918c50c6618f831896b718a427f492583de07c44924b4d96b60b745a64c97992e32927cac5c90b8e35ca41dd2fb10760efa7c1c069027d32966528f8319353dd615f82bb23f1325e64b8f749f1b0b1491344b981a612e27c5c1eb13253e1e090887c9f070b7c59b4f7d8be64fa40f581f11611)))) (q (q (ReplayFast.packedGroup 6 0x209c9a291b10a4d1f4e7358ed51d5a1f4c77e47f79cc63a9477a8ecd0fa7516c19f81a328e51f06330886a8e0f01a4021870701211cee0828641266d1096492842516ee078c59547078762097c1d485ab026a106c0eb939b0b2e18564138527a38e0cf60f481df19010c2e1858881067a03341859377085e158c12f825504c61e543c982050f0a197c31c86630cf60eec1d882d3076e0dac1d493e70a4e119c7948ea51dea3b347918341057a1852293ceb11db23c047b68f6b1e2e0d0415e8641287e08ca19ec3bb0616120c33d80430cc2113c2b8825f26ee098c1d485270176110c157833c8a4f537419ed36304590c2e12a825f019a158c1858527090616cc2dc833d0eba15a219ec0430616149c29493a10a5e0cf2293c06507520ec41db86490aba0dac20d93351df23b447548f471c860d04293430b87620edc185836b03210cf602183bb07520edc330844f288e0cbc970822c86170c2c324833d0905192679a84671e1d0cf602183bb075216ac2dc861d1e6a119c236875f1e1e3cc419e85290176110c29e82af0e7208b2185c04307760ec49d08ef91da23aa4324867905a63d0415e8ed11df20ea41d883b70eda1d7c20e8f4b1e8a0cf42098e43065e0c2a324c10909063c3c2318f4b1e62104c09994f11c3d164622182ae8ac7098c2b18f3886170c2c68c456384c63b7412a8eb504be158c2c882bd05763ddc7f88e288b233ad47828e71067e0edc1d88369077619247f882d30b21192675a8f051ce20cfc1db83b106d20eec16885919dba3c141d483b10c91158e2c8826304aa3ad412f8f0526ee3dfc1a083b707620dac76e83bb0752158c1698649883618562088d208b23098c76e82551d6a0af47bb8563a6ee158a2c7c67f2359158e12f9523085e098c3ca8793040a19ecaef86388abf19ec3784527882206bc5fb450b8f2a1e4c10284830c723c6c32f803b1ef5128633c86f089071e543c98205085a198431c43838cd23aa2173c6410c7e3c92144c87b051102261ee87ac8057137427186f701c602240158faf29b2423a015c08909c6137407186f5070600ac7d8863d1f52513c2418fa48057138c26e80e301120e0c37b86f529b200ac25080e300c6537c848909520d6420420b850b05ce41f4a2d90612742010c134809685cf018c04b809104be003c832810105260ad41448a2b05cd142e334863d287d128601594d909c6137407180890706412c84a906b082e122608c94f08057536427184dd01c602241c186f50912142c84a90912096419431e802b082e0464250450b80ce010c12a809289430a4c26d8288805712840158043008a418c84490490526105c08c93a509b728ac17644a180ce02421c1c3831f4d1226167810287075364839408989c6137407186f70dea02241c1907920d241ec244846b08e641cc83890770cf6535ca158593001a1132244cde31bca17cc52a88e5268e41cc33d94d72856005c03985451d1a417c28590770352163a1c1c4e309ba038c37b86f50706122433d94d72856005c00685eb1d1a136c6fc8df70a16426423484a12109142e2ff855689b711ac23984db0bfe164c2268deb1bd2155a26dc5eb210637d46f984a1889a113c1ab849d8cba4b62244d08f093a11cc8464383811201e427184dd01c61bdc37a812912ae256c5a58b7d164a0e0c3598b850bb64c7c40387a907420e941f18b6f16c60b7459c8b5904d61b9437482d106521cec7f8905902be2dfa1c1d0a3213e42448368ff1209e105ca78408989c6137407186f70dea513c244909520e6424431e849d211a11cc34888e728760e0c83e81bf26b6022419b811523fe412a1c1c4a1022a412c8ff838f0705128659c8b4b04a60a4c832449da122425427184dd0bfe04a4066846b2102114445f906521261ea4149879916a11226a27908e890719a434588df020a272c7cf8ff11f510e061c993d885d30f6c0e84231808229420dbc3e30bb655ca093c4030f81043e03294b0817f0ba481540838d42020a05ec5632b19020e34d876b0ce61dc405e8015001a004c05f804f008a020c994824d049e06dc5a286f90dee0a04a9e86af234e211a041c771010602f405f804f008a049c3b5877300a20cc4025802b001a19cc11886f90dee0ab408791c507024114820900506120a4c64c4381a44647bc84a8f87253d08c60938331036e4cbc3b08baf17624ab49a9846f208a0c247fa41b7a0564a3c2379286824f049c81c81b71fad049e0df81b3228502fe05e800d0ce61dc405f9343023b4a1c9318461251d02fe05e80bf007e1be402182ad0ed61dcc02083310ee214fc0068083021e4714911811d060e0c248a5411d996a326414992b6821f19cc9a140bf8ce602f40068771023a4d0c17440bd8ee2049c05e810f0dee020c08e82e92a7208c4994937705aa02fc93b91e5242e45ec15f833f19461d84ac640bf88d200cc8fd9229017e466a174d26308d24a3a118d0dd08d2432208ec6f7010640aca9c9043200a3f0415f93771fda5634a2787611ffe0b54250410f821e406c81c84612065043e087846f08d249a2087d26d08ca4a9205ec7710d36020c093844f021e40e494794bf26ee47ec8cd81a7023a02f4265833f034e016c91487011fe2437415d80bf046200c441791d510d25184726411d894612b437992a5213a48a495c81231495) (ReplayFast.packedGroup 6 0xb4c12bc2bd1945087e3ba83b1076e513c1b9403b91023c1400283b1076e39c40d3803b1d6a0da419f8005176104b63c987910cfe158a01dd49f2cae5112002c005289e03340028257061636e479c847108e611ac7988f3500763c3a042c7950f2610bc8fc403b800a094c1d483b70a5214b4297832f064100be2e595c4800b0c2c10f80051b5a00bc4a28ea4805f0c2c0028dad0fa63a7c10f83bb07521984754802f1d5a2f1c221884a805f16cc21682050cc216ac3ca85bd077a3b6c7618471025a00ec758877b0f823afc71c8a37005e239ca1d89ef010a396c02a934a807704b423884830cf63af49b588e72876200a002c005061636e418587d3000a36c419188df020a087c1ba88e5268e4dcc6cf866906ce0e5c1ca843d007637046d883bb07621e3c3c88ff105a6373415e87f51a5e34a45ed8d311a3601843e482ef1cae3a440ff858a807710f4002830b0fa636c410f832311be04149b98d9f00de0e543348367066e238498e82610ef61dd46e78dd32882369c2ad935d1b4600ec6da848308a22004190867b29b910f6002830b0fa636c410f832311be04149b98d9f00de0e547f88dcd0fea01846d3843d2696370221ec3bb0752119c2368db51b7a1984221844110010d9e11982b5057a36e42858dcc8647087c348800506160c8c6da87d3043e19a4345863d0c7e37246e78bc70ef636f42368dc08647201410f4005800a041446f882b263a087c3e9843d06ce0c8c21a855f1e9e1c1c238936a86cf10fc191c3670f261e3c191865f0e7e14042b8864108d651d22b8cf170abf11cc479443f9c1a18f43488473178e3d9a21ec005020a237c418943b043e19a43e9877b087e1a2c02d863d0c7e04047748f8908e210f4a3f8e02887f1f4c3bd8005020a237c10f83678cd215c2002c05b043e1f4c002847108d60e541b341239daa4dcc3fa812286cf0d9c76683211da90d9e9b987f502460c8478785091e450c86028880082473d647988ff11c45014602883bb07521fb2080c63d0c7e3e245e38f5a800b087c3e98005087e00cc08040058fa6087c00281230642239ca1d8367087f016c3e9821f000a048c3fa843f056a3c8c787850b8f2a1e442af43678066220a190c2e723a1048e334805b1d9a00cc32081011dd21a3c32088e111ce4c74a1d9475007619242808e3d009a0c840b981470342397a080c6410f261e3c191865f0e7e1404995930f23a1001610f87d309060d9c0028ed10cf64dac772400589060014772867b1da1001621f82b513c2385408080051da90406473943b00b60404aa8811f1bc90406042802d2aa23792002c8e7287623844758661085a016c33482030f2a16f41de85b30b5608142858801050a04040428005005a00bc6f28e3d07363b8431e86a30d6a236476884811db60ed477687091dd1040608481231bca0274768806f0201142e1908e3d005e04ac042436780b6087c33487d304c21fd428587ef1eb204b4432832306423e4c728863f005e1a34976836690cb016c3fa8661085a1e542de83bd0b6616ac10288651f2e3b6c7a0486580b61fd49b98e2f09061d04a2086851cf201bc4328dff1f1e10f2432c05b073602747c2935914aa051c4738e51287600bc04247ef843e142c24186790cf64dcc70f8f471e6251040968e671f1e01ac02d843d010a37bc017809d24e6390a285c05b0fea142c473943b087a1fbc3e983bb07521bd4aa8884b855e0e5440047ef8cc2110c6ff450b8d22087a284c79507760ec43c8867b1fe20b44378421f8fa6098475a830b1b8a0e542848e71043e142c4258f1a8fdb554467b82ae8a17371402d84691e723d8c3ba877b1f023dfc7bd83490cde1c248e4882f118e1d3c3a685450f6a46dc7bb421f872a09841858dc500b63b743ca8793040a04a44258f1b006602143f787ed263a04143fa8f771e7210bc33d86390c7651d428094d70a16087c00c81731c95212e42588008a131f4c1c7839504c23ad41858dc51dba219478d80331e72142443e887f110704a41b3487f885e0c2c6e2805b0f2a1e4c10287ef0fda4c7408287f51eee19ec31c850b0c76087c7259475028e53f243ec4691ec6156c4198e0b0c3a0044116450986161f4c1308dc51e7210bc75a805b1dba1e543c98205050a086431c867b0a11219643288008a133ddc094850890cb3ad4425cf39108b0a14241866100b63b7433d8f77108a37e42218f53025a1422422c4830cf63ddc142805b1dba0484284482d8f2a1e4c2178e68900b190470647fb8f2a16f41de85b30b563ca4787842f1db51fdea1f93da8fa70c2c759473b9d5a3a945e38eb88e0f3cd478b8f6b0cf6120a324c46b2635158e2ac87688a4f11ac78743839e6a3c3c2348db88617095412f80cd0ac60c2c29394e907060edc1d8836900860eec3c985b30f2216e42b586490ed21984227867905a63be47688ea91cce3d0479a833f057a11b46918f3109ba15f46924383a9a61c1c1c1457185ce1a2a1c1c3830e75149e1858563019a097c12a82630a4e0e0c2b887070e773be47548e671e1e1ceca2d47078a52511c2978ef91d52399c7a289491c8515c61c186491e6a14a477c8ea91cce3d1c2a394291c8614dc3c24527861616cc2dc85270ada4e6a293c30b0ac6033412f825507520ec42d5870708361f4c23187f70cc215c43e081d500d2)) (q (ReplayFast.packedGroup 6 0xf9409880de8253149c216842f032e1954311862b0cc2192405f86f90dee014c51381290706007400a822b045253e428783df23d24a3415e8a1d143227fc3e6838114111986216842f032e1a8432a4289885e10b492c91e925164a3402d829305121fd2284c0530a111926029842f2435014e324842f085a065c32a80bf02521a8450e8a190f8e15f4510805314291926216842f032e195409486490d42284c2c18a188cab319c239846924b5191e2f785c0832f19840cb8649085e10b405f85270252188c00a84330cc6195437c86a10c8e143c11587790ed63fbc80485690b4a4c7c66a83e7204640041498e828cab10bc21686548c8f04a40cb86490cc6149c21784330df21a8428787a9262216942b486470ee640247978583142519263988664832f149c094842f0c921a3457a8053203e10bc21681970dee19520cbcae7085e009c00e941b151a065c0c28fde8d1b04a43248aef085e10b405f85270cc210bc216901708ce408437c86f7204640943cc87b5204e1dac81446498c921a34347842f085a02fc3e38a208d1f014c330857d0b1226b2346ca1d0c9310bc21680bf0cc215f42c486a10d1a1e1c34789ba8a4f149c324468f8d421f343e3868f04e2270431180151d5e3a9c1eb822c8d1f2acc3ac8aa08d1b0e5c4dd87cd132d199621684331e31198e56b8ae70af22b72029c5ef00a5195680b855f88ce4082094c55f0a4e10bc0948db70ca904a6271842f085a11a40dd920f025224d232ac42f085a157c29384e30706405c80086630caa259c2c089348cc710bc271801d023204947dc93df1f51157e216842f0c9202fc33084e3085e10b492c8c6709ba486c094841712be255421b809912c61de42af4661885e407a32ac80b0bd6258c97a84370bb2257a324c42f203e10bc216864908ca4962324c42f24f5191e2178433217516462ec93a28a4f149c217842d0b2118fe235901c8b23405c230901c8a4f11a4293458b87ae0e02029c42f0866014a2b8c4792b71158e1eb84208abf10b4219933e8a5b1e442f692f48a4f10bc216846f24ad142e217828509021424323850b29164a32285c031050a23c43f193a48a1310bc8de44af8df20ab2244c667284d120e1a082bd046511562088488888305740ac8c4a887f32d4621815b175d042e085808086ff0c041bf443d87b655aa1dad2df20010d9e1e383b503b10c8e6318904864300f499540898bb60222185c2b50a150b9ea1093b285b70dac9d342618cfa1bc2080c4e92a36589a01dcce7007501463da8b428077333466487c719950016066810104c2114401d80510caa0e0c3b88f470f2a1e4c3c78791040a36e478784651e621bdc7a08f4b0f6a001433b86390eee1be457d8f450f323cf2002c10104c2114401d8051000a0e0c3b88f471b723c3c2328f310dee3d047a587b51d523d041dd83b10f220b4c6568ed084c3014416d84830ce619dc0028e3f060214a4080803b04c2551ca578db91e8e3cd47548ef90376237216dc2db09ba0b6c27083b10752108409142db800a16f42d584b1144a12ba130c3a90b560edc2dc8739121214f2028c05100763ce212bc5271b71087e9f6820f11fa2c4a091cf7d27d22c4c0f48b7680a300ec08093b91b723cc423580511e1d0406190806300ca00ec0804051800a014440f41019c3e076c733403b8076095c0028260807700ec10f81011e36087c1028661010a3ad40028845103d040601d847108e6040421780050f2a16f41de85b30b56081416d881f0cc238fc24184510a520a140428edb0602198c33d84810a020b9c0918f6b1f2e14b47c987090e4223dc0829441110239e2091c4830cc61a2c02d84510902001440f828511c2237c47581052916048c2d9842f040a16ac3ca85bd077a198476d8bc700023d9ca2088811ce90b9e39d8ebd0d46377c8e542db800a3c5c16d8f2505ce3a94a4f8075288a0cdca6b85450ab23c8c794866526d10b9e334805b0d16237c08291c9066e22040968e6306923ca216dc42f0f2a1e4c102865f0ef6021431c87fb1dea3a9433187f6820300ec21780050f2a16f41de83a90b660ec42d583b7040a18ec31e80851db61cec0808f1705ce1fec3bd836b1dea3cb420e8ecd0682104c65c4101800a38fc29487390201095e01d821f000a37146da8e3f0a52095c31f87391b9d095e102803b1b6a19842d9842f0b561e542de83bd1db6374c002881f043e37141dd83a904ae36f45e3859084af14a428084830cc6001471f830108da37042968dcf0e121c8447c94e0807710bc3ca83bb0b7a1e4c1de85b3076216ac3c883b7040a109c01d864108d60c2c0428edb0c72198c33d825700aa01cc037806908aa369c1b982db1b3e36b46e98dcd06920b141018d231a4e08e436c87432979095e01d846b040a0c2c0428467064236b43c98795085e18e433d85b30b5616f41de8edb1ba6370400283b1076e22046d38373069237346d683bb07620b4c12b8db086430014a86430b8076119c235865f0cb61874320842707620edc8d6950f00aa01cc03a80691b4e36b46e08dc91b9e367c33485091b9a1a8c162830b1ba61dd41b4812c8617080c38483490c36523411c403b800a087c01d8dc504c301a4a86421f840a1954416403b88d200141dd83b11ec600ec3ba8f7f110239c410f949f1d6a0d242848f771dba) (q (ReplayFast.packedGroup 6 0x16461c0852d91ee1c0a218c3db076210821c0c6310c5623bc3fd852d0836238c47787fb0a5a17741c08607086223bc3fd852d0bba07041c092f50b222a4a218c1e911e623bc3fd852d08361b5c4e087c9191a247448684310cc224d2218c8f30a5a23bc3fd84e32b5a10c44c195e313450e061c088ef0ff617ac013801d031e065c2fe852d085e10b42cc80cd0c6a265c0bf917122fa118c1c187c1230118d647787fb0a5a17740cb85990702033431a8b1f02a217f4479878b0aea07a44d4866109d224d43f8843113450e0647787fb0bd60e0231ac8ef0ff623cc296841b11f605fc3cb86230c6a1cfc21789c1132e26a44c687c90e3e4a8247dc8ef0ff617ac013801d031e23cc296841b085e23ec4e089970f92462a47dc8f30f2e188c31a873f002a009c0b988ef0ff617ac00e818f085e10b48b8918721d607a42898a9c91e714b447787fb032e009c2cc88ed155e18f60f489ba8b2323bc3fd842f003a005421686f709c6024412b452d8cc618f447787fb09ba16442ec862b0c621ac4005852d0de255ac1d284010c0e17ac04c86d7003a0e5c1c68de101d228545028bf9144118f633188f311de1fec0cb84e30bfe17f431e92f511f30ec41d4842091e7198c318862b11e65694ad386f091e723cc33186310c461b540cb870511ef1df404c48f38cc618c431583dd2ad6529c37848f183d22702477c885086618c431586f1087a436a476cdbb060923ae2fd80cd0aea014a1c1c383152523a6828848521d1239655f87c71585238e21e86f091b726ec3e389c0917f03ac16f90a68e873d546464431886210b43a148a3ac3a14c4aff425784ae3ce23cec90d0f3922260bf90aa8e87179c3a1488583d607c44cb488383de07ac49a480587ca201243fc0ed21951f06218842d0dee1bcc823443383e210ca283c50711491c862048720886710cc0f5899688671f0420193271106014c04c8027002a10b421983930ef61dd40b6887e9107100c993899d03ee27723e0c5f3110622143e08052910b026454948838be61f040298a93072e28323e0c7c10b3521fe2a085a5024d21f638f913a90f71dcc3824865ac3a1c54af286cb07d257fc21e8151264a0264a5383eb07fe0dd4658877b00a628cc5268ac3150a29c41e582750f1a0bbc161484b88f252a2422c5950a711fee3fd8aa901320e5c50c481f81a204f2402c0d125f1200e21b92168ff707a44da47f78d9657923fac6c92bc91fc623c84370b961fbea8d85168fa717a41f495e52bda1f4a3f6c3e70d961eaa3f1c3e72b311f4e36587f08d231a4492147c1885e009c00e843308b617bc3ac818d0ae51d0e06984b08e771ac425b47398d963352390c6eb05ad0e461c880988e0f179c06981d88d6b0fa40ec432f87ae0cba351c5e72b5d1a46804846b24690cbe1798385065d1a3e26796108d1b1acc93a4665a6f217ea331c663132e077c4eb466383d2078c4bc466183da265a31ec01d002a4f8c00345f788f213446b6410d821a044c7d8450b9f7e047c8274461a61a28a45678d9c883707042ee852c85131cfc3c4419780a60332094c01d002a024e9f9809480a700740298093002a526a08ed21f23560a6c83940938252005400e805301260474048801d002a0254217842d026a4204099920f0212496c0cb82892369065e216842f2186483c084925b04aa53c48f04129823a024c0cb80530c4610bc00e801508ce024404a8109026604d490e90cf211e04a48f582bb04c646fc12f9243037a265c4c388e91c4e08b2131c29104c64b0a094c42f211e487412c8255248646fc0de8291132e260c1ec841b075a0aa208ec197085e0474285846708c249f208ec093032e014c08e846102520994217923f037a02644cb411d80a6007400a8095085e10b40298265246a495c0cb85f7037a18244da4093832e10bc08e86610cc6024c31e4527882a149a331c6650d1e1a32049c053003a52c400a94390126065c217842d0ef21dcc271853f0ade198a347c467085e1a3c3324661832e014c217866104ca199434684670d1f105c90e468d885e10b420b920e8cc310bc31ec63d0cc210449114665885e10b49318467252d198621792468c931774302463d885e105420b92048a4f105c9014509a43a119c907411d832e014c217842d023a1424233846124fa18f413285268c7b065c2848467085e118493e842d023a18f4293c415247d1426217842d023a065c029850b0a4e142431ec015003a014c0cb842f085a50e4a5887790ee615bc29f86090cc5149e285842f085a0994284c5090826483a285c42f085a496c23692568a1310bc216923489b718f4471868a87072a5c21b8a9c870326b40f48aa082eb436c0ba4197802a0074029842f0252065c8f482592482486c12a91bd04ba4a24216925908c649ec0488109026a4234172c41105130a4426d94fa832f10bc21692590252014c00e8015032e46f4144924104ca486c94484630cd249ec0488133026a4334846824d13950a261ba8197045e4bf4094426394560b92126c87b29f5065e217842d24b204a402982632512118c93d921b04be490400e8015012204cc22a90cc8253005400e809500a710bc21683830a4e065c513865500a6198437b86f90c9204a4284862b085e007400a802325160a24149824f049a27ec975840504f20b5c72782ad0a16) (ReplayFast.packedGroup 6 0xf601880751f3a00f4aa18f80807b001474d8f2d0c9a00f402a87930f1e199c23382e7284e4e547cd8e5511c20c940a3931d079a0c8402385011e260ac2018c0310cea19ec7c0805b08e611b46eb8f5f01761bf202dc07500621a0c33a805f000a3a6c7c086431d8e3e74637805b11c2237c6eb934d020a022a02fcf9d1f023b1c2ba8e7d0a8e0d243eb80810efd00c62ba80751f3a001474d85b30b72021c7c0864300be31bc46f8105006239f42b69441288a3b1a018c0751f3a021c7c080051d36190c02f8c6f11be0414470934d0116375c01888cb00b63b1c10380850cb2065a02dc0051d363e747c0864318de00c4473943b00b654fa045c07300aa001474d804522a23b1c0488ef126e653ec718812f1c11017e03a8f9d010e3e04333857500aa16cc2dc847308da375c7af806929ae02ec8d6932f1f323e44718856d2396454446f8ec7020a0b1402f8234810f1e543c986530ff24d0a03ac0cd00aa01d47c087751ede19fc30787950f2601a43fc8dd70ca611a479640758cfe01d4041d1d31bad01d602a87751ede4ddc73e81a9000a3a6c018847300b2021ca1d88e70c864744a278ec680ab001474d8f0b04ba375c03a80551f02190c0418f4b025a4ddc7b78e7d08e601640a28ec704e24ca2041c4b700aa3e743c08f811e16001474d825d1bae3b1c13693db05b620ac235934d1e5a4e5c040d54d1ca9015602a80810f061944041882d1e95020e0408f9d04ba375c78580551ede06fc03a80051d36081c763834111ba2a0c18384691caa55347964081802a3c2c0028e9b0f2a1e4c1d483b70ce61a6c3b580830c723e6c196830914dd01561e2801500ea015478580051d3609746eb80310f2a0edc2dc87771f36550440e810527b63b1c10386770d32093a03ac08100ea3d2ca22868307620edc100937710661e1a040c075040e3d2c042868300aa3c2c0028e9b04ba375c01883b1076e19443298f9b1e5a55044128887106a3dbc299883306d901d61d883b706d60da49bb8f4a80ab0ec41db805500ea022c1b4405580aa01d603a8f4a80ab005402a801b1e161e542de83bd0b6616ac76380811f3a3d2c039812d1db639f47b7869b0f12197419f8f81117a3cb2040c081011701cc7a540819e16001474d825d1bae00c47638055011620c4a1d8e7d034e02047a5806f1c620454778425d84ba01a47a5425d800a3c2c1d483b10b560edc2dc830b065618f431a87710eee0dac1b6832d06b60974a1c94b1175e00fc72a854103b210fa31ec0051d360c243bb8f9a8c6b0cac18580051e160ea42d583b70b721ddc7cd832d0c6a52c4a5c8e551e5a1504a514635802a1dc47ce8795076e16e412e869914d23b1a195c30b0656534c7a5432b896e3e740028e9b1e160ea41d883b71d8e09a41b58341296239541958307195d0c2e1858ec7096f513c7a5430b86163d2c00a8e7d00c23c2c19f83b1076e08bc1b487950f2612dc33f863501061a6c54186388c6b08bc7b780050f2a3e041348789117a280c4668f2c896f39f41178f6f000a3c2c2d985b91f3a15b42a3890f04d21a7a185c22f1e163bc41d483b1083a0edc185882f118e3d2c9bb8f9d06d619bc1a08787002a1e543c9890f0cea15143a787091f36194431c841114fd0c2e7a593771f3a19bc1a0848304660c2c7cc43c58ee23e7216dc3b1076e1d0416d42b19e5a3e440028e9b077616f41d485ab1c120ac425b829b078918c627985930a71188e1d983a50655144614885108837106c68881e318c1033e00a80c5019d14b600a80cb238511068738fc503323f6a118c015046200a4060816c887f110421f442d9766078c5c84237a1fa10b2003c015046e001a219c011285d10b66bc8d7f0af6303a20dc1e503e2315a1c1c1e503d62e4a029d5d92bfd008e4558892802b0054011805312aa07a449a40538046014c0f3899680a7008c0fd8660804f0f9c365938a803b246427e4015802a1fec0118884802b008c33180230836265c06680530b2e2a840bf8027003a063c2cc86310c46005421685dd2b5a23fc51780d3152e0e0c21986d522f21acc557441b819a014c2cc80230c62188c01380150cc61774ad688ff01a610cc36a863d083607a421689a31352260c21b868c8837033402985990046198c219863d08361f2447844618bda1ef2219c02711d910c62d585b30c0d0e061ff838084af42f477f923282eb1004983402384ae0f6401187fb0c46005404c8421072e0e4c1d6822b02ea220c217c0d105510e163e395e284af008c3fd825721b50e061c2953a84af219401187fb08660e04217931904ad10be1c086310c461b543e0438180461fec2178ae10a5a132c2308381122a22bc4754381870218c431186d50dfa026431a8430885f178c31884610c4657a436a81c111f24bd401187fb08660f6c1c0842f004e0074ac880990dfa06343b985f10efa15ba3e0c0230ff610cc1c088e501321bf431ac77d00a516461cb95da88c34c6401188830ff510c65198ab72bc62afa12bc25703fa236a12bc9730f8e25b20cbcf9105263bc2011c023032e17fc2c8412988e2405a011c1970a5a17f427184310046005426e80df003a04a431a89dd1276095c23092f48a5b0e0429681968c6b077c0f0893484af10bc21683b10752095c3be841e8c571dec0444431838210c497a81970bfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c20083ff08060fac1d095e90f5a58742f281bb14762bc45458a5b14ee27ac56c8ac90f1a0bbc13a83cb101a558a0ddc7152c3a07940f58974812710841eb801301320e5c1ed8092812302444e74093942e25ec0fb89c2812307dc4c440138c4a004c0128637040a037428580910e7e05cc0498591293225ec10581bb1401082e2858091012608142c88a0e837705740dd8a0b0b0e082c03f8465127a286c271887c841718b400d8fcd0b2e4cbc7e441bba24a1c7c50d40938026006c04941a5835e3f0a07fc0ff036206ec0de8fc481ff03fc80681af1f9903fe0dc81ad222102a605480ff034206b487740ff81523f340cc8fe281230094ab085af0b3218242eb86330c5a18940098637012205b429d84dd0ad902a60d881bb034a3f0a048d5c90026006c048850b040a164428585990c1218949b78443262a0824ab085b50b66082c1ed83bf0802202c31695c90026006c04880cd004203fc99780990ef219541da82071fee02a47dc450b8a1607a406e8aab14d6502c4a887270bba142c31686250026006c01286372b3e55bc2cc932f0e7e05cc3ec8a988e4f142ca0580dd0c5a1894009801b004a18dc0b687270ed61f04acf85990b2e1cfc99787f102b207d43e28a988fe3278c3ecc15d0f8b1c7c89a47c1955607d44f8476b92a207d449b472794d607d44e7450ba81624c44c980dd136e1c9cad6850b0bda26f43e495c912fe26dc4c486250026009431b873f02e62694351871f133e342435992c48a171774ab781c10026009431b95610c0a181c0b984ff0f820ea40ea410d821a142a376c5d72b6909963a4834c81bb18b431280130036009431b86ed0b32165c27f9499265e1dac06e80cd04ca2624009802502e6176c3c7830512ea057c72091190f8210dc303899f0b621b2483a42658dda16642cb876b01ba033400d862d265e189400994990c6e009427f81730bb61e3c1328079060a1f143c18e410f81099606686250026526431b802509fe05cc2ed878f060a09943e2c15b02ba273a132c01b0c5a4cbc00980251c823f2488c80950f8244ac231818f225e43ac13281a322191f0631980210bfa571a06ec6ed0b32009418280dd1332255c0f989d881bb1bb40128599060a0374009801b01221dac3168597265e05cc3e08989126225d40af8fc9023e41623e0c7c102ba3f2403f8937127a06e40fa910d072e25423e0c94b03e6273a3c1cfc92256119488c476b8dda16642cb8ad314e6269400d862d265e004c012817302fe063c18289e302b243aa376c6ed0b3e009418246ed8dda567c0ef81e112611bb6012801302da1dac37685db003625d44f1815d0f0655bc4f3818f02fe43ba3b5c5db0e6214f43b595048f07161c4ec476b8ed618940098731089e14fa3b5ce610e62128c29f40dd8026008406e84a91c691d8e2e585f68e9f11e4aa546ed804a26243a783050dd91d3e2ed8013004a1cc42cf816d0c1d1cf63508e888e5717bc73b472783c625d2376c1df139d0d36177834c8d7f1ae435f87c30b4a16c498f83a50d5d1afe1d083ad263e16a435741b386b64db2090c6eb0f8904460888fab249e3eec090904c834f02cc0588c64833b06747f0916b036643b20cec19d1f96069c887419d833a066c80540df802e003406f46a785e6573234fc78b0b9a21ba34cc48d0b42145a263c4d5098d1a5e14086be8d271d5c37792f08d1310dc2e5851e8d070a7476546778bda049a339c5ef0f7919b62ed85eb0c02398439892d9010618c2331c5dd2add19862ee95b48ca322ac40a409d85420a941df4015813a011c00a464d8c4e0e2417986290c3a0c1a31ec75b0cd918e6037934482171a9433d821080af015c016810a856717ac15946358bb2137c303460faac2166496544838cd6120a2dec13127f116e635380a108fd005600a929a8adb00547db4333802a0cca299c0151891144600a883a896f00547ab449b802a33e222bc0151c750f3600a8ee68547005415143c5802a1c9a1dec0150dd90ede00a845686d300546804365802a32a2111c01504450d6e00a8762867f00543ec432b802a0d92190c0150d11089e00a82268617005424d4309802a572a183c015169d0b9e00a8b0485b700545a242b1802a586a14dc0150e7909b600a962e84cf0054395425d802a4cca061c0150185093e00a8692846b00549e64211802a18e2014c015005108069a1862708fd06fe2f787590f79065e1c49360828b228cacf412d8a5e534208ac52f26bd03c69728c0716de07cc63c40bb89d2022e2e68cba810f12e430a4085808a113200ec01d1215020e251941480eb0054133869680bf0e0c7ae8c6080ab11b4066403180623d2a01ec25906b250c4a1c403180aa00c47b7803d0efa3e0201ec05500623dbc01e8e5500be4d3447080751f3a199c0028e9b0103190c345403d800a3a6c01e80311ede21ac297861d0cb23a2c7c884810102382401a829b042246b44108e310ffa03c47784081807a00c47b7852f1d1621ac30e80cd094a3d7c238808280bf001474d81830ef63e6a01ec0cd1e5a001474d803d1f0211ac2318dd71ebe01a4a6c8f9900b638248e986831d8e3bc415e81250a21016e09a8dd4807b00c47b7877d00a900c603a8f9d0b660ec41db85b90aea00c4796803d1cfa15b42a394451d8e0dcc1a48d5708ce11a47c093931bad) (ReplayFast.packedGroup 6 0x182427181ed12e1253627181ed12d524c62ed860481b31134225800d2a1d024604880d912622494acf81ed12c124c649289312b3e1e34214842b0b96229444785dd124a109c304956f0996122c24686b1014e5794414894d129f15e4066494d95d225946838a3892632494482d59f039307b40f1893881b32414048878d124a109c21584290b960364452888f114e145cacf8609099612340f681c91271036649285dd0b9602443c68427085610a406c88a5114e242c28b815103da567c58f896b129a1f243d04091812227dc0fa89be81232b8c56085dd012215e4ab78aea81232b8c2e58ac1124a109c215842901b22be43c584cd114a223c453848d0a2a145c053871f02a2024453e40d9884e10ac21483e92c3a1c5406c85151e2a546a492c925126224f60f489be926324f4498494b915e54da4a4c6e708c124f6aea893b83d207b44994937884e01fc23a4935937e57544bb49258b3215d448289251263078c496c1e912ed24962e5878d085610a4a8d85dd0b96109c21585150a2e1c540a8961d03aa0f943c6842b085207a445289b91302242c3e495e292134c2c8d288ec920b07a44d347278e4e113247ec5d50b9e2b7a47dc8af2c5523e60ed84c891e7551424648f1885610a42bd869f1166236a477ca950ba222ba475ca9512a6580c4ea48e7884e022438a851b02a2559c472d2fb13bd238e0f488a9084e10ac457878b15be2ab428b81df02a2559c4f948ddaae2230a46dc42b02fe1532466c7150111167626586088a37146c2ce851e8d3b086434e8270919709e41d182f905564be40248028917f4a5c2359262917b178c12e8540915f10a4215886e910f1014b0348858bb61dec3ba87ad074240fa441c06f121d05be0238e9302dd21f62ed84a30846112a251c4a308a520b69b6882c90e709fc052486d809a3932432c3e503ad20d617795e0905b19cc0c847d98fb220b45ce815f182d20b60ac815d19111f666358bed02b6351a186c30d0fb11fc638494c48fb336fc109401380261fc239ec0130fb1178600985e08d6b004c35a4015802600520d9c0130365042e009810a8c9b004c326452d802614b2118c0130461033e00980ce896f004c416433380260cca24dc013096d115e009849a879b004c22b43c580260f32151c01305450ef600983c4876f004c1de436980260eda1adc01306d1088e0098222867f004c1ad432b80260cfa190c01306550c260098320860f004c18442e780260c1a16dc01305cd0ac600982da8537004c158429580260a6a136c01304d9099e009826684bb004c12e40c38026030a108c013042100a6009802880c30184a35420988f2344a012c5e51cdd006e1fd92dc8027006c012883500261cf200dc01b140e07a44bd42058bb6574200dc01b127a079c4bd401b8036082410282b9052a25ea41ac8351f1607a44d8485187c212e201ac09b006920ee8e781d0906b3e2c552483387a6578c359886c904b17ac2cb8644903b1724a4e87a0901b0bbc3ed47fb8aaa17023fcc4dd0c0d1fc622b87d98bc609746fe47c58e061a9438243638d42010e137804304d10d7e1b1835f077d1f0630e844e8ed71bd400045e18bc21cc473086c30d721eb43bf83a30d2a43fc10845a38ba211e42d14727801a4d1238ec0a109323a3238cc4dd0c11064e008800d03251ad60e180c325a91ab63e587c7182110b621681df03d2311231fc6e7283511162708444878b0e241e2409d800a027231bc4630c7d18c61bc8e7e8567164c1594121881204822dcc5d70c610d961d68364893f127c2dc429d87960a7219cc3f306710da606b8368860f1014183463383861ab21e2c405078918b63278ec884470e24111462587f64b5a2c8c8c921410c66002831888b30fd422c436587760d922b6c40305b1142e13c8c1a89ff03546d2401d803a3bda217c62521c60aec90042b987ca10ba009c395002500d601a8c752749082e1778f0c840f0ddc1778efa83ef13fca72418d8dea0b5207ec71d0e32186a06ec5ed2c09024e1778e9081230f8498440218bd21ad200dd575004a27e401280930806287c0128093080227f40488013004a006c50b8a010f8e0082048c02501260ffc5014025872e1cf2010c01b0a16024a00dc0930806024457b80930806100452083ff151e006c012818d137a05f40108403137a00940f581df15e227d40a283048043299400d802101fa22fc4b74091812610040488a5f080226140f580dd14b506ee37080f717f1024601281bb14f6004caf48a77060a02420ddc78d0376024c1ff83eb004a004c103820b03ee26dc4d895e903ca23b44ba41f785de0de49f981f6841715b451d41f784ea07da103c2b9151507de1e5880910a20c4c0a88a1b142e57fc85a41bb8376082c0fb81eb136d07de1058093080607dc0f589bc83ef082c04981f7080207ac4c241f784161f1c2e4809307fe0fac00d802503ee1edc6468591031a081c15cc1eb131d081e1e7820705de0ae48ee834922cd0ae63c58207040a0af415c91a922b221cc0be891712fe0a4c3d146258dae095c15f82bd216d16462c8820a83ef082c0fb859183d626220fbc1ef123a24343c5809307fe1644516894f070a2a1c4c7931903ee274a2c8c91d01260fac1778ecf0adb07ac4bf450b85de1e2c1f58ecf123a13f2105c01327e6285a0ddc0130e2a)) (q (ReplayFast.packedGroup 6 0x238c4dc487d929e1bb2433c49510fa19da1c0c0cd111a219c3c686ed0b9e077c47e88a7038e109c21585791276251c28b8177030a1d041c0488d90ce1e34376888d1162276c2bc89309163022c45885d9229e054444688670dda109c21588fd114e253c28b48b1911a219c19786ed116223944738ab513be15e42ee894091cf2234197808b084e10a447e888f0916123435886b3014e4dbc4e383d929de39ca472c08b084e10a456689f326de029c24688fd111d22c643386ed129e022c04487150dda109c21589370a292236433888d0dda17342e5808b085222c44ef8acd087a239c52988a701ee1b8444c84c89163022c37685cd065e10a497d89f3259a4c6421e8a3f12d629841fe80ed05be1b84407c275101d223637685cd0b9615d42bc8609157a276cafe8ab490cf1e3404586ed0c8a219c4f483db111a172c2e68ac72bda2ba2446c645011617748a7815126de029c19786ed084e10ac21488c3118222ac44a8517091a15d438c8ac690cf1e34197808b0dda191421485cf115e226c26184c101d21b5c3708a5908024cf4ab5432f8dda0cbc2e685cf0b96022c43389f3157a2b349b780d309aa25aa433c32f0dda173c2e5808b11ca022c044871507ba132c19785c30c1215d437685cb0c8a109c8a781510a36229c45895ed158e236c4d0432f899619141978abb10ce2b044a48645157618242ba85dd11de276a433c645065e2aec26586090aea022c87b867711d62af2197c4cb01161bb4322832f275e219c57584cd15a24bec4468af890cf132c197894910cd250604586ed084e10ac4a049498f1a18242ba808b0dda109c21588ef126225068a781510a2e24de47e88a69263252c4bb48ef8f1a022c37688ef128e02441ff838d2b221d040bb8e6491df1e34213842b0852230c4a388ab0e92145c0ad899090cf022c32284d5099a2594563931913d2077c4d5432f899618242ba832f10cd0e0604586ed12ee26440af83811315219e2ec85db099618242ba808b10ce13345688acd0cee23ae3c58741128d223647889be90cf19142668ac6865f17743c686ed0c8a109c2158429118622ac28b8867065e27a40bf8976865f1bb4215842708521e3446188ab0a2a1c5428b81510116056c0af888d128e1d244c5832f1321223632289aa90cf1bb4322893b13d2056c4d5408b8116219c4ca488591d62ab243ec6d70e822522433c08b0c8a2a7c47789d50dda173c0ad8427152215e42158517114e10a44338aad0f162292433c08b0c8a2a7c47789d50dda173c0ad8427152215e42158517114e23f455888ad111a1404b008867099624dc4a9863d036e221426f8a8114da05c443e8379221523f621584290f1a2292477c6ed0c8a022c54f8a910af2109c21581c711de23f445988b71152223428b85cb0b9a2ab44758931126d23f6322808b153e1bb4548857911b523be2ee86ed011605440ae8b1f14d91bb604588fd1536166447e808b11de2ac43768a9a91fb23bc4a088fd2af227dc4df8ac10c8a2bac2c095e915f21e2c2ea894b82fe02424a4c42b0852130460a854a928f10ac4a548fd934e191455c894911de2b8c87b8adf0f1625044f288fd15aa18f454481810121250647783db1282251c5718677080619843ba841e928f0f6c21485990cc218244df8ac10996160446d88b70fce130c07b956b14cd24e62fe85dd229e4dbc0e08791127212524a0c5dd229e4dbc0e088ef0c8a2bac56a87910bda12549d7866112731c7429148ef9282022c49c8a9b13aa022c2cf8aad0b322a443c684292b3e254c30480ed1a261374477889a9273250449c89472c4227924a3c94712a205fc1fe83db0c1256442ba859911b62a2445d87e50e92218c48f87bb04ca1b8453a858b14ad2546b1089a69273132c4a38941085224e407681e714c625dcafb89909273138c4a389410f1a24e44ac893312c213742cf858102fe25744b585d10121251e3228ad50b3226ac0f3959f12c925064a081df134d25062cc81e103be567c499493b8f1a0242322c5970c89008e2e5848d0046145a3fcc5eb0ff124c604584d515211f5e1a487d6925b11ec10848fb884e10a42e895b92bc519162f586490c8a17ac0458427085610a447d892d12621e3449d89d515222a5426c80b111e524ee49681e1125a202c04c89e513b604241c9839712ee27440b8809700fe161c0ae8fcc926324b404589310ada07844fb493183c22752496c5eb0c8a24b4498959f0c12257449c89712b4e4e244a080b7005524c60458930925b022c4968931ab3e254a496c78d0bd6191447d8427085610a4acf895d12b21334498896b115e230444d88950982122c24686e10d621acc05389472626250247dc5c30c0919162f58644812310ac47d408b9276024404581f512591ebe3d7854c926b1c8c16d40919276022c0f189768117024421581c703d226843519603097205444dc83e11316567c2ba8599134e022c3e48934929b177427180d30d46358c31a48d78096235a492d42b268a1874006844e920b113c2dc4091924a241404889250cc125264a485870b022b524a4c9a70af226aa29ed42b2b1a2522048c09112a907262eb86010b5e1cc4730932d282a14f2048c94d0122138c2cf81c8929b25444aa84cb09c625342e8878d085610a4437889b03d224cc07684c292ab24943044951924a) (q (ReplayFast.packedGroup 6 0x20543ed885f056d10a672987a4884f0f9c254844b08a619743d540238cba112a004c00903ca008a1e3c3cd0f021a6c724821086831d6c58585af03fe0654a0d86e70dc60a54211821083ff0bec74c41fd8bc21b0c35c81218eba1d4c108408b8dc61afa029c7670241008e004802303be26ca004c02300a600240458adb0682008c02989b300a6008c0ff8aed01162b6c0fe8a7903d255d455341fd8b9a1e2c01184270856057438f851d114e23f40fe41ff80a6008c4f687f50046014c0458adb001207fc1a0cae50af626ca0ffc08b0dda014c0118acb15b627b40ff88fd15e622d414d41ffabca1ac4b0e8715084e10ac214888f114e124c28e80a702a20082048c3e501a20762045c0530046022c57689b303fe1174053878b0046014c4f68427085610a406980d1159621f404841ff8046014c4f685e303fe4c5c55341ff8046014c0f489b283fb185c579408b8046014c2cf89ec80a722340f781fd00a600240458adf0b062af2045c08b03fa002429a8341078e1e34b0185c503fe14544d0453592c2161449943c7953616144ca4341a7e625f42c28a10811707f400483410012014c0fe8535078e022c0df867b0535022e0f8857f01150f1eaf2842726160f1c2fc92628a6b2be456f85770e9622aa0fec0530b3e07f2029c00900a614d22bfc5cf0b0a15fc571856d15a9173e4df89a70ada15dc4d545358a6a07ac4df856d135615f4066453583d6173a264c04b27dd0d0657185831581022e54f85771535014e0f587c700a62684045834113021acc47d4341801207bc4998f71134e160c4cd408b80a6133c4d0405383de24cc98c85ce801322c400484c900a607ac04581ef1265022e045834113020f94ad0434181161a8c4d087c70d1d022e2e781510b921e34215842926322294045890b13420e144d38f711301014e00484c91162014c1a0878d2bfe05440f586452bd2269a28ad30b014e109c21584292bca1ac44334341899207f60f589b880a713240298aad03fe26e2029c009099222c402987f50f96109c214851503fa171c2fd88d111220d0228ac4cf03fb07fc4d04053899222c40fe8a95099e014c2cf8a9a83fb12044ca84c903fa2212264c0091162008c4d980230a2a2bb40f48aa70a6a28f43c68023084e10ac21481e712d24c64565887d0d6622944478493014e4c5c17485e302a2132229ac02303d22a9c3c692cd03ce25a47b880d12be6132228ac0230a2a07a45534515abfe05443c6802303ce25a498c95e90993008c213842b08522b6c37687ee8123229451e888f0121022e21584290b9a546c213842b0b9a145a004c8b10116008c00485150c2622ac2648ae50ada2a9a264c4c91e922a7a264c5c90f1610ac21485ef0ada58140df8a470dae03dc29a84c891572ba42b68aac8c27184c3a5c02303e22bb2309c0230f1607b40f88ae512d2184c43e86178bde008c2149605037e297436b80f7115e226c264461385b20e8425c4515811622c40048af90a2a2b4430b861312e1185e0118af30b921e2c213842b085224f455888c1118622544558617262e0ba42f181510a2e2b8a30bc02315e617242138429014e034424986b31485145628a88b08c2726fc01181fd15e5145649e8ab100462bcc98c81ef12e1002628a95e500121b2456840098a2a00243fa8ac680130fa4742961d2bca17a400495ed1ac9014e2e384270852014c1a0cf070919014e213842b112622ac02940098e46195c30b84270012184c3ac81bf0216089c930925923c21d2c5278903246a52341a091c88a2b12040118427085610a4af2859f2c3a0a6c35886ed0e2a233428a88ad112a122c2678ae5116a2bca466cad515c622d637381be9163008c4f6888d83d625da43ec0230b9217445654867914a223c24946ed8046171456d85cb159517162e285c715891916213842b085217143f7408b8046022c4d989770c8a17142e489a70b3e26e2322c42b085219143a0854b11661bb41f4842b0c8a1d042a588b31152109cb0e87150a2a3a144d346ed93721e2c43746458c8a26e443386ed137d219e3c683e9084e10ac214961d1d0a1c5446e89a68ddb008c4d986ed0806173a376d5e50d620fa42f480231366109c21487bf0dae1bb4260889b03de22440eb89330916034c4d046ed804626cc26795ed1341191632289910f1610ac37681850a991bb621584291169191601189b32bee173e0f889948a370db41d19590811707ac04540918d66124a045c08b004627b456d809115e607a47a48aa688bb079c4b4438184ba46ea048c78d0bc6008c0f4817f01222a9c98b81e712d2034c56585d10b3e2bb2197c1510d45022e46d88f1116622a4011842703d627b457695ff02a2587438a851a8047022c32283810b9e008c57589e910fa19dc20188cc804722342e78381065e022c376842910ce27dc2ee936f229e0f6c053815100462b4425c897101da22c422e4023884e10ac214802290cf22341978867011523363ba858c911b173c1c086ed0aea21f42bc8ac10cc2276a43ec5cf07021914575866113d1173e2e7864501160e0457590f715d2125436b832f0dda10ac214869f113613022e7c38110fa22342e788b182fe26fa2e7c6ed0b9e022c213842b0a9a0244459878b11522be44668514911b1bb42e7808b0a0210ac87b86770e82152c4a388b30f16) (ReplayFast.packedGroup 6 0x56dc45280a7051a10d428184e71816178c8dd853902a20c52326c5c708f2288cadb88a5014e140c60591bb0bf705a445587ee81cf0924073864d2b1e209a073c1f103d6171c12495a5104e304c608804d01a20f944028f7111a61e340e886b1181616944ac83c5126215d42fd88d101ce1e722fac6590cba4c4227cc4f91d31141e3748e1884572c840598c5481cf234444888cf0b8e11e428380e684470fa42f4829b0dd21a5412382d50e0604c40eb404d880a07041f2827901a2201411182b9121203f40e88307009a17d4115496582d222ae0b2881d81f203ec01447ff81f203ec3ff4007800a001a3f7c40505aa564c122825c8c9b034432645bd84921004993896089e3186c17884f081cb04f409f803f01c909263f7856d0491006e07b801a849307ac12487ef27e62eda1eec4d30199092612487ef03d64fcc5d642498fde25941ee959107ce4fcc04c89610bd25794b06930b1156207452786f50b7a17e4124825692cf07945cb481d81324fcc1f383dd2b2217a4af2960d261622ac52786f50b7a09247ba45838b0620724b2c7ef27e607ac49980990a6a4c8a4b1c1e5174d25869f990b492bf2254511494b83ca2ea22b4d327075a55d49f98568915755d4af483dd0bd20a6c47680992c1a57fc34a875d0032293c9fd870329ae15ba39cc6a10d81146e1ff87610a351b064a587048ad30f6c06882b91ec20ba220ece0717250f9e1ee87ed0d9636a445587ed0e461ce42d285a71e4236a41ee93e7083a3a8c1f3877b04fa15a4360867b0421146e1c6851a92bb0fec3c68f5092971adc49b493b8d8e311a465c3ab1c011b0639c8ddb0b4e169449d88e68b47307c21b8c30834f069c59780b716a50fde076894a87cf0f9c36043278f16168a18dc327063509961fb82648c9b0f9c46541ff8eaa07fa1adc4050c990a9e153835a84cb0604132460f8bae183a336c5990cd923b62cf88ec8fdf07c44ac87ee92b7578c5e2495983d62562133c3e304ce1eb24acc4cf1811255e12a82ac92ab056c69f41fd8b2a07f473047ef83e21fbc7be81eb1f2a2f64608895518261ab44a8495581ee0fe42f787590f16302423c81bf0dae5674395889b1142302c448886f1036139c0ee81770ae6301ca6b8ff1086e01a424680a7026d254e3c5871f06f20bbc0ae82c28fdf1fbc413930b014e579435881eb18122f646098a2308f223ee07b94048fdf1e3c2f781bf104e17a498595ff2c1a510c47d87ee8ccb199427e495198122f6439bc5351825059e1f0816703a108b6677873704210126116804d0092008246ec03f11b9001e13c8006929703dc5af47f38dc22cca305c4510fe60aaa217c6e30421095e21782568aff097c30582a8800f09142bf8007077d15fe17d82470afd191e3c8864692931694a2c4947855e1bfc13e84a0928309ec052493d843209aa360c7530d811eae32a8fb88d831d743b786c08cbf1e1c32f87888d831b043d5493baa8615a249cc5c90b8e309a49bc7030f8a1bc2144d301051124ce5e087c7177d197e32f81209263169c4738b810ad12426157865b0551231627988c48a8709140c5854281cf11e42e380e7260a122a481c8b501160842039c4f30ad201cca2640538bde014a395c59509e617bc3ac872b0ce64bbc2b448fd8a520ab247dc1c31489186630c8b29161e05645b348f187ca0752477c18b031200a2475c21525a1239e2d3951091cb04842b943258efe0c943c3431b800a0c6a471d27d0c6e495a45fc8bf2055233613c88cc91bb010401048db89f21c4a46cc00f02e6008206bc0d7042e0ab2466c3e51b8d232e36592f8918b0f942d384fb10ca075406b81729187135c9c648c1a1c21f1c458c1eb162922be04c8397217114d61fc80f70a69024e1bc809291570eb49f98e36914f1bb42f486bf25f61ce4433489d8dd21c0a41bc49f106d0cfe19f84a6911b006400681728293007c0a493508d7f16140f681e71819123e26c848e86870d0c46f44238dd61afcb0285a5094e1d5c3a8887d052a108a442cf21064121f619092f090cf167c48447ff85f200a23f7c3e91b763a140b946d18712544a360c6d10d8208423f0c7ff0dd610243508bab0f7e1d4418347df880a57c2340c6810ed11f5626e87668f4b0c1c37e479b886e123230bc1610c2d1d9e3668df08ddb1d9c3768c348ecf16140f680ea8e971a843c040fd8f264d9a004c00901f9186e00487e08c2f00244624613801223622e2c0090c350d0e00487d482c300243ef40eb81d61bb46068585087a0582075c6ed181a184c2c28be101d605860f08ba281d71e2c1ed936f2ace1714053815107f203ac61b86e10686308c9668bcd07a609d416f862502c237ec42188192b224b9c1a38bfe86871b8407583f90ba23a0430b84d108f20a7c44d88a10fce2f344298891103624843a5849125ce1eecaba8bff0f361e641a192f317e110a638286b1061210a23a5c3d92b211c760ac815b1a951c462e6871f1d95036e36680db1a9d1bb60f385848c8b549474592e28c2f3a0444e84fc8c27161430981e71865184e0f785848b9f0adc85345c5aace4dbc2ee81c10f2217b424a8677275e198438e89390e2217022c2c58516ea07a4588458d886e58622c2c099072e2cfa2bfc307119514d637084cf2b0d14561ff838b0b191176658809888571d5c23042b79026)))) (q (q (ReplayFast.packedGroup 6 0x76029801c81031bac2538757193d014e9f98bbc803b159c00e8c25040e30e42e88c0f0c2a0f940688f7103a230b40a88225082e10440408c01106a014a040c24b1876303c1128411082e007430a80d107ca07440a88f71185a081c61c83c9184a17444d7804d17c62ef410a8a491d162fcc21b871f0f4256cc48589110d420e3c178891910aa48e464683170dbe1b6c32183430101092e5de8c0f044a104420b801d0c2a03441f281d102a2234c2d28f71185a30941038c390ba22c2c600830b106a2fca112c01d044a0c6c1254225844a092e61d8c0f040e30e43e4801d0c2a3dc461680d107ca07446128a491d16200a112cbe3040e30e400e8615181e3dc461688d30b4a2c2c07b8225177a309423c8c01040e30e400e8615181e3dc461680d107ca0744469830b17e622345248e8b0e3e4cd4266843714c6149c90a8c330ede2212112cc0117c63c44029cbf306162ef200ecbcf040e30e46078c2507de00743e484171876014c1129613094e33c40c8958d22bd08965de8be3184a081c61c8bcf181e0fbc00e84170f9230ec02984150c2a1acc1e486a104962fcc4648395185a482c35b8251298e0894901424b84ea014c600878b05de3b3c40488131216235438f8c2d0e5630cc07b8f6880a71acc3c5839d2bba116c41f8be30a86243413a8bf3053a235200ecc0f07de18541038c39184a2f3c35983c90ba21e8c48589131022246442d8895003a104416e8be3177a014c600824b1876250c619830f14922fcc26688c9119656da125cc010dd630742538c3319e21d047b48db3069d014e2e887a31216246440884050476014c61d87430e521b5c3a08c1905a603a41d9824b25cd014e375805301f6306200ec207187230945e786b30ba2303c1e487a3122e1fac1f78615083220cc61d801d18020ddc5f98a490b2223244659216803b00746074833840e30e46128bcf0d66174460783c90f46245c3f583ef08320dd4485883d073a370c35092310d6e20ccb098cf10322459a419cbe304a209d41068832873b5774a0d8be30dae3342187c91110aa242c3c582ef10120a1c1ce830f0e2a1c7c0a88f651859007635985d107921e8c48589190e521d043a186d7003a0b745f18bbd06570e3c443401d8d6617441e487a31216246439487410e861b5c48b87eb07de10641ba801d17c6221c5de401d8d66174400e405388121bac2e8878b00a608ec60c8c3305a611e41d288a5065613a46164225886e2922103c207044a159e9f48b12844b568c30a4207981e2f3c30a930b2bfe5794b0e80a702a21ac41948dbb05361a5410388571072583c5f182251779081e34a8bf30e2a081c6008bbd071e159a467c0f72afd232e21b8c2c91872f5c3a48be0916f003c14148ab962a381c5f2438b8716026244ec40504760e3c1588ea0910b1dec47348618d361b1c382432790360c9a406c4cd24211fbe1d2827f19390d461358f2b06a11ad635a942a8fc7114c42387048fc30514b0e82052b3e57fc5e587150bd615d40a885cb08f2547c5e6479d87c22c7c0b1874b8a5a075a399c4e32b3e587414d8777113910ae373842a8e3b1774ab78c0d180e11e42668d6c8da34d0c8d68f828d6b18e4319464d8caa405a325cb9b1816057c5f546338cf6513c16a4485a406481c242906e8c4748f483f8485249517e62fc80b301622e4a2fccafd016e2c0224dc3cf1019101e2cb8608867f1d6423041b3abca1b0c3fb85e901160fa40e08791080e06cc19f849a878f570445b430d8d360842124c75b071a506c20186e70dd61b8cac883c707460922133c64b061906ce04582670c3a06ca2dec58d18da0574647458d82b2056c6a441b38dce06ca2b3c2431cb114665b680af19f50f8e287873307c636a41c98c4127e6232a1efc4e907be146222bc8c9019a16442cd843722e9076622b81d8893706cc373863309360a5407e94ad11b20a0a2a1c2f3080e1d6ca0d8389094e1b8c37383c70493166c1244511874a1c82281c1810e9236ba273c8611b5d0f7e4af88ac844f1a841c787030e0a1f1436182b10f021c8c1138e58877b0f8c399850f07120bcc36186b91c020ac43a5438785621e021c2c71f1dad0cfe045833f0d864c7a1adc08b0fc61fb42d28f21110a1c8c3de832d8dce084218dc6eb0fc2506c6af42f58e3a31c40ae8c9281871e4420482f504f20f7c3908b8301f21ad40618a350a2109ee12995aa842b03441c3821525ee188c13d8457011a0904ae143158b5e1c4a146ce610bc21b0c35c82b084931e1c1b6836b0d421a5467f40e781ce16f40f581f118110896283823f286e09aa0c4c761080a07041f0838906b60bcc67786d10a86384c1088189077a383c1128029065a09fc18d421b8ace156c3bf41fd8dae1b943dd83cd1ddd05ae10d827081cf09240738f7d087a083a073c1e503e207ac2e3824901ce17e4b09816b2b1e209caff930b2c3a57940fe8151014e1c543588c0b1446224c2c6961e82d705ac21e86ad182505ae4a587c7174d039e124961303d60924073958f104e4c2c053958f03e207f4af28c0b0d62288cb0f889111a2230a073c0e703e207ac12485bd104e304c5e28c1107fa0e144858919191a1b5c4ac838512262254488885512160f4c359878d0b8e58443268bf708f256dc4528503181605ac5f582ef101215d42e384791446) (ReplayFast.packedGroup 6 0x579435c859f2c3a0fa40e082250f1e0edc20595ff063a05241df88b702e50edeb0e829b2bca1ae432b87f5005e167c19088b50dce20b4678859b2bfe22349a281e9046e45fa1d9c1e91a85089678183b3044a33221d9c6150fea07a4017437399b6337c66985870d110d160fa8c72844b0d1430a40cf819e08921a2c049071e1a845ae829a86870fecafc430f996e0bbc66042a385462ef2178c2f10372068c7f442f1a02606848b6429f853e1ca2151c1df189d0a7e48f885f08b10a761fe81850e924fc470b424b89e6191a112c4b3096a112423e8028840f1024367820705460e8c11283b70d2e0842112c72326f5081e31386ef10f90466a49837280930fa42f495ef009103be1da8413117d027e04f955881d7105c07540bf817e48c2075c415241502fe2089250803b007405f810b044a198c0758c23161a07840778b9e81d7089421e83db114e0a7407582f101da1744ac880cd09b211e42fb8a6317ad03ae14e843d01d6566c73983ff040d03ae14f829d087a4dbc0758e2b023222ac5e8411987b64dbc40380891146092c264860902321be402d80cd268a0ed214fc43d01d62c5495e824a853b03ac21e81031192229c7a483f717ce2c5c5fa83f9049630f43c5829f079e2f4c739809907fe0dd40c88c05030a0bbc2e78f68849710f408183db26de566c4038089114638ac26486090df2016c06693450f5503ae0758b0d049607845cf424b81d6308c077c43d07b63d245ee8c29037656445fd40eb81de03ac112c099072e0892075c40d01d617449b79567087a0f6c0538151053a0bc4066824b0bee2f7a125c4e90af210dc28b88ad112a092a178cb0303765644583429d9e9210f41fb8be718622c5c23c829f09d21a7c5e988131ce63da41ff8c0481df0c3c1a182f12b1e566c40385f90d620a741a285850b961e34077834f899a03321a2c1e1083a2e521a1c2f121ee0512187c43d114e0d0c1878b15185e1d8c5f243439e920c3c61e40ef81de2c3a178cb1503c22e9a14ecb0f03c22e82112caff03c22e420a2cb1703c22ea2085c01d1a7a02fc00e82252b3e02643bd8089071a1dd42cc9575019a06440858c23184e30845f78bfb0e3e06148d0410b89c6567c04c877d0e061c143bd8089071a1dd42cc957527e61ecc1ba814507b239ccad695a510c20eb41038ec502160a745d18c2b17fe56145f8429d8ba211e42668d6d11864a120a2c4e30e061b5c3d986c1080210f4ab58145074a03a409e92b51bc1051614e8bf9028a30d214ecc0317862ff45f483d11731089605f801d0132567c27182252aea16643bd8775071a033433b8191180a30a461b8c3d17ea30c40c284cd0e3e464a112c0990c56567a104c4c5280656da103cc3517ca06ec6014145979a2e8c61583d117e103be274874e817f007405f802f028a03bc6098c090d7e081cacd8c110ba21e3458489c510520ff460384d908f217dc0768a6317b208245fb8279113622843f3840500da21bc40d89210dae5622103cc09178a081c6088b09180e136423c8c3f01da500c261420790ce2712077c0ef028b198c4e240ef81ba2f6458480ef1812134423c86bf0c7a298c5fb402f803a34f405f801d181a30240178b9b0ba6138cacf8599180e302c21b814518261f8c23c84cd1ada495c35a8bd8828b3024606959f0b32302c603843709c610ac31e8bf7032206143f186d122e100be271802f0bba58a2017d5d5182630240178c110ba2138cacf871d180e16645ec84cd181619142d1402fabaa304c3c68205028a567caff961d0bd6302c2ba81510e2a00bc60640bf803a081c05f81ed161902fe4e2830f0bba55bc35f80cd099a11e411285d105e21664ada82d30f920d0c1f280bf1ada0a7205fc2790d6a182c9479263017e119c04b86a1252d0d0e3e483c903da17443c58479099a24bc58086b32bc61d0c48589130dba1b6444c88a5112a130c27684ef2b6e03d407984390876185a178c5d10f1611e406685dd2ade0bc4322843706860b4c3e492632c164d144478019001a092c05388fe86871774ab780dd0c7a14f414e8103032245c486180ef27390c3eacd886685e307b45874207803a081cae481e3173e575461495ad17921774271959f0b2e033432282f1082a1f24613873307d223b45278bdd003e006407b8107268a42fa178c01b17ba1ad4943922324c6104423192470efa4a5a103c01d040e56b4271959f0b321f8c06682f1086e0c3c20b880c861f56b4acf859905e2033421b84e306890bc60f18ba0840f0074271959f019a165c1a18207099a0bc418b834f061e1ad4943841724310d3e1f884cd08f20b742b342f1819a133423c959f0b2e037431e830f05e2078c07b8a6317450d0eacf85990b2e033427195d50c8a0d3c2078417082a0d0c3c687c908f213342938567076630bc5f285a3886e1ad492b43b38bba1664271873307d20ecc5ef45678dc203dc40745278fc22f421d9c437149e48da1a1c0cd0b46133492b92c70c720d0a1a7d5d52b3e16642cb84e3069e0ecc2669269086e2f7c35a928687670fc423c84cd073b1b84467434f8b460d162669268868745cc0ed90c4803709d416e801a862f078c5d4430f83c62e52178c1e317310b4e0f68b16853b07b4581424b8b9611e4266879a844b30440f68b1480371b8400d420783c62e4a029c34525cd)) (q (ReplayFast.packedGroup 6 0x10f42df83e903d610f42a285f31d0a088c11b819117ee061435a859b22fd022e0f5808a819f580c026408b809a022c067931907ae259a067c04d0be60bfc0f88bea8117022c02680bba7e64c6485a408b809a082c04588270d4605440f280bb07061a8c0b2816909720e9435d85e701a613840a0806304ba033c23e86c509620c8429b852f012a1a843bf420b809a209c25c83a90d460544b0184e10a8a17cc0f280bb0706082c031c0d309c210ec0318140870707c4605420b8bce034c0e0825d02ca11f406784b10be212ea0f2c1f1182103e67a48542809b079406181eb01f2013407395a71e920e0c5d38b9f0d9e58449f98c4c8187013407381eb018606ce9f98bba818701340f593f3013255d41c68baf06ea030a07cc04d03d6563caf5832701f213245f7853517e903e6026958f2bd6039c0f580f917c2140c29a8c3681f3013404c8375264a0ffcaf581eb27e6030e991820b176101360f581f11812177c2f98615009a03e42118c110952108c60880c30db62faa07cc1f10bbe07ac60485f30c2a0c9c5ec8beb0cf206cc60880f912162264267839f81ee11e426141b383e207ac5ec804d0be618542ef832717d619e45e2827507960fe460480e726160fa42f481b3014e4c7c0c88bf70d6206141778a231cf621d41cf46798fee1b6c608404d8dbe07ac0f88c091826177c2f986150dce304402684a9978a19e4b0f404d8bbe07ac0268f7109511b9e0f885df0be618540f583e904463a14254cbf70952302a36fc1eb03e2254236dc0d107ca3dc40e88c0b02a202ea367c4cf173d1a4623c8a6281df03bc348464f8afa193a28fc5cd0a3d146608485188bbf039c26d40cf8bbe033a151d0b505451b062e6883483934c0c0e4450381ce140a262c63d09891ab6310889c870b17341c2468387de1a0a27cc75309f11a6649c801c8d2f132468f432786020c9a347d2f9128d0ade1f982b684cf0f3c4a941c98b32072201cc03904cd1a261d295688beb4bec2fa844a845708ac63b4583912222a434c44d3819a134c2c1451f8e3e1e849db851e8d070ff41fc8d2c8cf315f4347452789c21bac25387510a4d193e269927a8aef1bac207864d0c9e21f20d3c1a7171502ee2bb80ba8cab16242be8c0c87af0f5c180839327b20c9a254c1850951193637587008c8f102437595dd1b320202315c6b70df9185e0358e1c8a3302c428c45f9986a1f3460645f7986e1f2c60640f992b63022062c3ef07ea2fda052c27f01f211f406280a48bcb377404a45cfa7063cea2dfc6ad18261f3461e455fa35e193432a855e89df1ddc198416b811e05aa22bd14919d10c9e27784c92aea07ac2f98f7d104e0bfc46485bf03e230246058c1109d2115c3568c13098a2fdc0c283270871115e0f58f7d0be60bfc0f88c090e6e209c46481f1181615142f982371efa0bfc60484c503222fdc0c284568b7f36ec41345a38c4218743b4456781da4af22a1c1eb03ca2e8a29ecc350f8e30da277d57509dd149e38087030d2a09b2277c4ef0a2f07c426d450383d6308a277c0e70be60bfc7be405389fa247449089231082206402942e389c20b8a116ccef0eb222d40df86e3045a084434d877e89db0504a85813c89cf04f4acb814089b707ac60644d18dc608b2264c4c903d62f52264d57503d607c45ec43bd9b520ef2262c45b0a850bfe4288614813b0bfc04e404384d2010c79b44b38e2a0e243c042e381aa1b3417184fe89531d244a188b90b7d11de3aa8e4888b313843b34449980230ec3a48c3288771384069813c876709b41d942cd87f203dc27e86e11242248c4208819059a0edc21cc3f9170d109e270838f0d4237c41848780883b1d6ca0d87810dc61b9c1e6440f8dd61c0a064c5e31bfa2594064873c85170ff43c587b90e86247414587da87cf0f3c3c5890d0d050f4623b84350e750ede11795ba876712cc9b2844712590dce7108d1486cf40440d6911486b7013c227402f801e24fa013c02f0952009a1a2c147279d0c7628188b91c2d0bb67128d68821719e41084027805e36a4013958f005e009cad1840d021657a4781817106b60f9c0c88cf105da3a3c17a8d1f1a7606ec6a842ed850a1e5c08490e521f61f44495884f05d9009e085802f0f2e1b2c01387f70fda05c4213831d1a8635c46bc8d691d1e161c21b911d225244843bb876d0fa2447c89389290cce136a18ec02f0fee042c1a2802f004e109c08587f702e21fb41be8e8f03ea324464a8c8b0b0e10dc88e877b2215042e01784a9021501d610880751e85014e1fe878d04ea1b8407b87db00a60b32017c02f07c600bc6dd86148117179436487a90e4657b41d086cf01160c846f38210850f18cc9a1422581f2564a017c02f044a4fcc6504225805e08949f982a2844b00bcaf4822525f600742f4914f2c3a02649f981510e2a0dd465b83cb05de0c4c42c889f06e50896017822527e633020c0c2650e920604273402f805e18520a4c6b90d860a5409084f8805f1fd4017814903d234120a4c7f5005e0ecc11281492bfe167c446933502a2108cb0e871507d21fd42f495e506ce00bc02483cb063a35546b88d871af235a41bc82ef07ea05f43c6843705864534143915c863b052414d86950dd21c0cb0e859f07d21fd42f495e506ce00bc112837d261604d409885070c660e643488cd28293) (q (ReplayFast.packedGroup 6 0x1f3628b8c590b9611e42668d6d03ce317c69e8b1a8b1731745c9840718be145c06e8c650b16314c0c093c118a9101e2038b930a2e138c3e5c1e71635101e20385168f8f55bc2c241a58882439c0d247ab874e55aa3d4c4dd0e090c161ed92db234a0c12269d3f309a51e861bc82ef0e3e3bca399c7330dce024c34b479b808200fc17447958e6e16fc5b5873c86cf0d9c0dc81af1fa11e4e966821e8ed703dc39b4769abc617da3b3c3e10e0d195632986590e0912e625c84370ca9115e3508456889303543669616809b01342244763809a3a3a176c04d05d90c3e026830e804f0134013401d809a007219ec04d06791d5e0268cf28eab01346784753809a3b4a3a7c04d1b851cf60268bce8e7701346764737809a2f8a399c04d1a6d1ca60268d8c8e3b01345bb4701809a1f3a377c04d1b211b9e0268d248dc7013469d46df809a356a36dc04d1aa91b3e0268d608d7701346164699809a357233cc04d1af119960268d348cab01346c9464f809a3652312c04d1afd180e0268c0e8c03013455145f9809a36122fbc04d1ae117ce0268bf28bd301346a645df809a350a2eac04d1aa117260268c328b8f013460045bf809a30ea2c4c04d174915f60268c388af3013467e4549809a343a2a1c04d1a0914f60268bbc8a7701346704537809a32da29ac04d195514760268ca08a3301346714517809a3182281c04d190113e60268c7289b7013466f44d7809a336a269c04d1681133e0268b128993013469944bb809a34aa25cc04d1b1512a60268d86894f01346c74493809a365a23ec04d1a7111ee0268d1688bb0e542434423801a006441d886487bb1b1c75b4139809a361427183dd0b32304409c81df19050f9e45d881b08710f7e93d92c723190f76026959f1b0904e61ee804d1b0a034c09c85dd07be56f46a7860687bf01346c285dd01a64f2c25843dd809a36142ee8d731af6574c6c483dd2c52360209ccd6b07be04e45bc800d1e564d1426a887e827301341ef8d81001a00440078d850bba14b41c092e31af6010409c8c1101d205fc9d78d8925ce0f8e40a87e507650f7e0268d850bba17ac301804d0b2e36121eec04d0b9613a423c84810f1a21bc459801d02fe0ecc6b543d78bb618021e8c7930f2a08420a4c10902910f061d094ee876713a42bc854c870f03bc0664373809a313a0e5c5d5016e578c35984791226245444a87e9092655ec0e5406f80de4d3a166c6c9004a252446b8d4e855701341b94223894a54920f8c04d1991031e2af80cc800f07041f28829018e001a0f7c3cf0f160bbc7028f6883d72d5c5b78b7116e615e421b80f7218d03f60268cc0819f173438f88a907ce1a7c1e8851c818709d431240bba45e4aa2045cce5009b07c402640638ec23682026c063009a071c4b04063809a071c413404d809a2584413804d811610f40f58f7d0176013404580a510a2034c0618beb00c60e042698c0a8117022c11188ae81170f740f7808b1efa02ec02684b907824b3406180cd01fa033c2c48bc500a62fda0f7c1eb17b103f604580bb1efa013496680c3019e162432a8bc50ec209d45d9838f0599033e05d85c90cc9022e04581eb1825030e0f780cf0766033c04580bb01fa4bec0f580c315f903f641380cf819e03f411188b081fb0f7c067c0cf064d001e13c840501fa4c1c1238007060e0aaa09dc08d0275083e6ec859508f6525433d9432811707c404580bb070e013410785f307ad022e1c380bb041e022c26d43df83d630421c3c20f1ef9033e05d80ce844702ec98c804c841f3d242b680bb041e022c2a140f9871e0e1a05dc1ef044602ec07c8327864e1f4a07cc0f9017623021e5c3e525f10c9e00f88ec845716942d78e3f10da14ea07cc0f9080602ec0f781eb04460f6c9f38afe8447258407c41498a3208aa07cc0bb1ef9039e0c28bf6818b47d48f1846b1ff102ee0a480c50176039a062c0f90292031411195e907c61e3c2f98543038257942f4930b064e57fa111c0f9018a07ac29e40f9829215b406280f8829317cc30a81490796039c3fa82228797052406281eb0bed052606283cb0292145a1e5c5f30796039c1ebc2d90742021a1e5c0c503d617e20a4c8b505b20eac1d084f902923c7448143b383d6258a1a9c3a325810c36136830c818b0d4c0628960861b1c0438286e306190e0e325895502b305640ae8c7c86a703144134335902610e211bd39b268a01bc09b40c5818a57942f4878f038215142f982371e92117498b914f2bd20c9e182814b106d08de0f880c50fea07acaff81512616029caf286b12c3a1c542a285f31812171c2cf8c0b046e0f7a181c78b0e3e5472111c1eb0b7d031606281eb0b7e4fcc49941e588f223ca062c1e509c2034c06284b907460e841d2820b0d760f349bd83b2818b15142f9859b1e920794062832709c212e435183a1111a082c997864f2c3d082e3ab8de683cb07c47a481eb182203145ec86991e92302460384d70f16151407b847914c6130c5fb889b1142506c585875b0c7e21bc40d85a5285610e44698549178a4a14359876a818b07c40f284a70e821bac21e85450a4e577419a86b512b207ac60480c517ee301c1058479030a15f4531855122fe03a445d87750eda0b54464886322d2461c1178beb06060d4a105c5450be6166c11b8bf7030a45fa0f2c1f103d6) (ReplayFast.packedGroup 6 0x27e0178d9b017d0086205809f00423aec14180ba813f469404f40bf8f2e07e40af85990bb600bc05f8607059a112c2298ded28cd06060f48b36817f0604028879703f20f5c0c8812902be025c2cc959b036e176c193860702e20b3400e80e3088202fc3e841818f2e01440fc815f0b320f5c094959b036e43dc97d8327003a06440718171017e33746598cd719b2060465e41eb82e2038c00e819121621f64057905082bf1e5c30481f882531e5c0fc84e30c121e5c0fc84e30bb600bc09487ad0eee1c0a094c79703f2138c01787030f2e07e41d186950eee1dc4a3382950e2616bc10240bf887e02fc077c17f02fa32fa05fc8e921d9014607786c30d720ac405f85db0252014434a87770efa0a543d682fb07420dac1b680710509014602880bf09c600bc381412980a2567c05f4051864e07cc07786c30d7202fc0af86c90d960a3415883bd068200bc0f58051071a4f9409440519e0601420f9c0ef0d861ae40af82b1005e0e3c07c87870e460a54121868511020dba0f5c0ef0d861ae4158802f06563c0c216415f817e176c07786f90d2a0a540ff85af0c0d04a60b8861901c6325c8849105220e414c3da81a680a3114c00e81710d62025c094861902be06e47eb8fd300a23f520afc0e320aa3f14889910b08d602ba094c09701c600740b88129087e41547e2807f015d04a609481f3188504a61be8cc3188a326c662848f198d03beaf28565005e1bf434a869b0bb6519c98f87230eee0e9410880e58d5e16c4302402f8f2e00bc0fc40bf9e06009c1938424816702cc2c485f302be1aea059c763016613e2017c0bf0c1200bc379877728cd00be05f83d7236e03340778599005e0094a338453017e0f5c094863701de1664017802528ce114c05f81b72c3a05c400e83d70c6a039417a817f03d50396072912e83d7203c8be414d82520332077c0bf07ae46dc2cc802f004a519c22981b72c3a05c400e80892b36089c066819101de0bd488086a5082e04960ef8c7e81df13340bf917c81cb118c88c402f817e0f5c391872f236e1dec3b6846d0b32566c0db878f0f8a1c1410882350d621b243d38453008610ac00580cd0252025c077836f005e025400b801905061c3c1df8099081500be00788dd005e0392077c4330fd102fe3cb86f50dee143c73095e5106e1cbc23680bf03f21374271959b100e00ac22580af029a165c3bd91b7003a05c40f583b501de0d9c092829707cd07ae2958e59012d053637a95e50f2e07e426e84e32b3600ac05785db1cc220dc397844b100e11b428786f70d56142400e817110061864058858d05c102fe41b87230e5e11b437a95e51cc21bdc3c78f031072176c26e84e32b364c7c015844b07460e841d380af0d5605342848c97071e1e1c3b086bf020604945a681eb017e104420b9608829b165c0a646abaade46da057c0af0e191426284921a829b17f43b6877b06d60db411a86ab029920e601386f52bca087a41bc6f50c1f5794a338565804e087a236c72f1269091e34a875f0dd2091c342428d8b320a32041c7310b323984307931501061822039c07329ad00f601e8565019a513c236449d889e1274226483588da0332419c1e903e11fae1e483d30a8507e63f58835106600740fc87f50b1107e600e92fb03f2180a41ac4cf10671fac2be482d87820b42267c7eb004e133a414cccf0619209e36b8d9a8fd71fac41381e709a5209e0138099072e14623f5c7eb024515763c0855d0f111fae01381e902711c7631886da8c674fa438e446f8c66474a236c7eb08da11bc80f46a5a25244f423191468bcb06840d690ea862b100421083a501320e5c18a85e509c61a923fbc44f089a197430746a5813218243be940d0281179602285e4862b02641cb86a5080210841d18563264e4f04271959f1a7a1dd43be877b0b32064435a87030e0a1ba418a801d019a18d4266c80f099a1fda407d18108c645c231ac43f22550c5631a831504d91fde0be817f1ab11a962008563264e57240b8433b83423f4217ec5db004d0a1646d82fd031d06d620295b08233101408c40af850a1fdc19d80af190d06a60d481b5033e3e8a0d4d05103523e822dcc6a50d6e1bc21c1c5b9120905661c1815918d1203690381af220516e62dc804f25b1200e88c912f08ce44b23fbc0b106751b8e0d48473036a43c21f8d4770c090dee1bd837d0dc5024e2ef85f90cf2024c36d43ed87da12ec1fd84a887db0fc41f6847c8e671a8404b45e98d2a1a6c1e8415b8e6e1ccc33240b382b617a2058c0b10166049a249c78d0f16124a155c2ab0a850f5e2f5859707ad11b63f5846f08da4082237c47108de4a223f6c1e909751fae80e927b08e649f21a2c52f06891fa6440943902511d966088beb0e3e302a31bc433287104a63b288e30c6e04a23f0c8f51c651f4e7e38fcb08c63f3a3e7c1e90f9d1f46662837b19791f3e0ef8c7a8f9b07c43e5c1f506e51d96471925b08ca4082341c3ef07f212ea2d4c0f7215e10e22c5c68303b9145e2d493ca817f03ac05f42e7871e0b9a203c45311f90f9e2718b48824f049c5c943e38eca1b52093c12703d2315a093cb93024e145c2cc87ca824f31742038c5f024e162c6284127972605fc28b83e318ca17b4093874107ce36ba3e5d59f0f950f8e5c9851718b21f3462d85d92ade317c0bf83e30871))))) (q (q (q (ReplayFast.packedGroup 6 0x167c5914007815e17ac2c2830316462c240bf8b71004206dc2e881e516e6166405384790bda2dec2d285af068e0d3c1ef8d6d16ae0c140e685390e2a1cd43928f7905b62d2400381910d6a45fa0e6c5990bd617b42da85b30096110caa787f70e6a1dfc0e6878906aa168a181c1df161107962808b0916e602bc2f68b7b0bd6161401081b703be2c8c1818b6107c2173418e84e90f1a182496d87190996029c5b880bb03c90c0e05785eb0b0a2dcc2bd8021036e173418e84e902ba0c0c23c871916e10c765b9831d004206da18ec0af0bd61614584817f0aea13a42a688bb103610e45ab85ed16f6077c59192e70fca247c45988a907fa1a7c1c28479097e2d845b887bb063a0da43a08b69048a10140cb410b8e16042a1bdc3ad1c8a0f0211fc1e1047d0dde63e81ed1651033623a80cc80fb01f4066436d88d203321b3c46701990d4626c80cc80f701ec06643478b0203321a0c47301990cfe23880cc82930bcc0a4432b87ce150a0f7c3f503dd018e2028062864f0f94211430584f21fba043c08702450bf60ac864a85f7549420342f58c5e1ab20dbc13916f102fe0db80be83fb1ba40fe428b87a60a2a040c40901010b861e8853285371774971804111fd08b6329835a83571afc87b86ec8093012419f85970eb255bc11692ef11cd012602481ab03da02ba024c56d0092180c2ef80210bf20f3c22d96130e561b6c25d86790e3e0a6a0d5d61303550b6630181df0a0504a61bd8128859b024c3014119831603ec1228118835707e42b681ab059a18540f492cd00390b362b684bb0ada01242ef83cf0bde2c2c39586db0cf21c7c301829b85de0de40be815d1d8210e20d5c027009217bc2b6829b0bf212ec2a185df0f161fac13a8b0b0e561b6c33c860305de3aac38f815d06f206aa14dc56d05b20e8414d42c983d215f20dfc8330a7901262b68049037e0e5416482d907420a6c0f842c9809215b4091429b810e0a5e0f4801c852b1fb439b42938a5205320dfc2d907420eac0df8cef0eb20a4c3c088b509a10a4e3389149085d0a462c380cc851b0a3486a811320590a360958fbc85071afc66a86ec847f2ca40f18b72846b0e3c743422d8bd60fc2113c3db2ad6229c0ff80ed27e606ec59941ff866e064445381f702fe3da440a87e503fe089c265860903ce229c7a480cd076616645c6422782fe3d240f3843d020642a426e8691171501fe03f80cc8423172c2c141ff914e2fe40fb843d27e6079c3f941f7803a13740ff820503ee0cdc00e936f01a6177421e87f90206159c4538191030a42a20ffc1ff03ee4dbc00e80d30bba10f43fc8b030376229a0ffd36f003a034c7a48b1703fe081626a80cc83ff3d249b7801d01a62c5c0fb83370bba55bc4538191030a10f426e80ed020642a20fbc01d259a4dbc0698f49087a159cafb8c0517862f5c58382750dc20b7c1a18843112e131c06641f3829a3fc438141eb838207669f281e903be2c8a0e4c1af034643c20afc81d05a903fe07f801c8147127c23f80a3026d004600880190129041e0af80cc803f007c00c810681cb0334072890f0f0502fe01380be83530bf42ed80be834f16dc27d89410051069632c93b4833f0d241a382c8823b04740b69065052642420b6c291052e47020afd23f10e248d20a4c3891f1904a62e383770be503c632a949881c7177c312871d095103163e5853c817f36ec10f40bb886e0332057c4d3024502a63cb84ce81130f840ec4083872a456a028c4dd2c4101262cb822c805f138c6cd4025a85618a431380a880431e5c02881f90bb6020c01280890ef604a4010959b25f61dbc3bc93f32bd206dc2fa956f012e06440f580bf293e157a012c02101061e5c02881f92b3606dc2ed802f07321a84024802528ce1eb485980af0cda07242cc85e1282e13d427b8681017614fc8ec816d008209aa05dc8011dd502be3cb81f9004206dc09480af27ca1862057c79700a207e40db802102e200bc2ed80490f5a42cca3386c3004a007404183990d4204a4acd80af0b2e1dd422586bf01e2064405d80e3018a05240bf8fc2829301fc0d3814908d606848784149a246449c3da912881cb1f4c072911b08e2447a072c46b08ca44da062d05720ba11ac7d040af8f2e07e402494670d860094225879700a207e402494670d861ae40db808307321a843bf8121004205c4ac6880301990126028879703f206dc04183990d420084094959b005e1cc43bd81710092096437e8d9b0d92128ca2780e30abe1f64057905880931e5c0fc85db01061dec391872f005e012414a8211263e0e9407240498f2e01440fc802f01061dbc0db83990d42012434240bf803a05c405f80c502921b8c7e784671f8d052689f8fcd08d64472062c0e3003a186403f815f018a40dc7d68fe3069205220afc19f1fca3f742448fea817f038c00e81710fb202bc0d4905a81534d1400b801903ed01263cb805103f2176c041877b036e008439881712ade18240c8939b09ba02a400e4021810604a43cb805103f2566c0db87f52bca5874024829b0b3e0c1435c87230ef210ac1cc80210a0e08fc1a8402187d207043c78020810704a419380990105027e22081a30349020e3cb805103f2027c26e801d025206dc2ed956f01061afc0c88171017e02ee9cd80ba817f05fc0d240bb82e24f9430c817f21d5) (ReplayFast.packedGroup 6 0x4cc01a90d129b2487c8f68065026a02e4a97929126e6424412691c0817353648f6929129b211549224037876a3cfc30a403583b604d409981090cfa54541c5837d006a484c84391b905ca48ea01ad5150cfa0e2c03294d9026a04cc084864121a2487c84891c102da491401b809b29f600d420888211046120413187fd10d2007415a80b9035e473412881c72262023c19b837f28310df6915926f213e437c8eb92bf082e0df21c5c2592aad0df608480f704c5076ea6c813321a2076c8c1436d86da40c2182c66f06090db61b6926686ef51f4ac6423f847e0dda1b3d191034240ba0f9d25d1392408a017c37d03d20e2c0f995c9129a191401084e32baa17744698d031ade35dc09c80bb0d66172c1a792652b6e225448988d50e2a0e441b383e107120bcc700802f146216e21c5c37d03e6138cae4894d0c8a06440f48d6f1aee0e2c05d834f22e50e466bb81390e3e35020f9d5c9129a1914acf85dd229e02649f995750efa2234a5881f2871705f46a941f389c607cc09f437d82ea0072092c1e902490d6e1ad8357039f18740e7801726850de61be83791392055c807437da46e402c4a2924886f3401c19f923886e7463c4e4917686db272494043678bba1e7219dc77d09dd05d626f86a301a605d219cd58d236e4b1c97f431da0562724931422184424a0a18cd2a7139240ea18bc157128a40ba186d3c700ad0b4e948902306824a2a165c2c7206a40641b3903a858f0b1c935834124dd0b1e4a2836d255d0b0e811925d06da4a2a110d25f1392409a10ac1b92061073e30f844708fd06a60d481ad03323f9a0d4c33b21e502ceaa9849d265d02c63f180b309c6186405985bd08a6211c17d80b082cf34f40b392d30c29059e1c481668313034449d82e082cf179c2ee801d05864b4c0b382151065059e0b384cb0bba4b4c2f3801d0bc606a42e181e90bee0b042fc85430d66116c254818908f256dc47d84ba82cf0b0c2f381a905e608840b3845b03121ce20b3c3e102ce073c708416782ce13b2110c2f301a2085411084ec8587179c2ee801d015e07ec9698632858319e405d85f6857b0e3c20e42a98b160edc163429984f61852147c78d07e6247448f89230fb6217c40c834b05824b9a13dd3f306e509e62e8850308f20c72124c6eb1b3106ee36d854307ea0bbc1478299058504a609483790c0506ce317922f1a39044600e820b2bea06cc0dd820b003a1374304809927e61df404b87a90e061b148db814d06fa12b4795811115fd06ee9f9820b062a01445d693c103762ec2105d3f30a7905d62ec8d6680db100413c83d927ea05d403687ab1e564be4154831904f5081e3d980cf80a2033c04141f797ee302c07682bc832b03dc15e40cfabea0072041c05103ee1cf410380830246020c05781e10b123ccc29e40838e6e09d402485c9004e15f404184030ac617cc3b581ef0492171a041c603010617cc39b82dd004e15f413a83f90092172400e84e10ed607bc2e3875b0c7e506c0ca830d0dae11dc16586bb0c2a20fc27486a301a6054406740838e6e0b74013857d07a61e2c13a8049098a06442e387550ed610e419c80830a79081e00e8527003a081c2be84090092172405781230d26158c9e086eb27e617cc2e380ed193e09cc0f741f780a200740fb83a10806021a0fbc01d03ee112427f820b09c211644148e3e83ef1e4c00e4145a442487c3cc922280a305142df80510039051606a8c1305a616fc00e80d51826253418b40d5803a035497d8c3c81ab0354602838b178103562df814517ce03dc06a8bd304ea00744128c3703de2fd41c88bc081ab03540a2c5bf062a051206ac3bd003a16fc2ec81f709be0354a2884e683ef16fc0a2c1f702890ef6366801c876b0e84a47437982521b6c1bc85de87671efc10587510f4902c637e80b100550e160f3801c86fb20d40a6859929310d569aa83a1266106360c6827910590b6e16d87de814302841aa429384de09c4a22829286d312a43a486da86ab126423f43438bd63762182c061069251ea181c00d29310afe9cd8639027d0af64a784e9030a1ebc7b442bb86060af415f82bb22ad0af685282bd21590c0e8aa9165058a429a115c5992b7904ae13a84392bf60d0a08dc003123604ac08d8fb482171e243c3810b0e05079633d9226839b13f433241cb8c9e1f2433c4007815e001c0f2805116e5001e00380af03ca2dcc2cc859d004206dc1818b6116e207945b981cd015e166423c85eb0b0a17b45bd85b10b4a35b45ab81cb16462c240bf822b06aa204c42e889b25ce09940748b6925c60c14439840504ba13041228e6c84571ac435983cb1691072e05785ed16f62dc423c85eb0b0a07945b981cd1ada2d5c01081b706062d842cc85a50b5e072c4488355063a1ac45a4822b2afa1b9437483cd0a71072e05785eb0b0a17b45bd8b7108f207945b981cd1ada2d5c18185990b4a16bc44d84c109861b5c07481cb169209e411593310d7a505c1d083cd26aa182c28395552869072e05784790bd6161444d84c303b617b45bd84c1116600840db830316c20f3c0f28b730b3216942d781cb06d21ed42a84303815e07945b985990b5e18441818b2286d302bc2f58585068e2c22115cd99055a08ac37e4355921a22442d285af09163b2c21a87150a710c7605b86b3092107362e885d3036e)) (q (ReplayFast.packedGroup 6 0x20c1d294a7011e18542f185fb03a9023e27084090dd60894140847f074a529c1dc84e301061d3c04788c90bc607540b4816501720e640af8617289e092c3aa9168811f0e94a53861480eb1bac20484e30106001401384e10d6e1f743e185af0b4a023c1b286570cb201d42a0408f88121bac11284e301061c845c18c9f02620e04047407589c6009c27080050d6e1bac204808300ea0e943908c9f12ca023e9e0861480eb1384a0a84090dd61f0c2d285af000a138c0138f27076e1efc37c8083294e01d416a89650c2901d6358800b0d6e1bac204879100ea0d8464f4075a94e1adc0418281194a1dd4aee8dd105c9001603a8005011e04d4033809307ca52c40e8409389c6024caba80c480eb01d4aba8075018b0f640478135000a0dec210407589c601d4049c005064501d6047813525aa04cc03a800509c613841f283c31ee2234c020810f003a025404185a70b4a01a41938cf50ad203141bf859b0125031646985a50b4e33bc0b3857308161d740c4409399ea24ec04192d50ad61fb47ba86f50dee3b141e0832505c21d7ca2a408f89c20074271800509ae11e403a85350996023c04195a71ee21f32047c08b0dc2023c1ec842107fe16a40be80fc811f022c37083fb004e00ec0f8957f01d204dc06880c480eb001427184e12b4a20cc00e401f88f20e72002d3f309c601d400286f70dea138c047944f0126117406b801f0c29035e00286f70dea023c049845d289e138c01384e10242114410c8253018e165406b813723fe0b3c3b08ec51d29048600286f509c60ab406bc0d10c29024e09a8956811f001437a86f709c6009c686808f012604cc09a818d07ba0ab4762825f01ae09f415783e50c29035e09083de8127023c68680050dee1bd4137826b127a0e3c10b815b038203441f28f7111a6074419388c5078206cc2d293fb29ae2392047cd0d09c2007400286f70dea138c8db833d003f009c0688f7101ae0f74156859b077a097c144400589c613849f98005026604d400e808f04363dc400f80930b360dfc7ba87ec834f4fcc30a4093800a04d412c83dd0d42138c013830b1ee2007c2cd8288811f0b5412a8354803f00140478133011a04d40d386a1003e0f941858f7111a60f0c2d293fb0ae60f1437e407587a2020a002c6a127e6007c27084e308ba0014041804928360c6c1d986830dfa0eac1d686c70d7a0c847238307003a04a43aa868507d201d40f486da80eb08bc01381db05de0d2c42e885300ea0ae430a4075841a094c7298310800b1a8422e93f3003e138c01384e1000a024c37e86b10d8e1af410d814f00ea07e4032809d03b60bbc11b8f71039508de38f871112222154189815d003901d6350807484374fcc0adc4e309c2056a03ac38f01f201d491a872505820f2c3e483cc82b70cf400e40938d4211749f9801f09c2138c04980c70c2a053e17d80d10f620f74227409389c2138c00f93f3000a0074013815b01260e3c30a8f710582053c91a409381261654071415b803a1a8401381f5053203441f28f7111a6074417d859b0b4e16942e18387071e1dd43bd81f90dfa15cc95083c90d624fec3d188cd1216056c48c81cd0e3e099a002c6a127e6007c27184e106ea1a740a7826f04e2121c00280c70aea0dd4243826f004e007409481af048218541c383e5017217e42ef82c10a3e19e2002c005082a1bf425486b10d7a0a94150800b003a04a40dc81a305620d7c7f487b51fd5053e34e8451088612bc13840a389521b8425d401fa89e095c7598257289e0e5c3508d0d071e1bf4135893d042e0e6c00f8049046d007e37e86b10016001435e8bc709c6138400e944f004e007c98382d50d6a057c1d580a3235a163c31483d103f21cfc10d877f029e155c0a885c307d20f5c0f4867887af0f5c38f86df00ca02ec93c43e983d2177a00fc6b100160e6c09b91ad0c52007a1ebc1db0f41099e27e85d4813b17543e485de803f102c00f809c84af13842718133026a095c1ec857f0131095e1ee91d30c4e18a49cd94e908de51c4a2780271a1a0f7c12f838f03f219cc1f6801d07ae086c3bf85950c2a0ae413982670576095c1f3c17d00c9099e332869704ce1b9a1ebc02707ad0f7e134865f1dbe1e021ebc73f07a33dc430a43cd89721ca21e5c64f0176129a1e3c4db0176135a1e1c13503a10efe2a88479078d0ef62cd9499018d07360e6864e8377177c38f85cd0c06057409486db03761e82041c3bd032a01242cd8123015e1ecc041807f27e64f0404b875503223f8a1dec1f90f2e01240ca86ed06fe253c35d43b7a85646dc974862a8723104420a922286ff0a441a386ee832b0654262837e87170d3c908432d8d42103c38187c50c5a0cb2040c0810d5215da1bfc1f906fa3d2402487b3032a020caee81e90cf218942ef84bb02fe173438f8ed70ca210e20cac37d1e9206521bec61500920444124c1df053106560ca87b31066020a0cac61500921a842cd8195081e581412486b50b4a128c0638135026614440eb419580921ecc04181e90db619e4312819509750b961c381f084c71ecc0f480ce844f02bc3319591044e2db2128c663044d09361c28181003907ce59a8b3683b70f0c1e785f8838f07cc93f416d82da02ec59d81fb198905b666381fb167902e62f193eb0e95019636d87c90d9d00d637b81db29b2) (q (ReplayFast.packedGroup 6 0x165c00e858502fe07740ff881716da009c5aa406d8076137400e81df000a01b4041843d0c92040c2f5858503222222041c0050076137400e81df0012132c03bcb2f164e2c841fe847902fa4cea036c347052216142f5880b0c922ca202fc03b014e4dbc26e801d00120014265805f07b201b40ef8421165e2c9c58e83ff08f21b8405a8b2080db0f6400293d925f21bd4036407583be2c9a02fc03b09ba001404c805f072e2cea02fc099014e4dbc1cb8b31016e2c6201dc00509ca02bc0f381e105324b3439e93c10076017c16f940080bf001405781e709ca4bec2be81e105324b3439e83d3001203541fe80ed0926171c01d94010dc209d4095819f0185002600480dd00be0014091405f81ba00ee002843d043d009e3f3839e8013002426e80050996009c01d849521ee19dcad386d70e82017c2eb880b2b6a06ac00e857503be079c0bf8b27163a03dc1df405f89ba0014265838501a22c9c58e80f7165a049c59480bb0b9611e435982088077009c002800909ba00d60ec801c804f0014004810309ba132c2ee86611e9215d400e81e703d22dc45ab80f708f20fe401383e11192164458f81d716e6054405380bb0b9612341088e1b111e204cb0581dd0b0a05f422d8b68804f00247a4800509ba2dc423c801d0bba00845b081b70f161744abc8b730e3e057408087c68013001405781e105323d24091400589c20074271800501420cf2002c0a1011e1e2c02f84e3004e138400281090996031c2a185f70ba21acc03a80090cf20b04adb8895122623543888715013a0f8400e803502fa1b6c179838908ae024a01ac4e109c6028403a808f000a031c2a185f70d66002433c84cb0ba20b04adb88951226223c23c878b003a235425488a50a0a13ac38d87171126222c408860125ce03d407980350dba1b642e280cd00fa186a01ac4e109c6028402f8075011e001406385430bee1acc00486790996174416095b7112a244c388809d111e235425483fd0b221c5448c80270f761d0401a8781072a00ea01ac6f70df249c2004c0750142138c06384e10bee11e426580830c4a165400e80090976028c0f880b50d4208d436d400989c2028406384e3003a01d425483fd1192177c04780050a8617dc35986010fd61e2c02f82b500ee00d40328129111e2254177817d1022216c489880925ce0d341a588d504ee03d43a392c90011020e05080c709c601d425483fd1192177c04780050a8613842fb86b308f2174402f84cb1ada12ec03b803500ca0da4447818510b60d3400e40758142138c00280c70a86023c04180750092232425d86250bbe07c413a86a101ee07bc15e86da815b0bbc11b40a18142138c9e093f301f9028606280a1015a023c27184e1003a032c0be833707a61e2caba809927e60dd421c812b061e0ada065c3f304ea0f4c3c5817d0872204caba87db05de1752062c4e1003a138c0ef8299087a4fcc29a40a1815a138c27080050996152423d8479003a031439d843d0141031637080b5278215e205ac17d0b5102b6270801d09c63d24050c1df04f5023e27181f880bf138c0fc805f09c2001404781090189023e271805f000a1fac3c580a1011e140427084cb018e17dc30084bb08f2174435995e304ea242c4898811112a09e424888c9016a02b42ef801d07f210e440488a502fe05ec0bc84f0818f138414b40a189c6017c27080a1052e17da050c4e303f2132c002805f01420a6420d95e303c6244c44a827881430014270805f02120284062c29706550286271808f03f21accaf18913112a00d62f184e303f2174426584792b6e124421a80a72376075c4b283a1074a04dc16b86f50069017e05084e303f2174404784e1000a132c02f8f492672029c21e80c70d66212caf1405f8142138c0fc8005099609ec02f85d108f2536a050c4e309c200142a480a1018a4f0436f40c59e92129c013810f0e51028627184e101ad023e27184e1000a132c041808f019607e405080c5094e152406b810f87a6014c21e84c8818b031427184e1011e10f406bc27b01a3077c00e40c589c607e42e884cb000a138404180c5018d032e9e0808e818f11ec2a4873b003f0ff400f408f89c2023c00e40a1818e15e2047c0050212028427181f909c2132c0f485f70582174404740c78d321b7c2e680bb011d031635995e31216244c48c8895039a02ecadb40a183d20caa047d5e30d6615c203bc4e3004e138403a93c100ee023c084800509260a5c049c4cb065617dc2fc82c10cf2174435984790916223c44a960b1226189438888d50ec212cc2ef408f89c201dc9e08075000a138c01386f9108e1a8426b851900760f1c346851c80ef01dc9e0815a80ef178c03b813112ca074a03bc077080a06d416882d70b761b94049808f09e604dc06580c111de097412740938bc604d40e981690129023e27180750be2178c0e080b9026e0ea405094850a5901de2f181c100ea138427183a5077609fc140847f011e04d409880cb03aa02e42fd82450dee01dc19c85f10a460d5c063408f874a3cfa03bc11911de51f403b407580ea1a8427084090dd608940478281074a529c03a84e3000a009c375840901061f0c3df86fd0b5e169465286d50eea1db432d8659003a183445e833c811f01d49f984090dd62e0c11284e3010656a41c0861480eb01d432386eb09c6) (ReplayFast.packedGroup 6 0x2a4057802b071e0c2c26283e1006e1a840028703126e16e412184270e0e0ca4134402b8d420e3c05080af0a2a00dc35885df0c0602a40db803d0c4a117c33c841d0bc611dc00287c5009a1874121802b01f239642988090809b24dc18380b4807b028405780a9071e00dc350800500921d8401887030f021e1c2ca8ec51e2500de05080af000a37c2018c761071e018c11d837105f20d8c40e401f8da61ffc72e401380361b6c25486030026007c31280e30a9e19e44648614803f06fc05080af000a004c00d84a90c06032c36d8601007a1d4c350801f12162444408891901ae222c21c92e70f721edc14a82eb01d21b5c36e86d90e8a28c442482d5027e0a1c8be861300f2096493e93350c824ffc066401f8c2a004c00d84a9007a02dc05080af006200dc2fb834f2bc6020c00f85430d62019201bc6a1014202bc00284450892034c2f386b10fd60224258879f0b9a16dc38a88450cf100c635080a1015e001430a80130062006c30184a90db600f405b807701a602743f585430112014c2e682950cf201342ca81290bbe200414f874100e61ac43cf8715019208f401b40738dfe353c039811c813b034c350800503820f9436682e30a16537406d850d0d1e083a044c6db014202bc3f585430f46014c35882950dfe013436b85df05de0a2a03bc0a1015e17dc0a780768107028405785d12bc61e8c2a183cf0616177a03bd5e30a85004e05080af000a06fc35087030dae006c30184a900261894176836900ed004e04480a1015e001405481bf0d421f146f8801b016e124c09e813f007e023430a8083087603043f585f70d6e1b54009834f0cb6195c33c8003066606ea044c0e90c2a006c2548753014202bc00280a9037e1a8438186d70c06032c0ee881912461eec3a086db17f2189440987c51be21ac405b80830a8602242ef8851072a0f8a044c90d014202bc0028703095202dc388895d039603b425d4083814202bc0028df10d621b6c054845906163dc409485df0cf2076c056401b807a105c0f4801a80cb201414a401b803a028405780050c2a034c00d85e728a2171c05b88510d4610ec27381290be605444b2809d0d822ee200dc615007a105c00d404d814a179c069876701120e540b1808d0105006e02680a1015e001403281e9003a1cf400d80d30bce0a540df80a5013a022407d813a813b00742e380b7014202bc09485f3013a1aec19786c0813b0284057801d014a034c0028a31070101363668296807b02840578005037e00f40268df10d42031c30180cb013a481c904915b286206442ae8657005603440ab9202813b01340638129014202bc30a8851018501360df80b7014202bc02683c9079e1fac1ea85df06160a62026c1bf01421a84032803d0ea602dc057804d0db6180c065809d121602e4491881925ce1854074881f08761da42a140b98f721edc4a186d70e82189437f86b10f461e7c2e68715017219e204ec6030196204448c80d708721ee48b082950dae185c99a880c809b00f40f481bf0d4201943a980b7003a027443b8879123224343dc87b70dae1d0402686ff0d621e8c3cf85cd0e2a1aec05cc5950f0902763a980a1015e106417f812880cb031425440378ea6028405480af0db612a430182d90bbe0b3406580e303b60bbc2f184f30a7237f4027816500ca0a3c14a8965006e28c41184065814202bc27e87b9052a1b5c0af403d807a0dd40df8753016e02840548493015e0e5406a8065013a37c435081db05de1ac438186d7018e12a430182d901963a7431280dd0f761d0405c92e71026205c429890d093621043888273039616543bf81fd0e2a12ec188940f041a0ae415540b985de37c435880b701d203dc25d83b5017103b62ca81fc8173028405481db015e021c51880b9046e19e206ec4a905de028405481db016e02bc48e8923051e243440c84bb0e22077406e81ca81ab0dd40df8753016e03b430180510792106496780d481db06fc1ca803d06ea1d4c05080af015207a436d84a905b2177c16680cb03b60bbc06a8923051e206414a81dd01bb03a41da8a310171035e4088919097a077206ac8270f71032e0be86da807b06fc12d8259019650c40c8803d0ab60534068c59501e1032e0df825904b602dc06580d1244a0f9c8b040d1819607a436d817d22c60cfc7ec40cb816e180c02887c9245a489419f9004818f02dc3e480c583d216fa061c5f711921644160838a816f028405480af059204e205ac23b0085020e137816b0105029e00282be80bf011402f40a183ce0282051c36505b5028610380a10b7e00842be87c90416180a050c01d02124fa43c993ed07b655ac3ca4093a0721df47f681a32029023e174933927f5020e11e802880ef0ff43dd891f12421f943f3854b0aa2168447c4075863a4a1a036c06d16ca0a5caba8b7080db01b400e80751716077c59382971e922dc203ac0750f922dc40ef8b2707b6089a03ac07503d22dc203ac0af00ee1614331807480ef18c40ef8b6d2bee2c9a036c0211711017e0258140807738b4a50402b8f8a042a013c03b09ba00740f380098076002400293c1004e00ac21e83f704a203dc5aa402ba782009c074803b09ba00740ef805f000a03dc58e95a52ad600ac34440278076137400e81df00120014265807700da00ec26e800509960f6c21e842107d6)))) (q (q (ReplayFast.packedGroup 6 0x7201ac003203240ec3298675006a055422740358ca6372405592e926920034a4c8023819a125c02640038156000c80c8dc9006a010c81a8055205e00e481e954d1fa2008c029849700ae513c0008ffb007a151404485c10ac21f5c7f340238cba008c227800f001a249410080b2807300d481a8055205e37240558039000202f402b867f2b1a01649a1800d0181015e029849706ed00e601a903500aa40bc0218dc901561c2401c8053092e513c7fd803d0a8a02242e0856102163f9a01ec283258e151c7f340399b9202ac2288ff301b2140401c8fd1124a022402c4035810204d2001c33f0262000c01a803d124a02ac08081330a5e44e40cd8881232100f6001833f0156156c01e810106cd00f6aa981a8806b04c41a0800300f601f419f92a3007a02247b380ab289e47dc02b803500b30d6c7454057811215141a0833f25463d9c0558053092e1704a3e85610002465c182819b0e124504aa692b2807b51148fb8669258e249431c91b7232e129486c92b121360b1404d8102806b00d48a04003867e0d0400192a3007a51148fb92c72b1a249431c91970002129486c8061061a426a01ec341067e000c9518f670156022401e807909e6170424b81cf089e003c0068200807b0364a2791f70446426c04485451ece02ac02984970b8251f42b08001232e0d24030882f10625094a1d965900ae450486c804f007a46b2001c33f0156007408081350a8a020c2ac855b0a5200048c8800323b6513c02c864323e20d24030882b105e4d34a1282132cb2061c18091390286045209ac04902674d14a15861d060504060318087092e040407d8553268a50ac00c8b5a82630cfc34382c724ca00dc440804480b749749488945204501168bc81a12031002e00e81a321d600740dc81a31f8606f4877837500d2534c87c800b21da0014a6c805b010e43d4045905121f61ef43da841501323212005c01d037a068c87781b91f86002c098815728e20722005c069008a002a098c1a321d104ae8978157223104a6814833f2509049e03b955282470ebc1d3841f03d5048694290291392498208ec0052431046694b833f2055043e72e84a11cba09841b7410b8e120c12081c17904060584418817d0471040603c80870a4203ea07ec38f032503ee2e0806500630ea401840f9805e0492005c7c1001503de3f0801c81eb06bc7e540f3a506497c0ab929281db0d3c3e740e99fc23f740ab8fe481c708141a7806c81bb4e4c441813e81b707644e240d7804e08fa059c0890a49002e059800a805f00bc00540d582ea002a068c22b001503361a1800a81970a6c00540c9929a002a063c82500150316990800a81871f5400540c1893a002a05cc383001502de18a800a816b145c00540af88c2002a056d5d5001502a631e800a814b0acc00540a3aace002a050d56f00150276405800a81235584005408fab5a002a045d2e3001502262f5800a810f17f400540838b26002a040c597001501e62eb800a80ef137400540738c12002a037c60700150196302800a80c717fc005405d8bba002a029c5d9001501368d8800a80931664005404782222e8c0f18c0c8087567c005403d8c3a526201ac1b1035a40d2018c00b00620ec426e84e3084200d2018c00b07760ec42d581d703aa00f40b18597006e2ed426e85e909c609340218e2b1dc64d14a03803080870e5415388ea806f00dc005403d8016166400585ab03aa22342cb93450b56075c0ea8047000a4fec44694a1001600c401bc4dd003900c66dc81a11ccd00ae218800a8037504c005401382fe1afa005c01b00163d241be400b8056002c29e801302ee05f428d80fc802755d4005808b278203f40098535014202bc29e81df0a6e0a642b4851d12ba0cd2015c00b00564f0407e402b814202bc015820b00620d1c002870300260cdc3ab8191006e11f43a480990ee61df48cc4037814202bc002802b0e06004c00583372a0206443ab820b00620aec074808b25ce205442f82652aea14da018c00b0a7500ae00586d700564f0404c8375072603f4045830f053a14ea015c013001600ac1ff9591071a1d841d1835306d6062c8e6402b805602840188013015216e405080af003a15a4124403180560074aba8249014202bc00287050d2a004c005809910f61df4368856f2862023ca1c80c100ba04fa015c0a1015e4c6401840138026082c00d40138016004c9e0883280270284057800500561934009843d0063002c151402b80560284057800500160204009843d054500ae9e0801b837e002e05080af0d4200dc00d838f00160bd411d80310d6a09a4123865b0145002e005840d0142006c1c780370d4202a4015875f048600f435b8043032e0e84043402b805600f601b86cd007a0072015c00b081a00ac05b83c9014202bc06287c900360e3c1f780370d6200f400e87370e7a0c24136827505ba11dc35d85cd0f46242c30a8811107a10ec07482a8807b07a4005402b80360e3c35080a1015e10740ca401b80161034131801a801700dc05080af000a002c015839527e6004c0ca832d0ea20bda015d3f3001607e43c586a1014202bc00286030bbe004c36d812901960f3c024840f05de1c0c0c884bb01ee10e415b90a700de457a005c1a7071e00dc358800b0d4200ac17983e1007a101417a823b1c260874173403d8142) (ReplayFast.packedGroup 6 0x12402e80631c5a037422080830339002e040800b25d2000a00bc02d0005002e001801d00460204024800b00b2001404380630062048c012400b800602049cd40038046000c00f91710016000c00f918b22d210543b887770132012400b91872312008409c879923061bcc05791850f6a35f405d8d74802f008c00180170016007c399807e805f041c03a841300a9007e00e80990102007c0bf802f0d7d007e00e817f003a02640408124803345f403d91708017005c0118043000600740d1917d01c6026401180170086000c00e81a322fa053400587030e0a1f14026802100820204024808f015a1b542dc8f4d0b46007ca5886a71119002e00e81af0015005e00c8071000a000c00e80230092490c8b49235128a06648048017221900660018005003a01240dc81a3035e002c7ef8017812e528401d8041002e0064033888d0136032a038c00500420264001801d004601242ba87770ee21bdc37c86a1015e025c1788071248e06e4049407180e21ed40b6926080e301c40a28417199901c66c481fb171d000e00180710122007401192350372405a038c0990006001400e807900c601240b681470102063c0248017001a01c4716888d1202026e68680e080f3000c048801d013606bc03c409b8006024400e910d035a4022048c0050113020421993a0802b06bc0364003800602048338003003a008c04c80490112010ca7580150676022c88682fd0b7a188c20b84848113000c00e8023010206bc03686a10c6d01ae6a2845f1b05005601f86a12871000e00e80230102041c0018141027e005403581af01c9000e001808880d3012405f961d02e1000e04c8023029a1dc4090877704421c2403a8107003a012435086f3015e00d41c880e300d2000c10a816f0f6a32148454089804605343508023029a01d43bb822100021e64307810701321054665408580aa104c09c40838d421f441a881f280bf460419f917c8047020c040804900be008c0448077003a021404f40898062018c04384332932113431084970ff5017e024805f01e2012e025804f0115017e04c80db0092017c0784083813216b42da81c101b60014037407fa2fa3f7c4e4917080fb01641b780ee80f7055c8c0407983723f22034c12100ea02bc1b6866b0f6a1c04493810528f2120c3a691e7066e540421e8ccc80b70c241b7405783da079c5d94033810200ca028c083225d00ce007805100ae00cc00e40578092003c03c808900a2022c0348091071a512404d81e5071210fc02d8fc880a3003ca24809b03ca01e4048835d00f601a4024838d00ae0d643bd808900fa0cdc294804b28fe526430785cf0c76187430f86f1056a01440c0807f051a046c7e486670d16238446f934d020a060c1198ffc8123012404d81e5001e01e4044807d00d25124048947f11ae183c9e08057013a014602880a1977e1f245d9409d800608140c040918092026c0f2800f00f20224a24808b006600748cf80b11f92020c0dc9112806702d402980910969000e00180328137003c37d809188660342044c529068a04b41f0814881073f2419f912a80fb02a403c407b82524a5203cc081032101a60079449009201860a0804b01e1003e030943900d200fc024800f002250e401f80cb0859003e00780b709cd01b6095912a80d34e1c030c8810299016e03f8b3703ea2c6202cc0e906e6251419f917280af04649434043808648fa02ac005006b00d490c4045808a0472026c0ed003901169078157243900e60348038808748d40ab9242807b00141494039800a4e4c9a78702806b483c4e49000806703d48054003835a06e488740018066000c00081c7006a211c0299469009600e201ac0350006000493f815300924a2a01ccd4f00dd00ce0008003204649fc19f92908003000c01a800105a6016c01980368047018c04380228067018c04380ab035a44c4011d5530a5e129424b802301f50006000800305864a7401a8077003a01fc00288f70efa1a840758b36800300e40008773006500e632980490071000600080032515000600186f72532000401e8079000a02941418347253a1ed4067403d8ca600e603b844a806b000c811403380ee08b407f4023809e052c47f872c800702ac001843500460b2c01a808700c600cc6e480770102024401240339102251400280330226047c86f955b213d00ce4a2919d0066513c42691fd120e000201ac02300060c5c18c4023804604249748675235a4d2408680a100ba014c06f4023a5d20224001809d00460014016806500ba014c03680bb01ad00b604092e880474ba40408072800700e4001803d006a0114011944f23fa02ac0218881109a4674000834900c220ac417934d284a01342a280890aa6020cb2c84ab0a52451484f91d710d600b431d861d04264d0c180888c809b010c4268001289e47f4440919d00c220c4a1d80ab02024a9c09986390a5e437c8a2811713dd010ea2791fd00a602ac02192af02a64a9c24b80570002013496382830a8e4672026c66f0156151404485c10ac246741a48061105e509446396590fe24514aa692ba8047011401c8003007a02ac9749349001a008ca3440458072000c93780c725d100e6001803d01560114937954300710116492808900b20304007800d2686080430e844b0a4a02e201ecf731e3e194c25b4039808a)) (q (ReplayFast.packedGroup 5 0x3c3cd81730145003e0078171004b4e6c00c819900d9008e00580010efa053404091b70e05007e0d287048037002c000877d010203f40194017801600043be8081285a00ca009c05f1fbd002e0408049010e018c018800b273601dc9a2800d004a07140e081c301ee38b4014400b80c60014000800b012e000c1cb80db11e2022c03b8ee28017004c00580490446022c00ac005004e036a005c00500260054031808700021dec3ba877d0102012400b88f10116006c01b83a3001610cc9be80fb0aaa0a1403b8e2a802f00dc00280db00021df40098081071a0644005c5e5001606647e44015800202040e080db02220e340c88e32802700043be8127002a004c0054015800202040248b47111a501a009c08100021dec0348037000a05fc376400ba3023f7c4a29170800700040248097072a005a000c00300ee002c3b8877700460264040804925d2000406780150026302c584820524ae4a1c94192850a261ed4895928100d21bcc608879924fd004e04080150002033c00592e90046004c3e4873300e9004e000800b00421a845df40018102002c97487710eee000c01180990092004c01680d5032210cc0549391003e18dc0838221024201d401780210d360b8c04282290f320cc40008cc702b21bcc03587b5226500b600586a10026008c040800b25d2022403a8107013200b42098034805b079c59b401f8d42002a00bc88d2941004e00580130e660056001800b01aa0264350842c8027020400592e9004601fc0d181068017008c005814d1102016400b80810046002c0a6944504de0264009805715fd004e04080230016000c04c8049007a003c00980cf00422ecc5dc8bbf01920b8c3828703063e02842e686b10dae1d0a009c01700b1002e04080232736010c00580190026419c00a401381024e6c04c8013181a012460584e9001615d42a688b3121a026402480810046000c9cd80131816002c00c80330042030c6088bc5032217341e984288027002c0118019008602042088433008a4e82005c1770026008c00180670016014c04c8081009201bc05a89490962016c00f86bf00574e740f681f6803f034c046842c8027002c06787b302ee000c01180990102004c6ea803f014e034c022812f012a366c021804708221f1408780e68027000c01180b50189002e01180812736068c02140038046020400e8003005a002c0098063003e4e6c00bc1a306f1004e0098087000a00ac001801d0132020402481eb0049004e00b802d00160204001801d00460264024958d288a004c01c803d00f900ae018802a805b2204001401f8102000ca22877106de243c9c9801d0132) (q (ReplayFast.packedGroup 3 0x2c000800d0102044402480030efa018406d804b2b7a1c12006c003001600043be80810092003c0068727089a3a2c00d8010801b003c001800b00021df4040804900a6005c030800d2b7a04cc141817f00250036006804f268a004602881990025003e001800b00021df4024801e8007002c000877d01020124011800f0006025c044838f072e009435f939b00560062007c023001600043bd877d010201240078111003a4e6c06a802101e6011400b80470032004420b87650712039a008d287252e055c931400f8102003c07c80170002008c005877d273605fc00c400f8046002c000877d010201241c983970022) (ReplayFast.packedGroup 1 0x18077003a079c00a805d000a01dc00e800903d2001c0008064800701cc000c04900021df40058003003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35744 : (runProg 6 (evenMask 217) (s35744,get4 s35744 0) p35744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h35 h39 h76 h79 h80 h88 h100 h103 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s35744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R (R Z6820 u35 35) u88 88),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4262 u20 20),(R Z7629 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R Z4997 u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2482 u128 128),Z6090,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z162 u20 20),Z3633,(R Z6992 u35 35),(R Z162 u20 20)⟩,⟨(R u93 Z1083 93),Z4471,(R Z7772 u35 35),(R u93 Z1083 93)⟩,⟨Z1924,Z5143,Z1924,Z1924⟩,⟨(R u113 Z2616 113),(R Z6354 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3855,(R (R Z7229 u35 35) u88 88),(R Z349 u103 103)⟩,⟨Z1307,(R Z4736 u76 76),Z1307,Z1307⟩,⟨Z2136,Z5457,Z2136,Z2136⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6508,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z522,(R Z4063 u76 76),(R Z7364 u35 35),Z522⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z4862 u100 100),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2251,Z5741,Z2251,Z2251⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6672 u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R Z6850 u35 35),(R u65 Z29 65)⟩,⟨Z926,(R Z4312 u20 20),(R (R Z7657 u35 35) u88 88),Z926⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5022 u76 76),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2508 113),Z6138,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,Z7029,(R u65 Z227 65)⟩,⟨Z1128,Z4532,(R (R Z7795 u35 35) u128 128),Z1128⟩,⟨Z1961,(R Z5322 u20 20),Z1961,Z1961⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6406,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z365,Z3884,Z7252,Z365⟩,⟨Z1347,Z4756,Z1347,Z1347⟩,⟨Z2164,Z5521,Z2164,Z2164⟩,⟨(R Z2970 u60 60),Z6554,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4087 u76 76),Z7395,(R u16 Z570 16)⟩,⟨(R u93 Z1484 93),(R Z4914 u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5962,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3181,Z6714,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R Z6877 u128 128),(R u65 Z63 65)⟩,⟨Z970,Z4366,(R Z7698 u35 35),Z970⟩,⟨Z1735,(R Z5074 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R Z6198 u35 35),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z275,Z3733,(R Z7127 u128 128),Z275⟩,⟨Z1160,(R Z4587 u100 100),Z7844,Z1160⟩,⟨(R (R u39 (R Z1998 u35 35) 39) u47 47),(R Z5358 u20 20),(R (R u39 (R Z1998 u35 35) 39) u47 47),(R (R u39 (R Z1998 u35 35) 39) u47 47)⟩,⟨Z2769,Z6442,Z2769,Z2769⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3991,Z7273,(R (R Z405 u80 80) u88 88)⟩,⟨Z1369,(R Z4794 u20 20),Z1369,Z1369⟩,⟨Z2187,Z5602,Z2187,Z2187⟩,⟨Z2999,(R Z6588 u35 35),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4120 u76 76),(R Z7534 u35 35),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1500,(R (R Z4951 u20 20) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z6004,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3260 u128 128),(R Z6747 u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R Z6923 u35 35),(R u1 Z102 1)⟩,⟨Z1030,Z4415,(R Z7739 u35 35),Z1030⟩,⟨Z1829,Z5097,Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z6254,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3794,Z7165,Z296⟩,⟨Z1209,Z4668,Z1209,Z1209⟩,⟨(R u120 Z2072 120),(R Z5403 u20 20),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u39 Z2807 39),(R Z6476 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z483,Z4023,(R Z7335 u88 88),Z483⟩,⟨Z1401,Z4827,Z1401,Z1401⟩,⟨Z2230,Z5701,Z2230,Z2230⟩,⟨(R u124 Z3035 124),Z6630,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4156,(R Z7588 u35 35),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u93 Z1532 93),(R Z4973 u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),Z6050,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3327,Z6771,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,(R Z6830 u35 35),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4272 u20 20),(R Z7637 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5003 u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6100 u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z166 u20 20),Z3641,(R Z7000 u128 128),(R Z166 u20 20)⟩,⟨Z1098,Z4487,(R Z7776 u35 35),Z1098⟩,⟨Z1943,(R Z5150 u100 100),Z1943,Z1943⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6368 u35 35),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z353,Z3868,(R (R Z7237 u88 88) u128 128),Z353⟩,⟨Z1322,(R Z4740 u76 76),Z1322,Z1322⟩,⟨Z2145,(R Z5464 u100 100),Z2145,Z2145⟩,⟨(R u49 Z2895 49),(R Z6530 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R Z4070 u76 76),(R Z7368 u35 35),Z554⟩,⟨(R u124 Z1443 124),Z4874,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2260,Z5752,Z2260,Z2260⟩,⟨(R (R u124 Z3104 124) u128 128),Z6680,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z6854 u35 35),(R u65 Z34 65)⟩,⟨Z932,Z4316,(R (R Z7672 u88 88) u128 128),Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5028 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6148,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z255,Z3708,Z7060,Z255⟩,⟨(R Z1142 u88 88),Z4536,Z7810,(R Z1142 u88 88)⟩,⟨Z1967,(R Z5331 u20 20),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6416 u35 35),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3889,(R Z7256 u128 128),(R u16 Z370 16)⟩,⟨Z1353,Z4761,Z1353,Z1353⟩,⟨Z2173,(R Z5532 u100 100),Z2173,Z2173⟩,⟨Z2978,Z6564,Z2978,Z2978⟩⟩,⟨⟨Z574,(R Z4096 u76 76),(R Z7500 u128 128),Z574⟩,⟨(R u93 Z1488 93),(R Z4920 u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z5974,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),(R Z6722 u35 35),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z6891,(R u65 Z67 65)⟩,⟨Z983,Z4380,Z7706,Z983⟩,⟨Z1756,(R Z5079 u20 20),Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6210,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z282,Z3739,(R Z7136 u128 128),Z282⟩,⟨Z1170,Z4602,Z1170,Z1170⟩,⟨(R (R u39 (R Z2003 u35 35) 39) u47 47),(R Z5368 u20 20),(R (R u39 (R Z2003 u35 35) 39) u47 47),(R (R u39 (R Z2003 u35 35) 39) u47 47)⟩,⟨(R u120 Z2774 120),(R Z6450 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3996,Z7285,(R u65 Z440 65)⟩,⟨Z1380,Z4802,Z1380,Z1380⟩,⟨Z2205,Z5618,Z2205,Z2205⟩,⟨Z3018,(R (R Z6598 u35 35) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z682 16),Z4132,Z7540,(R u16 Z682 16)⟩,⟨(R u29 Z1504 29),(R Z4957 u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z6012,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3268,(R Z6755 u35 35),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,(R Z6959 u88 88),(R u65 Z118 65)⟩,⟨(R Z1037 u88 88),Z4422,(R Z7747 u128 128),(R Z1037 u88 88)⟩,⟨Z1833,Z5116,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z6262,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3800,Z7178,Z300⟩,⟨(R (R Z1224 u20 20) u56 56),Z4687,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u45 Z2084 45),Z5418,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2820 120),(R Z6484 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z503,Z4031,(R Z7344 u35 35),Z503⟩,⟨Z1407,Z4838,Z1407,Z1407⟩,⟨Z2236,(R Z5712 u100 100),Z2236,Z2236⟩,⟨Z3051,Z6638,Z3051,Z3051⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4167,(R Z7598 u35 35),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1536 93),(R Z4979 u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),Z6062,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3337,Z6775,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z6834,(R u65 Z21 65)⟩,⟨(R Z906 u20 20),(R Z4287 u20 20),(R Z7644 u88 88),(R Z906 u20 20)⟩,⟨(R u16 Z1623 16),(R Z5010 u76 76),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2494 49),Z6118,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3672,(R Z7004 u35 35),(R (R Z189 u76 76) u100 100)⟩,⟨Z1107,(R Z4515 u100 100),(R Z7782 u35 35),Z1107⟩,⟨Z1948,Z5160,Z1948,Z1948⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6378,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z357,Z3876,Z7241,Z357⟩,⟨Z1329,(R Z4745 u76 76),Z1329,Z1329⟩,⟨Z2154,Z5479,Z2154,Z2154⟩,⟨(R u113 Z2933 113),Z6538,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4075 u76 76),Z7372,(R (R Z561 u76 76) u79 79)⟩,⟨Z1450,(R (R Z4905 u20 20) u76 76),Z1450,Z1450⟩,⟨(R Z2268 u60 60),Z5838,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6688 u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z6859,(R u1 Z38 1)⟩,⟨(R Z957 u20 20),(R Z4330 u100 100),(R (R Z7681 u88 88) u128 128),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5041 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6168 u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,Z3716,(R Z7086 u35 35),Z262⟩,⟨Z1146,Z4551,Z7823,Z1146⟩,⟨Z1972,(R (R Z5342 u20 20) u100 100),Z1972,Z1972⟩,⟨Z2734,Z6424,Z2734,Z2734⟩⟩,⟨⟨Z383,(R Z3974 u76 76),(R Z7260 u35 35),Z383⟩,⟨Z1357,(R Z4784 u20 20),Z1357,Z1357⟩,⟨Z2178,(R Z5550 u100 100),Z2178,Z2178⟩,⟨(R u124 Z2984 124),(R Z6572 u35 35),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4102 u76 76),Z7514,(R u16 Z578 16)⟩,⟨(R u93 Z1492 93),(R (R Z4940 u20 20) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R Z5984 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z6726,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3563,Z6901,(R u65 Z71 65)⟩,⟨Z988,Z4386,(R Z7726 u128 128),Z988⟩,⟨(R Z1762 u100 100),Z5088,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2550 113),Z6220,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z287,Z3759,(R Z7140 u35 35),Z287⟩,⟨(R Z1195 u88 88),Z4619,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2034 39),(R (R Z5376 u20 20) u100 100),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2778,(R (R Z6460 u35 35) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z459,Z4006,Z7312,Z459⟩,⟨Z1385,Z4811,Z1385,Z1385⟩,⟨(R (R Z2214 u35 35) u47 47),Z5646,(R (R Z2214 u35 35) u47 47),(R (R Z2214 u35 35) u47 47)⟩,⟨(R u124 Z3026 124),Z6606,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4139,Z7544,(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),(R Z4964 u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z6022,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3290 u56 56) u60 60),Z6759,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R Z6972 u88 88),(R u65 Z128 65)⟩,⟨(R Z1041 u88 88),(R Z4432 u100 100),Z7759,(R Z1041 u88 88)⟩,⟨Z1837,Z5121,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6272,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3817,Z7182,(R u15 Z314 15)⟩,⟨(R u29 Z1261 29),Z4706,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2107,Z5434,Z2107,Z2107⟩,⟨(R Z2839 u103 103),(R (R Z6492 u88 88) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z508 u76 76),Z4047,(R Z7353 u35 35),(R Z508 u76 76)⟩,⟨Z1411,Z4850,Z1411,Z1411⟩,⟨Z2240,Z5720,Z2240,Z2240⟩,⟨(R u124 Z3086 124),Z6654,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4182,Z7607,(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1557 29),(R Z4985 u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6070,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3353,Z6798,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z6843,(R u65 Z25 65)⟩,⟨Z922,(R Z4296 u20 20),(R (R Z7652 u35 35) u88 88),Z922⟩,⟨Z1628,(R (R Z5015 u76 76) u100 100),Z1628,Z1628⟩,⟨(R u49 Z2503 49),Z6130,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3680,Z7016,(R (R Z193 u76 76) u100 100)⟩,⟨Z1113,Z4526,(R Z7787 u35 35),Z1113⟩,⟨Z1954,(R Z5314 u20 20),Z1954,Z1954⟩,⟨(R u124 Z2663 124),(R Z6398 u128 128),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u16 Z361 16),Z3880,(R Z7248 u35 35),(R u16 Z361 16)⟩,⟨Z1335,(R Z4752 u20 20),Z1335,Z1335⟩,⟨Z2159,Z5510,Z2159,Z2159⟩,⟨Z2953,Z6546,Z2953,Z2953⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4082 u76 76) u100 100),Z7381,(R u16 Z566 16)⟩,⟨(R Z1460 u76 76),(R Z4909 u76 76),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u124 Z2280 124),Z5931,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3169,(R Z6700 u128 128),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R Z6868 u128 128),(R u1 Z43 1)⟩,⟨Z962,Z4347,Z7691,Z962⟩,⟨Z1724,(R Z5049 u76 76),Z1724,Z1724⟩,⟨(R u113 Z2521 113),Z6184,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z268,Z3722,(R Z7110 u88 88),Z268⟩,⟨Z1152,(R Z4563 u100 100),(R Z7829 u128 128),Z1152⟩,⟨Z1976,(R Z5352 u20 20),Z1976,Z1976⟩,⟨(R u120 Z2762 120),Z6432,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z401 u80 80),Z3979,Z7267,(R Z401 u80 80)⟩,⟨Z1362,(R (R Z4789 u20 20) u100 100),Z1362,Z1362⟩,⟨Z2183,Z5580,Z2183,Z2183⟩,⟨(R u124 Z2988 124),(R Z6580 u35 35),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4115 u76 76),Z7526,(R u16 Z582 16)⟩,⟨(R u93 Z1496 93),(R (R Z4945 u20 20) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),(R Z5996 u35 35),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u47 47),(R Z6739 u35 35),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,(R Z6908 u35 35),(R u1 Z90 1)⟩,⟨Z1023,Z4399,(R Z7734 u35 35),Z1023⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5092 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2554 113),Z6242,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z3767,Z7153,Z291⟩,⟨(R Z1199 u88 88),Z4654,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,(R Z5384 u20 20),Z2043,Z2043⟩,⟨(R u39 Z2801 39),(R Z6468 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z471,(R Z4011 u100 100),(R Z7331 u128 128),Z471⟩,⟨Z1394,(R Z4816 u100 100),Z1394,Z1394⟩,⟨Z2223,Z5674,Z2223,Z2223⟩,⟨(R u124 Z3031 124),Z6616,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z722,(R Z4150 u100 100),Z7559,Z722⟩,⟨(R u93 Z1528 93),(R Z4968 u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z6030,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R Z6767 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3615,(R Z6976 u88 88),Z141⟩,⟨(R u93 Z1070 93),Z4451,(R Z7767 u128 128),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5138 u100 100),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2612 113),Z6280,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z329,Z3843,Z7186,Z329⟩,⟨(R u93 Z1292 93),Z4731,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5442,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2878 120),(R Z6500 u35 35),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4052 u76 76),Z7357,(R u15 Z513 15)⟩,⟨Z1416,Z4857,Z1416,Z1416⟩,⟨Z2244,Z5733,Z2244,Z2244⟩,⟨(R u124 Z3093 124),Z6662,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z791 16),(R Z4254 u20 20),Z7614,(R u16 Z791 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z4992 u76 76) u100 100),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u16 Z2454 16),Z6080,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3372,Z6811,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z6821 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4266 u20 20),(R Z7633 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),(R Z5000 u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2483 u80 80),Z6092,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z163,Z3635,Z6994,Z163⟩,⟨Z1091,(R Z4474 u100 100),(R Z7773 u35 35),Z1091⟩,⟨Z1936,Z5146,Z1936,Z1936⟩,⟨(R u113 Z2617 113),Z6358,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3857,(R Z7230 u88 88),(R (R Z350 u79 79) u103 103)⟩,⟨Z1311,(R Z4737 u76 76),Z1311,Z1311⟩,⟨Z2138,Z5458,Z2138,Z2138⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6510,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4064 u76 76),(R Z7365 u35 35),(R u15 Z524 15)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z4863 u100 100),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2253,Z5742,Z2253,Z2253⟩,⟨(R (R u124 Z3101 124) u128 128),Z6674,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,(R Z6851 u35 35),(R u65 Z30 65)⟩,⟨Z927,Z4313,(R (R (R Z7659 u35 35) u88 88) u128 128),Z927⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5023 u76 76),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2509 113),Z6140,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R Z7030 u128 128),(R u65 Z233 65)⟩,⟨Z1131,Z4533,Z7798,Z1131⟩,⟨Z1962,(R Z5328 u20 20),Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6410,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z3885,Z7253,Z366⟩,⟨Z1348,Z4757,Z1348,Z1348⟩,⟨Z2166,Z5526,Z2166,Z2166⟩,⟨(R u124 Z2973 124),Z6556,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4088 u76 76),(R Z7396 u128 128),(R u16 Z571 16)⟩,⟨(R u93 Z1485 93),(R Z4915 u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5964,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3182,Z6715,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,(R Z6880 u128 128),(R u65 Z64 65)⟩,⟨Z971,Z4367,(R Z7699 u35 35),Z971⟩,⟨Z1736,(R Z5075 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R Z6200 u35 35),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3735,(R Z7128 u35 35),Z276⟩,⟨Z1165,(R Z4588 u100 100),Z7846,Z1165⟩,⟨(R (R u39 (R Z1999 u35 35) 39) u47 47),(R (R Z5363 u20 20) u100 100),(R (R u39 (R Z1999 u35 35) 39) u47 47),(R (R u39 (R Z1999 u35 35) 39) u47 47)⟩,⟨(R u120 Z2771 120),Z6444,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z406,Z3993,(R Z7277 u128 128),Z406⟩,⟨Z1370,(R Z4798 u20 20),Z1370,Z1370⟩,⟨Z2188,Z5603,Z2188,Z2188⟩,⟨Z3011,(R Z6590 u35 35),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4126 u20 20),(R Z7536 u35 35),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R Z4954 u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6006,Z2329,Z2329⟩,⟨(R Z3261 u128 128),Z6748,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,Z6949,(R u65 Z115 65)⟩,⟨Z1031,Z4417,(R (R Z7740 u35 35) u128 128),Z1031⟩,⟨Z1830,Z5100,Z1830,Z1830⟩,⟨Z2575,Z6256,Z2575,Z2575⟩⟩,⟨⟨Z297,Z3795,(R Z7169 u128 128),Z297⟩,⟨Z1215,Z4671,Z1215,Z1215⟩,⟨(R u120 Z2076 120),(R Z5410 u20 20),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2815 120),(R Z6478 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z491,Z4024,(R Z7337 u88 88),Z491⟩,⟨Z1403,(R Z4828 u100 100),Z1403,Z1403⟩,⟨Z2232,(R Z5708 u100 100),Z2232,Z2232⟩,⟨Z3038,Z6632,Z3038,Z3038⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4162,Z7590,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1533 93),(R Z4974 u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),(R Z6054 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3328,Z6772,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,Z6831,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4274 u20 20) u100 100),(R Z7638 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1604 u79 79),(R Z5005 u76 76),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6102,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z167 u20 20),Z3654,(R Z7001 u35 35),(R Z167 u20 20)⟩,⟨Z1099,Z4494,(R Z7777 u35 35),Z1099⟩,⟨Z1945,(R Z5152 u100 100),Z1945,Z1945⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6370,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z354,Z3873,Z7238,Z354⟩,⟨Z1323,(R (R Z4741 u76 76) u100 100),Z1323,Z1323⟩,⟨Z2150,(R Z5466 u100 100),Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z6532 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z558,(R Z4071 u76 76),(R (R Z7369 u35 35) u128 128),Z558⟩,⟨Z1444,Z4875,Z1444,Z1444⟩,⟨(R Z2263 u60 60),(R Z5781 u100 100),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6682,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R (R Z6855 u35 35) u128 128),Z35⟩,⟨Z933,Z4319,(R Z7673 u88 88),Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5036 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6150,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z256,Z3710,Z7061,Z256⟩,⟨(R Z1143 u88 88),Z4546,(R Z7814 u128 128),(R Z1143 u88 88)⟩,⟨Z1968,(R Z5335 u20 20),Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6418,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3892,(R Z7257 u35 35),(R u16 Z371 16)⟩,⟨Z1354,Z4763,Z1354,Z1354⟩,⟨Z2175,Z5537,Z2175,Z2175⟩,⟨Z2979,(R Z6566 u128 128),Z2979,Z2979⟩⟩,⟨⟨Z575,(R Z4099 u76 76),(R (R Z7503 u35 35) u88 88),Z575⟩,⟨(R u93 Z1489 93),(R (R Z4937 u20 20) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z5978,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),Z6723,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R Z6892 u35 35),(R u65 Z68 65)⟩,⟨Z984,(R Z4382 u100 100),(R Z7711 u128 128),Z984⟩,⟨(R Z1759 u100 100),(R Z5081 u20 20),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2531 49),Z6212,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z284,Z3741,(R Z7137 u35 35),Z284⟩,⟨Z1172,Z4603,Z1172,Z1172⟩,⟨Z2030,(R Z5371 u20 20),Z2030,Z2030⟩,⟨(R u120 Z2775 120),(R Z6454 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3998,(R Z7291 u128 128),(R u65 Z441 65)⟩,⟨Z1381,(R Z4803 u100 100),Z1381,Z1381⟩,⟨(R (R Z2210 u35 35) u47 47),Z5632,(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,⟨(R Z3020 u60 60),(R (R Z6600 u35 35) u128 128),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z696 u13 13),Z4134,Z7541,(R Z696 u13 13)⟩,⟨(R u29 Z1505 29),(R Z4959 u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6014,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3274,Z6756,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R Z6962 u35 35),(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),Z4426,Z7749,(R Z1038 u88 88)⟩,⟨Z1834,(R Z5117 u100 100),Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z6264,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3811,(R Z7179 u35 35),(R u15 Z308 15)⟩,⟨(R (R Z1226 u20 20) u56 56),Z4691,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u45 Z2090 45),Z5422,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2822 120),(R Z6486 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z504,Z4043,Z7345,Z504⟩,⟨Z1408,(R Z4839 u100 100),Z1408,Z1408⟩,⟨Z2237,(R Z5715 u100 100),Z2237,Z2237⟩,⟨(R u124 Z3080 124),Z6640,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4170,(R Z7599 u35 35),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1553,(R Z4980 u76 76),Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6064,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,Z6777,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z6835,(R u65 Z22 65)⟩,⟨(R Z907 u20 20),(R Z4288 u20 20),(R Z7647 u88 88),(R Z907 u20 20)⟩,⟨Z1624,(R Z5011 u76 76),Z1624,Z1624⟩,⟨(R u49 Z2497 49),(R Z6122 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3674,(R Z7006 u35 35),(R Z190 u100 100)⟩,⟨Z1108,(R Z4516 u100 100),(R Z7784 u35 35),Z1108⟩,⟨Z1949,Z5172,Z1949,Z1949⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6382,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u16 Z358 16),Z3877,Z7242,(R u16 Z358 16)⟩,⟨Z1330,(R Z4746 u76 76),Z1330,Z1330⟩,⟨Z2156,Z5480,Z2156,Z2156⟩,⟨Z2942,Z6542,Z2942,Z2942⟩⟩,⟨⟨(R Z562 u76 76),(R Z4078 u76 76),Z7374,(R Z562 u76 76)⟩,⟨(R u124 Z1452 124),(R Z4906 u76 76),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2269,Z5845,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6692,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R Z6862 u128 128),(R u1 Z39 1)⟩,⟨(R Z958 u20 20),(R Z4332 u100 100),(R (R Z7684 u88 88) u128 128),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5042 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6170,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z3718,Z7087,Z263⟩,⟨(R Z1147 u88 88),Z4552,Z7824,(R Z1147 u88 88)⟩,⟨Z1973,(R Z5343 u20 20),Z1973,Z1973⟩,⟨Z2754,Z6426,Z2754,Z2754⟩⟩,⟨⟨Z386,(R Z3975 u76 76),(R Z7261 u35 35),Z386⟩,⟨Z1358,(R Z4785 u20 20),Z1358,Z1358⟩,⟨Z2179,Z5554,Z2179,Z2179⟩,⟨(R u124 Z2985 124),(R Z6574 u35 35),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z579,(R Z4103 u76 76),(R Z7521 u128 128),Z579⟩,⟨(R u93 Z1493 93),(R (R Z4941 u20 20) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z5990,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z6730 u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z87,Z3564,(R Z6905 u88 88),Z87⟩,⟨Z1017,Z4387,(R Z7729 u128 128),Z1017⟩,⟨Z1763,Z5089,Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6222,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z288,Z3762,(R (R Z7144 u35 35) u128 128),Z288⟩,⟨(R Z1196 u88 88),Z4650,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2035 39),(R (R Z5377 u20 20) u100 100),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2780,(R Z6462 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z460,Z4007,(R Z7319 u128 128),Z460⟩,⟨Z1386,Z4812,Z1386,Z1386⟩,⟨Z2217,Z5657,Z2217,Z2217⟩,⟨(R u124 Z3028 124),Z6608,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4142,(R Z7545 u128 128),(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),(R Z4965 u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z6024,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3317,Z6760,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R (R Z6973 u35 35) u88 88),(R u65 Z129 65)⟩,⟨Z1042,Z4442,Z7761,Z1042⟩,⟨Z1838,Z5122,Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z6274,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3823,Z7183,(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1281 93),Z4707,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5436,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2867 120),Z6494,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z509 u76 76),Z4048,Z7354,(R Z509 u76 76)⟩,⟨Z1412,Z4852,Z1412,Z1412⟩,⟨Z2241,Z5723,Z2241,Z2241⟩,⟨(R u124 Z3087 124),Z6656,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z788 16),Z4183,(R Z7611 u128 128),(R u16 Z788 16)⟩,⟨(R u29 Z1564 29),(R Z4986 u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6074,Z2435,Z2435⟩,⟨Z3355,Z6801,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R Z6847 u128 128),(R u65 Z26 65)⟩,⟨Z923,(R Z4306 u20 20),(R (R Z7653 u35 35) u88 88),Z923⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5016 u76 76) u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),Z6131,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,Z7017,(R u1 Z195 1)⟩,⟨Z1114,Z4527,(R Z7789 u35 35),Z1114⟩,⟨Z1956,(R Z5316 u20 20),Z1956,Z1956⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6400 u128 128),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u16 Z362 16),Z3881,Z7249,(R u16 Z362 16)⟩,⟨Z1341,Z4753,Z1341,Z1341⟩,⟨Z2160,(R Z5511 u100 100),Z2160,Z2160⟩,⟨Z2963,Z6548,Z2963,Z2963⟩⟩,⟨⟨Z567,(R (R Z4083 u76 76) u100 100),(R Z7382 u128 128),Z567⟩,⟨(R u29 Z1473 29),(R Z4910 u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5954,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3173,(R Z6708 u128 128),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,Z6869,(R u1 Z44 1)⟩,⟨Z967,Z4350,Z7692,Z967⟩,⟨Z1725,(R Z5050 u76 76),Z1725,Z1725⟩,⟨Z2522,(R Z6186 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z269,Z3724,(R Z7111 u88 88),Z269⟩,⟨Z1154,(R Z4567 u100 100),Z7834,Z1154⟩,⟨(R u39 Z1980 39),(R (R Z5353 u20 20) u100 100),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2763 120),Z6434,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z402 u88 88),Z3980,Z7269,(R Z402 u88 88)⟩,⟨Z1363,(R Z4790 u20 20),Z1363,Z1363⟩,⟨Z2184,Z5593,Z2184,Z2184⟩,⟨Z2989,(R Z6582 u35 35),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z583 16),(R Z4116 u76 76),(R Z7531 u35 35),(R u16 Z583 16)⟩,⟨(R u93 Z1497 93),(R (R Z4946 u20 20) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z5998,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3237 u47 47),Z6740,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,Z6910,(R u1 Z91 1)⟩,⟨Z1024,Z4402,(R Z7735 u35 35),Z1024⟩,⟨(R (R Z1814 u100 100) u103 103),Z5093,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2555 113),Z6244,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,Z3773,Z7154,Z293⟩,⟨Z1200,Z4655,Z1200,Z1200⟩,⟨(R Z2056 u56 56),(R Z5385 u20 20),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2802,(R Z6470 u88 88),Z2802,Z2802⟩⟩,⟨⟨Z472,(R Z4012 u100 100),(R Z7332 u88 88),Z472⟩,⟨Z1395,Z4817,Z1395,Z1395⟩,⟨Z2224,Z5675,Z2224,Z2224⟩,⟨(R u124 Z3032 124),Z6620,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z4151 u100 100),(R Z7571 u88 88),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1529 93),(R (R Z4969 u76 76) u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2358 109),Z6034,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3321,Z6768,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z150,Z3619,(R Z6977 u88 88),Z150⟩,⟨(R u93 Z1076 93),Z4462,(R Z7769 u35 35),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5139,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2613 113),(R Z6291 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z332,Z3847,(R Z7187 u128 128),Z332⟩,⟨(R u93 Z1293 93),Z4732,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5445,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6502,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4058 u20 20) u76 76),(R Z7361 u128 128),(R u15 Z517 15)⟩,⟨Z1419,Z4858,Z1419,Z1419⟩,⟨Z2246,Z5736,Z2246,Z2246⟩,⟨(R u124 Z3094 124),Z6664,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4256 u20 20),(R Z7617 u128 128),(R u16 Z794 16)⟩,⟨(R u29 Z1568 29),(R Z4993 u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2456 u47 47),Z6082,(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3373,Z6813,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R (R Z6828 u88 88) u128 128),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4268 u20 20),(R (R Z7634 u35 35) u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5001 u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6094,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z164 u20 20),Z3637,Z6995,(R Z164 u20 20)⟩,⟨Z1095,(R Z4476 u100 100),(R Z7774 u35 35),Z1095⟩,⟨Z1937,Z5147,Z1937,Z1937⟩,⟨Z2626,Z6362,Z2626,Z2626⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3861,(R Z7234 u88 88),(R (R Z351 u79 79) u103 103)⟩,⟨Z1316,(R Z4738 u76 76),Z1316,Z1316⟩,⟨Z2139,Z5459,Z2139,Z2139⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6512,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4066 u76 76),(R Z7366 u35 35),(R u15 Z531 15)⟩,⟨Z1440,(R Z4866 u100 100),Z1440,Z1440⟩,⟨Z2255,Z5745,Z2255,Z2255⟩,⟨(R u124 Z3102 124),Z6676,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z6852 u35 35),(R u65 Z31 65)⟩,⟨Z929,Z4314,(R (R Z7666 u88 88) u128 128),Z929⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5024 u76 76),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2510 113),Z6142,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z244,Z3706,Z7055,Z244⟩,⟨Z1139,Z4534,(R Z7802 u128 128),Z1139⟩,⟨Z1963,(R Z5329 u20 20),Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z6412,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3886,Z7254,(R u16 Z367 16)⟩,⟨Z1349,(R Z4758 u100 100),Z1349,Z1349⟩,⟨Z2170,Z5527,Z2170,Z2170⟩,⟨(R u124 Z2975 124),Z6560,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z572 16),(R Z4094 u76 76),(R Z7492 u35 35),(R u16 Z572 16)⟩,⟨(R u93 Z1486 93),(R Z4916 u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z5966,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,Z6718,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,(R Z6882 u128 128),(R u65 Z65 65)⟩,⟨Z979,Z4378,(R Z7700 u35 35),Z979⟩,⟨Z1737,(R Z5077 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2528 49),Z6202,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z277,Z3737,Z7129,Z277⟩,⟨Z1167,Z4595,(R Z7847 u128 128),Z1167⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5364 u20 20),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2772 120),(R Z6446 u128 128),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3994,Z7278,(R u1 Z408 1)⟩,⟨Z1374,Z4799,Z1374,Z1374⟩,⟨Z2189,Z5607,Z2189,Z2189⟩,⟨Z3012,(R Z6592 u35 35),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4130,(R (R Z7538 u35 35) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R Z4955 u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6008,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z6753,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3581,(R Z6950 u35 35),(R u65 Z116 65)⟩,⟨Z1035,Z4418,Z7743,Z1035⟩,⟨Z1831,Z5101,Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R Z6258 u35 35),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z298,Z3797,(R Z7176 u88 88),Z298⟩,⟨(R Z1222 u20 20),Z4675,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5411 u20 20),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u120 Z2817 120),(R Z6480 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z492,Z4027,(R Z7339 u88 88),Z492⟩,⟨Z1404,Z4829,Z1404,Z1404⟩,⟨Z2233,(R Z5710 u100 100),Z2233,Z2233⟩,⟨Z3043,Z6634,Z3043,Z3043⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4163,(R Z7596 u128 128),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1534 93),(R Z4977 u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),(R Z6056 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3333,Z6773,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,Z6832,(R u65 Z19 65)⟩,⟨Z883,(R (R Z4276 u20 20) u100 100),(R (R Z7642 u88 88) u128 128),Z883⟩,⟨Z1606,(R Z5006 u76 76),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6106,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z173,Z3656,(R Z7002 u35 35),Z173⟩,⟨Z1101,Z4496,(R Z7778 u35 35),Z1101⟩,⟨Z1946,(R Z5155 u100 100),Z1946,Z1946⟩,⟨(R (R Z2651 u20 20) u56 56),Z6372,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u16 Z355 16),Z3874,(R Z7239 u35 35),(R u16 Z355 16)⟩,⟨Z1327,(R Z4742 u76 76),Z1327,Z1327⟩,⟨Z2151,Z5474,Z2151,Z2151⟩,⟨(R u113 Z2927 113),(R Z6534 u35 35),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4072 u76 76),Z7370,(R (R Z559 u76 76) u79 79)⟩,⟨(R u124 Z1446 124),Z4888,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2266 u60 60),Z5809,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6683,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z6857,(R u1 Z36 1)⟩,⟨Z934,Z4322,(R (R Z7677 u88 88) u128 128),Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5037 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6154,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z257,Z3712,Z7064,Z257⟩,⟨(R Z1144 u88 88),Z4547,(R Z7816 u128 128),(R Z1144 u88 88)⟩,⟨Z1969,(R Z5339 u20 20),Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6420,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,(R Z3935 u100 100),(R Z7258 u35 35),Z372⟩,⟨Z1355,Z4766,Z1355,Z1355⟩,⟨Z2176,Z5541,Z2176,Z2176⟩,⟨Z2982,(R Z6568 u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z576 16),(R Z4100 u76 76),(R Z7504 u88 88),(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),(R (R Z4938 u20 20) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z5980,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),Z6724,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,Z6893,(R u65 Z69 65)⟩,⟨Z985,(R Z4384 u100 100),(R Z7717 u128 128),Z985⟩,⟨(R Z1760 u100 100),(R Z5082 u20 20),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2532 49),Z6214,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3756,(R Z7138 u35 35),Z285⟩,⟨Z1174,Z4615,Z1174,Z1174⟩,⟨(R u39 Z2031 39),(R Z5372 u20 20),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2776 120),(R Z6456 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3999,Z7310,(R u65 Z447 65)⟩,⟨Z1383,Z4804,Z1383,Z1383⟩,⟨(R (R Z2211 u35 35) u47 47),Z5633,(R (R Z2211 u35 35) u47 47),(R (R Z2211 u35 35) u47 47)⟩,⟨(R Z3021 u60 60),Z6602,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z714,Z4136,Z7542,Z714⟩,⟨(R u29 Z1506 29),(R Z4960 u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z6016,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3280,Z6757,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,Z6966,(R u65 Z126 65)⟩,⟨Z1039,Z4427,(R Z7753 u128 128),Z1039⟩,⟨Z1835,Z5118,Z1835,Z1835⟩,⟨(R u49 Z2588 49),Z6266,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3813,Z7180,(R u39 (R u15 Z309 15) 39)⟩,⟨(R (R Z1227 u20 20) u56 56),Z4703,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u45 Z2095 45),Z5426,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2828,(R Z6488 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z506 u76 76),Z4044,Z7349,(R Z506 u76 76)⟩,⟨Z1409,Z4840,Z1409,Z1409⟩,⟨Z2238,(R Z5716 u100 100),Z2238,Z2238⟩,⟨(R u124 Z3081 124),Z6648,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4171,(R Z7600 u35 35),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1555 29),(R (R Z4981 u76 76) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R Z6066 u35 35),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R Z6778 u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R Z6838 u128 128),(R u65 Z23 65)⟩,⟨Z920,(R Z4292 u20 20),(R Z7649 u88 88),Z920⟩,⟨(R u16 Z1625 16),(R (R Z5012 u76 76) u100 100),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2499 49),(R Z6124 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3675,(R (R Z7008 u35 35) u128 128),(R (R Z191 u76 76) u100 100)⟩,⟨Z1109,Z4519,(R Z7785 u35 35),Z1109⟩,⟨Z1950,Z5173,Z1950,Z1950⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6386,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z359,Z3878,Z7243,Z359⟩,⟨Z1332,(R Z4749 u76 76),Z1332,Z1332⟩,⟨Z2157,Z5501,Z2157,Z2157⟩,⟨Z2946,Z6543,Z2946,Z2946⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4079 u76 76),(R Z7376 u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨(R u124 Z1454 124),(R Z4907 u76 76),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2271 124),Z5846,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6694,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,Z6864,(R u1 Z41 1)⟩,⟨(R Z959 u20 20),Z4334,(R Z7688 u35 35),(R Z959 u20 20)⟩,⟨Z1712,(R Z5045 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6178,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z266,Z3719,Z7100,Z266⟩,⟨Z1148,(R Z4555 u100 100),Z7825,Z1148⟩,⟨Z1974,(R Z5345 u20 20),Z1974,Z1974⟩,⟨(R Z2757 u56 56),Z6428,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z392,(R Z3976 u76 76),(R Z7262 u35 35),Z392⟩,⟨Z1359,(R Z4787 u20 20),Z1359,Z1359⟩,⟨Z2180,Z5567,Z2180,Z2180⟩,⟨(R u124 Z2986 124),(R Z6576 u35 35),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z580,(R Z4104 u76 76),(R Z7522 u35 35),Z580⟩,⟨(R u93 Z1494 93),(R (R (R Z4942 u20 20) u76 76) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z5992,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3216,Z6734,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z6906,Z88⟩,⟨Z1018,Z4388,(R Z7731 u128 128),Z1018⟩,⟨Z1811,Z5090,Z1811,Z1811⟩,⟨(R u113 Z2552 113),(R Z6232 u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z3763,Z7146,Z289⟩,⟨(R Z1197 u88 88),Z4651,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2037 39),(R (R Z5381 u20 20) u100 100),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2785,(R Z6464 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z465,Z4008,(R Z7320 u88 88),Z465⟩,⟨Z1390,Z4814,Z1390,Z1390⟩,⟨Z2219,Z5658,Z2219,Z2219⟩,⟨(R u124 Z3029 124),Z6610,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4147,(R Z7551 u128 128),(R Z720 u80 80)⟩,⟨(R u29 Z1510 29),(R Z4966 u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),(R Z6026 u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3318,Z6762,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R Z6974 u88 88),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z4443,(R Z7762 u128 128),(R u29 Z1044 29)⟩,⟨(R Z1840 u35 35),(R Z5128 u100 100),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u113 Z2604 113),Z6276,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3830,Z7184,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1286 93),Z4708,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5438,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2869 120),Z6496,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4050 u76 76),Z7355,(R Z511 u76 76)⟩,⟨Z1413,Z4853,Z1413,Z1413⟩,⟨Z2242,Z5724,Z2242,Z2242⟩,⟨(R u124 Z3088 124),Z6658,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4186,Z7612,(R u16 Z789 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z4990 u76 76),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2452,Z6076,Z2452,Z2452⟩,⟨Z3357,(R Z6805 u128 128),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R Z6848 u35 35),(R u65 Z27 65)⟩,⟨Z924,(R Z4308 u20 20),(R (R Z7654 u35 35) u88 88),Z924⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5019 u76 76) u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2506 113),(R Z6134 u35 35),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R Z7021 u128 128),(R u65 Z221 65)⟩,⟨Z1117,Z4528,(R (R Z7790 u35 35) u128 128),Z1117⟩,⟨Z1957,(R (R Z5317 u20 20) u100 100),Z1957,Z1957⟩,⟨(R u120 Z2667 120),(R Z6402 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z363,Z3882,Z7250,Z363⟩,⟨Z1343,Z4754,Z1343,Z1343⟩,⟨Z2161,Z5512,Z2161,Z2161⟩,⟨Z2964,Z6550,Z2964,Z2964⟩⟩,⟨⟨Z568,(R (R Z4084 u76 76) u100 100),Z7383,Z568⟩,⟨(R u29 Z1477 29),(R (R Z4911 u76 76) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z5958,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3179,(R Z6712 u128 128),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z6875,(R u1 Z45 1)⟩,⟨Z968,Z4351,(R Z7696 u128 128),Z968⟩,⟨Z1733,(R Z5056 u76 76),Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R Z6188 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3726,(R (R Z7117 u88 88) u128 128),Z270⟩,⟨Z1155,(R Z4583 u100 100),Z7835,Z1155⟩,⟨(R u39 Z1987 39),(R Z5354 u20 20),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2764 120),Z6436,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z3986 u20 20),(R Z7271 u128 128),(R (R Z403 u80 80) u88 88)⟩,⟨Z1366,(R Z4792 u20 20),Z1366,Z1366⟩,⟨Z2185,(R Z5598 u100 100),Z2185,Z2185⟩,⟨Z2990,(R Z6584 u35 35),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z584 16),(R Z4118 u76 76),(R Z7532 u35 35),(R u16 Z584 16)⟩,⟨(R u93 Z1498 93),(R (R Z4947 u20 20) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6000,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3258 u128 128),Z6742,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,Z6911,(R u1 Z99 1)⟩,⟨Z1025,Z4403,(R Z7736 u35 35),Z1025⟩,⟨(R Z1815 u100 100),Z5095,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2556 113),(R Z6246 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z294,Z3774,(R Z7157 u128 128),Z294⟩,⟨Z1203,Z4656,Z1203,Z1203⟩,⟨(R u120 Z2070 120),(R Z5389 u20 20),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u39 Z2804 39),(R Z6472 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z475,Z4015,(R Z7333 u88 88),Z475⟩,⟨Z1396,Z4820,Z1396,Z1396⟩,⟨Z2225,Z5688,Z2225,Z2225⟩,⟨(R u124 Z3033 124),(R Z6626 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4152 u100 100),(R (R Z7577 u88 88) u128 128),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1530 93),(R Z4970 u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2359 109),Z6038,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3324,Z6769,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z156,Z3620,(R Z6983 u35 35),Z156⟩,⟨(R u93 Z1077 93),Z4467,(R Z7770 u35 35),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5141,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2614 113),(R Z6292 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3850,(R Z7206 u35 35),(R Z347 u79 79)⟩,⟨(R u93 Z1299 93),(R Z4733 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z5449,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6504,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4059 u20 20) u76 76),(R Z7362 u35 35),(R u15 Z518 15)⟩,⟨Z1425,(R Z4859 u100 100),Z1425,Z1425⟩,⟨Z2247,Z5737,Z2247,Z2247⟩,⟨(R u124 Z3098 124),Z6666,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4258 u20 20),Z7618,(R u16 Z795 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z4995 u76 76),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2466,Z6086,Z2466,Z2466⟩,⟨Z3375,Z6815,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,Z6829,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4270 u20 20),(R Z7635 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5002 u76 76) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6098 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z165 u20 20),Z3639,Z6996,(R Z165 u20 20)⟩,⟨Z1096,Z4478,(R (R Z7775 u35 35) u128 128),Z1096⟩,⟨Z1940,(R Z5148 u100 100),Z1940,Z1940⟩,⟨Z2628,(R Z6366 u35 35),Z2628,Z2628⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3866,(R Z7236 u88 88),(R (R Z352 u79 79) u103 103)⟩,⟨Z1321,(R Z4739 u76 76),Z1321,Z1321⟩,⟨Z2144,Z5462,Z2144,Z2144⟩,⟨Z2893,Z6514,Z2893,Z2893⟩⟩,⟨⟨Z536,(R Z4068 u76 76),(R Z7367 u35 35),Z536⟩,⟨Z1441,(R Z4867 u100 100),Z1441,Z1441⟩,⟨Z2257,Z5746,Z2257,Z2257⟩,⟨(R (R u124 Z3103 124) u128 128),Z6678,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z6853 u35 35),(R u65 Z32 65)⟩,⟨Z931,Z4315,(R Z7669 u88 88),Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5027 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6146,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3707,(R Z7056 u88 88),Z247⟩,⟨Z1140,Z4535,Z7803,Z1140⟩,⟨Z1966,(R (R Z5330 u20 20) u100 100),Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z6414 u35 35),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z369,Z3887,Z7255,Z369⟩,⟨Z1350,Z4759,Z1350,Z1350⟩,⟨Z2171,Z5531,Z2171,Z2171⟩,⟨(R u124 Z2976 124),Z6562,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z573,(R Z4095 u76 76),Z7493,Z573⟩,⟨(R u93 Z1487 93),(R Z4919 u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z5968,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3202,(R Z6719 u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R Z6889 u88 88),(R u65 Z66 65)⟩,⟨Z980,Z4379,(R (R Z7704 u35 35) u128 128),Z980⟩,⟨Z1755,(R (R Z5078 u20 20) u100 100),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6206,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z281,Z3738,Z7130,Z281⟩,⟨Z1169,Z4599,(R Z7848 u128 128),Z1169⟩,⟨(R (R u39 (R Z2002 u35 35) 39) u47 47),(R Z5366 u20 20),(R (R u39 (R Z2002 u35 35) 39) u47 47),(R (R u39 (R Z2002 u35 35) 39) u47 47)⟩,⟨(R u120 Z2773 120),(R Z6448 u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3995,(R Z7282 u128 128),(R u65 Z434 65)⟩,⟨Z1376,Z4800,Z1376,Z1376⟩,⟨Z2199,(R Z5610 u100 100),Z2199,Z2199⟩,⟨Z3017,(R Z6596 u35 35),Z3017,Z3017⟩⟩,⟨⟨Z671,Z4131,Z7539,Z671⟩,⟨(R u29 Z1503 29),(R (R Z4956 u76 76) u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6010,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3267,Z6754,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3582,Z6951,(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),Z4419,Z7744,(R Z1036 u88 88)⟩,⟨Z1832,Z5104,Z1832,Z1832⟩,⟨(R u49 Z2577 49),(R Z6260 u35 35),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z299,Z3799,Z7177,Z299⟩,⟨(R (R Z1223 u20 20) u56 56),Z4676,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2083,(R Z5417 u20 20),Z2083,Z2083⟩,⟨(R u120 Z2818 120),(R Z6482 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z502,Z4028,(R (R Z7342 u88 88) u128 128),Z502⟩,⟨Z1406,Z4831,Z1406,Z1406⟩,⟨Z2235,(R Z5711 u100 100),Z2235,Z2235⟩,⟨Z3044,Z6636,Z3044,Z3044⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z4166,(R Z7597 u35 35),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u93 Z1535 93),(R Z4978 u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),Z6058,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,Z6774,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,Z6833,(R u65 Z20 65)⟩,⟨(R Z904 u20 20),(R Z4286 u20 20),(R (R Z7643 u35 35) u88 88),(R Z904 u20 20)⟩,⟨(R u16 Z1616 16),(R Z5007 u76 76),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u49 Z2492 49),Z6114,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z179,Z3671,(R Z7003 u35 35),Z179⟩,⟨Z1102,Z4510,(R (R Z7781 u35 35) u128 128),Z1102⟩,⟨Z1947,Z5158,Z1947,Z1947⟩,⟨(R (R Z2652 u20 20) u60 60),Z6374,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z356,Z3875,Z7240,Z356⟩,⟨Z1328,(R Z4744 u76 76),Z1328,Z1328⟩,⟨Z2152,Z5476,Z2152,Z2152⟩,⟨(R u113 Z2928 113),(R Z6536 u35 35),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4074 u76 76),Z7371,(R (R Z560 u76 76) u79 79)⟩,⟨(R u124 Z1448 124),Z4903,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R Z2267 u60 60),Z5810,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6684,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z6858,(R u1 Z37 1)⟩,⟨Z936,Z4328,(R Z7680 u88 88),Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5040 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3713,Z7066,Z261⟩,⟨(R Z1145 u88 88),Z4548,Z7818,(R Z1145 u88 88)⟩,⟨Z1971,(R Z5340 u20 20),Z1971,Z1971⟩,⟨Z2731,Z6422,Z2731,Z2731⟩⟩,⟨⟨Z380,(R Z3973 u76 76),(R Z7259 u35 35),Z380⟩,⟨Z1356,Z4767,Z1356,Z1356⟩,⟨Z2177,(R Z5549 u100 100),Z2177,Z2177⟩,⟨(R u124 Z2983 124),(R Z6570 u35 35),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4101 u76 76),(R Z7513 u35 35),(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),(R (R Z4939 u20 20) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R Z5982 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3208 u128 128),Z6725,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3551,Z6896,(R u65 Z70 65)⟩,⟨Z986,Z4385,Z7725,Z986⟩,⟨(R Z1761 u100 100),(R Z5083 u20 20),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2549 113),Z6218,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z3758,(R Z7139 u35 35),Z286⟩,⟨Z1193,Z4618,Z1193,Z1193⟩,⟨(R u39 Z2032 39),(R (R Z5373 u20 20) u100 100),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2777,(R (R Z6458 u35 35) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z455,Z4002,(R Z7311 u35 35),Z455⟩,⟨Z1384,Z4806,Z1384,Z1384⟩,⟨(R Z2212 u47 47),Z5637,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3023 u60 60),Z6604,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z715,Z4138,Z7543,Z715⟩,⟨(R u29 Z1507 29),(R Z4961 u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),Z6020,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3289 u56 56) u60 60),Z6758,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R Z6971 u88 88),(R u65 Z127 65)⟩,⟨(R Z1040 u88 88),(R Z4430 u100 100),Z7754,(R Z1040 u88 88)⟩,⟨Z1836,Z5120,Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z6270,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3816,Z7181,(R u39 Z310 39)⟩,⟨(R u29 Z1255 29),Z4704,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2096 45),Z5432,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2831,(R (R Z6490 u88 88) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R Z507 u76 76),Z4046,(R Z7352 u128 128),(R Z507 u76 76)⟩,⟨Z1410,(R Z4849 u100 100),Z1410,Z1410⟩,⟨Z2239,Z5719,Z2239,Z2239⟩,⟨(R u124 Z3082 124),(R Z6652 u128 128),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4172,(R (R Z7604 u35 35) u128 128),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z4982 u76 76),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2420 109),(R Z6068 u35 35),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3352,(R Z6797 u35 35),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R Z6839 u35 35),(R u65 Z24 65)⟩,⟨Z921,(R Z4294 u20 20),(R (R Z7651 u88 88) u128 128),Z921⟩,⟨(R u16 Z1626 16),(R (R Z5014 u76 76) u100 100),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2502 49),Z6126,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3677,(R Z7015 u128 128),(R (R Z192 u76 76) u100 100)⟩,⟨Z1111,Z4520,(R (R Z7786 u35 35) u128 128),Z1111⟩,⟨Z1951,(R Z5313 u20 20),Z1951,Z1951⟩,⟨(R u120 Z2661 120),Z6390,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z360,Z3879,(R Z7247 u128 128),Z360⟩,⟨Z1333,(R Z4750 u76 76),Z1333,Z1333⟩,⟨Z2158,Z5502,Z2158,Z2158⟩,⟨Z2952,Z6544,Z2952,Z2952⟩⟩,⟨⟨(R Z564 u79 79),(R Z4080 u76 76),Z7378,(R Z564 u79 79)⟩,⟨(R u124 Z1457 124),(R Z4908 u76 76),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2274 124),Z5868,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3158,Z6696,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,Z6867,(R u1 Z42 1)⟩,⟨(R Z960 u20 20),Z4336,Z7689,(R Z960 u20 20)⟩,⟨Z1723,(R Z5046 u76 76),Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z6182,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3721,(R Z7106 u128 128),Z267⟩,⟨Z1149,(R Z4556 u100 100),(R Z7826 u128 128),Z1149⟩,⟨Z1975,(R Z5347 u20 20),Z1975,Z1975⟩,⟨(R Z2760 u56 56),Z6430,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3978,Z7266,(R (R Z400 u80 80) u88 88)⟩,⟨Z1360,(R Z4788 u20 20),Z1360,Z1360⟩,⟨Z2182,Z5579,Z2182,Z2182⟩,⟨(R u124 Z2987 124),(R Z6578 u35 35),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z581,(R Z4114 u76 76),Z7523,Z581⟩,⟨(R u93 Z1495 93),(R (R Z4943 u20 20) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z5994 u35 35),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u47 47),(R Z6736 u88 88),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,Z6907,(R u1 Z89 1)⟩,⟨Z1019,Z4395,(R Z7733 u35 35),Z1019⟩,⟨(R (R Z1812 u100 100) u103 103),Z5091,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),Z6238,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3765,(R Z7151 u128 128),Z290⟩,⟨(R Z1198 u88 88),Z4652,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,(R Z5383 u20 20),Z2041,Z2041⟩,⟨Z2787,(R Z6466 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z466,(R Z4010 u100 100),Z7328,Z466⟩,⟨Z1393,Z4815,Z1393,Z1393⟩,⟨Z2220,(R Z5666 u100 100),Z2220,Z2220⟩,⟨(R u124 Z3030 124),Z6614,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4148,Z7552,(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),(R Z4967 u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R Z6028 u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,(R Z6763 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R Z6975 u88 88),Z139⟩,⟨(R u29 Z1051 29),Z4450,(R Z7765 u128 128),(R u29 Z1051 29)⟩,⟨Z1871,Z5129,Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z6278,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3842,Z7185,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1287 93),Z4730,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z5441,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2872 120),(R Z6498 u35 35),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z512,(R Z4051 u76 76),Z7356,Z512⟩,⟨Z1414,Z4854,Z1414,Z1414⟩,⟨Z2243,Z5732,Z2243,Z2243⟩,⟨(R u124 Z3092 124),Z6660,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4187,Z7613,(R u16 Z790 16)⟩,⟨(R u29 Z1566 29),(R Z4991 u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2453 16),Z6078,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3359,(R Z6809 u35 35),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R Z6849 u35 35),(R u65 Z28 65)⟩,⟨Z925,(R Z4310 u20 20),(R (R Z7655 u35 35) u88 88),Z925⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5020 u76 76) u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),(R Z6136 u35 35),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,Z7022,(R u65 Z226 65)⟩,⟨Z1119,Z4531,(R (R Z7793 u35 35) u128 128),Z1119⟩,⟨Z1960,(R Z5318 u20 20),Z1960,Z1960⟩,⟨(R u124 Z2669 124),(R Z6404 u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u16 Z364 16),Z3883,Z7251,(R u16 Z364 16)⟩,⟨Z1344,Z4755,Z1344,Z1344⟩,⟨Z2162,Z5516,Z2162,Z2162⟩,⟨Z2965,Z6552,Z2965,Z2965⟩⟩,⟨⟨Z569,(R Z4086 u76 76),Z7390,Z569⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4912 u76 76),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2299 45),Z5960,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3180,Z6713,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,Z6876,(R u65 Z62 65)⟩,⟨Z969,Z4363,(R Z7697 u35 35),Z969⟩,⟨Z1734,(R Z5073 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6194,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z273,Z3729,(R Z7119 u35 35),Z273⟩,⟨Z1158,(R Z4584 u100 100),(R Z7836 u128 128),Z1158⟩,⟨(R u39 Z1993 39),(R Z5357 u20 20),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2768,Z6440,Z2768,Z2768⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3990,Z7272,(R (R Z404 u80 80) u88 88)⟩,⟨Z1368,(R Z4793 u20 20),Z1368,Z1368⟩,⟨Z2186,Z5601,Z2186,Z2186⟩,⟨Z2997,(R Z6586 u35 35),Z2997,Z2997⟩⟩,⟨⟨Z585,(R Z4119 u76 76),(R Z7533 u35 35),Z585⟩,⟨(R u93 Z1499 93),(R (R Z4950 u20 20) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6002,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3259 u128 128),Z6743,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R Z6920 u88 88),(R u1 Z100 1)⟩,⟨Z1029,Z4414,(R Z7738 u35 35),Z1029⟩,⟨(R Z1817 u103 103),Z5096,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6248 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z295,Z3793,Z7158,Z295⟩,⟨Z1204,Z4667,Z1204,Z1204⟩,⟨Z2071,(R Z5398 u20 20),Z2071,Z2071⟩,⟨Z2805,(R Z6474 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z478,Z4016,(R (R Z7334 u35 35) u88 88),Z478⟩,⟨Z1400,Z4825,Z1400,Z1400⟩,⟨Z2229,Z5693,Z2229,Z2229⟩,⟨(R u124 Z3034 124),(R Z6628 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4155,(R Z7587 u128 128),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1531 93),(R Z4972 u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),Z6046,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,(R Z6770 u35 35),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3632,(R Z6991 u128 128),Z159⟩,⟨(R u93 Z1082 93),Z4470,(R Z7771 u35 35),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z5142,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2615 113),Z6350,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3854,Z7207,(R (R Z348 u79 79) u103 103)⟩,⟨Z1304,(R (R Z4735 u20 20) u76 76),Z1304,Z1304⟩,⟨Z2133,(R Z5454 u100 100),Z2133,Z2133⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6506,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4062 u76 76),(R Z7363 u35 35),(R u15 Z519 15)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4861 u100 100),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2249,Z5738,Z2249,Z2249⟩,⟨(R (R u124 Z3099 124) u128 128),Z6668,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4260 u20 20),Z7625,(R u16 Z796 16)⟩,⟨(R u93 Z1580 93),(R Z4996 u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2472,Z6088,Z2472,Z2472⟩,⟨Z3378,(R Z6817 u128 128),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35744 ok35744)
