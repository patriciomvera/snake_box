import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s36022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529118) (lf 1044953872617767000) (lf 57349)) (node (lf 130303739125901) (lf 1117024659922944112) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614661) (lf 1130537656016338952) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 972874285931233292) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140924423) (lf 3391797) (lf 7969930297422576746566) (lf 1140924423)) (node (lf 64325255864341) (lf 98967589650476) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040730827) (lf 138003206242392) (lf 16040730827) (lf 16040730827)) (node (lf 68726792429613) (lf 129751902421006) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 172051) (lf 3162467) (lf 172051) (lf 172051)) (node (lf 12416639157) (lf 138552827412566) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 16846274670) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856689) (lf 130851816718356) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99517413499013) (lf 12080144436) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 7379562420672666271798) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 137453719142602) (lf 8560172030501967134728) (lf 137453719142602) (lf 137453719142602)) (node (lf 135805995245751) (lf 8707691955289546227748) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1597579) (lf 3326211) (lf 107764488110136) (lf 1597579)) (node (lf 1433647) (lf 900814488306286608) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 1130493676355878932) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257863) (lf 7969885229540465754124) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740152582155) (lf 3506497) (lf 9002983999846767853648) (lf 24740152582155)) (node (lf 134702591025301) (lf 117659421818926) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418185) (lf 1071957873766367259) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 7969732111551181389844) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782145171) (lf 3342703) (lf 118209782145171) (lf 118209782145171)) (node (lf 516123) (lf 6715425585324827770924) (lf 516123) (lf 516123)) (node (lf 1108004270019068102) (lf 6789041405042750504968) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16309182643) (lf 91269531746326) (lf 16309182643) (lf 16309182643))) (node (node (lf 8486322024707295297670) (lf 14362632278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 9150666024534118629430) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 8707908112678497615880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295481) (lf 118758262374436) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10000343173) (lf 3326223) (lf 8781695115361749106744) (lf 10000343173)) (node (lf 8781505959783715651750) (lf 1135006070465789968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860044872) (lf 6051198666989325418510) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1215980696489771014) (lf 3457353) (lf 9076897081329353392216) (lf 1215980696489771014)) (node (lf 65424633159703) (lf 105565330604086) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948557) (lf 16845930564) (lf 16174948557) (lf 16174948557)) (node (lf 69826438291503) (lf 7231952420594004721684) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261038683465875464) (lf 3219847) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575917) (lf 8264961095818015064110) (lf 4362575917) (lf 4362575917)) (node (lf 794713) (lf 81372987424776) (lf 794713) (lf 794713)) (node (lf 136905641205941) (lf 7969885235038023893014) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15637717129) (lf 16913031292) (lf 15637717129) (lf 15637717129)) (node (lf 98531217821732469624815622) (lf 9371864833728054919240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 6124985642184786214924) (lf 1925349) (lf 1925349)) (node (lf 136905641238745) (lf 101166210285606) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 8707800059272789360708) (lf 2617368583)) (node (lf 1466419) (lf 1080973869248479248) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 1130531060825522212) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 90169483231246) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10035389073414974177288) (lf 3473751) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1089988771729391762) (lf 16846028880) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974385) (lf 108861583835156) (lf 1974385) (lf 1974385))) (node (node (lf 1368227) (lf 548880) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 9372080992216517935150) (lf 4228309039) (lf 4228309039)) (node (lf 761939) (lf 828759097586679816) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 7231871364596804927524) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11611234443) (lf 1144021519950659638) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 9372081028500401651824) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 792723703766220812) (lf 7852597349) (lf 7852597349)) (node (lf 2056427) (lf 1107986675215024184) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457101795695841518534718) (lf 1108013063494090856) (lf 77978150488493595035746308)) (node (lf 103915728511117) (lf 12214255632) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013063) (lf 96766418706444) (lf 119311039013063) (lf 119311039013063)) (node (lf 1892455) (lf 7231952416195958210572) (lf 1892455) (lf 1892455))) (node (node (lf 13490004103) (lf 3359031) (lf 8560262136579375169606) (lf 13490004103)) (node (lf 93091568025198314593337364) (lf 112161729380396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040730767) (lf 134152230699035) (lf 16040730767) (lf 16040730767)) (node (lf 110016382146554406048989228) (lf 6789077440436839301140) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10000416900) (lf 3309923) (lf 10000416900) (lf 10000416900)) (node (lf 16711622839) (lf 138553498501216) (lf 16711622839) (lf 16711622839)) (node (lf 103367511405016791359471638) (lf 5460866824533992112136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587504) (lf 792723704437309462) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1368103) (lf 13087719478) (lf 1368103) (lf 1368103)) (node (lf 12953575609) (lf 7527172402059630149686) (lf 12953575609) (lf 12953575609)) (node (lf 8389402717) (lf 107761266884616) (lf 8389402717) (lf 8389402717)) (node (lf 135805189939383) (lf 101166076067876) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1089541) (lf 3482023) (lf 8781541992974418231352) (lf 1089541)) (node (lf 11142328850567594852390) (lf 1135001672419213328) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7969930299079227113608) (lf 1130504671472320532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 9076734909961325903884) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3195205) (lf 9076843033735778336848) (lf 42334217707533)) (node (lf 6936804533563976614036) (lf 138550143057966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843418129) (lf 16845832248) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127393965) (lf 7231871355800711905300) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145159) (lf 3457393) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 7527172396562072010796) (lf 1548467) (lf 1548467)) (node (lf 1108003719927611542) (lf 9076437670186895654920) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329415221) (lf 1044931880640380950) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15637733541) (lf 15033720928) (lf 15637733541) (lf 15637733541)) (node (lf 97926681079912863791333380) (lf 7527172407557188288576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 129751499767816) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528305946681) (lf 129753378816036) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 11074117765) (lf 3490065) (lf 129754720993336) (lf 11074117765)) (node (lf 8781505959233624260750) (lf 918834384642424848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 42336231399437) (lf 1130512368188047382) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 6051207674188580175886) (lf 16175145191) (lf 16175145191))) (node (node (lf 11745222795) (lf 3539277) (lf 130857453863016) (lf 11745222795)) (node (lf 93696104703966975552176150) (lf 123157516910646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556937) (lf 1130522267014070342) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 8560117993903508357140) (lf 16175194347) (lf 16175194347))) (node (node (lf 1261056277933621256) (lf 3441021) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8389107757) (lf 7379562416274619760686) (lf 8389107757) (lf 8389107757)) (node (lf 8120967257) (lf 6789077433839769534472) (lf 8120967257) (lf 8120967257)) (node (lf 1135043461982863540) (lf 8560226081394077073430) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15637880969) (lf 17047249022) (lf 15637880969) (lf 15637880969)) (node (lf 13490512007) (lf 9371954905720602493000) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 7305577262904345001996) (lf 1925351) (lf 1925351)) (node (lf 1121531563521933496) (lf 108862791794726) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 8560262135479863541828) (lf 4765048839)) (node (lf 12282405043) (lf 1080976068271767568) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 1130504672680280102) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 7674674275065304383502) (lf 15906726091) (lf 15906726091))) (node (node (lf 1204243) (lf 3391835) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 136352864600136) (lf 1515577) (lf 1515577)) (node (lf 5973254165) (lf 1130537661385048152) (lf 5973254165) (lf 5973254165)) (node (lf 62129722695761) (lf 9002947938064399990804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29140078338053) (lf 109964249595920) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575599) (lf 9150404814656219037748) (lf 12953575599) (lf 12953575599)) (node (lf 778315) (lf 972874285662797832) (lf 778315) (lf 778315)) (node (lf 113038991888536552793096246) (lf 91270471270436) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1417261) (lf 1080969474624847936) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 96766150270984) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 7969732107153134878732) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050675216444) (lf 972885283463430212) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1335429) (lf 140204511772862) (lf 16376004724) (lf 1335429)) (node (lf 130303739076749) (lf 14362001424) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 1130537656284774412) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 8707691942095406694412) (lf 7047274535) (lf 7047274535))) (node (node (lf 80396297311661228071944203) (lf 3359035) (lf 8707908146763358076998) (lf 80396297311661228071944203)) (node (lf 101716973740181) (lf 136350985551916) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040648847) (lf 2056368) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639757) (lf 8559964871516177481748) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 3228009) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 139654083887216) (lf 16711688377) (lf 16711688377)) (node (lf 119311441748119) (lf 792710509358055432) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085497268139327664) (lf 7969732112650693017622) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10847144907794593103878) (lf 13423108168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953526449) (lf 9150485880549023481910) (lf 12953526449) (lf 12953526449)) (node (lf 15101305037) (lf 108860778528776) (lf 15101305037) (lf 15101305037)) (node (lf 9150697582724241866934) (lf 107763145932836) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 8707800052675719594040) (lf 4630585349)) (node (lf 97318524510375) (lf 1080959575597105168) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 1130522263658627092) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 9076770938758344933388) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 94567463469188) (lf 3162439) (lf 134154378182736) (lf 94567463469188)) (node (lf 9002857884217955877012) (lf 109963242962996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192721) (lf 1130517868833275972) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368015970476) (lf 828759098391986196) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5972877333) (lf 3277175) (lf 5972877333) (lf 5972877333)) (node (lf 1564843) (lf 9150548925446248644652) (lf 1564843) (lf 1564843)) (node (lf 8120901719) (lf 6789068426640514777096) (lf 8120901719) (lf 8120901719)) (node (lf 8121131061) (lf 7674674279463350894614) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416508041) (lf 16107462768) (lf 12416508041) (lf 12416508041)) (node (lf 1026932878649893058) (lf 9371846814931498893376) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101305041) (lf 5460875833932270125068) (lf 15101305041) (lf 15101305041)) (node (lf 13872496543862660726840) (lf 936845490657034278) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 135252279214136) (lf 13221798021)) (node (lf 12953460911) (lf 1144014369366392848) (lf 12953460911) (lf 12953460911)) (node (lf 59928820162573) (lf 1130533258909286422) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 6789140487533087719438) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171591) (lf 3293521) (lf 130857722298476) (lf 1171591)) (node (lf 135802505339063) (lf 139650191573046) (lf 135802505339063) (lf 135802505339063)) (node (lf 1080987069898653896) (lf 1130537660177088582) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203907735727) (lf 7674728321559367811092) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1564823) (lf 3359103) (lf 1564823) (lf 1564823)) (node (lf 12685058221) (lf 9150503890549486485550) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043081) (lf 7969669054559328321544) (lf 136903762043081) (lf 136903762043081)) (node (lf 2023543) (lf 8707908120375079010326) (lf 2023543) (lf 2023543))) (node (node (lf 1044936279761125512) (lf 1116991674574110772) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 9372081006510169096264) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891)) (node (lf 1121530463204868280) (lf 129753513033766) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 13355786375) (lf 3506477) (lf 8707908145663846449220) (lf 13355786375)) (node (lf 16308953267) (lf 1144037459110920208) (lf 16308953267) (lf 16308953267)) (node (lf 130306960629901) (lf 1130534359494672422) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 7969876223440722624526) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 123158993305676) (lf 4362543159) (lf 4362543159)) (node (lf 12544308438262711205908) (lf 1130533264412213352) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1657386792527921232) (lf 9002983966861419020308) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 10773348923200854310916) (lf 136350381572112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564855) (lf 7896107282434980642868) (lf 1564855) (lf 1564855)) (node (lf 614427) (lf 7305739390291907379208) (lf 614427) (lf 614427)) (node (lf 140204444672231) (lf 972874287541846052) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11068532857727317475340) (lf 963880284506996808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259970569) (lf 891787497707888648) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 90169349013516) (lf 6778560549) (lf 6778560549)) (node (lf 1139548161054703836) (lf 1044943977013116998) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 7969876246530466807864) (lf 1335431)) (node (lf 8707655931444491223180) (lf 16912449552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906181) (lf 1130522263255973902) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798631) (lf 7969876222341210996748) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3375425) (lf 135253218738246) (lf 13624270987)) (node (lf 134702322573461) (lf 100067235512366) (lf 134702322573461) (lf 134702322573461)) (node (lf 130855843971214) (lf 1130522266074546232) (lf 130855843971214) (lf 130855843971214)) (node (lf 132507057823949) (lf 792723704303091732) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5838921751) (lf 3539307) (lf 5838921751) (lf 5838921751)) (node (lf 499755) (lf 7895990184446622285868) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 8559919828922833928200) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 9076536757075279380502) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745419399) (lf 13691543628) (lf 11745419399) (lf 11745419399)) (node (lf 614467) (lf 9371864823832450269238) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 9076734907762302648328) (lf 6510338135) (lf 6510338135)) (node (lf 66528440393833) (lf 114360215797796) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483200005) (lf 3358987) (lf 8560262128882793775160) (lf 2483200005)) (node (lf 131403519221903) (lf 864790088797028368) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 1130538756333289492) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205487820872) (lf 129751768203276) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112161729912964) (lf 3293511) (lf 9076843038133824847960) (lf 112161729912964)) (node (lf 31339772698647) (lf 131953475846196) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716473473078722576) (lf 1130534361507938372) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826572574827) (lf 972874286468104212) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3825377289) (lf 3424633) (lf 3825377289) (lf 3825377289)) (node (lf 2056363) (lf 7084369475098456277038) (lf 2056363) (lf 2056363)) (node (lf 5973401673) (lf 7969660047360073564168) (lf 5973401673) (lf 5973401673)) (node (lf 136905641320629) (lf 7674728322658879438870) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11879620745) (lf 16643981379) (lf 11879620745) (lf 11879620745)) (node (lf 1026932878448541828) (lf 7896125307828606435400) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876645) (lf 9076437672385918910476) (lf 876645) (lf 876645)) (node (lf 136905775554745) (lf 7305739406784581795878) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 8707755023276515573828) (lf 1543577607)) (node (lf 16174686381) (lf 1135012667535654928) (lf 16174686381) (lf 16174686381)) (node (lf 100344827885064449117683724) (lf 16845553686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 8560027918612425900046) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 44531361898509) (lf 3490133) (lf 135256305746036) (lf 44531361898509)) (node (lf 135801968418967) (lf 131954281152576) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839151123) (lf 1130531063778312272) (lf 5839151123) (lf 5839151123)) (node (lf 17114718439) (lf 107762072190996) (lf 17114718439) (lf 17114718439))) (node (node (lf 1835200) (lf 3473791) (lf 1835200) (lf 1835200)) (node (lf 1564735) (lf 9371954891426951331886) (lf 1564735) (lf 1564735)) (node (lf 136354006221000) (lf 7969732104954111623176) (lf 136354006221000) (lf 136354006221000)) (node (lf 69827109511271) (lf 134150485868566) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 3154485291) (lf 1080963973643788342) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 9298276018015710412876) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 6789077436038792790028) (lf 1990819) (lf 1990819)) (node (lf 1007723) (lf 936849889374634040) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11208417415) (lf 3440943) (lf 129755526299716) (lf 11208417415)) (node (lf 31339638579237) (lf 1135043453861691408) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 138001058758712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722662989) (lf 114358739402766) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14161436819) (lf 3473761) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 139651667968076) (lf 66524816023605) (lf 66524816023605)) (node (lf 1761367) (lf 1130537662727225452) (lf 1761367) (lf 1761367)) (node (lf 132507192074449) (lf 8781695095570539806740) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15369347237) (lf 11678277678) (lf 15369347237) (lf 15369347237)) (node (lf 2089151) (lf 9371846808334429126708) (lf 2089151) (lf 2089151)) (node (lf 2056413) (lf 101164197019656) (lf 2056413) (lf 2056413)) (node (lf 136905775440055) (lf 7231952429390097743908) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 97318390292621) (lf 1080976073842098252) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745161) (lf 1130522262853320712) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 828759097855115276) (lf 15638241445) (lf 15638241445)) (node (lf 9335178535360133824700) (lf 1062963873080770640) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544902529086) (lf 1062968271127281752) (lf 155653)) (node (lf 103915728511141) (lf 11543085072) (lf 103915728511141) (lf 103915728511141)) (node (lf 119310502125765) (lf 1130538755527983112) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 1044931879969292300) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140924421) (lf 3424565) (lf 8560226107782356140102) (lf 1140924421)) (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415695) (lf 138004279984232) (lf 14027415695) (lf 14027415695)) (node (lf 59930162339885) (lf 130851414065166) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3556941829) (lf 3195235) (lf 3556941829) (lf 3556941829)) (node (lf 136901614297269) (lf 139652339056726) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038939215151174) (lf 1130538762775740532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057660081) (lf 134150351650836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 7527136373262611120182) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810525) (lf 8707745983091911983112) (lf 1810525) (lf 1810525)) (node (lf 140204310323415) (lf 8781478931584518651940) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1335443) (lf 3350935) (lf 7674737348549831868472) (lf 1335443)) (node (lf 61026049810471) (lf 918828887084204048) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 1130494775867523092) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257831) (lf 108861046964236) (lf 15638257831) (lf 15638257831))) (node (node (lf 42332338626571) (lf 3522881) (lf 118761215164496) (lf 42332338626571)) (node (lf 103915996881045) (lf 123156980039726) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535388905489) (lf 1130534360702631992) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 8560027921910960783380) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12282159239) (lf 3375473) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 7527091331768779194412) (lf 417835) (lf 417835)) (node (lf 972895731106496662) (lf 7674485120582419595272) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9224480056519836713138) (lf 828759098526203926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879637157) (lf 14362001475) (lf 11879637157) (lf 11879637157)) (node (lf 1728707) (lf 9298239977124063477814) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 9003056017858387312648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440164409) (lf 8781695104366632828964) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 11074084997) (lf 3408145) (lf 9003056044246666379320) (lf 11074084997)) (node (lf 8781442908838841073806) (lf 1144013269854748688) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921925) (lf 138000521674774) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605860028488) (lf 792714907807285262) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1215997189231337482) (lf 3391821) (lf 134154915053656) (lf 1215997189231337482)) (node (lf 93694038668630720082395158) (lf 109963377180726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206729) (lf 936857579513495579) (lf 15101206729) (lf 15101206729)) (node (lf 13503521126143666995246) (lf 7305739396888977145876) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1261056275651919880) (lf 3375485) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8389140541) (lf 9150404811357684154414) (lf 8389140541) (lf 8389140541)) (node (lf 729161) (lf 6051207670890045292552) (lf 729161) (lf 729161)) (node (lf 139104664461493) (lf 8781541974282720559126) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416589961) (lf 17046683683) (lf 12416589961) (lf 12416589961)) (node (lf 12027736550504384708614) (lf 8265105225299742343240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990885) (lf 792714907673067532) (lf 1990885) (lf 1990885)) (node (lf 136905641107641) (lf 7674728331454972461094) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 9002947964452679057476) (lf 4764852231)) (node (lf 3691421747) (lf 1117002666804314128) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 16845668388) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 936845489046421518) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023080250851340) (lf 3490135) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076626847213796245654) (lf 117661166649416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852417093) (lf 1130531064315183192) (lf 7852417093) (lf 7852417093)) (node (lf 62129856946281) (lf 7969930269934786052116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1400995) (lf 1597456) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 7084369478396991160372) (lf 8523341879) (lf 8523341879)) (node (lf 761931) (lf 882802293115224072) (lf 761931) (lf 761931)) (node (lf 69826975260727) (lf 7305658340891777351716) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15772000427) (lf 900825489529700416) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 1130484879457419272) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181)) (node (lf 2072701) (lf 12349472824) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1106053) (lf 140204310388927) (lf 15570698344) (lf 1106053)) (node (lf 130304812916909) (lf 12885426192) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455614601) (lf 828739301008433164) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 7305739392490930634764) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490004101) (lf 3408183) (lf 8781623065464292442182) (lf 13490004101)) (node (lf 93091568025196665124454420) (lf 117659287601196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16040681671) (lf 138005085290612) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091627) (lf 7231799298206673846292) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12080816274) (lf 3342691) (lf 12080816274) (lf 12080816274)) (node (lf 12953526453) (lf 139653010145376) (lf 12953526453) (lf 12953526453)) (node (lf 103367511432038939215052822) (lf 5534653800828964536328) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8892402629997261095088) (lf 6789140491931134230550) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 30239724199943) (lf 12886237248) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575601) (lf 7896107283534492270646) (lf 12953575601) (lf 12953575601)) (node (lf 761933) (lf 7674737322161552801800) (lf 761933) (lf 761933)) (node (lf 9372063017957968363734) (lf 7305793448880598712356) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 872488965) (lf 3514795) (lf 108863999754296) (lf 872488965)) (node (lf 11142328842320922066958) (lf 1144008871808172048) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8560226109437932765320) (lf 1130511268542185492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 114358605185036) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797105876965343236) (lf 3227973) (lf 127557308317776) (lf 9887797105876965343236)) (node (lf 9002857885867424759972) (lf 139649654702126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192777) (lf 891820483057057819) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 7674593213570546450452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963870385950048390) (lf 3482023) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 78074452492296) (lf 1777753) (lf 1777753)) (node (lf 8389599349) (lf 11812388886) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416589991) (lf 15033172035) (lf 12416589991) (lf 12416589991)) (node (lf 125907840344261) (lf 8855337980866691924032) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401323098192) (lf 130851011411976) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 66527500640313) (lf 135250937036836) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 13221601413) (lf 3522833) (lf 130854232637496) (lf 13221601413)) (node (lf 11879702701) (lf 1008906378532012048) (lf 11879702701) (lf 11879702701)) (node (lf 59928551710733) (lf 1130517865746268182) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712016103) (lf 82472901722126) (lf 16712016103) (lf 16712016103))) (node (node (lf 1171595) (lf 3178833) (lf 9076897090125446414440) (lf 1171595)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579145) (lf 1130531063107223622) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 9002839851673342902292) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 221203) (lf 3473789) (lf 221203) (lf 221203)) (node (lf 12953559221) (lf 8855301942174068244526) (lf 12953559221) (lf 12953559221)) (node (lf 8120901705) (lf 7231799291609604079624) (lf 8120901705) (lf 8120901705)) (node (lf 1117027414004498612) (lf 8707800033984021921814) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 828759099600830600) (lf 864785697394393132) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503909063) (lf 9150666034429723279432) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 7674512144379207122956) (lf 1990887) (lf 1990887)) (node (lf 1121531563521802424) (lf 114360350015526) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 9597689991) (lf 3375405) (lf 8707836088069808390212) (lf 9597689991)) (node (lf 12148170899) (lf 1117004865827602448) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1130511269750145062) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 8560117990604973473806) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 3440987) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 138551887888456) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852302357) (lf 1130538760896692312) (lf 7852302357) (lf 7852302357)) (node (lf 13577312605488510992464) (lf 114359142055956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 55528894341157) (lf 112155286855696) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581247) (lf 7379562419573154644020) (lf 1581247) (lf 1581247)) (node (lf 778267) (lf 1044931879700856840) (lf 778267) (lf 778267)) (node (lf 140204444672243) (lf 828759099465728036) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 59926403915789) (lf 1116998271643877440) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 138000521560072) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 8560027917512914272268) (lf 7315693605) (lf 7315693605)) (node (lf 14020088513050138345532) (lf 13154779204) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1597573) (lf 140204511707326) (lf 16510222454) (lf 1597573)) (node (lf 130304812884109) (lf 15033171984) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311039013061) (lf 16845471756) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 101164465455116) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3391803) (lf 127556637229126) (lf 9597722763)) (node (lf 134702591025331) (lf 138550008840236) (lf 134702591025331) (lf 134702591025331)) (node (lf 130855844004038) (lf 1130511270958104632) (lf 130855844004038) (lf 130855844004038)) (node (lf 139104127639725) (lf 9076473705580984451092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3691175955) (lf 3309929) (lf 3691175955) (lf 3691175955)) (node (lf 1116998273120780468) (lf 138555109113976) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804250415303) (lf 6789032397843495747592) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913395) (lf 8560027923010472411158) (lf 7986913395) (lf 7986913395))) (node (node (lf 10847144912192639614982) (lf 13422362691) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 869299194305118384) (lf 9298059833138968330294) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16980386013) (lf 7969930263337716285448) (lf 16980386013) (lf 16980386013)) (node (lf 9372063017957162926262) (lf 7969885242734605287460) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 9002947957855609290808) (lf 1409392645)) (node (lf 97318524510351) (lf 1116988373152940048) (lf 97318524510351) (lf 97318524510351)) (node (lf 7181279307) (lf 1130533258775068692) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 118756651761676) (lf 1908841) (lf 1908841))) (node (node (lf 112159649513604) (lf 3211591) (lf 135253889826896) (lf 112159649513604)) (node (lf 9002857885867424645268) (lf 112162266251316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078755400) (lf 1130522266879852612) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298226494919463764140) (lf 882802293920530452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3825393673) (lf 3342711) (lf 3825393673) (lf 3825393673)) (node (lf 2056383) (lf 9371909854331165917228) (lf 2056383) (lf 2056383)) (node (lf 729175) (lf 7231790284410349322248) (lf 729175) (lf 729175)) (node (lf 8389566565) (lf 7969822184643240591382) (lf 8389566565) (lf 8389566565))) (node (node (lf 15637880999) (lf 16107044931) (lf 15637880999) (lf 15637880999)) (node (lf 918844288368394372) (lf 8855355995265201438784) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101272273) (lf 6051171644292049518604) (lf 15101272273) (lf 15101272273)) (node (lf 13872496542763149099064) (lf 972874287676063782) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 7674737355146901635140) (lf 7231862348606289805445)) (node (lf 16174686383) (lf 900825483422728208) (lf 16174686383) (lf 16174686383)) (node (lf 59928551661581) (lf 1130534358420930582) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 7231862345302922264590) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11745222791) (lf 3375445) (lf 134156257230956) (lf 11745222791)) (node (lf 101717107859607) (lf 109964048269376) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 1130538759688732742) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 7969876226739257507860) (lf 16175194287) (lf 16175194287))) (node (node (lf 1564815) (lf 3383707) (lf 1564815) (lf 1564815)) (node (lf 16980091061) (lf 9371864819434403758126) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930377) (lf 8559964864919107715080) (lf 136904298930377) (lf 136904298930377)) (node (lf 69827109511283) (lf 127553416003606) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1044936280432230536) (lf 864791194952532022) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 44535120453701) (lf 9371909871923351961676) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 9002677717688710758412) (lf 1925315) (lf 1925315)) (node (lf 1024123) (lf 135251071254566) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3522861) (lf 9003056050843736145988) (lf 10134610055)) (node (lf 16308920467) (lf 1117024657037197328) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 1130537658029604902) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 7969930266636251168782) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 131955086458956) (lf 66524816023607) (lf 66524816023607)) (node (lf 12544308436063285182484) (lf 1130538761970434152) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 132507192107241) (lf 9076770943156391444500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10773348927598900822020) (lf 11544059948) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325175) (lf 8855337974269622157364) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608356753915930) (lf 7674674271766769500168) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204444672215) (lf 1044931881579905060) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 11068532865973856059404) (lf 1080973874818842696) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333810761) (lf 1130512367248523272) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 6789149493632830849036) (lf 15906709733) (lf 15906709733)) (node (lf 1139548161054703804) (lf 13288996934) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 8560172056890246201400) (lf 1597575)) (node (lf 8707709976289488486540) (lf 17046683664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502109321) (lf 16845488142) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 8560172032700990390284) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3408193) (lf 8560262142076933308496) (lf 13624500363)) (node (lf 103916265447589) (lf 105564793733166) (lf 103916265447589) (lf 103916265447589)) (node (lf 130855441318030) (lf 1130531062167699512) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823917) (lf 6789140490831622602772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10256777044238822162438) (lf 3244397) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499739) (lf 8855220876281263800364) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 9076428662987640897544) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 90170020102166) (lf 16443662515) (lf 16443662515))) (node (node (lf 15503646887) (lf 13690830915) (lf 15503646887) (lf 15503646887)) (node (lf 680003) (lf 8855401025763917086774) (lf 680003) (lf 680003)) (node (lf 8523620447) (lf 114358336749576) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393817) (lf 8560262117887677497380) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 9002983986652628320312) (lf 4630683653)) (node (lf 131403384971407) (lf 900818886352863248) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758980235) (lf 9932333076) (lf 13758980235) (lf 13758980235)) (node (lf 13282196226605860044900) (lf 130851279847436) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1171471) (lf 3342663) (lf 127557845188696) (lf 1171471)) (node (lf 65424767508519) (lf 136351522422836) (lf 65424767508519) (lf 65424767508519)) (node (lf 101553901350691461164236816) (lf 1130537660042870852) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826572574823) (lf 1044931880506163220) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5972860937) (lf 3449251) (lf 5972860937) (lf 5972860937)) (node (lf 1126004373065187498) (lf 7379517380278345973806) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8120901719) (lf 8559955857719852957704) (lf 8120901719) (lf 8120901719)) (node (lf 139104664576181) (lf 8560172038198548529174) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15637815461) (lf 16644595832) (lf 15637815461) (lf 15637815461)) (node (lf 1630279) (lf 8855355999663247949896) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 78074720927756) (lf 876647) (lf 876647)) (node (lf 136905775456473) (lf 7674674288259443916838) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 108864805060676) (lf 2617319431)) (node (lf 132504104607917) (lf 1144019866924613648) (lf 132504104607917) (lf 132504104607917)) (node (lf 100344827939109294114947084) (lf 96768029392923) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081641) (lf 8781388847497343172622) (lf 16712081641) (lf 16712081641))) (node (node (lf 44531361898505) (lf 3539285) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968320663) (lf 136352327729216) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 1130533262801600592) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 7674737328758622568468) (lf 16040911023) (lf 16040911023))) (node (node (lf 303139) (lf 3506559) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 9298239972726016966702) (lf 4362592311) (lf 4362592311)) (node (lf 1117015867454570696) (lf 90169080578056) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69827109511255) (lf 135249997512726) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3020251147) (lf 1116992774085738550) (lf 3020251147) (lf 3020251147)) (node (lf 48933703852103) (lf 9372081008709192351820) (lf 48933703852103) (lf 48933703852103)) (node (lf 8929278100447367282850) (lf 7969669056758351577100) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2072827) (lf 972878686393663544) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 130855037943876) (lf 13355901063)) (node (lf 64325255864371) (lf 1144050653250650128) (lf 64325255864371) (lf 64325255864371)) (node (lf 8707854107422429315212) (lf 138001864065092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 8560262105793049591822) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 945853788350218387) (lf 3490145) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8120639541) (lf 123159664394326) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254343) (lf 16846258284) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192074417) (lf 9003056024455457079316) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12148056197) (lf 11677491246) (lf 12148056197) (lf 12148056197)) (node (lf 1581121) (lf 7896125296833490157620) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 7305793433487435923464) (lf 1728715) (lf 1728715)) (node (lf 136905775308983) (lf 7305739405685070168100) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 130304007577771) (lf 1117004868713644108) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135164195684672269221896) (lf 1130531058946473992) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 882802293383659532) (lf 16443613413) (lf 16443613413)) (node (lf 2089087) (lf 1071971072335528016) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90119) (lf 14093884496544902398014) (lf 1108004267401068632) (lf 90119)) (node (lf 97318390243469) (lf 11677319184) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 9127026696) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 1107982274752593932) (lf 15369543845) (lf 15369543845))) (node (node (lf 4899086345) (lf 3506485) (lf 8707800060372300988486) (lf 4899086345)) (node (lf 93089501971846011145191444) (lf 105564659515436) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040730823) (lf 138004548419692) (lf 16040730823) (lf 16040730823)) (node (lf 68726792233005) (lf 135249460641806) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 434197) (lf 3228003) (lf 434197) (lf 434197)) (node (lf 12953526455) (lf 131956428636256) (lf 12953526455) (lf 12953526455)) (node (lf 103366625961301253300994070) (lf 16846323828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132506789224625) (lf 135249863294996) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 125906229436549) (lf 12215148598) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028280) (lf 9150449851752004452406) (lf 175926223028280) (lf 175926223028280)) (node (lf 794717) (lf 9002893888271801679880) (lf 794717) (lf 794717)) (node (lf 140204310323383) (lf 9002839860469435924516) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7969885253729721565240) (lf 1597587)) (node (lf 61026049777679) (lf 1080958476085461008) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 138000521658388) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 7969930265536739541004) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740152582149) (lf 3547567) (lf 8707908152260916215888) (lf 24740152582149)) (node (lf 134702859460757) (lf 131953073193006) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192781) (lf 1130537659237564472) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 90169885884436) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429642887) (lf 3408241) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558540946620442) (lf 7527136367765052981292) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108004270019068054) (lf 7969633025762309292040) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2007157) (lf 891809493309505558) (lf 2007157) (lf 2007157))) (node (node (lf 12416508069) (lf 14362894422) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 9372026953419035902006) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 9076842994153359736840) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528306077785) (lf 9076843009546522525732) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221568645) (lf 3440913) (lf 9076843020541638803512) (lf 13221568645)) (node (lf 8781505959783715651726) (lf 864791188308672528) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162635) (lf 1130504671606538262) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803303) (lf 7674512145478718750734) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1215997189231337478) (lf 3457357) (lf 135254426697816) (lf 1215997189231337478)) (node (lf 93696104730989123407855654) (lf 112162400469046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16174948553) (lf 1130517868967493702) (lf 16174948553) (lf 16174948553)) (node (lf 13503584176538450182190) (lf 7674674278363839266836) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1261056277933637652) (lf 3391869) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094074925) (lf 9297978763947629002798) (lf 4094074925) (lf 4094074925)) (node (lf 991321) (lf 6124994647185017716744) (lf 991321) (lf 991321)) (node (lf 1135043461982863588) (lf 108861718052886) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15637881009) (lf 17046986878) (lf 15637881009) (lf 15637881009)) (node (lf 14430052551) (lf 9150548940839411433544) (lf 14430052551) (lf 14430052551)) (node (lf 1876163) (lf 6789068428839538032652) (lf 1876163) (lf 1876163)) (node (lf 136904835801273) (lf 107763280150566) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 9076734940747651481668) (lf 2617434119)) (node (lf 3557187603) (lf 1135017065582231568) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323589) (lf 138000521805862) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133265261412394) (lf 972874286065451022) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1225023080250851336) (lf 3539287) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651826838) (lf 123158724870216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241853509) (lf 1130533263338471512) (lf 6241853509) (lf 6241853509)) (node (lf 62129856946257) (lf 8560226080294565445652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1466531) (lf 107214061027344) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 7527091336166825705524) (lf 8523341871) (lf 8523341871)) (node (lf 761883) (lf 891809492369981448) (lf 761883) (lf 761883)) (node (lf 69826975162423) (lf 7969741127546529169444) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 11745452171) (lf 918839888039215168) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 1130485978969063432) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 7231862344203410636812) (lf 7047258149) (lf 7047258149)) (node (lf 14020088513050675347548) (lf 891820490170613828) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138821) (lf 140204511772910) (lf 15839133804) (lf 1138821)) (node (lf 130304007577741) (lf 13422362640) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906183) (lf 1130504670935449612) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 7674674273965792755724) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960357789828) (lf 3424567) (lf 9002983994349209714758) (lf 109960357789828)) (node (lf 93091568025198314593222676) (lf 123156845821996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 13624729743) (lf 138005219508342) (lf 13624729743) (lf 13624729743)) (node (lf 132507057873101) (lf 7674521155976508391444) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 98966046916740) (lf 3178857) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184565) (lf 136355548954736) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311441748167) (lf 6051162634893771505672) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919390896) (lf 7231862349700968775702) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 56628540203047) (lf 12885450816) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559225) (lf 8265042165009354391606) (lf 12953559225) (lf 12953559225)) (node (lf 1024093) (lf 7969885227341442498568) (lf 1024093) (lf 1024093)) (node (lf 9372063017957968363702) (lf 7969876235535350530084) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 7969930289725995352120) (lf 1409359877)) (node (lf 11142328850567594852366) (lf 864786790262095888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8560262142083443769480) (lf 1130512368053829652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 8560262104693537964044) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 3293509) (lf 129756331606096) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 100067638165556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 1130512371275055172) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 8560036929110215540756) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1543675913) (lf 3424627) (lf 1543675913) (lf 1543675913)) (node (lf 2056381) (lf 9371864818334892130348) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 5534689829625983565832) (lf 6510288983) (lf 6510288983)) (node (lf 68727597867061) (lf 7231952421693516349462) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11879637129) (lf 15033983072) (lf 11879637129) (lf 11879637129)) (node (lf 112713432342661) (lf 9150485886046581620800) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961617) (lf 134149546344456) (lf 123709890961617) (lf 123709890961617)) (node (lf 13872496543863466164312) (lf 828759099599945766) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074183301) (lf 3391763) (lf 9076897063737167347768) (lf 11074183301)) (node (lf 106114751783085) (lf 1116992771199516688) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 1130522263792844822) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 6125057700878335901710) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745222795) (lf 3211601) (lf 134155988795496) (lf 11745222795)) (node (lf 101717107957911) (lf 136351656640566) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 1130533262130511942) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 101165002326036) (lf 16175194343) (lf 16175194343))) (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 9371810776238875213870) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509769) (lf 7305586267904576503816) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 114359276273686) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1044936280432230564) (lf 918841537910636588) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14430036103) (lf 9298276015816687157320) (lf 14430036103) (lf 14430036103)) (node (lf 1892547) (lf 7969660049559096819724) (lf 1892547) (lf 1892547)) (node (lf 9187586568371679461560) (lf 8781623047872106397734) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 9002983993249698086980) (lf 10134560903)) (node (lf 16308936883) (lf 1135019264605519888) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 1130512369261789222) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 101164599672846) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 3490139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825655861) (lf 139651399532616) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711205956) (lf 14496235547) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1657386792662171728) (lf 8560262109091584475156) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10773132750418740527108) (lf 112163272884240) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114341567) (lf 9150449850652492824628) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 11812274184) (lf 680011) (lf 680011)) (node (lf 136905775538391) (lf 882802294994272292) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11068316684945203691532) (lf 918844280247222339) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745221) (lf 1130504670667014152) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 8781388846397831544844) (lf 7852564549) (lf 7852564549)) (node (lf 114852565098911132447113276) (lf 936857585956028486) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138823) (lf 1148555360443678910) (lf 7305793459875714990136) (lf 1138823)) (node (lf 6936768500368374268044) (lf 16107044880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 138000521609230) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 7305793435686459179020) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3522875) (lf 129755660517446) (lf 11476770955)) (node (lf 99517816152213) (lf 139649520484396) (lf 99517816152213) (lf 99517816152213)) (node (lf 114362766901390) (lf 1130512370469748792) (lf 114362766901390) (lf 114362766901390)) (node (lf 130307900154029) (lf 82473304375316) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5838659603) (lf 3342697) (lf 5838659603) (lf 5838659603)) (node (lf 516157) (lf 139654620758136) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 7674476113383164837896) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395719213236274) (lf 8781388851895389683734) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88859811120685952352403462) (lf 13423370312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 9371846809433940754486) (lf 565315) (lf 565315)) (node (lf 16980353229) (lf 8560226073697495678984) (lf 16980353229) (lf 16980353229)) (node (lf 9372058511608756486326) (lf 8560181053094384680996) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 9076734934150581715000) (lf 2483134469)) (node (lf 105015240155303) (lf 1135002771930857488) (lf 105015240155303) (lf 105015240155303)) (node (lf 5167996939) (lf 1130534358286712852) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642341) (lf 8707908114877520871436) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891447050372) (lf 3227975) (lf 8707908156658962727000) (lf 918828891447050372)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 12396644407632368042000) (lf 1130531062973005892) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298240007367613317292) (lf 891809493175287828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5972877321) (lf 3375481) (lf 5972877321) (lf 5972877321)) (node (lf 1466539) (lf 9372026947921477763116) (lf 1466539) (lf 1466539)) (node (lf 66526963769431) (lf 7305577260705321746440) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 8560117995003019984918) (lf 8389566517) (lf 8389566517))) (node (node (lf 15637733513) (lf 16107724912) (lf 15637733513) (lf 15637733513)) (node (lf 8412634141899923931268) (lf 9371864829330008408128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709823844560) (lf 792711609138135052) (lf 123709823844560) (lf 123709823844560)) (node (lf 136905775554793) (lf 11812519974) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1105927) (lf 3490073) (lf 7969885260326791331908) (lf 1105927)) (node (lf 132504104607919) (lf 918839882200645648) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827939109294114947140) (lf 1130537656955863062) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016101) (lf 7305649321597894688782) (lf 16712016101) (lf 16712016101))) (node (node (lf 1433743) (lf 3391829) (lf 135255768875116) (lf 1433743)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 712787) (lf 13288128539) (lf 712787) (lf 712787)) (node (lf 17114718443) (lf 8560172037099036901396) (lf 17114718443) (lf 17114718443))) (node (node (lf 12751913102) (lf 3408255) (lf 12751913102) (lf 12751913102)) (node (lf 16980091053) (lf 9150548926545760272430) (lf 16980091053) (lf 16980091053)) (node (lf 123159866687688) (lf 82472499068936) (lf 123159866687688) (lf 123159866687688)) (node (lf 66528440377431) (lf 129752439291926) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1044936280432214152) (lf 900827140072210486) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933166964805) (lf 9150666036628746534988) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 9076464693983683182604) (lf 1925283) (lf 1925283)) (node (lf 1040507) (lf 882806693846089784) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 9076843027138708570180) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 1135039055815114768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 1130538757541249062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 8560226076996030562318) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013723795) (lf 3408225) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 136353133035596) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262308438036) (lf 16846225512) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 132507192107217) (lf 118757188632596) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12148121765) (lf 11543273516) (lf 12148121765) (lf 12148121765)) (node (lf 1564847) (lf 9150485879449511854132) (lf 1564847) (lf 1564847)) (node (lf 1810643) (lf 7969822176946659196936) (lf 1810643) (lf 1810643)) (node (lf 140204444672183) (lf 1098975077108449316) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11068532865973856010252) (lf 1117002669690388552) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933703852041) (lf 1130517864806744072) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 8707610877302113878028) (lf 16443580645) (lf 16443580645)) (node (lf 1139548161054572732) (lf 972891880533196880) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 8707746009480191049784) (lf 1204363)) (node (lf 8707709974640019669132) (lf 783720896249823248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 1130485979774369812) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 107761535320076) (lf 16040927463) (lf 16040927463))) (node (node (lf 909820592747806859) (lf 3440961) (lf 8707836094666878156880) (lf 909820592747806859)) (node (lf 103916265447573) (lf 109962840309806) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 1062950674377408539) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 7231862348601457147924) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12282159251) (lf 3244399) (lf 12282159251) (lf 12282159251)) (node (lf 516147) (lf 9150368781461153497132) (lf 516147) (lf 516147)) (node (lf 135804116164759) (lf 76974940848136) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880275) (lf 7305658333195195957270) (lf 16577880275) (lf 16577880275))) (node (node (lf 100617059360903) (lf 13691805772) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 9371909859828724056118) (lf 1614019) (lf 1614019)) (node (lf 8523604055) (lf 8560262102494514708488) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393785) (lf 8707836070477622345764) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630814725) (lf 3211535) (lf 9076770962947600744504) (lf 4630814725)) (node (lf 131403384938639) (lf 1080962874132037648) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925323) (lf 9933119508) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040712) (lf 134149814779916) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25839664226315) (lf 3408201) (lf 129756868477016) (lf 25839664226315)) (node (lf 65424767508503) (lf 138550545711156) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 1130538759554515012) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574767) (lf 1062946279015677972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5973155861) (lf 3539321) (lf 5973155861) (lf 5973155861)) (node (lf 1548349) (lf 7527091332868290822190) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 8707529810309797806088) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028069) (lf 107762206408726) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416491657) (lf 16912769148) (lf 12416491657) (lf 12416491657)) (node (lf 12027736550504451858498) (lf 9150503904843137646664) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 106994141370981130044981282) (lf 5534689831825006821388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775456441) (lf 8560118003799113007142) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 7969930296323065118788) (lf 4764803079)) (node (lf 16174817457) (lf 918844280247222288) (lf 16174817457) (lf 16174817457)) (node (lf 100344827939107644646129676) (lf 1130504672546062372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145161) (lf 9002749776382260445198) (lf 16175145161) (lf 16175145161))) (node (node (lf 44531361882121) (lf 3359063) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 138551351017536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 1130534362313244752) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 7969885233938512265236) (lf 17114718383) (lf 17114718383))) (node (node (lf 319523) (lf 3539327) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 9298276001523035996206) (lf 4362592303) (lf 4362592303)) (node (lf 136354476007624) (lf 7305658325498614562824) (lf 136354476007624) (lf 136354476007624)) (node (lf 69827109511223) (lf 792724804888477732) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7181017131) (lf 1116992771199623222) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874311) (lf 9372026971011221946454) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 82472767504396) (lf 1876069) (lf 1876069)) (node (lf 2089211) (lf 1044936280431722552) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 134153572876356) (lf 13356032135)) (node (lf 31339638464533) (lf 1144052852273938448) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 138001998282822) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 118756785979406) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 8120705081) (lf 131955757547606) (lf 8120705081) (lf 8120705081)) (node (lf 48934106488855) (lf 1130537662861443182) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 127553281785876) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15369412773) (lf 13087653934) (lf 15369412773) (lf 15369412773)) (node (lf 1441187619047702584) (lf 9150548929844295155764) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 7674728314962298044424) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 7969822192339821985828) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95119232770189) (lf 1117010368419266646) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877768) (lf 1130533257969762312) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 891809492638416908) (lf 15906676933) (lf 15906676933)) (node (lf 69826975227999) (lf 1098992670099800144) (lf 69826975227999) (lf 69826975227999)))))) (node (node (node (node (node (lf 155659) (lf 14093884496544365527102) (lf 14496956504) (lf 155659)) (node (lf 130304007577765) (lf 12080021520) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 16845438984) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 11812306956) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740205138888510980100) (lf 3522869) (lf 114362497499206) (lf 9740205138888510980100)) (node (lf 93091568025198314593337380) (lf 109962706092076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027382927) (lf 138004682637422) (lf 14027382927) (lf 14027382927)) (node (lf 110016824881924623630630988) (lf 792716007721582612) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 98966046916740) (lf 3260771) (lf 98966046916740) (lf 98966046916740)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038939215151126) (lf 16846340214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367919587536) (lf 6125057705276382412822) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 8412526040113556504708) (lf 12214362166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223011896) (lf 9371810780636921724982) (lf 175926223011896) (lf 175926223011896)) (node (lf 6510321741) (lf 9076680864566774104072) (lf 6510321741) (lf 6510321741)) (node (lf 140204310192311) (lf 9076626836764408348708) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8560181064089500958776) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 1116987273641295888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769540) (lf 828743699054944276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 8560226075896518934540) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626565) (lf 3178821) (lf 9003056057440805912656) (lf 42332338626565)) (node (lf 134702322458773) (lf 136351119769646) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 1130538758749208632) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 792724803814735892) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14429905047) (lf 3441009) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 9298023798844391161900) (lf 1564861) (lf 1564861)) (node (lf 1108004270018969750) (lf 8559928836122088685576) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66528306159669) (lf 972874286602321942) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11208532105) (lf 15033172003) (lf 11208532105) (lf 11208532105)) (node (lf 5167980613) (lf 9372062982216054931510) (lf 5167980613) (lf 5167980613)) (node (lf 1585320401457348688) (lf 127552476479496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528306077753) (lf 9076861023945032040484) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 127555697705016) (lf 10000375941)) (node (lf 8781505959783715618958) (lf 900819985864507408) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928551710789) (lf 1130511268676403222) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404873) (lf 8559955861018387841038) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1215997189164187654) (lf 3490125) (lf 129757942218856) (lf 1215997189164187654)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16175079633) (lf 972886377069330459) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735787) (lf 7969822183543728963604) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1261056277933637640) (lf 3416479) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8389107765) (lf 9371765740242601426990) (lf 8389107765) (lf 8389107765)) (node (lf 6510288969) (lf 792716006916276232) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040563618513076) (lf 7969930271034297679894) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15637815433) (lf 17046683715) (lf 15637815433) (lf 15637815433)) (node (lf 15503794375) (lf 9298122893429356281928) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 7231790286609372577804) (lf 1876131) (lf 1876131)) (node (lf 1121531563521933528) (lf 7969885243834116915238) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4764917767) (lf 3309863) (lf 114362363281476) (lf 4764917767)) (node (lf 3691405331) (lf 1144024264971190288) (lf 3691405331) (lf 3691405331)) (node (lf 114912724033677) (lf 828753594659684379) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 11812323342) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250834952) (lf 3359067) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653868811560468630) (lf 131954818023496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852466245) (lf 1130534362850115672) (lf 7852466245) (lf 7852466245)) (node (lf 62129856913489) (lf 8707800032884510294036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1351717) (lf 100060054863888) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 8855256909476329340980) (lf 12953575607) (lf 12953575607)) (node (lf 778323) (lf 936845488643768328) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 8560036937906308562980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8633859947400709554314) (lf 963875884313002048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 1130494775062216712) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852630117) (lf 7305649320498383061004) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050675347516) (lf 936856486444400708) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1204357) (lf 1148555360443678910) (lf 15973351534) (lf 1204357)) (node (lf 130304812884133) (lf 13690830864) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 1130533258238197772) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 8560117989505461846028) (lf 7047274567) (lf 7047274567))) (node (node (lf 1006739467) (lf 3522871) (lf 118760544075846) (lf 1006739467)) (node (lf 101716973740197) (lf 131952938975276) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040681615) (lf 1441819) (lf 16040681615) (lf 16040681615)) (node (lf 132507057873069) (lf 7969669061156398088212) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12080816260) (lf 3211625) (lf 12080816260) (lf 12080816260)) (node (lf 16711622837) (lf 138554572243056) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415315) (lf 6124949611188743929864) (lf 135804250415315) (lf 135804250415315)) (node (lf 1085498367650955440) (lf 7305649325995941199894) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10847144912193109418018) (lf 13087801408) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953559217) (lf 8855337975369133785142) (lf 12953559217) (lf 12953559217)) (node (lf 8389369933) (lf 8560181037701221892104) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968232630) (lf 8560172045895129923620) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 8560226100085774745656) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 918829986595848208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560262142083443753096) (lf 972858889278283796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 8707836057283482812428) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835717) (lf 3342661) (lf 130855843250256) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 105565196386356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62127843385361) (lf 936856480001851419) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 91269397528596) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825393685) (lf 3252619) (lf 3825393685) (lf 3825393685)) (node (lf 1564851) (lf 8855401020266358947884) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 792714907404632072) (lf 5973401673) (lf 5973401673)) (node (lf 66528306044981) (lf 7305739397988488773654) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15637815463) (lf 16107044899) (lf 15637815463) (lf 15637815463)) (node (lf 125907571875973) (lf 9298059838636526469184) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305049) (lf 135249057988616) (lf 15101305049) (lf 15101305049)) (node (lf 13872496543863466033208) (lf 882802295128490022) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13221666949) (lf 3277079) (lf 134152767569976) (lf 13221666949)) (node (lf 132503030849709) (lf 1135007169977434128) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388872717) (lf 1130531059885998102) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 792723703900438542) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745222791) (lf 3244369) (lf 135255500439656) (lf 11745222791)) (node (lf 135802102669491) (lf 138550679928886) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353737) (lf 1130534361642156102) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 7305793440084505690132) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237135) (lf 3539325) (lf 1237135) (lf 1237135)) (node (lf 16980123837) (lf 9298059828740921819182) (lf 16980123837) (lf 16980123837)) (node (lf 136904298930391) (lf 7674521149379438624776) (lf 136904298930391) (lf 136904298930391)) (node (lf 1135043461982748852) (lf 118757322850326) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1044931881714614408) (lf 1080971124496269356) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486466154191170060422) (lf 9372062992111659581512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 8559955859918876213260) (lf 1892515) (lf 1892515)) (node (lf 1121531562716496056) (lf 118758396592166) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 118760409858116) (lf 11208302727)) (node (lf 12282388627) (lf 1144026463994478608) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1130522264866586662) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 7674728318260832927758) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3539291) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 117661435084876) (lf 66524279136309) (lf 66524279136309)) (node (lf 12544200349672228290580) (lf 16846094424) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1657386792662138960) (lf 8707836061681529323540) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10773348927599370608674) (lf 131954482479120) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292335) (lf 9298023803242437673012) (lf 12819292335) (lf 12819292335)) (node (lf 679963) (lf 7231952413996934955016) (lf 679963) (lf 679963)) (node (lf 136905775538359) (lf 891809494249029668) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11068532865973856059428) (lf 918844288233209928) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166948361) (lf 1130511267736879112) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 9076536751577721241612) (lf 7852564517) (lf 7852564517)) (node (lf 139104664527037) (lf 972886382975057990) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 7674728341350577111096) (lf 1204359)) (node (lf 8707709976289488486564) (lf 16643981328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 1130517865209397262) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798663) (lf 7674728317161321299980) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3350935) (lf 134153707094086) (lf 11476787339)) (node (lf 134702322573477) (lf 98967723868206) (lf 134702322573477) (lf 134702322573477)) (node (lf 130855844003982) (lf 1130517868027969592) (lf 130855844003982) (lf 130855844003982)) (node (lf 139104396091621) (lf 6125057704176870785044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838659591) (lf 3359083) (lf 5838659591) (lf 5838659591)) (node (lf 499763) (lf 139654889193596) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 7969624018563054534664) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 9002749780780306956310) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282355879) (lf 13690830883) (lf 12282355879) (lf 12282355879)) (node (lf 581699) (lf 8855355989767643299894) (lf 581699) (lf 581699)) (node (lf 138553499295948) (lf 9002947931467330224136) (lf 138553499295948) (lf 138553499295948)) (node (lf 2039929) (lf 108862657576996) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 114361557975096) (lf 4630618117)) (node (lf 131403519221927) (lf 1144009971319816208) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679563) (lf 1130537656821645332) (lf 1679563) (lf 1679563)) (node (lf 66528037642313) (lf 127552744914956) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112161729912970) (lf 3260743) (lf 9003056061838852423768) (lf 112161729912970)) (node (lf 65424767508531) (lf 123157382692916) (lf 65424767508531) (lf 65424767508531)) (node (lf 12396716465226405969936) (lf 1130533261996294212) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 936845489449074708) (lf 1957999) (lf 1957999))) (node (node (lf 5973155863) (lf 3408249) (lf 5973155863) (lf 5973155863)) (node (lf 2056371) (lf 9372080991117006307372) (lf 2056371) (lf 2056371)) (node (lf 6510288983) (lf 7674512142180183867400) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028083) (lf 101165136543766) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416589989) (lf 16644333688) (lf 12416589989) (lf 12416589989)) (node (lf 1026930679425286276) (lf 9298276011418640646208) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 6789041407241773760524) (lf 843877) (lf 843877)) (node (lf 136905775554777) (lf 7231952430489609371686) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 8560181070686570725444) (lf 1006706695)) (node (lf 12953460909) (lf 1116998268757737488) (lf 12953460909) (lf 12953460909)) (node (lf 100344237589254090412032012) (lf 1130538756467507222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241481) (lf 7969732108252646506510) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 3424597) (lf 135255903092846) (lf 9346855575561)) (node (lf 135802102669463) (lf 117660629778496) (lf 135802102669463) (lf 135802102669463)) (node (lf 679955) (lf 16845946950) (lf 679955) (lf 679955)) (node (lf 16040943791) (lf 9076680871163843870740) (lf 16040943791) (lf 16040943791))) (node (node (lf 1843393) (lf 3441023) (lf 1843393) (lf 1843393)) (node (lf 1135012671898681516) (lf 9371909855430677545006) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 136354476007638) (lf 6789140484234552836104) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440377399) (lf 130851950936086) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1400875) (lf 963877534855512118) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 9372026965513663807564) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 81373255860236) (lf 1990851) (lf 1990851)) (node (lf 1007731) (lf 891813893100847160) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 127556503011396) (lf 13355835527)) (node (lf 1482805) (lf 1144046255204073488) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 16845684774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 59930564993069) (lf 9076734911060837531662) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 138552156323916) (lf 4362543157) (lf 4362543157)) (node (lf 12544308438262711091220) (lf 1130534364192292972) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 132507192107185) (lf 8707908119275567382548) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11611185285) (lf 13087637548) (lf 11611185285) (lf 11611185285)) (node (lf 17114325167) (lf 9298059832039456702516) (lf 17114325167) (lf 17114325167)) (node (lf 1810635) (lf 8560117987306438590472) (lf 1810635) (lf 1810635)) (node (lf 136905775440087) (lf 11812503588) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 97318390292645) (lf 1144024269602144328) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 972852292208517128) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 91268860657676) (lf 15638241477) (lf 15638241477)) (node (lf 1139548160517701820) (lf 1044949474571255888) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 8781532985775163473976) (lf 1335435)) (node (lf 8707709976289488437388) (lf 819749693805658128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668971721) (lf 738671705165357076) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577798375) (lf 7674737324360576057356) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3473729) (lf 8781623070961850581072) (lf 1155085)) (node (lf 134702591025317) (lf 112161863598126) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395977) (lf 1130533261190987832) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 7305649324896429572116) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 516139) (lf 9371729710346070769708) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 792711608869699592) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 8781397859094644441110) (lf 16577880243) (lf 16577880243))) (node (node (lf 127005875364007) (lf 14362001443) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 9371954895824997842998) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 118756383326216) (lf 1843297) (lf 1843297)) (node (lf 66528440295513) (lf 8781623046772594769956) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 9463472261) (lf 3244303) (lf 118759604551736) (lf 9463472261)) (node (lf 7010555477762724118670) (lf 1116991671687872528) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663115) (lf 16845537300) (lf 1663115) (lf 1663115)) (node (lf 13282196222757368004680) (lf 135249326424076) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 25839664226311) (lf 3424585) (lf 130856380121176) (lf 25839664226311)) (node (lf 65424633258023) (lf 139650057355316) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206733) (lf 13153894427) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324271) (lf 11812372500) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5973155849) (lf 3187075) (lf 5973155849) (lf 5973155849)) (node (lf 4362575925) (lf 7896026214343152943150) (lf 4362575925) (lf 4362575925)) (node (lf 8120967257) (lf 9076464691784659927048) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028021) (lf 7674737329858134196246) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15637880997) (lf 16912449603) (lf 15637880997) (lf 15637880997)) (node (lf 12027736542807803314182) (lf 9298077857433082495048) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892581) (lf 6051198665889813790732) (lf 1892581) (lf 1892581)) (node (lf 136905775325369) (lf 8781478932684030279718) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 8560226106682844512324) (lf 1543626759)) (node (lf 1080969475564880044) (lf 963880277192015888) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100344827939109294114897932) (lf 1130512369127571492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016073) (lf 9076536752677232869390) (lf 16712016073) (lf 16712016073))) (node (node (lf 1224988445433233416) (lf 3424599) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 139650862661696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 1130537660848177232) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 8560181044298291658772) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1351843) (lf 1335312) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 9372062977818008420398) (lf 8523358271) (lf 8523358271)) (node (lf 778333) (lf 91268592222216) (lf 778333) (lf 778333)) (node (lf 66528440148023) (lf 6789149506826970382372) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 11745468587) (lf 1116999922186387510) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 9298276037806919712880) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 6125057699778824273932) (lf 7315726437) (lf 7315726437)) (node (lf 2056435) (lf 1062950678941237304) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1122313) (lf 3375413) (lf 135253084520516) (lf 1122313)) (node (lf 64325255864357) (lf 95669054717996) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027415751) (lf 138002669371472) (lf 14027415751) (lf 14027415751)) (node (lf 62129722466349) (lf 127552879132686) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3556941843) (lf 3539297) (lf 3556941843) (lf 3556941843)) (node (lf 106115288719541) (lf 136353804124246) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254295) (lf 1130538762373087342) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856721) (lf 129752305074196) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15369281669) (lf 12080930868) (lf 15369281669) (lf 15369281669)) (node (lf 1441187619047702584) (lf 9298239976024551850036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056395) (lf 7969876220142187741192) (lf 2056395) (lf 2056395)) (node (lf 140204310421687) (lf 8560118002699601379364) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 130303739125925) (lf 1117015863829921888) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754527527676485861384) (lf 1130534357481406472) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 936845488912203788) (lf 15906676901) (lf 15906676901)) (node (lf 69826975227967) (lf 13960085584) (lf 69826975227967) (lf 69826975227967)))))))
set_option maxRecDepth 524288 in
private def p36022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fe45c9231032148f644b88bb209948ee0239198a4730e5c30b84fb0781245648a8868a1eb002c00d90f4a46f184415c87ab240e470c9154209841207e419d5235a27222ca919c00b002e0422918c8f110cd479e8f388a6a45f174436f522d841a11bc05a522b8bbe18fa914d2230c7d489e31f9225877e488e8d4890ca44317443a251b7873e101c8db521f8e2e18042ed521d8aba0f142ab521b8c0246e290cc39d21e9485e0238fe0a42b0b049034915912e245431d52138c2e14041e0483591e220d2172c62b00e20f3a171c2e3065e0b928cec15b233948463a2826d0d69481e0ae9206a41f04ac007808ca41b057415d81932386190241fc92f107d482e2eb85cb241314541e752078c2201940c9484f8e2e1ee43c842b3923e213a157c2b306520aba8a2c3c50a411d3e1bb91448e9310dc24a46b58e9e170c3a446b18d6a170435852058fa6163c05491930d0a07cc901c94b10df24ac4374873914a21ca900c60f0c7d47fe0ec822ca3fb18140c351fb812602c28fcc7170e8d47de3008746a3e70b44167833a83430dc41ba81a0a3e30dbc16e51e5a3ca47cc8f8909aa3eb16fc2e086dea3e7479481751f18f52429a8f7c84b08b22294464509fa13e426c371909ca3db02a457851eb912e24528f4c299020d479e49f88b1077d05c60ad803503d605c28f2d1e521421e9c81651e58f561e9481951e381de04328f0c6670d651e4e04980b48f1f1e3c2e58792a3bf05848eec62d0341117e1b4845ea3b70e742c883b8912b0c944528894a3b30b1c4ab888d927622328ebc39d0c0a0ee28eac217043e078405951d38f1a1e2c16d85229fc3024c0594fdd9fc23f728e8c16303c2009a8e0c05d2381430615d8192a09b186c1dfc397077d40f682687a70f4a40f2826d04d0f5643028e7c39700d20f028e6c26906751e6e3ce879b2071472e0278108a393058431485daa38f43c4418451181ee14442704a418e621cac5204859810e21648e2c9411065470e878890c91a323c446848cba352232a8e0c397077e021c458893f106125464a8895311a546fe0ef823ea37b13b48ddc94911af24ec46b50e78fa6439a8dcc39d083646de02283b6a36b176c3ef871d0b012e0620c8660928b0bd417e8b80904b251441288f50b4946ce4a489398f5e209e4138938a36316243f243a9872a0ea28d7c035007a371a8d6c397077946ae42b91a9927e22c28d3c15b02e11f9e3e987e6a34b01b404647e58fa61f928cfc7df233d468e1ca85e307d20ea28d0c1fb0675467e38c8580a33b09f42f2803902e5466e2f183ed0c7d4666077810881730de440940b7816e003405c518fa31e16928cbc7dd0f0e20428c1c36d230545d61ae9174a32b1f543ad8800a3270d2434287eaa323169c8c7c383231b23ec47e88a08fef1f741b688110c4a0d3c2c987f70cce042a22fc1df049a091222cc4590ac6117a8c5c58f0cf6439a8c4c7dd06da204a8c3c5950fed043e21e87e10daa204c198867082171f6c3fa87f70e2e17ec2ed40078216003c0874003800e000c22780aaa30b013c1d9481d89ba121c291481b8012207440d51838fba1dac40850098b4e201c802d0e111e5214e49d88529fbb40047ee87a320113f867f08fdb0f4240127f0c7ab0f3e3f828c0c377101d45fe2fb83b0a2fb17940b8515d873e45728bdc513079d45e6138833aa2ef09a416f517586860e0a8b9c35306aa061a8b8c93f121945be57a80a9152145b6077812aa2d70e741dc84bd076d45a62fe846b0771459e23f851b0b0145968b0890ea2c7181402883b4915b23c44565161928221628afc7170f21457628a8409079d456e078833a90bf03bc02682a70219208e411885e846b08d4118833aa2b302a454751578b2210dc25f8474a2ab121c2428244902b1f740d086290c5a20528a9c161034145460ef824b0489453e36e914d81aa09128a5c5d10e8d452606a81df0489451e89b85a6a28b1f7436e8812a287058431781a0a28316442648474907724bc41d491b925e246a443c7170e8920b64168886a27f164c89ec35322771f6c3fb5139928222a246ec95311b921b64a3886ca26f438c47a513591ba254c4a148e391fa238a46fc82711bd44ce1288392a26322b4478885ca25f165423d5115869a4452407c7dd101d44b631f912b9152250448751298e5a0d1c3f451278cce1ab288dd11b0dd9220e441893b129144960ef8240a247187c330512183be1a9c0bc8216a23f16fc3c6511d8c4a1e3288dc95112a6248a494c6ed105320a44945119a1c2250a88bc16302ca0cea88ac1df0435444e430893f114d44463ed83550d521fe2417c82f11120b1a87bc35b21ed212687d837e905720ac424510f82ea0d4410a510d913622064a38880a2170e841d18580a21314c426a84f0a20f13542835105815e060410e50e5a1ca1bc2881c67d03e5440613490fca1ff0d0c57550fd83be0d4419d50fba1c6226a87cc4d30b0143de13182c6a1eb18041db50f390ae43c649f8860a1df0e1c1c2490192ba0dfc451c82d1145206640c89010b7943b6116895910f724ac43d50eb845a248c43ac95310e943a60bd81d0a1cf1bb43f590e5924a438e4a38944a1c3254c4a850df8b7a243449f89008b570e0c1c3c95112a622621c2c387062a0e122d4c5ab0abe16a286ec2f106b60e1286dc43d0925) (ReplayFast.packedGroup 6 0x3d82055c0291f2a379c7c580d9011e113c94c88ab107602aa6f6cf9900da4694022803f001e04ac15a92d300520f3c8d092c70c1237b472c8db31cb6394c373929925ab44ac9644ded80da0ad496992d501b237ac6ef8ded1bca018494986e723864b2296ac06d056a2834969d2bd259a036404792d324e749cc7ca83e91f154b4e1e791a10c124aec030929325a32194967c83f01814b366f583e91bc94b2e1f983e71f1d4b262f1863ca58f189c1e752c59efe0f747bd52c39cb20f7472a52c18f3218ea95fcf6f07ba3dca95ece5907d2394a95dcf6707d23d8295bcf7307d23db2953d04d246348c49235299889e468a945c7d10e2e1f3a939c3dd07a63e3a902d205209948fe3d187ab1f493a6609e8e98a43f3e4c09e8e9ea42719543dd87c10e46176a907c57b092948362fb8940a3a7474c7c983dd1f35481645d8869032147a68f48f9307a63e328f4c3e707b63e2a8ebcea307ba3a7a8e9c3f307b63e528d0c62f079d465631083cea32719bc36f518b8aee12528bec5fb234144a68859298a24318b48e9510380e6483a87bc61124192e063e9918a92a7011c95b49478c224a9a49fc613247d24ee1a49204926701448eb481582c22052498c349220524be1ce92ba925b0f84945492b857624ca48fc39d243d24660349212922f01a4939490b81e247a23cdc7990f3524260ad917c920f1f4c8c947f78fee4622482c59d232923f62fb8b808fdb1f4c3f6416f82b605ba0b6c15b02d905ce0ad817291f70bac87b419582ba06521e0c397078106460ae8190831f05740c748038faa200a404c7d5101120163ea880490031f5440048f184964482452c7d322511fa63e987e887870e5c1e147eb8fa61faa403c7d5100d223e452888e90972294425483991fa20e246cc8fd11f5231e47e88d8912f23f4463485591fa2152410c8971041210644b8840903f23c440f48b991e222e2462c92b1189230649588c0908f24ac423471592761c5245fc93b117d205e4a38816864b251c19240ed928e03b2461c947118523b64a988ec909b254c426409192a60242444c953111123be48f8930919f24bc4674009927e002238ac92d0e29199648c866491db245c33245bd921616f2475c9090b7923a648385bc91cf24142de457391de15ca449c8eb0ae521364738572907323b42b9481791d215ca192c893064903b642680ec812320e40484009902e002240fc81f001120864108008a4bf018c92f520b80f6482a923c069248d0b961cf82e4834305840d051fd82be47f20b8c5eb02e114461d18510a09b01a482651af807246ba8c3c7db230d46161ce9184a2e7057c8b95169873a45a28bfc39d22fd457603d915c8e471f7c39141e782c6079a406c7dd101920463ee881090271f74409418782be061a1d9c39d07650ee61ce83b88ce31f8433847f58fb61fd23f9c7db0fe51fc63ed87f0879f0e7c1e7427582ca09d2270c3a309c11fe63ed87f8876b0e741da43b1873a0ec2941c62b250508ce0b18232a32f0dcc8cb40b98fba02e28a1c07d2285458e1ce9162a223165488852bb88ce0ed2914c33506620b7a1dec60f072e48a41de52a5854a478a0c9c61102ba4a940c9421f85320cea10cc2190656087a95cc577092d1c2e369870aa56f041c00e80b0a56b18349529214a49f103c1cf851305c945c633386aa90c3183c4309171240144061b79100916309dc0864869912e21a2430c15d072e21844588193249e0f02959c4f902554ac602091a4a55f10dc23c52ad80d60232955c66721b54aa631286670bb54a9e3d090c1254b470c31f52a3a44618f28afc7b722bd4a862bd8528a53f10dc249529d91ea23564a388d4876f0e741db529b841202c2943c397250d4a668cf858101ee138294bc15d044a064294ac7c30ab10a7614e8006a52705740c9526d82ba184493642338cd608ca948c23723b948fe0ae925f044a48fa947c0d7010d477603c816105b64772946c60f077d16e62dc863ca51717843d29200a5130334013528789fa0f02922d24511a947ae3079224906f20dc8f5863ca50b47ac41b51818dba4602904c07b24114a0e1cf807b0a3e0f3a1dbc04f076d24ce02d86190f3a24ca804c59b20114a0621b8580923b24bc48e527f87a2023293ec6c310d2225c490527b808a0232448c95311220c9293cc351056149de38b878aa4eb17cc33386f30d5d49ce15c924688db01a4077846d025549c6020808c926743043898769126621a2934c06924d148f6034923d2181495e3bd852692830e741db48a9915225040349256a4df00fc046526d8572064a935c57b0a410a4614e8291067549a691c92312181499e21b8496a183057486052658542001a904c621073e4822931c5af0ab948262069208a4270e5c1609213248e48c691888b888db0ad491e924688c711b42318580a4c314642c0523da47a21a28bdc39f0c3e10348bd525f8c260efa92ec047016508ce11981fb012e079a92dc76b0bb5496638d833a9267225c49949039282240c2de51a18d561abc3f791a0a4af22cc8265255808e02540fc80b0a48717dc921525382ba016c860c6192181494633386aea49f13e4926c2b50255490e1ce9242a497488435551c5a38a22a2924c15d0c320b040c95243809e490a923c15d0c36064a922c94711ea168a921c419076d490615a84f90f21)) (q (ReplayFast.packedGroup 6 0x22ec7d182b5057621a40958fa50322007407a80f70c4a308241dcf691f323c3c41d8f7b1ef241342f192a7116646a415a9139121a04ac964801d01de1ba474d8f81007608346d9483b80c220ec09582b510c920ee030801d01ea03bc41d929321820ad462e8c5f209a46a4486863f0bc63e4262fcc5f1f163a7c2f1803b0c7e243c0a89139041236ce1d48441016931767cb904d2352243462e92c91f2131763cb8f990dd231743c787dd06f24a6a62ecfa7041a02c20cac46d0006070c055808901160f4420d819518c23e547b38f7f1f36018c934904d127e3c3c9538fa511763e8c15a862510d204ac0c8801d01ea03dc610c22123161d242c080b50cda096410483790dbd06560e1808901160f447cc81951ef63d7c307904d254e46a415a890d025600749168a5f1f0106567b4841b0112022c1e88f991e1e06547c9904d254e46a415a890d025600749168f9d14bf177c374863c832b02241e88a5f056a06540954a5f80c22196949883b90ce22e48268f96832b1eac04583d1003a03d49168195209a46a4486922b1f51065662f819488db000c0e180ab0112022c1e8840f080e11b47af8f7f18ba3de47be80610bc64bcc077812b056a0dc40c98f870f4a0b647c292a524aa0cea236c46d1f3604f491d8ea288db11b47b2813d24763a5a236cfa100c204f47c8846d0c8516e62c8847288db0ad4095801d01ea03bc610819582a24a6a001c1c3015602241e88f99000621946d9846d1be206547b191e71ec106560ae883b032a0e547c54195811e0184787883b1f1600dc0ca446d87a22194044808b0836297c09e85b91bce377c2368dbe8b7303640478de11ec6018c30785b9077d378641d9199243d36ce7bd8f5f1076378a52fcf931eca20ec6f448659f2a3d9c6f5883b80c2023c06c904d0b734b3c45a4003838602ac04483d11f32103c20385b9000603bc09582b514be20ec7af8f7f10ca378a52fcf651bd23e6c432c0610c2224548899292907736cc41d80d914be4b6a41dc83b1ece37ac030808f006e030441e883f227221941d485b7252520ee3d5883b1bc2377a41dc5e3122a44e4487863f0c223da2001c0031bca13a474d4003872a3d947508de91f360574030803301b2023c48a88a71156002441d80029bcb04f474b8dbf1d46184448a85e30f5644b22dccf791f1a04f474e80ef02560ad42dc4de180c2190a6d9d2d7089e297e0308deb0c87178c3d581928b733e3c7b08de500c2184494980d9011e4b420cac915114e43c4004929301d24932055c5b925a616e40da8f99015606542dc864300be01bc8d081b1035a3dbc7b581371ee63dac7b8860f24de0efc6f088b3235244e448689151eda486c7ba891d8bc21e9c31f4915806e4a62321c1ad1e1116e62dc81950156190c0e489151e123da497a8f6a922b4b9c7b74643838e16e62dc86431c9d1b0e08c83c08c8716e472c80ab032a3e647248e4d0c8639540e192f51ca1190e032807105ca4b1c72f8e5b0dce43dc0e18e508b733ddc2dc80ab1e36070c0ca80ab1f32190c361803f011a00543a480b28d87036496d8de725ea378a2dcc071079e1824963819501563e642dc86c300e24b1c1e786090b72017c17282e324de0234022891501b24b6c6f58de51bde47a46f1491594be046452346c3838601c4046803f1b66190e52f811925c2291a2dccf131e0e3c5403082250dce064443290f1123a24342dc86c2832b3e640ca86431c9a01bc8d081b52585190e05581951c923e64321891525ce37b49218e41039204bc7284915a586396495e807105ca4b1c308921b1cbe396c72e82c10f321b9c2f08915240d06560ca81b5032a01bc8d08f9924e601143a483b29e2f01142fb83b49e1b1b4c24c4195832a071c7bb4195832a3e6478681c3257d3c3e308861b1f293c367cc819524e60114055808d1e1e48cc962812f23ad259e13482aa832b3e64055864300e246541e781950b7e070c8dc92b6832b0b940389195258e0f3c304819505c649bc04692710052011495d92cd01b2023c4b380eb1d460fa474e41959e163c347898f071e323c5496e921b00c21e843738225032a3c5c87885e1121a18ea321cf990c86474c0e392f08c87190c97bc04500e2023297ac2b9254d4bce7bc8e9b09d23df2978cf7107b63dba977c61f0f6a49da976c26f01f53c3678983e91e194bae01b860f253248d41e052e9886e11d28f3c60f00c600dc8f39298a597233c45551e98bc6251a321d1e900e246549658f8d07d23e6a320c6430b6e190291fc5fd255d3e1e91f8f870f3e3dfa87bc7a121ed4b9e0389194a5cb09cc07d52e38f224b861b88154a5bf10ec04e4f0f9e260f74787496780c24b7c4b38f0b05823e1a96fc06112ce4b7615c82bb1e31259e0ae89672526207c43352d9889e0ea2055c0ab036a071c8d2806d001e04ac15a92d9232a00fc0228f991ede4a9c72692db25ae1d2452e52d980da02ac8ca91a5008a3e647cb83d31f2137b672a83d31ca536ce06c8de08157469401f80450052003c0368f9902560ad46f680ab1cb239546d98e532532229c87892471c9a4b4e0d68e4e815737b47cc806d234a011401f800f02560ad496980ab254e4b6c3a492d8a5b703646f081ad1bbd4b6603682b525a64a9c0318a5d25ae06b47b9860f077e22d441f80c1011e378296bcddf089e) (q (ReplayFast.packedGroup 6 0x148220bc61b07850ed62fe8045082e0ed29d0c39f09254d7e082935ea73f0114981539d88260ec28a5d14b0d594e6e0038052a6e701349b952518bfa49429ccc5d10d6520de02e8836a4a31194928539780ba0f029cac66723914e4e2fe83b4a723199c409538f8c1a1e7c31f538d8bfa104c1dac46507694e2e20e8940a7131724359538790ce22e41e144b7896e0ea29c2c45307e20ea293ed27d032114f629e853f14c54e0e34686990bb54e061d1839f0a454dfe3bd81270a493c3626283c501aa3c329bec35b05864dee1c0888d113919b63f0866d0b014de608f8125004d4dde2ae8526a6eb066c0e75373854e4d529b8c39d074211ca9b7c6970d16176a86fc73b0e86176a341c59b24da40142d246778d0619dc86f536d8b9616fc3a5536b8d3a11ea936c36324d9212e2d480e303eb212c47f41f183ea0c640f8536184a64d829b4c0bb09354d9e2609266a6cb417c6ca83d92105494637a9250a6c70f4c1f58d70a6c3065c121535f8b1a1cd43f691bb26b5437e86f863ca6bb3e2c24a535b89aa14cc2785211a4220aa29acc34126514d5e2e8874ca6ab180c0c342478ee62042121c2470662090a966c7732301241e2c392cd120d4d4e34e8472a69b065c17146d18da24d329a8c2f925b54d3e3ad9320a69b0ddc409534b86fe4d261c38804a68f09140d58248a68b164c89d53438b1222929a0c1d9127503ee26e80faa67f4a0c8d082dea6334c644a4533d887e027299dc7f52276471e2fd91c70d5d48be2e5922ea673163c3f5533781e6065299acf8b0ab14cce3d7929910094cc622d85690b414cbe35e8802a65b161429f85a0a4db166c936532b8a7e13c2994c1d903e54c9e342858f0fd94c962c78906a63f21b4440931ea6470c74144532189aa14c4283531f83e60c8c144531d8e7e1fd298dc6b7100d4c6646b84f0a62f04442835315903e23aa347c69b0d1e176a978c59d25e14c4e1af8804a62312a4376530f868e1cd43f452c391c6141a88dd11b0dda15a49618924a61b1af45c0495189aa14c43ad84f112a22012967c355259d4c2e0ba82a8a6131af4403530782ea072a982c26905594c0e2fe8940a4ab16343d792550fd14c061bf92ffa1f61faa97ec57b08f14bee1aa92f98b261fd2441c34711061fa2967c593259d4bce8708806927b228c49e52f18eb62012872d0e50fc94b9e0ba82aaa5bb20a437752db8e621eba96cc8a515614b5e1e585daa5ab03f415752d38d7a446a90fc5c3243d4b462548b80a59f1a7c89d52cd929a23642d052c585421ad288dd11b100d4b0e461845aa57f21ec11452bd8c4a1e2a95dc943256f0444417488391060a2295ac335042d4a962c6872b0fd14a8e3428b0ea5371ebc94cc82712ad20e641c895aa51f1d9c402528782320b1a942c36324db1d744025255904e2522471c8e312b549364a588c508b548b610a922783c61aaa90fc5d10d5535760cb823e9a8b487c6ae806900ce35126aed21f1aba01946a6521f80b2016c02e8f1ca3d3104497351e78c36064211ec075047944ae254912a90ff224443f8288a3af09dc0b951d38c221eac8cd51c78ba21d2a8afc89110d607ca896d2850c7d44ae45483a8916317c4458511386761c6e38d82749f4f20d47ca4fa580960eca7d1c40312813e7620183b29f2f18041dc48378c1e0f9401785e5106d3e560158057251d3e3e3028f8e9f27145420191a09f1b18147c64f8f88263e360288940906f20dc0434f8b8a1a1602432c60b10c93e1e2d98554882b17dc20a892e9f0b013c90c492f809624ba7c0c48d0b013dee3e285b30ab93dce13f8f729eeb17c41d44f158c2a00ac06b8f149ee717bc0b94f6d87b20efa7b4c5f125b13d9e309802b01ba47027b1c4390ce13d8613482e0906311b44184f198096483278ac225010e471c0c84f1383ee0cea787c4f90b66156a784c3a9225618f2783c06505724a4a750c03d07ae05cc8b292009d3f39844874e9d80d649ba74dc04301193a6602182189d2f488c1e04e61a2c205ca458c03d116205ca23ec2d301aa450a23bc4770aee11f211ec23d1cbf18a48a94e5da5aa245272dc37105c1396626f871f01f5395613b80069ca7019c9434e4d8c5a3932727c7370bb5393616d915e812b080433580949c930d9c1c948178b4a205c47a4e4188de0ee26f7c2690551000e0018f769bdb15ec24b40c5886e10fc05940c383420552002c0c5000a030a001c1ad000537ae30785e3244d37a62e486aa812b02540f34de7889a468a25bd2cb096d379621b84729bc70dcc19d4de1913a0e126d9c5930fe131862fe86aa98bf462c2da4c5d870e201a166c2cd02553086032926c815701048cc405f8bc64ad2001c0ab07a2022400184250822071c0e48f5d1ede3dc47b592f5254e3c2415a812b01de3a62001cf7701560f440e1800300be3d9c7bf92f51f2a070c7bf840f026e3e6a02fc003038602ac1e8805f1c9a3944032861124da0ae443388b918424a9c0c98e550f56103c72b4c2187a217842f18e5d1ca6486c2038e57250e395202fc0030156017c7b44865877e1b9c951405f83863e2402f83d124da219c45c904d026e3e842078f968007000c730483b921a11b68d4904c8007000c78d41958e3a1382001c1c30156022404583d1000611b40ca883b18c23e547b38f7f00c6413449f8f0f254e) (ReplayFast.packedGroup 6 0x203aa79c61f0f194f663b893d9102553c61b292f0852b0a5419d54ef895e0392a76c8d526b553ae81f8f4f0266367a3bac2690eea0b7aa74c06d0255539e312922f0f19539612b8158a9c7223416454e1807e0852a6fc351072552ee03694baa9bb0dac1c94e659c0235a406b8e64a9b70f4431f54d98d6e22344ab8802a9af07540e6806f23bd397e0378e5ea9ab035422f54d380820abaa68c0fd0561533e2f8803d225553363a886b71005532e1bd8158a86f50dc4a754c989ce4082a63c59d2611531608893d2a987093c0ef914d86ea4532883c533220d044e089810101d953063bd94bf824e0b82a5ec0850a860522a19c34306be50cc1c154bb80d60552a5cc3730d9d52de9078522a83709a4a4991010fbe506a9e7c35b279d52d61bc8814a9670cd415854b186861fa28a6c6d3229952be70380d71ccd4cbe3ae932e8447088c401541b84d244041b787e128354e4632c842c865f0abc15685ff065e4e4435754ad8e8205f415753d581721b1c9ea549da6b20d04436949ca8c7518c29154ab8cde025a98bc751262d51ee885810a902b2054a3d880c8d9f1b3c40954a98d3a461aa53c65f0fa152961e28498a947227c1be549b8da6526aa50cf8d293f15d42bd847aa93b226c1c1549b81aa4d9aa4cc16528d1525e229901686ef1b741bb54958fc2078c19d549386a2060c3a082aaa7ef4fdc1145467a8ce0392a48c67d03b207baa47c1830e820abaa46c72511d951f6068947c84470c8c11182c4a917438c3f55289819e4a22a44cfcb1e9a0ae481b52558e56151492a548781764f4aa42c7450559520e3338216a90350cc8ba547f89c21602a3ad475043951f60658026902b477440a807527a551ee11e881528f301e40aa547782320512a3ac047021151ce19a832b055551c61368722a8df2154450437786ee51b606a9150a8d710f4338546984d6009a96ed2dd113d43f61a890fd222e09b42ed543f8f0a50faa33c82b1141519638e8790a8c715ec2494439887210ec0f35461809610baa2fc04923f550cea19889aa8bb05d40e7545b8cb21c3aa2cc26d0675515e1ce839f084d51562e185bf0f21505ea0b82b0a8a7246c42d54518676445c0f185daa7430e849d0544386a2510aa27c07910293c4e1a8828f1e25513600e812aa8971c742ed544980d64f4aa23c0d91c0d025e04b81e6a88b060410c5443842e5106147833aa87f1dfc2ed54138d0a504aa1ec77527d950ee05480e2a8730d6c42454278686509c1c2541d8cfa507249dc343264a24ec4a7831f286f228c1c1543586e20ceaa19c343284950c61748384a85f509c9fe542d86a205d412c93e7056150ae4a7942991464ff2a13c89b284b438c95254238af611ca99cc67b26714ad612c92b4a8431adc114541fa1c650762c687eaa837176ca0a819f05bd506613488eca82f0cd410e54158ede1de42ed5413815207caa08c49d281f01fc07353ef8d921b342ed4e5b84d2396a9f5c4c50e1d4f8e1e28526a79f0bc41be52d386ca4b4a895c4af22554f2e1e991eaa0131f5480442cb87ae0b2a9e2c3dd27894e9e30893a6a6571614995486587ba2192750c5f11d4139761f48e5c9e2b018478a52eb87ba4baa321c3ed0c8537ae1eb8deaa6130d94984523f886e48fa9e4c59927dd4dae2f093caa6bf17bc9e44f6d80ba3db2973c34726bd3da62ca936a91db0d4497340c5808e03123ecc0351ed10b3607a82cc8faf1f6447647158fae1c52332c7d90cc903b60a580ec81230534048528f86c64a3a993c35327d54c3e2c893e29eeb00f47ba51e780d2479a81ec58d261d40ee1a493269c9b145c7264fa3809e3e8a7c9c07b1f250a6681e87990f421e7c81d40f1853203c29a2c601279d46861a793449e2f107478b407d80fa46828fec05123f94aa61b69189255220428f8c19723e14a3e2ce928ea81b1dbc3bc9382a81716741af875b26924ff2a04c437097e125aa03c591099a16d2a02c34106f919de33f8676a8070dd406a8154a80318ac28c83cea7ff166c2d2523fa47e11d29fec2fd07094fee09392e0a7f3164425f85b4a7ef438440388030ad60afc44853f5898e125c2bb85b4a7e716949f8d00510094fbe29691069abb0dbc6ae53ed86f220429f5c73f0fe54fa636780b8a7cf0cd41948175042d4ad61a8830f02ea4ad497353e586864a923b8c6d90ee220329f1c437097e11e29f0c4a901c54f7e26385b4a7bb01d48ef53db8d52461a9ecc6d50bb54f5e26092aea4b71dc492d53d586f202e440886cb24b54f4e1bc815488d711842358580a7a317ec9ca42cb8c1e178c165854524010b2e48691a90a664e5a164c2cb063a0b22078c0f10e3522c68b088b0a79f013c1dc53cd8bee46da925c5fb24954f2e30687990c7d4f261418172a78f15443e753c580d221929c9d13927254f0e0db82aca78312f43a453bf8572064a9dec4650d5544c62f89130a7770b848a1520580d24812898c03d226124fe034893ea77300f42f891a6a2630ea489891a6a40b186c90253b78d5602bc35653b5820a281a720c5fd009639029d9c10502e54e4e2f183a8880310049c95147a28e1faa9d8c6b7093511a61068469016d4ebe3c382e6a75b010408453ab8f4218fa9cec6012739216642c91a6a7534b2c1d453a78bbe18f29d2c86f113d3d9e1ef8f668893112442653a38ee6)))) (q (q (ReplayFast.packedGroup 6 0x17e410c533f82464cfaae1c7250f9553169f680b90ea208e4a6282c6a6f74dec47d55c184c625544ab8881111a209c14482c702621ebaa9bc2552a6d56fe1978ab6ab7b17d43a3530d89524c32addc01f002202caadcc049008e0aa2734ce0d1ae6035c73453c3a7860ac28a7c375229d56de2f28172ab6b126c1e284d0ab6702a470355b18cd2126a197c15906160cbaac7c2ad009a0aaa197c32f06d2563c1a99132ab5f005400580b4ab5b1e3c82855ab8042004c05855a9816e53f470355a7898a191c1e3842a9eeb0f447ba558fab1e0562ad2c4a90152039aad1c0d5280610dc36e91812b3b125ca7d84bd25054b5639292d4ab1f563c128832ea96f0f14a5b558fab1e0c04ace55a181aa5682aced59d02b156863698242ab3f17442e48790ab3b0cbc3a7959ca40719f4901559d9612563c186959d20221cac583559dab02566eabd9012ab332404403559783ca4cf2acac5ff19093f7e7ef8f6b03d637e2ac9c5ff0d59563eac78158ab231d9c404558f865e56361a59536ab171b5c36d85daab13048c08e8026ab0f0aacac2c04d23315566aac8b06a8b31f7ca2c5583808e01241575581960e2b243ae8b0aaaff0d4c98e54fda3da2a3268fd4fd1a3e035c06d8dfeaafb16548c3869128f522460a5826711215126a24808caa1b19749f5432faa1a0cbaabdc717223e1d12943c75f250d140e4718502aaf313742c05577857a050aabac341070555ce32f808ca7c302a49f055718e4a03f49ad52d7892e126421e92d6a9830dc4a60556f8b3a1d9c947853309aa046496155698552180c15651efa3de039aaabc07b025555063018744a9bf10dc26084970d925502901c34903e6480c3f6541f84d250d293ac799058d15b62a183a709da15b422a406f839a07540379152887310e419d511b83b240ea3b9c4c10e210cbe197815888ef03cc084432fa9be1dcc1a984770fe61fd42ca941f2236462419792750cce1abc0be82ab04d209aca5a93ad03a1446e3b9847706a61fd42ca8af1283e2c142c187f30ce62a8c58594df151a02a488d555383e6457c4388571112e116aa0fc25d0ee60d4ca6e486f803a042240ac3c709251dce0ac8b0929be2a341a48aa308ee0d2caa98b052aaa1dcc134943d05562c1c0b3949110de252c95247739546537c23b95532aaa2a8c564836106da205454681d916122c1433e834b069202e435b8773045a507c43b4773a7da1d4405c86b715920d845468b09160a19f40ec80bb12464f4c44481110daa1dcc58382f520920b1c356826102fa0aaa3b9d3ed017226b44d4956904d64fb43b58773135a26a405d93d329d24f640be865503a155565468b09160a19f41a481d916160d9435e836b2aae08b443b887b21c62564aaa87eaaaaf1af43e9834903b202ec49190e127ee531c564955115f5248e33e886b1246555a9fbc36510ea4fdaab6c1272a1d06361af8382831706340c5931484470d84870888904462242ab5c1d903d955a63ee82ab067605f4337925aaacf4abc2399565809647eaab1c3492549558632c87d0aa9b43ec3f354bf886e44a223bc47702b143b632d870688ef0d2c23b87db21da0db488b954ca1db11dc39f834b29be0dac5468aa316162c1c0ec836521da554ca918b05045a21ec4ac9531298e200c5648afb0ea2504e13494bea1db2a8c5468b070fb60dac05d81552826548c58290ed12b220a4aaf86ed093a12bc2548ae515e2165421b8749078a44a2aafc6730cfe461c578555985ea2b22876d531298e2b249fd8afaa1cf1af41b290ed261124c62268f748d9f0d9435e822c88ef1c94a6f8aa32ab21b3c5848a8d03b240ec5788a8d16122c1433e81d906921c943f3894b10de24c404f8b0506d60d2c3ee9117135a2a3433e83490b1a02e49f686b70daa1b6438b90e7123e176c24e85fb08ed557625780e6aab718dc37846cf86d61b3caaccaa30e4a537caa98b09151a2c2ca918b05069207641b2867d0fce250c4a5887510de20a411695579262036437655558abe201aaa9c36b0696504e12e8392a0770d2481d9203282555460938154aa9f18ac3c64b9f86c20d945cf554d935a549ea939188aa9718b43c6554986da0e4aaa3c65b0e2155161b686cea72313149c855438bf617d438355418982125c36685db270618042394d2181ba3482a9fc56711aa13c2407c61d101d4da6461884708b6038c2189368aa7b077c1258216a23712a41b286bd2235549e36a9526a8f71f6c9f680b90c4a51eaa9dc929113d54e63ae87aeaa6f0da41c9553584ae54ce18594dcaa630d84997552f86d209341c9552d858e54ae0889402a9c30d440c094e0aa53204c40886d5287d549e36c90deaa4b0d443a186a50fe5548e58286bd154554862c687e4aa3f19649f5551d8eba404aa8dc3c70931537e0ac836b29bd546635084c10e19545e26d876d0e7251c2a8ac6731251544e1eb8d8aaa231244293550f84d20b72a86c30b02b1542e042854b028d537ea6f8158a89301b4a245509825a30faa83cd6d2a0b3afc0968f2aa9bf0c2ca6f550382623caaa80c1311a8152bea578d6ca9bf537c0ac54e5a8fa0552a6fd4e529bd53fe8dd87e49b6b01d48a94d1f9a3e36d406e8e62a8f315dc24d407580ea51e2a7ecd1f1a2203646b354fb886e126aa7cc3c5092553de19a8214a9eb0424154480f8c3e) (ReplayFast.packedGroup 6 0x1b1c9f686cb069a0db43ee911704ae0cec7b48c0b0d36457a8c3c53b28ed457e9f6871f25513da688b833b042e302c38f81790bb53bce05782149c9f0db43754b0b8e42137413a422384462c2a138c27105bd32861af9598993b102c046472389be1c8a62dc26318b532266b68e0701ba3ffa633d5730395316e175937c8447088c0ac4c278e9a1f2260fc7df04e60cea605c5d7004a09d2604c01d001e02ca111c10304460cbc55b8b59160e0bec5518ac92b02098c1b1940301aa044422f94d9058d2fa639a858d020a220a5cfc8892a592d661a6836904961baa5a0c6b710012a8e12581df01aa35724d3c59d2b2121f6131887c92730f1421647098e2212243844925868e4ce2491c15f02c2073243bc48902a9088e11181588faf0c1c1c94223ab7e040c111832f111a0d341b582570dd656045838257069a21dc34f87f3000e4db408285450fae3bcc2ae827b898a09ea43bd5811616548c43b488f82ee02bc10c4223844656fa446c10311170d3412b8564910b00fc059487f8b7e1b7a43cc11910f108ee13782e08447040c12b836b069a0e4c2b282e9062208ec5848aa316162b2458395810fa60d1c39682632b8220142af856b0fd2088c4a1487d8faa1d741114877a01e539c80942f986be0be41c0486b8d3a1fc242ac89921c24bc2332c66524b520ae1ce83a12b563da2332c5950cc91dce265827b8cba1c420a6c1cd04f6074a081c159020605341a7832f04a21c9c2b287728faf1c5c3c64773ab5226a44d685952afa461c3fa95810d22404c9b6810a8e5f0944703472984a2090a393c36904a21bae18883928ccb1a8c2b8c73d0fe115be2ca91870fea1a443518e4e8acb0d9c182839288d31c9c39785bc858b18842ed428b8abe4c22143c5950d3a4f5a114c5950d3a10dcab341ef8a624d42081c159151a040c9f48aa3065e05341a781030fb60dac88b957d29fa2adc11482e9068a4fb43a880b90d6e0764582955f060a4ca4564886b04c60d8443a888903de0b1a114caa3068a0dac0a68103069e0e4c3ed91172afa02dca7e80b927da1adc19781d9160a2bc4aaf84a903e621c443688971056249422c95a527c21bac1f880810176178c9e99291000e04146e28dc105da0bec0c94103951a05341a7836b065e040ca5491ed016e2adc5518b0b04ba0d140ec87d506ca0e4c6048311060a2b24ac082631c0a457c33987f302d31c5c9b6878c82971cc41444103829a0cbc55b8aa316162c141a281d90faa0d94081828706220c145838ac904c64cbc4aa8c8f0649040e1c88aa303b20cbc55b8345029a040c564826305da052c8f68aa3069e0cbc2ca8ab71592098c58583650faa1fd43928ab7000e0414613887e82972c2ca918aa306ca1f54582834f2abe07640f9915f10d6328464e8c0b10ea11a433380b7045a10dc36f80bb0c4e1252081c32f029a040c8f68595056a2c2ca918b05156e26b43ed834f06d6445c8c387f50d22052c58382fb209648bc9e886df0c3a189c7e09047205618dc953414b8d2217ec2ca89ad0fb61cdca0a85db03360b8c09394be82072c2ca918b0515460cbc0a6834f06d6557c15a83650faa076455b83451356269c0f9886b21c221d41168229017602f405f818902aa554408e8afb0b3a20243a886190ec20b7c949826110c6457c2b8814b0fae206c4818029020605a42ee8187020e307a143c34f29b908ee5cf8b4106c62d6211ccd5d066a47c20a6c14d02b107b611c825e831708eca55414d961205340f6832f156e2c1c54682c503162a8c143825d05f63f8a143c32f156e2c1c39683492aaa2c148cb93ed0cfa2bec3a887e70a760a064a482fb127107be0889487045905ae128816a83db0534a1e8a8d06920b143e9836b065e062c5518ab72aaa2c2c0ec825d0cb60d941c983291fc607bc0f68281027209f481d8af1050e21dc1928c8918b62fa413dc04326a907b632d81ef065e2adc39a83650cb607641978ab706921f4c81d8af1050e21dc43e886d1102438c192882b03da0a2c2b281eb0fd907be0ec832f156e0d2413c827b20762bc4143887710da07bc3398772850f0d944d489ad09821c44387940d0d6e0b7c0c4822883170dac0c541ed83b207b42b781f282d7065c914816b2699062e128839306520cac8f8816b829e35720a6ca8d065e2adc56482870692215416287d306d6098c55189a7135607641b082ed110a2c14aaa867d296a02e49f682470d6e1d4457d8119058e222c447886d21c60c94a4885710aca052c0a68c6702d205ac33287ed0e52062a442c25d1fc50a1e564885506d62214176888d050e2a8a446d55515452216162825d2ab23f8a42ad5bf058a2154564487986c61d9c8ec928e90ab0bb41288fe28e2b2154442456f8ce6059c388941103a90b161978ab725760ba41888305151a0dacacd8aa315920a1e583872d06c2098c0ec89ab134e02e49f6828727d21adc3a880bb160a055495b8922850f0d8413181d906921f4c05c93ed0d6e1d44116887710f222048718325111a0a1c2b7856502960534162816902d61c543f686750315566e18883052b022c1c39683912b3640428a5c5fb22954aee1748311060a2a343a7832f156e0d24ac08b0b15922c1c13183630e5a5704942855f28064aec45255c78e4a1f22118c32b229908be1189228845708bc18f822aab8b)) (q (ReplayFast.packedGroup 6 0x4e2e1ea83e31b1139b6736906f07a6428a736c3bb07b65a02418c7bd0f7640fc4188e6d1af2071c7f14e6d87a20f8c81592832d0520c6b3a87bd0caa20c46bc8045271520c63dd87bd207e5a0cb3a87bd106240ac202928290631ef473688311f8139b63de81af1fc520c6b3a87bd106201740a78e6d1fc65a1c81b80db2d1206ec7c45689805e021ab43c4151f2a384ab42c13b1d995a0e09a8f36aceb1ed43de9674a39f186c8e75681a0ce0f54843567f807a3dcab3ed1a9078559ee8379679a18613ac77a56778ea24d261af859d2692589ab37d66f1b3d59d63dd94c9a07e532482756739ac60f546b24bbb9776298424f8a68977712b42538bbaa7e3166c9f85671895612c452e566f87b204cc84792831e9d59b685e907909ce434ab35c34f0fe559a62a485a8a48b16142cc924526b5599e1318878a7ff0d0c9ff93f311ea23fc87188a329621e741c0532da36652c2223c53f0e56163c3e984d50b324cb447988f511aa438c27687e90fca0c6c223884caccb0d0c33e92ff2ae9598e376882911f1598617b8a06acbf0d3ca5455978b3214d42d25319a07a1cd498c557d86ca4fca0b5c30502d51dd61818774a8db0dd4a36535f86aa55f2391c03926bd0336066959684e709cc391565d805e3e62430c06910c125462ce8950a63f0d1498f52138c96484a8a3c589228d2ce61b18b38ac83166cb2085a4acb71454b25565986be0d741ad8b46acaf35fc1f48d9cacab0d243f456538c561e52b28c9c10e5626eab27c07d093159362bf8496ac9701ec1e75649802a002c05856478c5e176ab22c5490a8e2f3aa0bd417076558aeb148d7f2c563672b21c5bf079d4fc69f885a6ac834bcc479563fa2864fec03e563da4d6126ab1dc59b06be0d048c85639803e02c2b1bc5a92c6b46341c25633926610aab11c57f092558762c48aeaac0f129c2568ae094cf025ca0f4a63810a051a523ca472c0e5874b114a4794c6299c3418a46ac630fc482e562f92da127c4b4562d80962502b14d62920d20f648444f479b263d1c0968ee2ac570f5c6c6562987ca0fc482a562786860632b12c5ff0d65588e537849f14cd58861fa8a0cac3f458c1d891850c020abab0ec49f0d062922b0dc4a7095a15245de52218bf648843595607ac0e298ab0cc17b009e0abab0bc59b06be463ab0ac35f286d584e89b87e8918f231c450541780a2505ab08c75d158d583e1a990df0ff14fce2cd93f2ac1b1654239547f84d651fa9ccc5c32731582e34b869d077151fe19b826d28fd58268ee85208397057c0e55607893e29aab02c17b00a54e262df9388ab7356e405956038b12161c57b545186a25142a4bd497206158060ba86b2839705840e555ffa102426c1f28d92abfb17f41d8521186a24842afdc041056157e62298b28abef0d041a18a92a8830a6ca204de38fba09a46f1541786a2012c0279416abeb0cd419582b0abe7184472e55f1879e172c27055ef8b3e0562a34d11728d20ceaaf6d0fb070957ae2e585bf0e8957a62bb8492a86f0d0ca1b94b090934f941a18848abcf400c70081eb1ee157962269130abc7131404655e18af6126aaefcd611ad204e475c5485855a1c5ca4255dd9e4e35a40968eb8abb723642d44d619fb6358409d8eb0abb3151c04284ad07f5519ea338384a90b55a4a4255d785ea2912a26c015289924062eb85cd0f211dc6250955a8ccb0d7c48092f0821f1dc43328691021d19962b786652bab0c9c40855c1ab820552ae9c7250fe957460818a12a6af17ec9ab86aaa24f17cc89355cf86da20423a3c6030e8d573681b8e1301ba35e2ae5c437097a11ca73fce7d1cfe1eac73652298612065c9148d5c830f17fc0c355c98c961f3aae0d573067556fe06b8e2aa95b0c3ca5655b58aae401aad7c6e91ffd56a61bc943d048e04aaad2c3d1254d566e16b8312aae70b64ab94c0b86b6302aaccc03f1fc1512e885944b0b0156462488489084d56062429188aafb1a9439e87f2aae703d4ab3c71f04e9557e2fd874c924f209c4935299aa624a643d849a786c6269aaacd00f0dce3ffaa0ed5751136438c1a0941caaab04bc7aa5551a6da1fd2a96c0071bad548e1a787d786ce1f5a3f3c67d0fcd0a261128fb483b70cfc14440a183b602840f954fd870a226ca73d0e320794c6e2af931aa6fb09bc9be54d9824e500aa5fc34325a152ae19f8382a9230d0c3f5487da1c221f42b59284a90f136c2c0547b8eda136c29054779ad235ac1f08d64a82356bc93751b58c5646d2a06c4a301cd4f86082935a864b07641a283248fcf1cb43f347ed868e1fb29edc5bf0bfe01ba9e8d3570d654df618491f0a6f756d424b535582724d6a9a8d35503a14cbe3ad9012a577010421552b7a33e1d32954c35527b53bce0bb8ef2a5230d5439b87f4a3db0d5419d515f89124aba8a7c30905bd302e175937a961318043a54b0582f20732446c75f0a621eba111c3790fba445c584913a82070564081888d0446077c126914e911b22341118b0502052c1e17682c6960b4fb405c834d27b60db419782570dd61594a5a8007156e0414582869f18161fcc0f087170e9605e48af4b05960e15145788b0509523ae475b855723b3145c43b515f8ca2086444281ce96131a4ca3d488d8446040c446832f069a095c7278ab715922c2458382ef1ed3098c5f44c0ba312) (q (ReplayFast.packedGroup 6 0x2f963d0860d0c7624348788c4107ee494c5f28c70988327c402d8946971f2e3c4f84be587e20f9459d8c6c971f1b8459f87a10c1a016c86090f1121a04cc6298c5124561ba41f883e51676312259fc7e10fb62e3a59dc6272d365a7248cccc91966339c313969a90cf06ec0d38bfb17ce2f943d08867167630545ff862717e62cfc48c4b3ba42a43c448680650f4218440d390f70c760f442f18b3a982b1f843ed86e10dc62ff45c7c2072b25219e90a90f1121a18440d387e10fbe057cb4d8bef0bc6017cb49863b07d22fcc5fa839f0bb617fc5fe86e3090a2ffa318c92b03760cdc19982dd034e1f7c3ee863110ce2fec5f38be518061844610862b21e25a6c3ca878d121a2fbc289879723362fe2433c9f1171e18ac4334b8f80b60e7c3f087df0fba057cb4d85db0bba180c5c78b9d18821e542898c149883315c68187a7277d305602d87df0fba15f4292878d0f2e4efc6238c5509ce31325cec133189d2e3e3ef87dd171e33cc65a879507de144c6714b8f8fbe1f741fc83f1197a32cc5a3c5130f2918c649581bb066e0ccc16e81a70c625a6c5a38ccb171e0f941f88cac971f069c59f8bf2968f35143ef87dd168e2e3c5fd8be718062fbc15c878d0bc61e5c0c94b8f82662d1e3ef87dd189e315c6248c472d321e543c684f90f2e0f0491196928c63069c3188be713e304cc6204631834e18c43128c0310cf04cc62b4631834e351449581bb066e0ccc16e863110ce0ae462c48678c1206ec0d3929310ce22e44f884f9168e31240998bf2968f069c1e083d1167e0f947c68cca967f0f440d38bfb07ae2cee7c68bee93e3182494990f1121a16fc0dd81a70fc21f6c3ee878f0f2e335c62c89f10496094c356813317f62ffc5fe89f78bbe1b8c31d49f18fba1e3c3cb8609252643c448681bb034e31644f886e1167604cc5fd969307c20f7431d8bef13ee2fd42ef8051271a2ff259dc1a70c8204cc5fd49f193e20f4497a49f1967627c40998bfe93e31f7459f89f117292cfe35e89f1171d2cee4f88b3a93ef338c1f28bf893e333d41f28c0692570cdc19982dd034e15f40af81d30bf2305449586090c96192430e86210a52341c6a28333066e0b7463c8c7d06720ccc12087dd13ee310463882bd0a0227c45ce86bd173527de860886711725a3462149f196862cfc3ad8b4693af33041ec8c069257057c19b833305ba069c0e985f9182a1f843ef857d2d36176c1cf852913ee31d43e0865f13e233ac8268cd713ae0f646238c931976140449549d797da2f9415d850113ad31d62be839f0a520cdc19982dd190227c46758c75209b300c66983d9197931d63ee8c7505760b046224ceb97ce31b41ec8c6a99030e7c19b833305ba0f446328c770afa0e7c29487dd1a0e0aec63ac9e113ae1d6c4ef4c6598d2311464a8919194d27de1cf833706660b7463289f10cbe27dc5f68c45026a32624fbc57d073e14a44fb8c4118da31bc63a84fb057a275a4fbc39f18ca15f429489f718ae31349348c4893ef1f7415c89e113ae277c3ad8c03026a33aa4f8c57d073e14a419b833305ba1f744ea89f113ee1d9c6538c750572315a632cc6517f233241ec8cb298cb31945f783e3195931961ea83ef17e530563f087df0fba187c3ca878d0bb61eec9c041a78372069c6328c15209a440c315969b19020fb463d5103a09a31f41f08c80a09b0f449278f8d18fa0f5c63d4c15a09a31940d383d10afa305429491031f1a474c1e88f86a2070f447c69102ad4718147d156a199525a7e3d08d06ad3b1214658504da09a069a8e9d1d307ba0fa465651d3998a0f5c65851b787a23e32881d10307ae0f84659510399920fb4656504d87a2010c8d24c65838206e46414c1580e2069c1e88e9a834f06e40e08c8323a606f40dc81a721e20ccc19b8c6518f23084621904d05be323415d90c1248e018463e8c15236e103c28a9102a36f3204b4e8c7b0c0a46dab4ec04309d2139c6128c8b054e478a826d1a90fc215fc2bc815f2d3a32048268c7d073e18ac8da969b0c0631ec2738c8aad3b46a4927904d18f9474e0de81b9034e07043ed815f121a320c6328c790c22247464586032d3a32348e98c810f6e221a8e9c611123a322c3f091d30f5631ec320922b123e321431283b5190e1b9c63f569d8c22247464587a10c8218fc91585e3190a31ecb4d921b076a320463f92690dce31f43138c86ad371f843ef815f073a18142ed56998c1e18446364ccb999632d41ec8bfaa75311342f493a909755a5e1a787f48b5b16b47c55537861a54dab4ac4a50cf6451a534d69514ea1a1453456958cfe19f453656938bc60f5c90056918c3a18a40e7568f8c2218fab46c0670a020f0ab44c6e50cc607ac34453ff86be16249ff56838d7a4022b40c3490cfa451a98ec3530b264c729c5d38b2d023642b37c7bb10625a24b37968307a25a349c58d8920b64a0c0998f3cad1b04dc09e8f3d25623b62b41c7bb10625a24b3783d107de0f54b4692831b22071cb41568d8f7620c4b44966f07de04dc6aa968b838e3caab37c3d120de59bc0e39006ad135a240e3804507a220c43dd9007026e469479556898f76195441883d1076e5a1eb438d9f027a3502b43c13f02723bd2736ce6d210e416c1f3908ead07401c7f983d51fd55a0682d83ef211d59d609b8d54a7174e2c6cf83d920dd) (ReplayFast.packedGroup 6 0x57c2dd860d18fa3234642839f0bfe46d22ddc051034606a464145b78b6e1ba464145b78b6e324c65a8cad0c1a32f40998c470a3e277a2dbc5b70b7600c422683a9115644e448d890f0d0e320c30686410f2e1cac6688ca51a0627743d5851319d1276602881a3034e2fac02881a30352320c02881a30fc21f7c30783e513b20e74302969b239218b44f086fd2d3e48ac32086e113e21f843ed8c85277a31fa4f8c6e7190d278602881a5034631e24ecc051034a068c63c89d900ba01444f082cb13e233a40998c551bd61e5c3d08d030a2e27724f8c05113e20a9c165805d027204cc6188c1d1c9a30e43d08dea93e3180c3ef87db0e9927864ec8cbb027204cc615885f188d277e3ef87dd0c5a0b6c3ca49d980a206941f2860f00ba48944ec49dd8fbe1f744ea49d98c1e247465449d58c5a1e2a318c7df0fba1efc31849478fbe1f74aa746318c56144c3c5405180a206dc648446d8fbe1f743c5878d09f20ad4495405180a233d465481a7065a0ccc19b81bb08da192c30f864d05be18c41c98945928a24665c882f1175918c60af85f9058a3e344eb8cd688db057c2fc82c5037611b465486310fc21f7cb4d85db18fa0ccc19b8cc107b2246416f8c8d128e197c4ea82bb18ed251e19b833305be1f7463b82bb13c2277c3ad892a9233330448c87b50f7633bc2738d04923333041ec87df0fba1e2c3c684f90a2e0ad448c892ba462473a236c051034e2fec0dd8bea858b1f843ef839f058901460288746840b0124102879280a301440d3863303a62764236805d1bd60f9430786fd1256190237ec3e500ba47aa236c9d900a2069c31981d3195218c40af846d18d632b402d86110dfa494c878890d128e0fdc6588485197227dc65b8703167d251e30890f7125748ac3708b3f196d1bf665687df0fba32f4495851f0c564a0c2ee879507a20ad40c9446d8c6232a44ec846d0dfa27744a389f118e613ac61149f187e2178c3ef87dd00b6064c15a81390f9a30b428b965293bb561431846fd87e2178c19983370ea2183416f863f121a43c49298c6d18e601ec27384eb18de308c28a916c88db0fc42f187df0fb6180c236860d0c7e243487892530e9a0a9c37e446d8c061f842bf87df0af21f6c0af846d073e46d44a382a70e9911b63ef87db19a604fc2368cc893b332a43ef87db0f2e1e9caa08d04928f04e461c492b8fc215fc2bc8cbd195a20ee1cf91b48dfb04e4611405199521d1c028892b0dfa1eac3d38ce88dfb32a437e874700a224ac31887cd01de246441d89470bc204fc674494787ca5a3c489813f106a21847ca8073183120ee0d3863303a620ecb4d87db0bbe17846088cf9040a11bc9c4483b99521bf43a3805112320f9441d968e925718143ef87db0e9a0a9c3e6c13f027230c2028cc770e8e1bf4b4d8605195218c43ef87db0f9a1894028846d8f6e1d12028d69b0c1201441f2892b027230da028c3e52d361824302805101de0ee47c6841308da337466f893f0bc21e9c60b807310c111b61f2846d121a247467e86e71ece4e9c608846f19f11f3637e874719521f34683492b907624723e6c3e524791d1e0d38c068dfb5a6c3048605073a069c31981d319521f842bf83330af21f7419b815f0e8e2f9c5f9815d236a189c16f8c0317fe1e8415d8c150dfa2fe43e6892b167e2e944ec8bfd0bbe198c4fb890f12061d841e58b9a9257069c12c9373027a2f8a3e6cc030c661f7460087cd0bc21c4c5d089dd174e18ec129890f16861afc481474799ae32a40d3863303a61d1c302839d0fc215fc1998579066e057c8da82df0dfa5a843e78c771a0e016c15d90f7010a293248cc13f18dd219e09f8cc88e8f5a6c3708b3f0e8e31b4666805b0bbe1b8c667862519a646dc4a34747ad3618141ce87e10afe15e40af91b50c4e1d1c67f86e321a91d1eb4d8627074a1d1c67b8c710bbe016c4a383f912325a8c09c8c348e8f1b8c09f8ce52d4604e461946fd88063e32015c02b01ba021a318c1a70fbe0ccc3ee833705ba24ac0dd863117da31a464d8c450c221bf465389f10e8e324c4338a5f192a18ac09a87950a263262433c5e30fbe1f74964863f0dc21e5c59f911d10ce327a52fc61100b62434361d0f123521b0c9234747834e2fb40dd8c9b13e2016c3f0857f0af2057c1ce8605236a32548f5969b0c4a328c0af839d0af21f842bf8605236a325402881a717da06ec64d89f10c221f7c3ed8b3b194a297c0ba82070e8e327c3cb922a967718442f0892d278a18f464c8c970dc64e3464f4a5fa3fa0cb43ed833726e604d464c87b7290927c61f883e519263254315969a8dfb069c3188bed18d2311449581bb19364854878890d0dfa27c41e883f11f1a324a4f8d36b194a4dcc0968c288dfb24ac0dd8631193631a4622921521e2243430881a717da081c37e8c9f07ee297a37ec92b037618c464d8c69188a48544319139034e2fb41038205193e303437e8c93236e177c6348c45242a43c448687510c22319431e8b3b10cf1b8c65146fd8056177c9c24631925606ec3188867173a24ac31888670dfa27c45c78b3f0f421834433925321e224344fb8c40971f1e8443386e1171e19041e883f11f1a33025c7c90d21e2494c4f846fd8c6224ac4338c7717ca2e3c02d90f707ee04cc62986fd18952f965c78b3f17ca177c620c13318a1))))) (q (q (q (ReplayFast.packedGroup 6 0x145c43b82571ffd320e9f38c81861623b2494c85f004a16bc5ce485f8ba6173436f892910bd3076b3185a893fb014410b4969a0ce421c1eb90aa925300942d985d30b9a1b7c01286b702b2127429589ad0b5223cc87089c90b36201c40083630ea205ac4c443a38cf61bb2012c5d702b20e8c6118025097a2652012c5d7135a009460a83a3093a1adc009839d004202cc4da89bb133a1524b34906f1c6623e42298928804b17342e986df06d20e8c24e86b710ee27242eb89ad18ae009400d859b0b4e23cc87088010ea230740b5812a9203014419c832d049a085a1d1c39f07460e8424a814f0a4632042eb89ad073a27f4480842912d2428a480c5d7073e006c009839d011a109c0da81c7039205642e685d310be1b7c4808c818bae26b42e985cd182a1b7c42fc39f0742217a480c39f07420e8c1b693ed092a0e4c0a783290a460b744804c37849a30da60ad3e906f257bca1e9189048e009400d95a9136a26944c48c15023221dc7a64c7d82723a3a63dc343267131961a1918e93e70c249a6496f869631924b4c96912de12b44f94969896212ac4b44c79982a26d25ddcbbb094a59c263ac3e51af931ce3dd93ec989f0f446274c71a31a0e02415d2a9105531be1aa913a98db0decaf74c6b86f2091a634c65d01193196186839298af161c4ce4c5587120cea629c3550d3e1fca4e6c5951399313e2ae8c22989b0524429889d0701311e17b94fc981b1d447b042f986be0be25d2c2ff1c9121561a58ba4855b1cfc1a982ac85f30cfc42a82f8974b09a417f82ac971f0d0c9e749838cb21c4231cc0b906f24762084cc4d02122704b2886390e6a154c62381588c730cf4193852b0b062704b2889950e6a2e3c6238555135a263c1239617139104260128013021231341ce86391db216bc4e09651135a1cd44c1830f055a4084134812f174a3cf231cc025002604242958583073e0e742f689c12ca21cac2758ee10b5e165c62789ad07a215444d285990b4a23dc4298c530dc2132c32c842b1dfa01fc3078639181a050a629c9b5097a30547754c5186ca5902627c39f1dc2006c009899507b202346a04c4da2160e746608025002613ac0848c3e98970d7c9f94c49821a30fa623c34b13053106a7388f48eeb0dcc3ba4bad894e169a070c111025a055405d80e093f340142d045d793f22eb42eb49cd87420e749a945d79882174c2e2839f0026175c1ce802113f2130c21493f90b6a164c35580b30cbe071c0e08745043227344e04c458b261f6c8854c43849a4452620c39f073a27e461cc4c3084d27e66118994939b27341ce966c939f1d343e849cd939a27e434289ce939b19ec33e89cc986f0da48df4c358b2616d2611c01307a2006c0468c2298670f5c7f44c31abb62532616cfe907b23fba615d62907c60fe41f7905698530f541f08d8098470e741cf938a983b0e7c1d1852098330fb46c74c1786ce0e4ca91834b138240f44c14c158962258a5d2c989004a006c0958151048e27241b1814f0b060e7c1d08c150a822e9260ac52b27625902608c93112ed2e962c1839f004a006c1d1812b131214845d2875113920d8c9f94c0d80ce48925cdc59126e12e3e5c7839f07420e8c5cd8be30b5e0f4c66b858097372e6c5c7839f19de0f5466b4b9b873e0e841ce83a31cda16c42c04b8f873e0e745cd849d1cda0e742d78b8e980743cc7b94c0187b2366a5ffc3f12a252ff61e98d9097f30fac1ef905a97e70d440ba94b3221d2fb6134835126152fae1a682571c9d2f9e47a85a897cb0d2ca9b4be38b6616bc670910a975b0e7c1ce84cf174f19742134ba5873e0e8c9d14b0784c62c1a5d0c5690b4d2e6e5d085b117352e861ce906693fb152429b89fc973b1f748854b9b873a2e3e660910a968f00fca304b4387ee178c01883a9238a297a59fc6670cd6091259dc5bf0b921aba437c86f24b9297e02b80db07ee021a42cc05d005e21624f8c5e50c7924c61a4867d0b121faa454c3d3115224c243fc66710fe1aaa4f0c5850b49277e2c9969693bb1ddc29049d989fa3162455c4a717a9219e2428d0090bf035424a47cd80c64a323a3c65928ad1a263078f6c8d0f1f7c3ee862d05aa1e32302ccf50f323412301c6630dc61a222dbc5151f0d069e3ef87dd0c562d1a028c33906660cdc0d380510352068c0d285b707a2277c317807d2d3618143438bfb07d60fbc66c860319c51a1e1e8807d0c5e0ce4199833707e20fb41f48bf90c062fd2302c3d100fa18bc19c8333066e2fbc65a83f707f232c46598603a2aa596c28993ba8b6f27644ee815f00a216ec0be817f0c0618bc30285b70e8e06940d18c79191631fc3e6915d0d0d1f362758133000e3072343c9e123c61f32302c6050b6e1d1c4ec8051034a32b46588c930c5e04cc09f8c4722ba32ca302c5b70e8e276402881a502be18142dd8c95198a3e3c43345b78e8e01444ec815f0b6e180c2dd81a5192a04cc624813910be30b22dbc74700a206940d181a902be16dc34389df0c5e16ecb4d85dd02fe05f44f88c830dd218f448791391156324c0998c4693e3478c63d8c8b09d630924f0cca509ce32624efc9d913bb01440d18c7c915700c46f3468780a2068caca89d900a2068c0af8c7d0b771f843ef839f2c8d16de02881a9034606944ec87470c125a6c2db89d900a2068c3f0857f0af2) (ReplayFast.packedGroup 6 0x596c677412980ea04a467a81af192104a66548917180e04a462741a7982a05ca094c05118c6179448b8c0707ca01d4654802f05b65a849008139121e30fc8b08e5502e501d615a8ca900a2318c48b8c07005e0ccc3ee833718ee0b7c16e928319ae491c43191611ee604fc6828cef182a145c0b992ef0bca33d202acca900a2318c48b8c07005e0ccc3ee833700aa0ad40d3807518ee0b74094807b19ae491c43191611ee604fc6828cef25de3054adb8cf480eb0ccc03a41a786660cdc16f807905c101566548917180e015403c8c4e80ab004c02a801919521f842bf857918ee31246838c5719ae01ec0d38947236a316467786550fa2180415c8cf50c86330262bcc770c3631246838ca900a2318c48b8c07005e1f7c3ee813f19de315c6828f7310ae43c48f38f0718b201cc28b8c1b0f2a08943128d0098af1f6c3ee87b72af5312663b8055195201446318917180e00bc15d90c110c645847b98d0518ae01ec66b8c49254d315e6548917180e313e0998c58989343d44eb4917922e3242611c7df0fb6308a622c05118c61f7c3ed827704fe34143e095bc984717d43a24c178fbe1f74a794c1580a2318c3ed827704fe34143db86b4981f18bcb2d4bada4e230fa5cdc6250fbe1f7488e879509f20f041f0966f19e9245e5cd81c719ea245c5d68cef07da49ec6604bad922e071c67a81ad18ee2e6c654805118c60ccc19b9271187e467442b90f1184231648d2800f008a33041eb8cd7249e145416f812a922f071c67a81ad18ee2e6c654805118c60cb419b8017001601c40368cd718b20f5c48b8cc110c643d48b082ab233a31225cdcb9b175a071c67a4bad9952014463185e50c222eb467787ab0c7e243c486916121e246746108c3f256231625d6c61100a2318c2f28ca90fbe0cb43ed87dd066e2eb461f82a9233a215c8b090f1121e308448e968f18b234143cb96a10a2e47e45f1c5bf0f152eb6654804124e246940388c5925ea335a5cdc1ad18ed11ee6608cfb00a2318c19c857f065a15e4609821d08f607acafc4b2983d62ca25bbc7310e562dda5acc4b1232127ce19a832b055127269398f98936b26d44e48e25089a38624e4c45108a641724dad09d1c5e113c83549ad82b617c401e931492a31d6c989439d8e5616344a8401380260e744d6497d896258da4b6c8a3171d04261af859b0b123192009c59f00260562010c77b13e5004e01091890212004c1ce8c79135904264e48013136a04244b686bd12f925b6084839d135a16144b649c186ce2f8a4ddc2ff22ed26562cd93088213042401094d4931312c42e6c3652d050a267338289201d0e7e1b4824d2249006e29f86828027006c2e68109069a0e7c12d87d71312454c01080130622196c38795e303a526265ac8108873f0e741cf8c4f13290e862cd8bac873f00841cf83a1098a124a2ebc9f924d904261ce89ad02120d3c2eb93e92cbe315c4e489c113761524341898913df09742b249c18212175c4cec34f182125de0fa85a28baf0e744d68585136a0e744d68109069e175c47990e113de27242cd930912fa1c9c1ce89ad0bae23cc87089b513de27242cd930912fa26ec2a48683131204241a78b9a8baf0e744d685d7093a132e2a085a88213175c24e839d135a04244e08977136a24c4b40894d0b3623644e49669182a26ea084c39d135a4fa42eb849d1392166c4bb89c10b120d242d388f521c64c943f4899d0e4a132c4ca810918452f8e17f8f60974f19fc8014ba58b1259525cdc2510ac927f632c87ce93df00848c4498f869e1baa4b2c0bb10951ca60cb872892c707ac7fc482b86d244ca2ebc39f00420e8424945d3904a1faa2e2c33913f911ce1ee83f71af50e7601085c5274100962c684d5020a4c62010c473135a00842c88025099a2e6c350839d074256ac23a4021804226722e2c5b30bad00864b2882b08e626b42eb8025002600842d780b312c6171412d89ee8b8b27042e985c50d6625dc34280a9181e442a415c82b131d27be88589cd865a0ce40288214934b113c71a482b90562e924b2c473188a26b2415c82b12c611cc4d685d7133a128c4ca854d0aa62694a0589ba905711cc4d68be30bad11ce4158965174a11cc35b8c5712db40241b2897c92cb1adc5d28c17004a11cc4b686d312ca0d942c389cd2c8227bc1cf839d0a562e9a60bc4a708e626724f7d62f094e12b44f74c1184ba0c44a6e4c01a0ce30048434ba5804a4fa44e44b9d86962e924e6c02527d2272435b8473093a009462b900906ca1b4c4be492986c64022415c6d3004911ce012882b004a4fa44e4859b08e61adc4e085892012169c18a835f06ca0d8c47a898f12fa262487182550fd259441838c168e8f36246468d9088e70e841ce849d125211cc01293e91392160c24e80250d6e2e744b184ad132a1d1c369852b13992e762c180250d6e26ec29f86d3139b31444be4929893a00944e686730d4200949f486b7139227044bb859b0b120d2436987eb12fa250c1b292f2804b24a44d68c790049217e42f8b9d219e1e748234b9d8f321e9c828485fa09e43643d090cc804b321442f80250a561adc49489ad0b5223d48718b9d191616544e08c111369322e4bb89b519163072646c3d71b4d322e4da867f133932160128be3190a0562643c35d0705321642f836d004a26b460a88110aae)) (q (ReplayFast.packedGroup 6 0x15417487db0afa341c29084fb0f3e2f1c5e287c70e821c943008b7119821394274888304c60c245c5412987c2014463185e500d204a4683938f244648e2094c06900a2318c1f0860f0bca189423687972d1e064c48682b523522e6a02fc05f0666301a02fc05500be1efc3438c770072335c307805118c6179401783e508da16fc3128d01278a338403a8f0f272d01d60288c630fc21f6c45988b922c2244c48489f103d21b8437186ad19f5017e01c8cd70666301c1f2805118c600bc683860f0bca18cc1cb815b0fb61f7402f8c770dfa48043cb860502520ad403a9247125633ec43188690eb61d548b085bd17a219d448441298072335c1f2805118c600bc30785e50fba04a41da875f03224e5c8d591a6876b24ac3ad8b94832307a431986050f2e0f940288c63005e183c2f2839702b61f6c3af8757272e22cc45c91611206244c0b9867513e209dc67d86e1229504a63ed87dd17a21d745c940758fbe1f6c2fd874480bf01540d58c90807301540c88cef00be00e467a92092486316461f81c9025a301a01cc055025200e467083f7076900e602a819119de017c0288c630bca11d461f803922c2243c42d891b00ea341c2428d0108f6119c2328c1288f718340288c630bca18cc3f087db273a181431d89f70dc2318467d446580a2318c2f2844108ca33ec0f5860288eb014463185e500be0644677857f0af23e8c2fe918519f6110423a8c1308f207ac0b8885b1236180c433447580be4614094846719c20fdc603823780e249ba094c05118c6179402f819119de01d468380550afe15e4094823718b211d401c8c3f1f4617f48c28479246649bc6038007005e475a23ac85722c243c4487921526d631dc68281610c0216ea01cc05118c600e43ef87db02e61c8c13b8d050f8647da11bc19119de017c03a8d0700aa0144631965b0a2a16fc94a8fa31a0a30fc9b591650e4504a61998c0702523164a84805f00ea341c7c28d05230a4dac24384671226306c7d38c128253017c0c88cef2cb63e4c24285bf18ee121c680892f18363c54609405f832233bc03a8d0700aa330411b8333180e017c0948cf508ea16dc62c447588ea18340288c630be200f402c85b3010e04b461f855d0f2e18fc487913922c20ea49dc8173015207a413b8953182511d6306805118c617c401e87db106620d48b0891302e64dac31f82771a0a1e5c35a405f992233841998c07046e11d46098333180e08dc0288c63198217c401e80751a0e01540d581c518ee33d430c805f08822d0c7848c1b0dce1244680405f80ea341c02a81ab18ee18640e28cf5046e33040c88cef0fc21f6c23d844d19f608349c486b32cb617ec62c860500bd11ee0288c630be200f43ed9131177e3c240f486e10cfa1ac467d447599c233042bf8579013e0374227847514b90cce1998054846f330402a823719ea0fc41dacc070667070c6484237998206446778055046e301c1f58f7b19c108de0e48054832301d46838333066e15f42958191198208dc62c852509fe01f463b82e705822e2c1f683ef19ea47a4603423780ea341c0c88237034f069c67a423780a2318c66080550fbe1f6c306879f07da139c274919b1a0a30fc48782a101de22c4023955f08f5064629580751a0e0144631857d034e33d42f28191271e2434878823718b2149490a807d18ed08de03a81a7032208dc603805118c6341c67a85e5271e243c8b0802f02e609dc09d8c3f009e478a11bc07b24f5064603a8d07034e33d43cf860d00aa0fe41f98c0719c212141da84871a0233ec60d89f70362243463b90f1044a01840c841a780aa04a60e28c9080eb0154318928318b201d467a8cef00aa072409a8c0680eb4a0c62c80550c6233bc03a8c07036231dc308806502520fcc1f68ce1198212141da84871a0233ec60d86630dc6089493e4129a506316402a8075180e06c463b806500a2318c03885e502525a3c0c9890f056a45844a387b91a0a1c8c5d6412980aa4a0c62c863119de1f6c3cb87a51a0a04c49628c3e80eb4a0c62c80550c6204d467740559952245c60380750252190c67a8055034e335c9418c4e834f014463185e5005e0f94900813f121e33bc8b081a680ab0144631864319ea179403a812900aa32a448b8c071a0e18343ce823719ae0f9490081330272243462c8c3f235203bc95993968f3b190c028891703a108de3218d07046e1f3c03a862f2286596ca0142378c8633d403a8129122e301c654805118c61e744eb8cd716ea05844e885bb228633bc2fd81d5046e094c1fc8cfb1a021b8c5e54b7580a207424ebc5e5005e0f949008b9105da3a7a4e8c1610f3a190c67a80750252245c6038ca90c5e16ecb2d860118b2330415e83f117211e763218cf500ea04a4654805118c6245c603832d066e3414155827f16ea2da41f283f9057a074466b8cef181e3162321cca9122e301c321813f19dd190e03a86431a0e1eec60b4643802632a40288c63122e301c01787e1066e15f432187c11a0a3dcc42b90f124a631dc0b092128c87004c6548c4500ea04a448b80510fc21f7c196833718460aac5ba8b6913a20aec15e8c7718b2188cb2d85db19ae17dc4eb412999521e5c0948c171a0e1e746118d0482531e5c65487db0fba33d43d396a12af6341203ac0750252335c3178917180e32a4099813f18b2) (q (ReplayFast.packedGroup 6 0x26c41c2889b21c64ce4ad189988eeb26f400c89b705fa26a42c48775134258d4acb4775937a00644db89a90a924ffc4e28775174e26123bac019136e0bf44f24019937a05844af80191362248c4d489eb11fe228c5c783852c4e261417b89c50eea25fa491c9bd0032248c4af85d50b8e004400f899118f20d444b986ad016224ec98789989247257c4d882e9070a228446c89eb124626a24f5c4b1099500664de801906f627aa491c30f1321006632d837b02b2004400c8c8b011a31dc4bc892304b225cc0ec895f0aa61f44392903b280e2662664c34328721fa2662d1372b2d33066cf8f4f025a3bd265ec8a118cf23644b84ba786e205840b28127275d21ae2ca886a8a7f14fc4f04a01909226f24ffc2251f6127ee2cd880693eb1f540ec86bd27ed072e0e58c6909d227ae187899102b127a63df93ec93cf166c4b8c54113c113a64db84e5130a25c4274835309ca279a49ec7af127a0e124f3c5cf0bb2272c3c6951d138925c64b881cb09ca0ba44c289b713cb26f41ad884893c7164c9ef49d38852072421349cb8fba0de488b497198d2262a274c4e5039631a418944e583960c040088023020e325c75f41cb98ce072c4918c69197a13944f589e30cba10942088cc505ea274c63489e9139617542e3816102ca0dc416e814f024e4f044f386af13ca14ec5d344e5997a319c0e5892302c2057c66082f105fa27d432e8425083a10442118971140227ec9538f5d1f5e3ecc7d884e90be212c425484e51d4d27ee0af8fef1ede3fb47f2813d096212a42f88eb509cb27fc4fd84e522ad330663381cb12460584008801902be0234662865d083a1044211897119822802662c1cb1246004400c808d084a15147ed4cc19faa3f5c7b58fad299e3f6265ec1cb0022006493f47b1870224f43d84cbb86925a52634c36b1922058c0b28c69069e0cea634cc6912e532e640386e50b4d31a66348cb91c0e057c0f58f7699730044b1c4c69a22e4034634838d039531a61c685d50b8e1ab4008801918d2248a659c16302ca0d3419d4cb186d60d3c88b4cad8aa6529a653c311294d32968b3963c9323055c4c84c6782c2004400c815f18ce248a651c4cf28b526464c885c70022008c2ec874d021a325c4c58ca3137a25fc17b873506123b2a651c991131626f44bf898505ee3da264fc35f1937321481e4c97820a25fa4c8cc970022008c086897f0aa6153c2e38011128200642e783cf011a16cc08289911933326464d8edb07d63b3a64dc3d907be3b4264ccd351a660f4c69b4c9780460044083897f020a3bd42c985431726264264ac4d309dd324e26485b4991b004400f80b1255256ea645c16102be0742642c94f114652aa63cc011004605940af94f498ef094c32e892298cb186c72e4c6185fa26da409c68b10260c9c198913b0aee19c262bc19722ed29a60548a94944729a45118a250cf628a2627c589161d31266248d4f1e6204e47464c49989234dc0998ec4989304bc0968d728d0f0914343823e816730a46bd4015802a002c0594c45878a4f022b6c58b0ad930fe2fa8886984707d40724c1b8a6e169260bc9d1102130562cc89e098271cc42784c0f89ba047c29247838f061df42db4c07a9d2003c8d24bd186864bfc1c14bc78b361614412903c978b4a742784bad86be52aa5cdc4372b392e562c98b93898616d25c8c3530fe92e2e1e2849496eb164c40889d110252dc636c86d50b6d00ae1f5802a841f07fc107833a9687187c38f85b693ef483c8a249d987ba12cc465928c93af0d54948935f22761a4c2db49d18c4a44ec333810a92a7199c31385b6928f154c32c87c6925f196c387492d8d6e5022495c343254a246e87d8b8e922f1e446f1878a9207012c72083b90c021fe2009c01328a122c6009960e915f004ca4c4883802651a2087c013021d21ee00995888adf004c2b748678026562a430c01329bd216e00992d69067004c9f7482380264f623fbc01329c91f6600995268f3f004ca94479d802651f23c9c01325111d5e00990fc8e8b004c9ea47238026506a37ec013287d1a3e009925a8d0f004c9ca467580261a3a321c013282918fe00993788c63004c9b7461980264e0a302c01321bd180e00991d08bb7004c8e445d380261fda085c013021516de00985da804f004c01344ff841a1e4a272c03d007e21bc2209131075207a445789531046475a23dc60d275511d61ae887b294511b606d91c088cf0c0c8bb44658c1a178496043b58c3601a489593cb13e10cce2c4859b27e6169418a9612834f16242cd85d28327053c29441918b1a4c62094c045076501d62c6961480e7013c906402b8fb24714015405f8c1e27c202ad67d10ad00e60d3803919ae014463185e500be33bc1f080551a0e13ec3cf83bc80ab04a4680803919ae017c67783e100aa1f74039868718ee11b42df80750f1e0ad416b89d9125501d601c8cd70252340402f8cef07c201446318c910c1e015427c91cf038601d40178c0680e70f84307805118c617943cb87b90c7e3414487890d22c246a43918e5324be30fc62c8c1b01de0b5c0398861025631dc27c81b1272e301a094c03919ae017c67783e10c1e01543ef87dd0afa04a463b86290322448416a81b10f721e546038d0509f24e5c911892c8323004c3ef87e10072335c02f8cef025231dc8e483e10c66) (ReplayFast.packedGroup 6 0x57f430087f0908b02141ca839701ce0fec45f884499f7140c1ca8d010b26264c4b08cfb010a340c4e3822312ea19fc05491ee9a0725842818993010a33ec6808395072e0d7c68286bd12f6500c0888d471a0626e26a3c2fd27fa51bca854d0592c2140c4c9808519f6340468289b90c6e4b749fe4d0586be140c4c98395072e340e98e89812956227c460854307f534064df8503072a0e6433d858f06864ce44a588c508aa33ee250899299db041462645098ea204644fb4503898614242818b95137d25b60e281c3085d140e28485530a5633ec281896d1371321618b89da92db0e544e389bf05fa0de44d8833d06a62604398810509e6236c416c8a3105a2396991837c8a07154c4dc8cfb06be153429589a307360e5c2ce875b0a064bc2284c5090a56154c67d8973137115ce13494c08a1334042c68c85134614244e3859d19f614cc3e9839b073233b42b9450999f60e6c1cb943d130e31ac9f689a30ea214cc08c850912da2392680ccfb1a0226e2179c2f3109134062a2897299ff154c9fc4c85878a321267ec43f084e10b4022863e990b16d42ba8c8499f7055c4c64cf9a4d653e267bc2fd1091324e2c88c9299e70f144d14973872a0e6c395858d237a4f922b9c9730ae533ae1b989b089ef0d2c8e6422f832e0c241b79229045e0922279c4f30ac213da674d3fb25c5339e05d92e099cb339483b83d9212533961f883e520b5338e1a686ea98cf1a442db41918a8240f40c8894d0ace319a670c5930f861efcaea87f499bf0bb41788b6c99bb01dc8ca441d808a1074906486f808e21ba5a0c24b1ab91bfe37f912284830d9c12891f1269a065c19a8751168209021d0c587074126461b6834f0b2a2642667c4bf0e9132e609e8d2e9143228446c889921c20d7c2cd85891972333a4afc67b12bd2dd625f929e96e3041455849d78cce56c22b7c5fb0cd216da008c0110add032600880c8932300444c84999802226623c1c0110f05254e008895293a300445b849c5802227424dec01113ad26c60088b74858b004416248b1802222c24d4c0112895043e008810e9077004441d487b802221ea433c01110cd2186008886090b7004442d4833802220ca411c01110451fde00887f68fb300443ec479f80221e7a3cec0110f391e4e00887928e8b00443a2472380221c8a37ec0110df91a3e008868e8ceb004433a46438022190a31fc0110c7d18c600886308c33004430c46058022181248fc011123d174e00885d28217004408545b7802216da013c011004d01960329248931749643fa45d5826204f479141cb826204ec6a3401199ba00440e5834d192217541c494dc92e7228cb13495f8b1e2f420b1c59b19ad0046008825719b90066339870680230064008898b02ae26a2008c163002226f20b1c95f19ba0e3c0b189c512e6166c66b825d1361337600c898a99b315040d340198022006266bc4b12d01334e4298de099a319ec2c7835f17a1333e2c48bd0802300444af4ccd86ea25e2665c1792a7915be1a7856e915f16543fc41818e1e199c38840cf830222ba064c0cf0192009c43d937c9967196c1298cb183a6010c0e6491d923a45947b94c9784de03ea646c3432a99322e2e886ae80bf0f9402f446d87be11b2642d18b18f3053c2914c778f9659bc3e84c718b121cb48d988a498d317d42f987f098c7003c005812a98c311442f5817128a65a2262dc3492bda1faa62bcec7025a35d24b1c9631bfd083e028820e9853102c11b49518b36254260bc3e318512ffe1f48bfe96870bb4b33416582ca2d0a605c6f3224d26ee1a6952e8f9b0d9c4dd45c587ba1f322ddc32d0b8905860b085ba974f01446314b8f8faa4fda5acc35d29392806afe94168fcf0d143f349f7867e302a4f5c33f18b527962f993da93b70bd494349cb85ea461a4dbc0511e251c8e181872293430144a2046eb84ba1baa111c35504451e7e1b9879e8f071e0c4084999869e0db44c8cc172311091e1b68246930b31c42d2416382c605943ee836d067525e63ed91ec8bb34b1c3a445d5996631a2175c2eb04c6076a2e7c3030555171e2cd92d289d30cfc5ac40118022276c0ac44e58a9a4f8a083c3c513ed008e1508312802300444ed898a803f1d6c71f4011803e26442c985c70bb2004434e94a90fe20d4c3a54011803e264464692cf09ca13a41298385113621b42c9801106a644ec339899912e625e40549358802326640118011020e25cc0548c971bad13964c88c6082bf0d4ca0f401f86f6264400f815f06aa0d4c18984e504be500c093874f1341057e646816302be173c10a81ca8b9f17542e789cb02c61f6c0b2833b06ea1b7c0a9801f191a070c4c28e3b1d06035c6d5401f93221f6c2ea85cf02c605944db89cb06760dd41b886df003e261482549b78022008c1a9810718c2325c76649a1931626dc4e2940b1341264698e899093b71f6c658498586ea25e44d886bd138925fea88880c803f0bf400f492386e255b21fec08507f91dd63df87b7055d1ab633e835b17a10dfe1808c56803f0bc44ed4019803e27141af8019136e0bf4500401fa7d2248c1bc8019136e1f743ba89bd05fa0d0c2ea85cf0b8e00442ec8165003e26c44bf80130d5a0dfc44d90e326722664058930e92ff248c4de801912fe32149f289b6924700644db89bd05fa0d0c1ae89790da2)))) (q (q (ReplayFast.packedGroup 6 0x5244339930f013e231467f8ae2935b164467f85b527da50f43df8ac715fa2b8c17884af206d0a1e14389ac88d30a1c2344677850e19da410c28710410026143800891cf0a1c47345bd850e16f2474c28711d12066143881890370a1c40d4d479742351c6ba8de795de284449d8a8a9bc3078443d4d7595de163c6ba8de1286e1cac57f4de195de163c6ba8c9b156a50dc5e887250ce64ad26a3cd47174135d61ae8aa09a8f28441a18d4715fa2a84577930d1605351e05c86b715fa52fc5774ba197422b5a682c08529dd33e6987930322ad33ce2a9956093730d344dc47ed8b1a1cd43f64c958c9e25025f4c25b2a912f7601c8f809743055c0c14b818d7a19ec2548b810dda0c6418a90ea96af133c4c14b198e721d044194afb886e37942c083a5192923ae042940c918b0214aae48258b66367a40fc5b320dd203e2a98b928f5b0d745ab47338d0a02a44a5894d118a23645d0845a89af0d845834113850e1c4c399872b11d223ac477881f0ed2135c089418382b22bec0c1874f03062c0450887ad06d6203c1a681df049a0354a0189ed19220cea265c8f50995203e5ee8a8a8f5b060c5808a110f5a526ca618b0315fe2bbc545859b0a92129c48347ad84aa4534195872683072c044128a11030655143d6858915fe2bf467984b1226e59a23d6c1832a8a28441b58aff15fa1524258966911ea23e447b90e31052209c4988a8b16321d445f487ad0e4a0d2c185817504ae51cc6f18917101e535a3d6c7ad0dc646c25f4caff183a1bbc33d863715de2b8c12b8b2f897a155c7fa4b1995fe203435b86ef0c660c2c12b85571fb9245ea2c8916830750f40c18ac7156a208e13182ed17d1060eaa28afd142202e435b836b061a0d2c2589183104619543a087d10a563074339867d1516524ca478183066a09aca3a48259602284458c8b2f1606166c6828cf90b122bfc6798549104934162cd8aff151633ee1a4853e99e733cc57f4cf98b12096c57f85490d062e745634b1994222c645974b33868e5a52597cb2f09622bf2597c58916062bf42e68aa096332c641b58ce2963328442c48b3317ba2c642588b2e97bb33e42cd8b02966728445ee8b0319f61274256859b0b122a845458b3315c533ee2c4859b0b4e23d4871903d15692f761b58cfb09622f744b78afc97bb33ec2588d0517ba2cbc2cd8cf89a0b33ec256849d154216245818ae31516166c599c3650cb20d244b8801991e623d487090e3100e1fac35b801896332ccc58c85cd165d33ee1a5858906d62a8458183652d061bac57e496f84b625ba67cccd715f933ce4528ab499b31cac8724cd586aa26c2663d35f195533162ca9111086e1aa42c08719293e4abc300916b1987003c2704cab90221dac4114c13820a304a62dcfdb189b12f42ad45ab86be16ac9844bf786ea45225f8c68519b114fe95291370a7d27b64dd8c3700f20b324e3c659232926fe1e7801709c1228645096269373096c3eb49b386aa4aa44d5c3b12bfa18043f949a38c020ec24cdc6d50f051db63bb876d0b6d07960f2887a9327563c43d48138cd244ea363c6c7102526361e28437097a124a190c14f09310a1e14383211355261e2ce8ca092ff18fc0aa497b92fe4f4a4b0c3c5100e201435b875119f121561bc87f6908b19f462d43218a820c8240bd1bb09e91e1e1e38618873751ec21383ab10650e667c08528872f0cfc398884507010e561bc878728250c8614389ab0b0a258414389ab130e166c3ea8855072a0e6c1cb8399102e169419088f311f259049f990e111821adc3a895d9132626344bd9309136633cc262929f1986129c4cd498d93460e541cb8cf301aa57842908cab082612624c3c9c7130e0a1c0ac4987930e55144d9498792c2215414389ab072a0e5c25885a911f22304aec8993130e4f4c67980b90912421a4c3c85513460e5c28fd3ed0a2e147c84749818b12331445248c78eb6231a4bac975198e106c5f849758806101c5fb4855850e0e541cd8397135616642c28c1511e623d446e88d50a0a13bc276811901fa04143928987130221540ac497386e20c0c7b0496b8ea24fb2281c1050a05231e17d87ae850f055c143898c917b07441c881ce908b231c27945038e6213ca22bc10518990a1e143850313250a1e22b896b0b5e14ac42288bd12e60a1a45ec9b3086e21143cb85030c6e00e499a88bc88af115c4cd496b908a115c9fc896b0a963352143c503050e26fa45ec395072e2dd4849905b0c3a23f2422c457133625d429588451372153c4f689bf27d225842818993010a0d0c3e9839507360e5c1cc858d1346271c1af859d117a224c42688d711be22642778505025e0e024f6c503050f10dc26685910d3a0a1cb0687f1009648624bac84508ae140ca0389ed0a86115c4ba896a908b115c422899a99ab115c4bac50313da02141ca839712e921164d9896127f2140c4c984af0a5612fc2c88085108a027c8ab923f2372366a65fc4370b22500c06a9409199e1b6cb25851b180b00e42c048e1918223824bacd9f20de4bdc84748bd872a0e5c66a8cbf25ee301222bcd4719f6140c1ca839b073226cc4b0858b1326128c68288bd1186235422a845709da13bc33980a90e4a03f40828975285a26026a3c5030a86264a682c395072e02141fd4d0387660ec40059642989b02146264d018762) (q (ReplayFast.packedGroup 6 0x3dee0248fe0948329047bd439b8aa20e6a7d1c343162d0e6e26083c50cb20e6c4c64f95824a33a27c9d0ab0dc642b27c7c48b1f153e1e1a18a189cef2f2c3988b729c5302e41bc887699d31e745db4cdf886e124c91f89d0976f33a40568026970b0bf4aeb4b6f825e40fa5b4ce291b32035c73b4b6396d2337c5b18b84915712c44554b6999be0bf417b8b6896c70bec5b14b6d96de2db439a8bb696df1cc43958b6e8ae70c0c2b94f858aea14927bdca790e6a28fa7b7c6710b6d3dae1808f6099bf0bd466f4f6984d20b9a34ac6a70d2a16da674cce9004d3d9e0ef824b04293d762f293c49e47511c7ff4f15a00e540c75f4f1385621ee41544c23984616a2787c72b09e13a0e7758f4d025e40da73cd49300253996a4a86aa852b014414a4c75a6ca2ffc63a90529bff15048034b3986be0d9459c409d824a18fc301809c9bfb1e7426e8f810a452f0625684a71781379e1e587770a4d339681f8f37026a35e20c8c105032107d62d481f501cd1d1e67287469a23366cadf8e7899d3180c96f4c9d9c3a38dc6f58e2297a7078c10e4bb984de0b725bed5e10a451d2e352874a96f701c464e4b318a822612464c551119129ce53584a514e52bee301833a933f085410c85f3244d2326262896090e70a2c439859f04ae394a439c24f05160dac22e47ad8ea205aa3acc12b0fed1d4e1c4830b22251b6600b800b02191b3e0968ecc8cef04bc7a7445d84ae263a145c24f02b2164c14592cf08ba1a743f884cd27ae2184323d5651bc911760ac828b049e164c26385b50a561b3c50892cf15ae1b6422e88c90fe244ec39283270656191c06a86d310e62bea323cba115de2df478787ad1516191c1be889f113a267c57f8b03108e209c475893d0f661d4c3ac86769193093c0ac828b14224b3c36784c70b2616d456b86d908ba19cc5be8ba10ab2191c439c0d50da6126420682530e1d191e78787ad15160df444d8aa110da4d6222ec15905161b3c508824f259e2b5c36c8593098e16d45d087db06a61fd489d85590e861cec339863110660f1c323951b09261c3c068815301aa032c11984311106022cad383a515de2a2c2c5845d119221cc9ac8aa08db3093c2c984c70b6a4b3c98e855314222cc45d080b70db12cc65bd8bd317720d7c68846d994221b647154afbac9e092236cc4a315c51b3e9f4828a859700f42f883b485172bf456b824f02b20b2c36c8ce916060d7c14584370b261f6c2c084d315fe1b3c57d940301aa0dd435b80f7199e2cc427095571132226c38e90e111aa201c2af8c1306fe2ad2367cad719d2093c0ac82cb0db20a2c58184370b261f6c2c08aff27fa2264870887515162a840ec95310d9e2b1c05d8371281205549178e82851710dc2c987db0b02134c25f91110d521c946f283a52252500c5818aff27fa226444d90e111aa1514550828b09d933a61278159059612fc5088593263a203c9548cbf04be001c7ff8ebf095e2dc236cc4370b261f6c2c084bf021e4fb405c8c3504461c7436c89d10a2213843c88ce9247e003c8fd47718e621eca165cafd15de379c508824f02b22b5c165859309522bfc17e93fd113e2274a0180d5108e2304414885302221dc457184c317263ffc73c852b028e035c12580b71c55379e508824f02b22b5c165874f0b26203c98e8b0306be2ad46888ae28ee312a431b854b0ee20214462845307fd344619f82f7020a0df4a3794bc85972bf45778a1115ae093c0ac859309520b2c78a8aff1bce0d54550913b0d7a19cc78942cb9422093c0ac8ad70952164c98e8f0f05960d7c6f3838306aa2a8444f913b0d7a5452165ca1109522c0c12781591422164c05c8379044650f4655825f016e2e8439e86551bfe36cc70184c310ee16cc242848924a2318c8d28e651bfa37ec1658d109e2b093c0ac85931bce088c5814de784be379a789d53b27f90e5e17b8545020a0e5a430c437233e21822b8c6310ae11a3e9af868e966355d41c282fd16613c3e19f8ab4982715146094f09820a0512753c731020a4caa0f9c0a90cfe07ca74fc0851ad13a3e38e8e8381ee1382736c6a50d2616da729c5412b69393e184873f283119e6398810503b518d631a86790de13936a7189569c93160439084e09c6b2d1c7f047ad86be1eb2717c4a70cf6171a6f3ca11016e2e847034d75895e556a6a3c5890b4e44dc9924c9b95fe58445814b0584b22c12101c1f704060cea5d0caef01522a2a580c6d3098e24ba127c24f1601176632d87c8849f060c64d824f0bb22e84ad18a8b1a8e2264870949b16060d7c57e966526362bea6a3d6271605326e5d0824f1bcd2df617e82f716f9093e2ec8aa31936060c2ec824f0b2212fc21b8cbf01aa500c9e0955701ee16043ef88670d4e33461d58de49937060c2ec824f15f70354a0449ad8fbe45e2127c5d903be26b4127914c935b17645d0837715de2bf46688b028bb32e840c18d4715f626b4550835d1aea0d74266859127be154c2c68bd10ce637949579649009647ec2ec940895f7351c5d08183135a2a841ae93e90b2213343508de5086e45d444d8b0311aa438c2c693e51936585457f8ab50e4a501c1a8947f0a56154c01c8f8d29a22bea661ccc3128126b655081831a8e2e841ae89ad1aeb33dc57f49ad942212fc4d6834322ea2bf4581889b113e16ac87188470abe) (ReplayFast.packedGroup 6 0xd3412b856525520daca9a814f000e1ad40bc899b047a14a488e922f1cb21a84447879c847b0f1425e898d09ba43d43ce861d01160eb4215417987561a9c0bc86570c0d08460fe95ef04ae02748b6859f047a546412b814f092208449bb862522d508f68b6859f013a57bc12b855d069a15940fe814f01764aa40689535222a0e4c11e84871f6620749bb86a70f3a1bfc0bb88bd00fe44c21c9c6b50b3e157425884ad1cee1504861423d8b3e15742a090a2842315741a682570aca053c248823d0a46266c2ba86a7232107f604e8c450b3e57bc12b916d0dbd02760fe814f042257bc1a6914906d60e4c174809d231245b42b2953510fe2bec0e486730d3e1c3c262849d2c06167c24393770ea22f3c47a90e3110a4fc418a836306ca1fac5a24885ac8a2c5458b8c71157d21fe8a48211013a5434af7859f069a54d48a4856503fa053c108809d231245b4b038fff090e4ddc3a8887f2c0622149f8836306ca2a62442c59f2c8a157457680851b3d21fe0b48c5283fb08448a481fd098a45b42cf86df8aba37fa2cbd19b0a4d084610880bb0dbe01fc2cb849d22611b7eaf78211029e0d348a49535000e541a2cbd149200a3ffa108d1490b3e07f42688211013a167c9bd91492bde07f423f836b087e25fc0aa812527f60d341c994af0092012c8a4859f09a2127408882e92bde02748b6834d2a6a165c8c791530a564db42d488f710a605147f584eb2021165e0e7841f1bfd07f60fe8fa6841f199c30e86f30dbd064e2fd82b0813b452404e848f22da57bc2cf820f110a274c0c986cd0cba1c2434f86750fbe136c2cb858083270d34a6e834d0aca48bc88e849106162bec43f8faf0325274e1a6848f092212241b6881113360e4c57d85fd13a6143c8d586a50b2d2bee1a6903a910b0274af7834d229215948b6859f110a551411e48858b3e45b404e8491229257bc1a6820f029e4ddc312806b011a05dc10d803f04320114020848917761b7c4cd85fb0ea73bac83384eb2161083eaf7834d2292083ca6e423d829e12443a9855d09b6148a107c09d2bde0d348a48565047a1244244820f110a18740df86571336086c32e86de910b10ac49981ce841f0274af7834d22921594247848922da083c0df88852a8a1bcc32888330b76086426d92170b02053c2c18bc10f052216107861d013a4524244916d177619848ce9217029e1e0e7758f4d025a366a107c09d2bde0d348a48565047a1244244916d0b3e073c0bc899b0f061c444198389029e083c38f93768f07167c91787538922447437cc14f26ed08462108dfe83fb1e0c791409da29257bc1a694dd0422027437c81c91f4d0276af7834d2292159404e801504223024a9a94dd22da221424e84c5090a120437a926f0b76460c0bc81fd22c620cc26d85810b0616ec1a6856506d6325c3a9852b18a61d1c5f34885802a1c443c188848423167c8a495ef069a53745c584d1042218740df865713361b7c10dc1e32905084604e8b8b090a167c26880152bde0d34a9a91490aca45b410d82110402460c2108afb245e21fc88e8faf0a412bee1a687dd06da325a10dc09d002a57bc1a6953522921594a6e85bb0436460c0248179133648bc57d499b86da266a5c5c09d22921e0c7d348858422460a3c1c015110a00fc21f8b8b0119086e01f8f7a813b4524af78783013a1bd48de409d869a086c10c833102ee02723c1d1492bde0d34a6e91bf0c3a06fc8ce82150662078c3c186dea37f57bc1a691490aca167ca6e91bd09a246fc1c48155013a04940bb9182a37f0d340de808b042a0cc404e51bda2923c8a8c3c36713593c8e7918e6697b315245ec4217849a077c1a6821697cf461c5f34199986e06645db419d833a30da8dbc683157e0bd478451b5962a24a456651ab8fba160204ec155023e25fc21f809ca33b17ccae24fb3890e053c2ae881d0a461e740578fb2a23f170c88f43fd8a8e0ff25e7c5a90b4e15242a3859b179d466e26d878ca323223c6fe49f382ea27cc88748a5954e2aa44528a96a31f126caf0926b23ba148a8c3caeb21c6461a8c6c3c52315325eae08b0b0a4104860908c96a30f4b645745183839e5a448a9503b837a40ec10c4f7b837a47525e0c4a7095a586c5e08b890d062ef210bcc431ef6085a8bcc3bb29f545b6af7834d229245b4a6e514ba2961f428b6c3112bdd45ae3ef86950b75452e213842d008a3e5a8a4c2572bdd44ceb438d792d0a40fa898c5411845449e1de8ee08d9f1b3c79b4d618fca2be433d8b109973577c6b0813f197137a62df8de895f70d341b58155023e09d457d5125866a0784adc4b3f967e1aaa890d22d0431445e0ba9473221d44568a191df0a4d444e00a926ea2170c44ae449cfa516273a882ceb91fb604bc79351038cda1b7a87ec1331e9943ee2688fa6961715f4585833aa1ef15fca7c8038a1eb136c58594950b6d2c163288b04a1e70fe41f68d7c93a311dc231477d81724fb43be89d0855b1cfcac382aca1d7109c022842ca1bf0d4488250cd8aea508a827c83307963eb2826c2592a8d40ee01f91d494030ec43008a0081f718fc07d45c78962171a802c4b1094e2bca801cb17132a2aa2458c5951161204e409810a9fbb3e3410c4fb3a94208627d7c3550aea136c3fa874b227533360ef8ccc9f5b10dc26084929f4f3ffc73380db1ad9))) (q (ReplayFast.packedGroup 6 0x1adc22d843126f515a62c385688d4f0a8c112809d006657bc51a86a7048e1f62151c225013a29fa112c199006657bc1518753044a091c37c836d848e027454a4225abde00cc0cc87530e664d04151809d0d6202dc11285491625089605493410b52212c47c80bb10522c5c587836d27a64fec5c5867f289e08946fa4733813a2a4c39987f98a922a42399c5a911ea438c5488a8f0cf61cca3a9c2a3013a288c3a9824714351d4e3a98a190fb34c944a688d92cd2285a3a9c09d1452289cb3488f521c61cce39591b0854702742c3859b0b9a169c47a90e3054612265479341161d0a8e53a93251449066604e80330b0e57bc24487d90332091c3a98b6105461ccc58f4753abde00cc04e84890fb20e8447a90e314fe4c9455441998912027401995ef0ea655140cc8c3105451f66aa286a68ea7122404e80330b0e166c2d388f521c61d4c2a48033013a12243b9c59b14fe241c554475396ba4c9458e46a7986e28d228fc4c50e1112262a095ef0a3e091c04e80330b5223e442384890d4e02dc0538a951c66154438d46a78b5223e442388f321c2166c1b288c90d4e1c6e9a080a911d62baa353c36b013a1a9c1a586ea8d4f2a4c5e38a808913027412384888a3f1504af795450066027428f86a7152a1be69a08b168d4f16a447c884711ea161cabe87510d4e1a249a08acf0d062c4a353c12727f6270405d943b1526438c548934315011a262c385d79522175c541451f813a122650d859b08f7280c210c90714310a8e5b09325163d06662a48b5e82bb2ccc54b41438bca0f9442c41219ff627fc73140f18b0e2292060c12702421fda019d5ef028626742a080f10066127c2538a0c806703c42cf855d2bde00cc07880c1013a02dc3ed85870b3e428c71980a706d655f41b296410ea21adc0ae93fb02aa39f465282250aea117c7e7415d890e1be2060c0f10b3e027406080b70aba38ca0a1c0f1177603c4019859f013a13442c380b7028638ac0ae85cd014d05768ac8a14828702dc0608e2a81e3050c07880330a82129c26283c50fb6161c0ae8a0506ca55f4b2087510d6e1a9a0aec4a71435050e07884c5078a00cc2c3809d016e38ac05380c106ca4fc480487510d6e1dca078c08f0a82161c0ae859b0b4e02741e280f1154a28140608a7f0cfe050a078c09d2bde02dc1b5858702ba166c2d388f511860f141a787db0b3e0d942e6957d20121d4435b8199142a45641518421082625943ed93fb02aa4deca3c811f024a10c421e843f004e116c0f3867306761fe4078871b052e014a151c3c5228a149c0a795e083330f14353415d8a8200cc0ae85a911f2211c04e83c507a257bc0538a1b016e388c7158e330842104c20f8d1d1c3a38dc34485e31172244c1b58e070722038c70980bb08f6055428b8e3e82bb129c0cc4143983a03a635b8b34818328140548a7e814f29a450d4033abde091c01995450a82086a019d5ef232e52d4aa2809d016e1504019808f894a129c50a4033813a0f441b68811231200cc24488770a2e044427c85a911ee214c28f8fcf1c6639f40ae8069239e023c45988b5107e030405380d7103604040a14033878a0a8c1e8899906da20448cb9189069e1f6c27c8fcb231a38ac843815d00d2473c06880cb031622ec19d8753000e559c77580e900664ed405188208ea70db41a787db0fb22f0444185f30bfa4aec3a943fd895a0ff2455c8ab14e519e617e86788d87019c361499ba45e29da0bcc25902f10a8e4cd9188852b0a8c14a4b0184a62c0260ac52d1829140e2a2850289ef0d9c27b46ff8be61bfa012c533004921ce04e88729f67101c97b4b4183be2d0261fc7b5187d0dfe1b7837e9f5f0934ac643b5807a0ed2361c61b0d853dee29b92449ed716eca214ef385ea2232108d4a5042218940834a3786ba0d7c51b4cfd86862bda5a9c35d06be2d4a384c551078a19649c88cfd2296109c0e186df0bfa1c2267ec3c50aa2196424a8cfd296d3a6e2a496409cef0d4c30287f49c9f2a547278ad0986f28745178c37146d15a66a393250d0a15a49264dff810a308a64bcadd15be166c5428d4715a931c60c5941e986f166c6a34c1f86ba55d25f3c371024e3daa5a2cb4515bd2f061a987430fe52e2e33f86ec968b2b0456d8b378a92175e2cd85d69087151c47585871086211c46188f926612cd647a936911f12c2e59a867b166d2beea8b87410b6d29de8fa8952948f073474d81d293a71d74504453d8a7a291a22fd14308be148a3b9c773093126ee12d834d061a5372478c57b073122a614c90b6910b1af4b20487fa76a3afa10dc59f04351dcea7c814f25411b7e02283b88d4f53e424c95e90af6053c1cc45298a82120635e8c50813b57bc04e8393000e4ed412b8ebe88bf450cb04439384ae0d34a99421b977613442ae90a284230f14a52918d241e440a0ccca77094a29ba04ec09d29860844af7809d137603541a6824d03be3bcc478836908be30dc0cc8629034a307c10d85b68423027406a82112bde0d3404e8c37137606c418581df1682117c3a7824d05d20da48b6940302220f1458586b71f4e324424e8481192e160429585830b5246d447b8853236e051411ec10515590846af7809d186e26ec12681b10b3e43ea0fecfff1f6a3fcc8068feb11523dda0bcc6a10ee502760fe95ef013a45b410883c5131a) (q (ReplayFast.packedGroup 6 0x48e2c385a511ea438c1a387e90e4a1762047c4cb011e048c1b5831b049a077c4bc80d513da500a126c3a10996048c2c3836b049a17342b28393152d15962e6859b0a6e168447b88270aca117455345658a6e1d6c17d92da849b166c29b85a111e643841b58aa529e2117458641238996023c1d0859b0a6e161c2d088f321c24a3c26581230b762b3c126859b0b0e168447990e1251e23d4565867b0ac916ee2c3815d9596173454c412382ba048a2b2d0e30b36161c2b287ea842f085c5a04565862a201c35b8bf682bb09341a6856482470e8426587130b3614dc2c385a111e64384410812302ba400c5874123860e0d341b582692926525432186ab1cb6048c08e82570b76507c89294450c0505762cd858710960574552484b9312009455c48218b3614dc2c385a111ea438c47990e110962624a78882117bd212e1a695351149208671794f116191c4e2cd88210e26285450c8b33140d20862c3872f942a173450244cb89960e8429b84a70b36161c2d288f321c24a3ca61872f137228223fcc75b1599132e1d0836b06361d4ca61859b0a6e161c2d08ce311e64384947858709962b323a9c34d13dd1cbe50294f1142d0e862c3831b1422129c1d0887311f202dc5d088470e5e2bf42e68aa101aa503c12894ae8e5f093c1a7872f18221e3c64d8e3e8e5f093c368c34f13dd1a9e18a92f08baf2c6c9928b5a8ad32b3c6a38a8289c7196c3e744cb8d062a64a788ac688630d7c1ad8b98863700ccaf742a3a1c624c2019c431048e0c6c57c843100660c6c151859b141e1a9c66b8af7069e1c9a151c2a306362bca218c03309961d3c21844cb80660a8c18d84cb15e612c42cd8af52cd223cc870926d0a7a2b12265c31b141d127e89b893085470a8c24e803304aa1b4c8a695a10e1e0cac0d9882a85470a8c019831b04aa2f941b48ab30322263c57b42a380661b44151843186362be2151c31b05460d3c2c289ef093d0a8e2cd803304aa0c6cb0182a3173a127a151c43111ea438c57a82a315ed127e57a8b371589115689b92a48863169c2d4858917b110861768f08863700cc3a78c6d093e023c18d4021824e008218dc59f08420c6c0ac80330152027405b872e8637108418d859f02b210c41a78727006510c604e8a95013a00cc2c383a111e643842cd87f90a7a175a210c31b0b3e0564019834f0e4e161c50d859b0b4e23cc870853d10410c6e24f809d0d6202dc265831b06db02a43608e388637027424f84cb08422a1404e803306da15a44258a93074223d487188c311e6166c3ea809d0b0e167c3f591b10ea60c6c49486b701aa4dec218845509c62132425c09d15261a2633d8a8e8ad30e8447990e10b3614f609382408997280c265859b014e15a453e44cb9a8e2862210c49f013a1ac42c38033016e132c21080a90ad238e433f94d917462f8459b8bde8843286c50b859b0a921082265c09d00665364344449f8066132c24f84a70a7a212c12a8be5000e21fa425c51f14a514f6253858700665364786853c903703541e5849a82970bd41a28263020a052a265c0330996206c1ba859f02b209544c7481b813a02dc40d80330b0e2d143448859014e212a42cc587104202a4425c2551c0d208650b8b371411132e04e80b7103600cc64b82551042132c87193252b662862410c03310422f9404e8a9303222a02410c09d0b0e20842cd8f0d179e23d48718689264a2c5a410c5870d12351c5898acf166e2c5a344ca950ff21a2240dd4d9006509061828240902317f4300966a90030c2c41547d98d6e1ca23b4ca0901522a0a3a9cacb19762a0a399cb1116662afa389c2ff1f5d1c26252870910e24ca2384c58711b2225c99846f98b3627e440046c18cfe4a8a340c68517c10e460038ef4864b151c4bb88ea844f062c86d8096806700cc54f8585044d099e2588c311261089e11380332bde0c941238af90a82099a192c5410066089c19295ef141e0e441b58af9200a2bcc57a8af70b52465c8c488f7158a1adc408882705ea30743a886730f5e1c94b354391813a2a241c888f5200a16a21c8d0e312622bca192c2670a922f5445585cc84cf0d94b2086bd15e5044e08982671041089eaf795450066089c57c8325133a2bda192d5ef0066089c35383250722151c28f8ae087231e5c4cb834903b20d942cd87d309f255f42d29641034e23cc47a88f90d7e1b0434090e121c6211c4648ba515c2581c389808501ca16f447480e7017e02f447780a5104222443b443258066283a113d54515f21f542cd83650d4e076457a85490d0655f42d28ac50ea223cc47a836710ea049c9fd89c101762acc113818905ce0b8c1308391191e0c92353c09d15110a8e9a18ab2844b049c4e04199813e076490140e98d7a3a6a019c0e9094a129c50a80e9094e281407484a72bde00ccaa28a1a8067089407484a7093e12740198587054629940cc870914f106661e283650a923a6cabe86830d6e1d440cc8a4e85470d245f8422581d2129c252849f093a161caf7809d143a28845129545145608943848a26844b0d941e2809d0a923a6cabe86830d6e1d4450f8199a1ee5294a7c95e9024e23c2074c0330b0e57bc0cc822505461a9c054856916b619fc37c884316ba2d3c1238b61074223e441483c501d21bb237ccb5b0b0e167c2a49669109623d460e80bb1186) (ReplayFast.packedGroup 6 0xc6c0f880f1064a1cf4b3586730caa177405c80b70f2e129c5d08e2b1c6e210c24283bd1c450c9605c86b7016e129c2c3824f0b3214dc2d188f511f2438c41493e90e9e1ac41b6841e843757bc2c3801503e203c41928537094e16642d188f311ba0de418d859f23124fb42ab87512146086c43b436d87460db220fc4890bad102648b83678316079ca2693d2864b0c6c2cf8ba1016e15042ab8e3281e303c4af7421b82224f22078c1f1002a0de425380f1198e46249f6862510e614dc1bc831b0b3e155c8518325043621dcac083d1211e0d9c1bb91dc86cf0d9c3c8945518c61c5c1dc91992cf50d9e7e782b5254d0c961a68be918a61d4c42740f1802a0ddc00a8beb002a55142c381f110e614dc25385990b4623d487188f311120d9c0788325154e102418a831713b62a621b3c0152a8a161c0f888730a6e129c2cc85a311ee209c42988f311120c6c1b38409296a107c2198b13159e3bcc1b089db0e4a098464044338b0e21cc29b84a70b32168c47c882911ea438c33d87e50dda1c9435b880d2b3e515435582571905107e5868acb02320bd40a3807f04ae0c2c983440990e6129c126837307431c9407e8f7a86cf55142c388730a6e129c2cc85a311ea438c479888906ce222c1d08b13157a2b3c08c875f09ad0e862cc89252d2a2aec556831519090dce1a6817505fe37ba126c34d02ea0bfc4b341f194160dcc12680150fba161c1a581f10b3214dc2d288f311ba46249f687512792044408c93d318e228221b9c24d0b0e0c6c50880b70b3214dc2d288f311ea235400393b5187a375c61d84d5089213ba1b3d0e3161e2ae49a18b0c849b0934164c3932bdd093616480150b0e0c6c1268a110b3214dc2d288f31112291451c836706c20ddc5164367823225ac583424d863600545088537069a167c12693ed000e4ed477a85570f6e1a3c34987f2849b281c5f5824c85930d9c164831b15ae09a41a8801506e61024a4a826906e60c041d04409a972161c29b85990b4a23d4871826906a205d456c84a515ba19ec22387e515b61c942e743a191da18143c2819b22ed0d9e164825717390c96554969515490c7e51c82fb14ad0b2600a831b142214dc2cf943d000e4ed4150c5571de9093650b8981143108e639893e0846309a41808175055255c447641e583ca507a0f8c31b142105760ba8f668247378472d408385ee0cfc598401f8612094c0cb8cb3019235740f28238802b57bc00f85870636286c2538015016e029c041812302ba2c445818a950b3214dc6a3867f064a168c58b8c1d15da1cfc35b8ca71c56102459a415d8636286c00a80b70246020c0538b1116062afc54a85990a6e2ccc1a2867f162e1c241a787271555048e041836b094e2c0c54a85991a8e2c5c1a786ea8107029c25385870246057413b8b111606270c58a8a950b3214dcacb867f03ea307447988f511f2020c04088dd10da230c41481f108b6116431a86f102e610cc21a860b10ae46a440c80091eda1d5408a850a82bb2c445818b15157e2a5429b815d068a0bec33f870915560c141288df88247029c091834b04ba54ca091cb03162a2afc4c08b17069e27bc568878f0ebe38fa00aca1b094e161c18d88730b3214dc2d188f521c6048c11882a1049a0c341b5825708ba05d458b8d610e4a445c15780151812011c3ac424d86d60932150c2310246161c50d88730a6e129c2cc85a311ea438c0f482b506ce0c1c12682691c9e23b458b87251ac1093622e8733162d08c650d8873069a222ca9a815d8b0e14dc25385990b4623dc42988f311ba222458a8abf15a2098c17d81190ebe0b244ed8a630a160d849024123869a0dac375836b04b6161c50d88730a6e129c2cc85a311f2211c47a88d5069a0c6c2cf81230d3e314ca6e85570ea6057414f82a10432475477a809f18c603847a7415d962a13547538abe824721cc58a8393162e260455f408f8ece4b0a00fc1230742161c00f84a5094e08c450a401f8742161c2cd85370b4a23cc870928f011e02dc1b5831b049a1da400f815d04a2263c3c78acd0eb6381200fc34f0dd61e3c00f8acc849b09342c3859b0a6e169447c8847016e167c368847b01520c7c7158e3309a2039c20f84090826020464e431f91ea21b447990e1120a53c497886b7063e0c540f98aa504a209040cb814f048511ee2c3859b0a6e169447990e1069e2a3c2e68a7f01aa11ec3938a9088f711ec53f424d8b0e166c29b85a511e64384947834f1412093439780d50996285c183882a899723cc870928f141211ee3ec8904849b161c118c34f0b3614dc2d288f321c24a3c4f78a088247023c1d085370b36161c2d288f521c6048c2538a03264a2862091c3a10b0e166c29b85a511e6438494788f521c6023c05b847b0ad2048c35882310ee60db46a3824d151e1a24183933916661f9419e8a810e4a500c066826913250db61b68a92849b166c6a38a8f15221a9c99c42318b0e262424441238742023c05b812304aa093411887d6849b166c29b85870b4a23cc870824d1626241435b8241029e4d82126c59b1a8e111c54841238b3614dc2c385a511e64384947847b0ee653c41268123159e4d0454141238ee60c1c09184cb0acb0d2c60844cb95024d0455e424d95224d0458941238b0e166c2d288f9108e55f43a88123152602a438d84c51c55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150413383928743093c50d8b17002a0c3421b8579152a26ec58884b10696095c0ba83a1066a4f9ca3f8471042915e62cc834b06d6335c1c9c6eb16210a8e3ad85852af9096e3ad8767149900661c982a30032027412d824f173a023c3c7932f1599006600a859f0032060c3bf854106ca00543b985788eff166c50c8a1719f6280a3b9c49d06ca166c25684370b0a59042d2957d0d6e23cc3a894f921c20894561928515d115e600a859f0b5223cc87089fb0d6e13047d6921d214500661b2808f182a166c47990e125e220145488b13159a1d442608589069200645ce81af0f990e4e15183930b3615e44b8445588aa16a212aca151432280c12a89948af323cc47a90e121c626545868b0f151e1cac5d244558962313c2d242a38546167c22a809d04b6394a22ac01506960dac3bf8541162a286c58b8a950b0a1dcc1a484c108aa1cac2b392a5095a250c4a48aed10ea235c622898d09da02ec0c586b70d9a0e948ff94590c320d846f28ad10af213da22aca95162a2c5c1a484550b511dfe1278599152a1dce58a8cfb162d0a8e58a8b1114362c5c3b984b10b3259a443988f505462a523b9cb1114362c5c66b8393152910e62bf84388ee31964260873916324a7c3c3870681c30384793475991ea2354278d5d309e11d56862903f0f4242ea1cac30107291d4e1a0956a8e7f2654565928f15f907860f092de8e67512474f472f8eb64fca394c35329511c6e54a928f1505171e4c485c70b0619cc89e43a182ea0d4415483a111d91c562ca957e8e2735cc6bb83e91add1b4636887098e1243cc20f470987ce0fcc1fa8d808dfb3654aff83e11b151b46b2b8d928d9704b477346c78bf64f42353c0ef23951a961d188e3134d072eaee81cb1d0e04d4697468f8c4a16da344cc6323c50876afe821c886b0cfc21a83808cdf13b41d28de4874716741d146358e2a0512302c5450ee1180ea6681068b0f14ec2c345d9894a16da2ebc2fb1d61173e18b882e8b774afc4ac45a38d4622c22d0c43f12fd161e3ad929b29e115a671e8dd709d638722b0c59d0eb64c8489a92a48a17163c33d872b29fe442226bc4d51e1d11662c5845889a30d4c4d844cb99ba125a253d1a113be1cdc31886450d161a5c98e831104ba05342ed862d125e16cc88544a586de065c184864304e1122634d871088f711445e8445d8aa6133c2da445b8e7618c222cc7d509aa20e497844498b2639da223c75b0b3a53c44719320886b443414642b184d20ac2219c47f24c10876499821c883f417c84d83ef1b290d1e1aa86a519950c6e2438242816758ac61580b2855b4084709844f206d064e89083350325085e261896082bb0d440ae4015835216149f68751002a10cc2cc821b0232107c4794015802a2b140d480150636085ca1e82ad086a111c5798aef15ea2b5429b82fd068d111e36380b927da1b2c3bf86fd0c622f0221ac7dd06a6507c8c482ff27da19bc3c286fd0c0a2f042ff9472855b06a4a1e82ac868f25f450742ad802a0c6c2cf85410aae001c77a82ab820a2aca126d5450351085eaf796030352005418d824f043623d446a90e3287a085c1558af715ea24c4544824d06e61c9407e9108855755145794217835250f418d8015086a093a0d4c01515f206a41558217002a0c6c145808f172e2e0c2c280150a6e023c1af821b2c8223fc35b86bd11462cf4aba946d1645023e29b859b06c61d9c047856127e5085e21983470a6e0aac10b801506e2111c1a9826906062b542c282ad181a312a223c0150b0a086c47f88a315aa2eb45594347855600542c2821b11e6438457a895115a90aae18d801505562bbc29b859b068e15840478ac4868f005410d88f321c24a3c56242ab8866085c0d4834f002a2bcc1558585043623cc87089950e4e2a7a155c585002a2bcc10d88f321c2265454f8af5120a1adc06a872884ab446449842178b0a0c6c00a81a9049e14dc10b8af704aa228456a4255976633f4b0b42398e4a048a10bc31b002a093c10d88f321c24a3c562801503520c6c1278af7002a086c47a90e311e643842cd8af3132a24c411c821715121c8c54f4217a1c6005457989311512283c2588a9f042e19cc5598347228d08e621a82ff15123ebc54f408fa51e046404741a98b0a06a400a831b04722bbc57c853704360d7c62588ff0eb61d9c4518af5158a52ac1b68ab284732bbc57c8af70a6e04220d4c585047200540d4899d15a906a62198239002a095456a821b11ea438c47990e10a6e0dac1a5830d17ca25bc57c8af7153e2a24947957d2caa2b143a8872504d21f343e481a9055509562198537002a2be457b8bc7156508e600a843304722b5410d88f321c2005457c8af5251e53c45628a9f04aa2e7211ccaf5043623d446a8239156510d657a8af713022aca219c31b002a2bba20fc8dd220d0e8e08c8767220d0db639f932706061a5c34586430bb10c9632187c8852b1cd49f0412386a20dc41818269260a563c155949529260a5432181228437166460d41f18602543a00acc6d002903c61ae94aa802b57bc10d80f1002a0de40f884a70636167ca1e95cf016e02e435b832527d21d3c65594b50e7a204432a966b0ce617fc1b68537074602a47158df71c7a387471b8df11c661344308803d0f7e0f4448e8e128747129c60e8a8e86db00541bc821b1956) (ReplayFast.packedGroup 6 0x2a942cd858513c2006c47c8a99108e13dc9fd80bb031634144c68a9c81c300542cf899104ae060c2cc853704ce0a8c2c4821b11e623d446e88d5154e135426b80e101fa0dcc54c42a393222aa2133c59f0306099c5188a33146a28742c2849f2b2d099e2cf81830a6e053212bc09d0a8228140a6caa901d32a941338a7e80674fa400c80e9152e06a4b2f8aa90b3e597c0a681830aca00cc29b8aab154e023c3ad8a99066609a417f948c829b597c2b28aa9013a00ce53f8aab00662a9a074c01918da2a6a019c59b19f5006600c8a07054600640748873013a167c00a85372bde4aa40a68beb00662dfc258825706cd00ce2c48873002a4aa415f88f9105223d487188f3111214dc04e859f15762ae42588257072619cc3f587e50de20c5418b87a713b60c340194393911e2cbc2ad873315610d9e8038c4d1ffd0c361828aac857f086c2c48abc854700645038015003203a4af78991029a2a0455e854104ce2ae20facabd1502335c55c414da7d203a600c814d01d221cc55f853705462aea074c14d003207d455f8365057e161451e80e9147d0afe55c84b1132a256c46c9669157507d60a6801918da07d40d4965f155d07d655f8541157a162455d859b0b4a23d4871872b0741053600c82bf029a21cc29b81f5148616142408a3c83eb2ae425885851572173455f414d803257bc0a6834f035200442ca864b0b961f6c1b5843703ea160455884bd078e4f04113833b01f21e74270855121d507d615f95ef06d605341a787db0022165421b85cb0b02192c00c83670a8e16a447988f721c2214c1c981f501760554186811105d2298a186c155076a14443e741f58a8e0d9c2d488f321c237fc1c9414d803257bc18881f5057e0dac2cf840929ba0ca418684550f9e1f440a691dd02aa4f74a6081830a6e401a186c409003257bc18881f5057e0dac186854706ce16a447990e1072602146b68c2301760ff40aa87c923ba01b45234409803257bc18881f5057e06a42cf840908aa1f3c2388537030626348fa89ce88e30dac677903f071e0ed40a78f4f025e0e4222ac59f0aa216140c1821b11e6438455f89951571102600c95ef062207d415f81a906d600e4186854706ce16a447990e10726021461180bb071e0ed43e483fd8e4a0c342a383670b5223d4871858507422af21dac155173618948c995c08743595454041f580320afcaf7836b062218cc32f830d0a8e59bc1b385a911e623e487088c110520e4c04283ff0742071c0e081b529ba0ca416f8fe31f6a404c0fa82bb0de22d9a0facfe31eee3ed40fa9013057607ac59043a19b3e1f040038dad09d63502186d61d06190e4e521899514790d9e25584ad14790c365bc8a3b13122dca164c6cf027204cc74a42bfabde0afcb2f81a8857f57bc18880192bde06a4260825d0cb61c4438786990d6e273c295858518a22afa12ac1cd1962061a0becd551af204bc6a04113812e268200cc2c90031038608c875f0a0d00ce62d8fd8803357bc185801901721b549f695ef044a0d2c12a8113006626440be80e1140505f600c95ef02fa095605c86d506961f7413484f70f3e55a40c581e727a600348cc417dabde00641a580b90daa4fb411294b50226150400a899127d205f49f68acf161e2c4c17a84b1207e18e481b417d8efa05f400a93e90efa17749f6859f04aa0afc17a8fc1207e3e2490e85170aba40ac71483d10756195ca449021076a411a15fca8304ce2b2a12aca9104ce2c32112c34b06f21f74123943d296a02e465586d506ce1954a56817d117a456ca74804110a903860ec8a19142e038450441138c4a0de420440e186920d843e982f50a7e4954952856b0ea2250c4a78895101a21d415f9420817f1d7c52840bd8a6a1cba00ccc6d017a00641a980150b2a597cabf80bf162a2c440898015086e2c0c2ca957f162a286cb2f8b11096259a447c884711ea23542a4836b0fb6167c2ab947f0b0a08948888cc50e4a44a404f820901c23dea112c35306d61f6c21b859528fe0cec414965f162255fc58a830b034e19cc34886f1012e18cc31b815515da12f489491e4834f10dc3ed85950b02134c1a988af0e4a1cec89484ed09c205541d2800f23f644ba089ca1b096259a447c882911ea23542a485950fb610dc2c084d30b0a044c35b8c1d0dde19cc31b88af15da1c9425e866e822712c4b3488f91182211c4c68aed1a0a18dc05d917907f902fe00c80bd002a1654abf965f06ca02fc50b858501d2285205fc0150b2a55fcb2f80bf0226152429b8afe8227597c2ca957f017e16144c4957d161a1d6c57e40bf8a8216144c4957d161a1d443ae8225159502f656f80150032282c2e3872915b1029617a9538803357bc00c8393061a02741a5836b014a1bac12a40a58ae600541a5836b0dd6150404e84f906ca166c22a88f311ea43848718995100a27ec5658b0f135e2a3c3b287630d6e1afc2c483492caa26340d385e715ce16f404284ad184607d405e80bf014a044a186c24f0a6e0e4c1b28015061a0e84238858506ca221450a43a1849e14dc1c98365002a0c341d084718b3e1614b2093f30d6e1d449b38fad01a2271c3e787c90ee215521d0c24f0a6e0d942cd801506d6115447990e1100a27ec39f87510d6e119c4e0814f086e125ca7d84bd2c7d0e4e1d08b170696286c04e8a9506d6)) (q (ReplayFast.packedGroup 6 0x1b442d180e9083e0fac83440e987ee58c205fc011020502f629893e52376135a04ec011065d020e12f901080430bbc43e401b84b602fa00cc58d0e6a1f4c00c8893109a235c4a184f5089a1fb200cc58d0e6a111422188170fd900564638935126e43844409323100900461268019048e020c00885890fc600842cd80150032091c5038ab903ea12c443985a70a5a23cc87084bd02122abc0d4801b073e1adc3d686f88023005455e85410042005455c80bd002a161450384b1013a2a04b1d8aaf048e06a400c843729b2165c55680110d062aea05ec24703520064af7834f0b2a1f6c21b9403015b44a43fa4021802a091c55f40158a82005200dc1df069a461c0cf8695120202b200ac0150b0a006c2cd85a511ea438c01085470b0a166c2d288f321c24a3c294887306c64fcc341826311ee214c47a888100322f1c50c8a93162604141768345076a52f4142807f15d6059c12883110305008600a80e9049e161400d80bd0b36169447b885311e6438400c8bc715ba0a840108b1281d300542c2801b017a03a2056c36f03be0d34621833b015e02b41378793033a009a074c5850b36169447988dd21c200645e384d515ba090498b816a803700541238191162d00562c295ef069e0054074800700321c9c2cd85a511ee214c00c836900362b321b4c1050b36169447b885300320bec0a2814902220944a8240e98b0a00542cd80190b4a23cc87095ef01d20944a9140e9800e166c00c81050a7a03a2150c1050b36006417d814502220902074c59f054102f619f84c0802b31b400a80e9017a21ccaf7965f00320da41238ad1152a10842d488f51102052c58a8251131d10861238455143503a61238adf000e00641b78247020a09444c783050bae2c5205ec7e3048e1b3c56f4083a93606a200dd52b08410066af78083003602f400c81911551020e12384d30b3606a421b8083095a091c0d480bd095621cc07484e90fb6165487c44e9848e06a42ca834f0b0a00642a081050eb225c2255c247035202f400c84ab0aa112b605e8a048107134c2cd80bd0032161427484ad16960d7c04144e989a6166c05e8019145a32f45d644ad817a161400c8a9b0b360d7c27440bd8a8257bc29b801b048e06a42c284f109a60d942cd80190b4a5904abe88f50d6e1d4446a90e326ce3eb405d80d1017a093c4c6819115d612b46ff40bd803616145a180bd0a8e064427c8b13020a4d6c4e383072b8d14de26989e7048e06a4af7843709a6006447a88d50a8216140c881050b321f6c1a785950af114a647f88a3175a14da278c01909e257bc00d8191143113c626985850a522852269c019032257bc12381a909a6597c58b44d3848e2c5c35f95ef048e06a42ca87db003210dc2c084d309e223d42a084550b5113c61a7824703521654082858511aa13c2367c24703522c5c255c595069e574c08284aa89e3150427846bf848e286a2ccc5850a522c3a2a8c0190aa22aa22bcc58109a613c229bc19115b912ae2c28c1509aa14b45e2436181e60432123d5ef0e9e091c4c88014848f00640c880190af20d8412782471626001c35a81050e623c0a1b0c0192a8a14dc2cc8aa9095650f4ae785a9159e1d44479826305da0d8408c882e8b331664589466f85ee20b2192c3090649193636993ea8c7308a443046058902326a05fc0bf14f5058e3288162852b235c14a448189022c543af8ad089830bdc26045998b3225c42c28731253a4f822f3d0e31249173659c8b4d06c22e1a2e3d19f04e5127e3b3849e843b3e9410e451f85f6181226bc58d09ad0e6e1cd851e8b7b16749a745a38a561c22101c051040512962e184a4894f4b3c25345978db6206a14ac58d052903061b880c08af309dc00c41e1815a07822b5c577102515963ef898a8abb258c7cc455b8ed22b120fac1f5140d155e1e484948983166c26045558cfa2f6a2a8cc41182913061af8984845313041144549a14a417c2298e268a8f40f4567453f9bda266c9074535a2de285a28bcb250cf62c9a283ca1b140e282c17c8a1689ef0d741af8aaa897b2afc9478aac89572c3c2588a18893f393494744818ece1fe2238d1b32ca911562588b108813307c9d2875287fb2c2c59642a5a4d618a4249421f854a087a1dad57702910e860178172872716fc2e085a286e736442808dae816758ac0598c2b182e30621b5d0a31e9a13f4843436787be42221a5c57525f9093613b80190b3e0932199c7c1055d0c3686790930a023d4a17fc0432bf505f6164817c857f0cd4195958e854705eca6942678c9a195c2db424d849a056212bc5970a4509361a58800844b170c2df8794843731f46a841a78fba4a020c1c65f03a9058e34c8710829b3d8c2db40e18126009a047c4c11bc900ce4ea950e8037597c126401980322a5caf78033003203840d48a0500361c541a5814d10e614dc0c188f511aa2aac554808f0b12086a0a6c541029903a65558aa514fe058c55440e1803200ccaf7801b17d6089400dc0e10352038400d81a701d228140d3818310e623d446a834b1556023c2c2821b84622a62074c0e91409069e2a4853716a903a600d818301d22a9a0c1c5a909622a92074c8f511aa23cc46e90e106d62aac0748aa10b3649b45548585269e2a643ed811109ee05540d38691012d006e502854104ae1f6c04e8aab154e) (q (ReplayFast.packedGroup 6 0x51ec59d86af0ade275cabc814f24ae09d2393c699209e186238dc11f1f291c5605481f4819b0dd4066897e8e13380c70083ed1bf508563518c6683270d4410c819304291bf61808bec8df3153c61a46ef8b1653b444d46eb9ea6369c0968efc8dab1b543758d2507ee39ea375c3f507e6349a36acd231cea0fe473946d18d860f746ce46cf8c26183c86446c38d820d9c1f983db1b1d0d9e1fb83f506cd1b0637e95ff07f20f8c84145d78d86215a158c351056111ce2eb8c7517fe11ca35fc3cd07921562341cd331a6e0fa469d4681a03a40c42278e108ca73e2caf8464795f22bbc3528ac48baf31d42eb83eb07a6363a2ebcd8107be415a2e7d0d121921ba485745bd86aa1a4c5e945a9841639922d3d3030766486445745a588a2113470d419d833a1f422ccc59925e1168e0828ab884630d44118459f86be4d2a2cbc593172108ee43d823b004d11d6191831708ea08b222bd00d2b5e402a22ac4552ce635a222acc2d07de0f8c7f24391a8ee0e447f783f91fe10e461f183e520010be6afe8fdc84c7154c2648c3483eb07d41318a9508aa055c5018a8506be0cfc17b839115160be454885970a56154c22b459783ea0e445458277000e04142998ef4872311542cb8a930b3e2a0c09393fb0b460e445488c35090e495a1c8c5a303ea09dc08285450721168e0fa845502ae2a1417b833f04c62a541af8a030a56153422bc457150d167e2cb8a9303ea11540ab8a8505ee09dc15a8007020a167c2a783131d99167e0fa8455020a09dc0038157150a0bdc2cf8a9106261514763459f83ea11540828277000e164c77a8543101e2a1a2cbc1f508aa055c5428263193e2a5223dc2fd0cc90fee395858d265907d65018597150a098c54a81f51502115423d8a8f07f62a4c2c983530fea44ec392867305fa15149fe940b127a227c54587510eba20a45418d75024e1394543447b88f60fec549447b88aa131c2cb8a8504c62a540fa8a810fb6164c1a987f50b6a44ec39287430e7614ac345883305fa502c49e8a8b0eba216c54180d514cd0fee2cb8a8504c62a54a1981f58b2e2a145408263152a1154548931d152611ec2d18a8b0b3e0dc418181f507f659dc7b041f595022a442cb8a8508aa4c74549847b0b462a2c2cf83030a6613542c684c704c62a541af8591293610dc4078a7f007245d45e88581113619cc86688d5074a3e340fa45a3952211ec50184550a9e501c544839b098e2a1c2a184a3214511ee22a8a030b2e2a141318a9515024c7454995f706be2a3c4af8a892c4e226444f90e1108e11ec545857315060bc42c693010ce616249878c45013e2314543447b88aa098c54a859d08f6201c0a7892c8b3f2a0c1318a950e36255c46f83a28b3708cc19d44d3a4aa173c49a426388aa055c54284d315220bf49f6875104c62a4cafb925484c7134c5488a8505fa0e149f68751113a209c1bc845509a22a04131919703de2a2a131ca8127d22a142698a9105fa0e1444c888915060d6c18982631fc6531412f44d3a7d22a3c5428a0308aa31aca1e8a8b01724fb454186b70ea2046417890dd13ee22745408853263a2a4cafb92d1151233fc2698a868ae34fb43b580b90c4a15c43a2459991c616f223dca8f0b3a11540ab9403150a29fc2d5940b2bee0cfc548931d15010fee22a84c71512162c05b8597150a0d7c545853307f62a1c2a98c35152638cc23d90a287f7053c0888455098e2a24545859d140614cc26a83a7010a128c1fd83bb0932166435b86a515050fee28288e107f5166622a8a031512128c04283a7029e131c24a843f10f6419c0228d9a8b2f055c22a456d894615b22cac437097e333c4cd84968b1312fc2c88647261d16162c88de48af33d24817812f1dc9155677e8f530aa304bc82345479dfe555482445419e023d5c097904a8437150410d813f027a34b22a0cd491e6604ec744453d80fe16cc5fc8c008a733f2479085011fa5029e0538af887fb0ff429c867f0aa914e63408bd68a6f2a2433e8af68a5b2a3c3608af28a530cdc02882a880b7016c01544f58b3a4b4a278c5f70bfa1c42089d45d0226073a04ec09d083d13be19494f689830fac26044e99d2e27c2269c53914c5004600889d8898300449d444bd8022574225dc011149512d600884b48973004425d44b3802212e2258c011171912b60088bc289570044595445580222a32222c01115c9110e0088af08843004455b441f8022284a1dac01109650e7e0088a7086df00445e4432f80222b24197815715810cbe197835f06de2b42197c32f159e0d0c44e838286df0cbc567889d0e9e45d454c432f80220dbc56083b51592164c44e839f083e2b34197957504462a0a20fc011113a0dbc56083b515924c74a558aac876b0d741af8a990e9e2b421cfc01115822b249fe8acd263a2ab4a558c6b06be2b421b7c01102ae2b221b4cd9b206e0d360e18ffe865f2b44a058ac685df01ec036842a854341a49dc8f9a85332be456a8af7193e2aca142ced104b73b941eb8eda84a342ec83783d7211d09367528ed91dd6579477f42478eba18dc94c42418be645c20fac4ef25aa13b20d4c7df0fc216da0cfc65306f232aa0cec8312b8652c20c8c5931379060e03883ce82d712347c54109821222a414c90430f46432a084c7250f360a6485c87a92089040e2c6847081d3) (ReplayFast.packedGroup 6 0x44ec08589b322fa07fc30487770c3e4db413b8029049a3ddc0b68857235246b47f941f7810612f45ba81572806055406580d1017216c426184c70b660ce46fe811303c6149c19a827503f207ec0fb805522fe30fc0e281c711da4e6a02ac1e9005213e415090bd1e9e42fc7d0908f2176182c2f591a700ce0152150c15501a2500c15085430a4e0a3c6f392570f722bec88a800716e2151c77e8e951d5e48dc76642a18a4e12f45ba84f90542013c02283b11402177415f828f16e21e5c89386ea857f1bac1fc83e11b210a86303876d0a860a3e2a28ae884eb401c7958f15026a49c46b6424d87220104126825ba00230cc7f7424d849a04c475d83e11d69093679283e11e51047e9378e988227149c19a825f03ce17042e4866b076244ec1269257023e44540898c3f1961044e19a82bf000e072c88285430225093605b88870cc2402c703900720221e9429a411f84be149c3dc87bd023e044c0e5830f000d044e05b82ff00822b845b8811303fb1c546e1411f816e0e4438482ff0082044c38a82988227288c9da8ebc810712f4041857d0afe588c24d85b318f1037e25487151b95033e1eb8ed28107033c19d8261097a2dd40ab80830a9e15342d985af0932124c86d80b90196034406a814f0af60e643a8871f023e0b3c9ee83130f1a447cabd8883051e0a4430f83b101be070ca70870f0d6207f206fc2e9017611cc0298113013e02dc10681e9285a093406f8a6514c2294c52e8a3712bd037e06f8baf17562d245d88b811751037eb2c8ac321fe0e0444c889f1112211c163812d01bd047e19d84bd010616cc24c814f0b5e124c2bd83990e3e035406880cb017215342a78157019e047ca0f888327ba1e34abd861f04b5047e38f849901aa034405c84bd16ea13e4003811f2ace4f745b1878d223e003c604861f0762023462484731a8a2dc47618dc51d924bac760411f800e1c7c24c80d10172436c25e8b7501821e242db811f04ea11241508ab088931ad400393b514823c0a150c00705270a5c74142758d6a001c14982750542021414b8d731d8a40cc0228043050619444e442a18d6a001c5b88ecb16ee2ba214bc4a3053109d635a8007276a2904765411f800e15040be8e8324de011408f8ab915e60a4c156411f8dce1b942aa85f30a8d020e19d811f029e518c293881d0e3e020c13a800723e619da149c2fb05ee2b6a135cf4f16de3bd2041c11f029e12f4a3185b11bfa0cec293871f0906131c26180b901aa03440ab80cf16ea13e4a0f911504d60874187871f0f1a447c6f4861f0762020a10ec21d04b609dc014852709f2187c12b817b054619c46a286b103d20a4c1e188b322c205b414b82a11e1604d46ab42a1826e04fc6a142979e223df40998d5885270a4c7a0902502663632149c2931e5e04d46b84293826e04fc6a6421d8a4e18243c6821d0f7a0a4c30986151e3a3f1c09b8fb885270a4c30d8f1f1f7e04dc7e64293a1163d0c09b902884d7087c1498676823f12f40ab80cf06762dd427c93fb09361264af08155087e10f493584c3098e047c09280272ae61c7c05c816508be095c2df8de90eee187c1d880832bd6096e15190e881070a4414980830386096cb3c881e84b71d1c12d826b1dfa04ec6d3426b89ce1e942f083bd20b5096e781813b1b59020e7b580831fd6139c80342578f1a16dc57d8655043b0c3c3e84165a7f60924122946d2a9618b40d586b102f606bc3b68afb2c32181a067c4bd0b26033c06a824909361264af0843d0b661484316810a819f0cec2b2826b28b2507c25e931d1362055c2c98b7509f2095c0f492cf043a126424990db019603440a7879d0af6033ca3180290732165ca9284490a9a552c0b2821f0526280430482970e7e25142eb857904b60a822ebc4a3095e2bca150ced1025e3ce212dc3d707d2096c0978f3e852f0a5c81582a1202e407c7bc8f5d1f6d0a861eb91ad116645844848f88852f40bc79a902720363ef47bf83d30bae4ee210ec4bd0aca095c0f49459283e4c7413b81570b260cec5ba84f90b66130c2cb913b2a4a087410f8293052e39b434986090e96126caf08155087e49ac22f863f02ca00a415087530ec6409c80d90411f7a1d647354763a0560f848d688b322c224247288f5f127e3e0a3a9d0390ec64092150c7530542423c3b1c7631cae39c473f8ea08ec7018c1e188b31176458443489091eca4a5c7cf42a19cf64224150806300a91d4e09e87531df2391c76a8ead1dbe1d661ea893e8ea704f43d5891907c20fb4767474b829e19de3a58677026e04f474a46778cee3bd23a5d03f0e873b34394c1311e6d095ea0f84bd263a26c42c98b750e521d2c2d9859722761d0c59d86af04ae053c4eb474b897a164c5ba84990926436c0a7857b073244ec88f86ae8e5312f45ba833b283e4c740ab8593098e16d424c84930b2e44ec295854d029e15ec39282932bfa0e643a887330e511cfe5c28a5705e22932399c73315b60bc4566473385fa0bd45604729816e0ab456a893d15e9159625e859306761ca4399873f0e96131c24987f5227615942b7474b897a164c5ba933a8e8b02dc0038b6306263ac46fc93b50e2a0aaa39fc4bd0b261fd489d85650e951cce25e85932aa11ca625e859316ea153c37c87f522761cf439481910eee379c397c14f19491ca625e854f27be)))) (q (q (ReplayFast.packedGroup 6 0x55c5ba8111052609d455c89f71595033e041811b06a203ac196806702821ad43dc80ce828312f42d985b10e5e149a067c0eb0106046c1a884bd00ce16cc35a947b0e9a18042fa80070172131c261815706522dd4a6081f90526033a08dc0eb097a019c05c85b30b62131c261815701060cb41958b75016e0d5c358946b02160444093814f194a02cc089825f028232e408d80432af61ed4a6b4141acb20cf4174829b06fa2274429814100a645fc1c881f882830ba403f81470a8607e208dc2af008632e2089c249048a05940d581ad0e2e5864b0240b381060cb425e80670b66042c2d8814f194a049c1958b75098e1ac4a35815706ae02e4261800b043e49c4027829d022609241228165035e545c05989452991044e12f845503f1042e041832b097a2dd403384c702ae0d5c05c85b30986002c196940302aa097c2418f15043e49c4027829d08aa042c2b9828f200d042e29184db0016445410e40eb897a019c2d984c702ae020c195832906a625e400380eb01060cb4033835306520cac4bc810b097a2dd405b8007017216cc2d884c3067a0444093814f0936329421e876d0e7a31a40bf87d10fe20ba4afe934700a6596403f837d113a214c0a081470a862dc2085c4bd16ea001c05c85b30b62131c0ab80eb024e053c24d8ca5087a447c0b486af0fe103aea01825f1e29019e25e815701062dd427c8499017603540a794630172153c0858113044e3d34857908700ce184c1e188b7056603ac1a880b71c5614d417e9037053a3bac096946681d73d340038eeb1d0603ac18982b50235089e113823506a2001c35a8b6d03fe3ba211ac0b703e238aa113c32b06520d4c4bc8007016e07c46e581ff820a2aba0f8c71515a9044e0f88353000e4ed4775410b8932053c041832d2bd2124c2bd83990ea212f4a31854d0a9e14ac05c80d502ae042c08981f1942e064e50582fd146e06164248a1882270cf41a98007276a283450b8a0b05fa28dc77083dd0f61042e24c814f01060cb4af484930af60e643a884bd28c615342a7852b017203540ab832b067a0ca45ba810b06a625e408984a315ea2b5417e8b530f620fa41cb8ab28227001c5b880b71bae1c54570410b897a12640a794630a9a153c05c8083065a57a4249857b0732035486d815716ea042c3c487810b6e044c0c98ae9030a0d4400386b516e22ddc781418586ae02dc12f86b1030a381c8068f770e2a2ca20c9c4bd0932053ca31854f0172055c2a6811301060cb4af484930af60e645ba90db01aa042c3c487810b6e13e437086510e0e1c3cafe869b0bfe0d5c05b81f1060206b40c981ff1aaa36446ad8da700ce1b3c27441ff826603746ee41939e6e40ac8108e131f1235e4033802a822712640a78083065a57a4249857b073212f45ba815721b6035405c94630a9e153408587890f0216dc2eb86510e0e1c3cafe869b08e60d5c0d681f08217447c0858351016e1acc0c987070e1a071439981128327175c0fc4113a23e0ec408980850bae1c1c38681c726c635ba089c2ad17122ef45df892b1751042e003831316c60a5c5b88ecc810702e40858083067212f42a7811303fe51e40c98ca528f657844ee849b087a16dc32a843f12fe15ac0ab84c709860494093833516ea089c11a829304ea2ae456c8b11193e2c3a13ac29904ea2aca14cc2a10532282c50c8c9f14350a865758ad3193e2bb214cc0cf010a01146a042938532168c0828275955e2ab455f8abd06c6257a128cda90dc636aa067c0cf1d9e3b7c1f68edc849b2b846eb82478e2a2832067c0cf1dda0f5476a40cf87c2033a11ac1851e25089e32a9271009e013400380b315f6181c35881df03f107fe0a7811283f32b840fbcae715a659644af8aea8217044c0a7849b087e25fc0938083067212f40c985b30b62329488f843d2bc2055c26384c3066a2dd41d881f70fea44ec085917d0dfe18b40fc8e671f6a3fcc49f900e83f3150c12841f7824e447c1d881252af61aac0fb938b24de0bfc1898b631c2640848248453053107de0fc90bf211e07dc73e9007127e08d47e741f788be07dc49f8fce83f31514b368bcd177a19ec5e541f7851e39f20c9c3210227020c19c8335097a2dd40ab940302aa034405c81132bd2124ca3182270af6153c2a68399032645fc30f856b187e07e433085f9223e07fc4cf886f2b3257d40fd81f683ff06bc0e282dc83f307e412c870c83f714f46008bfd1b1107e661f861f0ea215342a783350466025433a878122fe07e44a28ae1055a07246448a0c83f345fc295853d03f207ec64492710392023417f829283f71cfc5368a5507f629aa0fcc1f90e7e0ab40e48d6c83f33224251927103923a0a0c9c1930e0e08cc3874193867257a4249857b073212f4a31854d0a9e500c11390db017203440ab8b7503260eccafe804503f2285457380850bae366a0c9c19303f607e450a8ae70bae25a20fcc5cf1f261b9437390c6832714ac0c987f502161c9431687890ea2291c17481f915d224f456941f99ffe175c50a84a114d629245378247145d064e0c980070d6a3ffc0fb85d7142a290450b93b50c6e3bea0fbc00716e23afa0c9c17503ee49bc938819283ef073c0ea82d527b9044e25e80b902aa0344065940302ae020c19c833516ea13e42d884c3098e16cc2938dfd022607a40f181f70fea) (ReplayFast.packedGroup 6 0xde43a884d115620e1444e882701fe2b0c8cb81ef15c503fe05f8aeb088a174c56982fd0b26088c0fa8385113622041bc84d102962ac205fc0bf15a6055c22240f785ea1cac26987ae817f02fc07b8aed01fe0d6c8cb8ac281ff03dc57680bf01fe2a74635948115d103fe07b8aed017e4b3407f40f786be03dc561811505e62ba208ac11501ee2b0c1af8445017e1f8c87f854f02c22a748ba88991136438487188051006157c35b86bd05e233243f58ae70e4a19cc26393df27ea06743838575029e1ef42924161822a03dc561835f141a1f8c87f8445279e22648708803197e1adc570946d127607d208ac0f71586246c05f844501ee2b0c3ae8ae90a9e1d443fd837b0fc6045454e81a1150e05840d28ae103ee4f7c0a88f84834b0cc4222854f181e501c150815102a62ac429381e10b2a0f3486f8026834328348ba8899017e11142a780f715861f8c87f893b13ea2b84a038ae682c302fc08a8a9d22ea22643a8844501ee2b0c3ae8ae90a9e303c3fd87e321fe0dec0b08ae1280e2b9c15086bd0b1a2ac45c787eb03ae19cc86f871b0fed058607b8ac3022a11143ae8ae90ff61f8c87f837b0b1e07dc3f584c70ce6413208aca0d088a32fc570893b18f62a1ca618ae681ef02fc07b94d9153903de05f835f22ea226c87180f70ef603fe67b8ae881ef02fc09387fb06f61f8c15093e5156225cc57440bf81ee02fc576835f15c603fc570858f269250dc3ad87670e4a2ba456181230e6a2ac207fc44501fe2b9c26680f70d42164457180bf15da16741af8cbf1bca4c3c54e80af22ea4d2444c875b21c22ba440386b7192a1c1a07fcae3017e2bb42ce835f0fc643fc22285ab12be2a7465f8ae081ef2b8c05f8aed0b3a28343f190ff088a07d449d8ae101ee2b9c2d58cbf153903de2228a0d017e2bb457181f512762b8426693490eb62ba41af859d2aea226487088070d6e226c87187e321fe16343f5867321d902fe9f48ae30fba28343f190ff088a2b9c1bc80bf287a02e456193ed0d6e18941ad8119279e0bc43a8876b25a222644fb8ae111122ac41638261019a2a1c73c89e927f103362c68844817f1f8c87f942f15d1020e39e8db280f3379405785a6803706c400d81b3127212f40d881b301ee006c07482d300f202fc0d29153044206ac06a8157197e1b5407f8d1f019a0014014804f107a458417c95fd0e16045437c830f276a020a08ac3130a8609dcaf3816d1ee103fe65f8fa481ef06c40d58a0d029e3e9a05fc01b0c5e18b4152401b85a603fc8a1874f017e30d407f81ab00f206c40d9807d085e02fc08a81a505a6093c07b8b9327f204ac631847d1812476c7cb8d1f0432089451187c70036435207bc0ff036206cc03e842f022a0b4c8a181ab0c5e01e42fe8161025611f407b81a101f62cfa08ac07d05a6450c0d581b30c9902fe169818905d202fc5088111073e127c25d40ff83660b4c0c4811105d203fc0d8842d0396045407f81b3036210b40e582d3031204441748ac315da055c24f828a83970b4c3a794b4822b12b4258849f06dd03fe0d981b1023503b608a826501fe1364076419383be0d440ba824b068e1a1ca9e417f86ca16ec40440eb8e2a03ac25541698ece21e418b859e82cb21ec5dc8026828302fc50a411b8d821b0c1b386d11b19044e3988b128217170c5f140fb8b224a02075c41f0152110a068c1e9019f091c5704037806e113c1f580dd096d02ce059813b0262342a059cdbd026a3422041ca231dce34f4b108eee80cf185494b4055897a0154033849902a216cc5be406782a6015625e8b7501060ca402a80b30196034406a879d00ce18fc26e852302ae497405c854f0a9a16cc8c28007053a02341a980cf03f62ba40c982fd2b99033e56985b303f502ce02a85a10935019e06580fb0f390156041832d06560ca425e8b7502ae019c26184c70b6216cc05c814100aa02cc075835106aa044c3bd810b0b8210f433892b70b52084c06787bd02d1044e00386b516da3c0c8618b710a962b6a085c083065a019c0a0876d0caa03ac3bd84bd06a2001c1aa8055017216cc26384c302ae2dd4149827515b1033e17c80ce81d702cc02a8083065a019c0a084bd017216cc2d884c70986055c1958b7504be03ac1ab86b1021651ac09381f9022651ec3bb825682272b6c2a5900681d712f40ab8353000e03ac0a7817f039601140e480ce81d712f45ba93fb09361d1421e876d0e7a31a43f895fd019f2b4c2a1825a8167020c1968067028212f42d884c306562dd406a8249048a51b424d862d034606b405b843d01660d4c00380532bfa247c3f840b381aa126c21e8067097a2dd4041832d028251b405b80b9098e055c19583570166044a02ac11b28da12f404180eb065a019c0a080b90b66131c261815716ea033c0b280550ef605a20bfd10502ef175474381371d6105a663b81f880ab059425e808302360d4400380eb00ce16cc263816900aa3c520b4c0b9097a055c0038b75024e2d8c1498ecc80ab046c041832904060d44003816502fa071c02a4165897a020c08d8351000e0cb403381410b66055c0b2959b02ee01540e28f1482cb12f4041811b06a203ac1968067028216cc26384c30f7a05dc0b28055823612f403385b30986020c195816928d601520b4c351000e082c78a41658ef612f400387510172)) (q (ReplayFast.packedGroup 6 0xe9e1f88020873f0fb4010439d894600821ccc54b00410e5e257802087230fac010438187d200821bec3f500410dbe297802086db0f94010436787c600821b1c3e100410d561ef8020868f0f74010433987b6008219ac3d900410cb61eb8020864b0f54010432187a6008218fc3f900410c5e1fb802085ff0fcc01042f98c6e0082179c33f0cdd0916298824480030f74000416586e2059211dc37104750b2e1ee82ca85db00c426042e386be1662033c06100cd0906379824085bb59642e642d58ba21292169c51d1d1d0b1e1968528813b165c04e42bf89a2027215ed31d01390ade2ce8458842f153410b40138352004a159c1a913510a960d4875685430d0c1c08a9f1136163ca45414b9dce052c6e5429b827a26d214cc3e700410a5e2a180208527130c8c58b92815702ac2a984c30d4e10ba042c0850041095e33e858d19b109161ce84d70e56163418a88d712921fa210dc257048a086a147c5af02d50a160fd84910e1d0a060b583ce843b39a410e8d211b6d09e618f827585ee0bf451f426594d60bf452a425b80d24e1a12bc21b18ae04c409a8d30849b3d1c12681310276353a126cee31d1a04d469b40e981d210bc010424789420082122c12f026e04cc69c423d88a2525a11ac105157d0536010814d232a3262043c0310bc60fc48968086845317f48dc4001876a004446680012725089e27883b884431a6430c81a9290d087ea268c630161087606d80d91a25046e216811b0041082e3408e09089a38320fdc42b08e600820fcc3a7004107de48d8c7a81ef151407b41ef8626073200ac2fb0a761d6c2ce8014814b0d8c05241e1a27a001a0ecc7e70e5a0a02069c437097e1b748c08b75092e034ca0041cba59e21ac2c9863880f31aa41aa8079255d0696a6c828a814b0bd43ae80a5266624dc2af953e82b33c0c78287991df903fe33f931081d715d42da4083876257f404140d18b2636cc89d873706563dba067c0cf097a164c22e40cf897a033c2c980d10f7e4f7a068c4bd263a03ac43580ff05564ed45b884a3010a4b3c38a80b70cb61f1c06885b31a29034625e80cf01a2070c2d9892e81ff12f498e800701a203ac6d9869710d6033c32d81590aa60ec407f85b30e1e070c0a6c683029a3b441fb8ed4829b0fc41f58ee481ff12f496780b7049903ae25e80cf0b261f0c9ef40b381663732067c115097a164c2da814d03c203ac25e855301a2196c383868b0d2e19cc37c84a7051624bc12992cf263a164c2b8800701fe033c60381a516e208f408c8f311e5a0fa479a41a59d823b247448ec507d2069207fc1cb01fe2b0c17682f116d5072e0828aad05e22aba07fc28b0396021405b800701fe01f40f787b703b207dc6038c6326a107de0fb81b903f22ab42ad82791b7d07e608c82b71d2507de69f8d091a5a0af42ad41ef8fea1f2441d9283064e12340aa40cf800e033c9da8b71010a1c4a0a6c0d10d3a053438341e1897a154c06883b12bfa550c6d9415993c612f207fc0ff050903ae32d830901d6056434e869f016e0db4003837102ae1a5c34586430ce650f437087cf0f9214ac2a987250e6e57f43188609003e066c8a782e304aa0984088870303b207849da8ec51b8a3b2472e8ec083c307d40108a6310a2214c46188d5113a07842b68ad483c313dca0241d9839607d401081e115362b545578adf03b20d9438a84a30b160d143ea955283c307d417b84f706822a5c55f8ab303b2162c3ea87150946554a0e5d6611415033e05b8dc51a623b2476083f1019d03ae0ac869f0d3a03aa0acc159034344ec0cec59309790566068819d0e0e0d3c2638158833b067438281a102b2164c6d987c10b690686b3583070f821ed4271419daa4606740ac414d8c8a193c068886b29521cdc195814c833b0344263870c81a3034425e40eb86da0584003841f016e03ac6eb4161820a1082068c59327be034437987c11b65034636980d081ff03fc76f83d31da903fe1ee816081a303fc6d986970d160c942c987f5064e154c43595fd0dee4c7400389df01a21be4967819d034211cc5b881a5039618a46da41cb839e061c6318e86834b2b0c08c828a834301f496381cf0016061a0cec0ff1b661a5c34583250aa621acafe86f7263a001c06886f9259e1adc72f82550f7e3384419827329d200840ce8aad158a0e9c0828eb2833b067455f86a51569067632383a7020a3b5c75482c11d1505861f48ece8297114c2288ed0822b131c25e40d181a203fe39b873d1065034637a80bfacd636cc0ac4021804203445764021888a008457480bf15d6055c569931d156231aca1e93ed15c6142456140d1817e2bac222802115d24c740038ab1020a055c56982f70b261f6c1af94ab1d9a3afc44d8881061207140db8ac31dfa3a945a182eb0bde2b8c39283bd0df2153c3e384331dc1008622280ff15da0084571815728162b4a010c445017e2bac010854501a21c942cb40d181fe2bb4222815715a64ff444e882700420bf449e95390ea22f9c561402181fe2bb4222815715a60d7c55894ab1132226c87088d501a22b9c0108ac329b22a74984855f0ace304a068cab1088a02fc57592cf03ea008456193fb045202dc0688b712a59008607f8aed088a055c569835f29562264444833f0eba008447d952b153903fe05f8aeb088a174c56982fd27da) (q (ReplayFast.packedGroup 6 0xe9c8d38005096e0242010c4eb004109462288af283d700ec48791612765063e2f1885d22c222b448791a309520f420b8d071134a42920a0c14102e2424419090a482e30e041969084828341c482c834720c104861cb839d15e5019e0b88657028217e42fb85f30bea048483c90d31f5200f47b9885721e2019c7408487096a071c8064067a01a071c0d784b51fa2121403390d0824305c40a085f90bee17d432b86550b7e04840c782bb03d611247f9849b10ae018c0da90f123523ed48608251202507ae0a081710b7e195c2fa85f70bf204840c785f90bee3ddc733849b1d3a46740f58e06857717dc0908fea831f121c242818f036a3fac6b683b3200e45740998f2a831f0a247f58fb509f2403c30a8067066a063c94182bb1d0913e6431916108933ddcb3f9010824305c40a081210bf217dc2fa86570caa071c0d784491b1241f47e28f91005e3dcc42b90f12352494c83f825120b6121c2429283066a41ea128c5bf0b86491c9208250889312f42fb8449097a17d42fc85f7090e12142718031076613e42d990be89f3121c2fa84bd0bf217dc28e851309f114762d98e7c8a27019c28985b31f41144e43191611ee616cc86144e39a56138c6af43358c2a019c7838e4a82e3195c0a081210bee40847f181c7097a35e41d984e8828305042f990ad097a17cc2fb85850bf205047cc81210cae19542ee8525202e0cd47ec803d038e06bc28e8fbb24123cc40b8885721e2019481a917b0a2601dc9e9810a82e305c48d38e0d03d202da292c1411ffe071c0a085f70cae366c251848d241243f2290d1672c9507ae0f581f48a3b405c81683b31ae50cd67ec90172046071c19a448d891a419a19ac3351ae5143e7f58ff3064a401a224c4b1089113e66af8fc5076616cc7e744498b661122274c5b3207d138e6bc8dab1b5a36246ad8067007a300a258c4b106ce0ecc82d44b19b220c946c44449904a207c219c335211d105e7ea8fd7064a3f6a132c485217d0946034841684871b2c128416b82d641746be836720a505ae0b583b3066a42020b5cd8b064a364a090c1c5039205042fb86570caa13a47f384491fea31fc13292630a1213a40e281410bee072432b84491fea3f9c13286550bf23ddc2fa8ffd0bba17cc0d98fb124c631fc27c816b1cc63fe425881211ff6090c21984e316a114267c7855889f317dc0e281c90cae13a422481411fea19542f992631bc911f623e8fee89d312f42d981c50392195c20ac415200d138e32b81f884cb359c19a8fec8283099432886570282107e579839d142905062f985f7093a194413285850281099627c8657072e17dc2f986550c6613a41f78247072e107c24e84e314d60e6439593e51292209c13287b289d3195c1cb841f093a13a227cc657072e107c32b8247072e12742f985f509d236cc53644e98bee17cc2c244e38b0a295226cd0671b360e9c85544d79a760d1c69a44d389ae134c1c883811aed135e80b8d73074e40ba269cd6f062e406a268cd7920420e4481b44cf9e920e4479d44cd85fa12ac33243338f8a0cca263c72501391306260832106aa3622260cd910722416a25dc381074e365a25cc07d03a112de0f586f08227044c55e44b59b52425419a9078896712cc835831f20e112ce1d383b3216912c67cc965d007a35f2157c1ff000e2db4765423d86020aba105c681047a082a257c3010d6912b629681f50cfe14da255c34103e9129e0fc906082c3058409482ab276a02141ce8d9a84a34274842965b1e950586094917f094e369c0b085b3094e04a4afe917f02c216c49ef85a304a2121422c44a7810a4ed2252d0bb062e428a251c4a320de428c1c88d9e8947128c833837d1b11128e14c83b31b3512860428146893f40bc80b832d204502962a280a489373fac7f983351ad9079622c81e506ce0db485d448d9b360cd4843437f8e2e2c22058c7dd0b2210dc2c080b927da143c24886250e3a1e442c884bf0f3e032c66f855907560654ae5800f0d2a02c20f2cd91210e424c2d9831f211d032612580c8832f09a41bf819703ca563c04592ef21d1120e2a9940685ab15349fc40c986122d0416a81970192223c658864b0d2911f66b483351fd111ce1b383251ac511a679584fd1fe5117e2fe86de82d705ac66e445d83f22b5222dcda7073e362222ccd9f1b4e0d8c6c844559c2e389c1cf8e24888b116c04e4443807e010c2774415888a110c6b683b3090a121c20a940922fe3faa20acfeb082a52bc20f444988920df414c8d628893359c1d98fe6888b3fcc1b38d6c888735b41be8ffe8867056c30a80670cc6218c43484691cc10f0e1e183be885f1ba4008425b8c36096a216c90d07a110ae07585228787232c1e14421a3460ffe96583b487f3232c1ea43f7a85225721fac33f19d90fce86790b30dce435a1f1c4cf07c50fc62c885892b96100c66743ef82ae107a10dc21b268a03a21f6ca6b144e1a1453c43eb879e07ea1f4cca30aa633cc5ab866707b627f21f3cde307cb0c04a3943e38a9a30d21efc67f048e0f7a1f0c6272c950f7e17c86f086930d240fa43dda4620efa1edc7170d1d0f668398299216d0f5e2c58af887a30f4431e43d587a212d21e9c3d109710f0e1e884b287530f441d443c187a20f021dfc3d1077d0ef61e88640876b0f441da402187fe00821d9c3ef0041) (ReplayFast.packedGroup 6 0x152c7c586928277090c09d82c599e232dc2fb82c482770ec412183cb20f2340c23f8591230a45fc85a813b1ded034663480d0879741e468183b104860f2c286965b230a45fc77b812d1ea114368bf84b38a8e42921d8c2431b0636842fb83b10bee58b42ba42439b520c5c25986a304861a7c6814243862e0c7c1dd850d04860afc66d80fa848746141d885bf057e090a351c31f21791a8628680fa8d3f0afc66d86938aea03ec02589410b8616fc4df44b3862e18cc25982bf20c117be20d812884ff01147ce416f9f6601c49378eb7184a3aec7598dc323d20a64227851d1d72283c06c828f1c8500d61dd80351d6e3aec19c869300ce46e475c40358776071c0d681b903863a8c7728ead1d920ce434d861b1dda486c02291a51df64ab474885ef04fe3c1c43191611ee605bc01a81e91b9e1684a08469b8d360d1c1c08ece8d373b7c1908ed48d273acc1908eb489af135c69b468f82ae0a2a343c6210ac61482341c36d068e34da340d093062e3642338ce251c320c84710466f896e1612334ce1f064a385a332d0bb20de0e0485144b189624032327c7f50c9d12c680586e3201d0cd630e847c865f0cbc19a90bb074e41ba219c4b120de10cc6cf46639e7a0c847a6466180fe1e0c18b86ea8caf3b5418b8d328973153c2a987c30f8249c425c81fa8c8b2cecb2d95fd03f518f63228ee48977353c6a583811aa50a066d184bb1b0901de03b828086c70d8c31e464f8d6207040e3899e8c8b3b6c1968ed08c8738641c08e2c839b0ba40e646418d6619a424b429b8536052a314d5e90b3d12f631484bc8c7f05ac01f816b06474ab42d0416b82d60c8c0b5863f1afe0c846c644eb86de415476e84eb211918fe0b58355072241521b1c36320720c9480d436387760cb41b1463da04e40541cf90248c73048484f8af287bb08641ee462d81b2283a314c62d05fe18a2316c62d06720a6482b462d8c5a417a31bc39f21250d8e80c8363202918d61968325217518be1b190768c5b0c948414629897a0d8c1cf90528c2b12ac0c646079416585450d43f595aa585457c43d987ea0f6417f838120d917d602791688be307e457944bd897a417482a834720d112f625e9081065a426a25ec32107024222049c093097916162c284bc8bd744fc25e4091812212f2274c4e90979175e65684bc885710ac25e43e387c612f21f4c3e9097907960f284bc8bab209425e43f187e212f22e9cc5f0979173e5ca84bc816302c425e40d381a612f2147c28f097902ae05584bc8397072c25e45b98b7212f22e6d2f90979171e64984bc85270a4c25e40eb81d612f207dc0fb0979034606884bc8107020c25e4191832212f210bc2170979170666a84bc8b772c0425e45b5903e12f22d9ccf3097916c667f84bc8b5f33e425e45ad99d612f22d4ccbf0979169e5ba84bc8b43333c25e44e589ca12f22cfd3df097916664a384bc8b2f2e4c25e4595986a12f22c9c9df097916462d684bc8b13502425e457fa7ea12f22bdd407097915e69fc84bc8aeb4c3c25e4573a34212f22b8d2fb097915b696784bc8ad7476c25e4567a28212f22a7c54f097915362a684bc8aa7154c25e415782ae12f2264c4c9097912fe25f84bc8acb16d425e45638b6212f22afc5af0979152e2c884bc87af0f5c25e454786fa42d22a1c8671076171a2a0c4bd16ea50243108cdd0a9e11f229ec53d0a8236641c08da48a830e9c1c890a88a7b41d46c3831720c914de25e92ad007e3ecc8ab4483897a120c2c886f3011e3c649874531897a12fc2c886a319a10b5616a84bc810f183402b808686c30d842c0452f897a154c01c452d897a0f1461c44c3898612f2294d4eb19ca04fcb3a4135998204d4a808d54826b04ec09a8e948637121418d4247868e3a0a090c121048e283a1f5c4bd0b661eec2a983ea8a4f470ca6d4525901e12f228ed1570979144e25e811b093a079227ecf3709fa40aa23ec0670cc111ce23e851308e63f92289c47d08e60ecc6b242718ede09c2244c651091113e60e79143023512de21b8220896b36a485683552129126e3bd93c6891b557c3e3445b8e1e254c0fd4459898a260a1fcc085072e039a04cc3f9077d024e04c80932281107e3cf837927da46ac05c8cab0c4a5192123c247083d112618f82ff1acd10d66b58ff706fa40021fad0a720c60e7c85043ddabce07d21ebc32f066a207c1d390ba866b0c7c1d99076865f116c6cf432386fa0ce414c8d7a85e7019c89142eb8982123215fc5b309790aee9199270852b0de415f4287825a376a131c4591b3e45fc25841dba08e4084196902a81db01a41ee40918a9a2e4a009d49300250016a6580910a6604140ed82f701da50f40128b17000a2c3c17988db26b6162c57b848314320214143814881db0cbc14a8ace812312f4299810503b6024406780ed0a6604140ed809105ee0bcc46d935b0b160a1c0a4808504c62b14a1e83d6850f0cfc42888531102227447241db85ee046431a82ea81db041417988db26b6162c17b853306be0014a558af3113a33fc4298085029102460678a1514120014a1e8a1a800b0cfc08282f706be14cc2ce85ab2956328421a859f07ea226444d889f113a1ae435d815b005e1d8444088d501da20a442981db26b613cc0a283230ac6162c2f881171032239c1438857114e20fc1d480850722))))) (q (q (q (ReplayFast.packedGroup 6 0x58483b42a78a9e154c11483cf0b7e020c15f80090f8a4b1c38380cf029e09649b3864082c3020c2a780090f8a0afc2a982290546058400487c5029b0afc855410d857e00243e28553029a0c3c08642a3838601c4259422980121f140518553057e0182051c2bf0012154c3e2808301461b3c25a410f88d64c0c34d800f0016194a051c1c304521c42041c2bf00121f0c3e285530a9e043c3ed819d017e028c1518083260617f48dc82bd054e0c246318782857b4c0c005800f0bfa46e434d84d70ca611aa153c2bd0aa61ae2151c0090f86043c05180bf0ae20af415f87c50aa6153c15182a7058e1ae431e42c7830608bc59d42a7854e1ae436142a780fe0e4435c86568547002408787c3014602fc2b882bf0f8a154c2a782a300fe05340fd84bb07c21a0432242a380120afc1748368821f043c151832d00120afc2a78553054e4c0c16387c509b10cb62a9854f021e0a8c1539303058e00243e2832d0722056a196c32d0aa6153c08782a3058e00243e28da6865b154c2a7810f05460a9c98182c700121f14172c38102b50b1e0c1822f1bd10a9e2a9854f001e002caf883cf258e37a42c4854b0aa62f72151c2a3057e154c00487c509690a8e08782bf00121f142a9822900c105360968ee5074e3b42087c2bf00121f142a9854f0072043c0a682a32156366c1d3816d20cd0a8e01c816102b605b63498d0282c30e440b6415b9b120c5c83b414d857e00242a9854f038601c4117926f037a08640fa81210ab9043e15f80090f8a154c25a81c308ae00242a982bf0f8a12d40e180390a9e018402885ef008a170c0468a15255a005c79184e108c5014625a91b900c1002615f800902c2154c2a78051048605340ad810f0b52083a0adc0510012058412185f30a9e154c0a6861d0352199c241851d0f761f0460593b70d2a09cc07d879d18e616a429f414d886e132c2d34051801205842a9854f02b607ec269807d00a212ec097814d02661b2c07d923301e657c2028d20b0a22074402880fa845f01c496385370b11056e004815b00e201ac2d0415b8aa649bc0b080090a964ba2030c50d0659010e937851c8013157c15f822f02b600242a9806102c2010c2698133099d00262a9800900c208bc038812124e23a0a117c15b0a5e154c2a78009019e08bc3e482a303060d9c36085bf0b921c1c12c86b28547018402181610aa6134c099812f0d9648cc00382a7097108be0308043001205842a9854f05ca18ac1f584d3246604cc09786ca82db0e046d3415b80c2010c2a9854f001201f40b087c10f7647a466e8621232a056c2658ded087a05b42db94710db205f20b6c5f909a204cc271415b8012154c2a79195002e0184297848b0b02138432d8c73280648ba0a6c4d30c5a04cc5fa40618012154c2a782bf07c2157c030814f2c9901862a9800924161444b2d85bf057e48242a783e11f02160421f814d02da0184067815b125d01862a98009057e4824941854f07c201f40b081570d82301c95881b906e208bc7cc859104be07a415183f320ce4ee40fc8857055643c47628e451d56018486042a38b4617c4768416d829a00242a9965b0b7e482c94192090a9e301c0908371019e1644613414d8aa6002415f92092cb616fc2a783e100f601f40b084d303a607440a0814d0272366c09080cf02b71c1c12c8640828303bc02680268087010c15f85530a9e00248f481411892196c09041418a9e010c2a9800924664652021c2bf0086154c080cf4d07023d4a021c1611e7900262a98161057e0bac02182bf0012154c32d82bb0d75010e15f81610aa60cb40b085530085028e15e800680c7318c8cc4043857e1432004c55f057e05842a9854f0f2e053c0a88541234a444c60382bb0052010c001814100121f043dd81b5038e196c16f81210652110c75b85cd0c9e1aa425382aa8013127c31e82ab276a09f41ce80091c4e385c7508e1e80130e740ad80a3015205b408081f910ae39bc8298063001105062a9854f0a82301c8d28043057605442af82bf02c20af419982a30eea0b1c23386fd22521ce40d6819b0ade0504aa384ac8a830afc34f81618aa61b3c15f8541025245fcb0f918502c2135a2a0c2bf0d9e154c2a084b5008a0c8a2a0c553241a012c639865b0b52150410785748dab053c2d046cf8a9e154c68186cf00164c0c368c0390d251b3e2a785531a06152c1e792c70b9616fc2c48cc317b91b2e62486c39a660e0469d46638cc63d12360c07123d201f452346bb82423a0a35cc5a3072e4ed2354c5a30d4619f40fa46a3820a2af234fc55305d51a0e2a6856489af135c3418edf06aa3b92341c4d70d060c5c76d469b88c257f2286c50d06420e04849432da0ce0cb4855463d8d3618f2340c14f0b1118b63168bfb07022fba316c317072232d2267c1211b3512ee25d84cf074e0c5c79c459184d201f499f950e8a8f0b5c3c744b58a8e1a0425a83551b4d151e855908706da366a25ac3470d01127e25a849e8a1b419c82d834720ed0cb61969086896b12d41908381204d12d680d8347202912ce963870e86cf01c47c792c6827704ec25a82c5827636a415f909506ce42f209dcda902760b141d982bf21790ec6227862c858b36a409d83912159090e2a584bf1bc904ee12183b1058a04ec25f85750b0a012c1e5920d09650f2e25f8585086e) (ReplayFast.packedGroup 6 0x21947258f57091e160420b8191106e050c00783af0dc21ba40f484e119163d5220bcd5501ba37740258fe0882b104c7a684031e8a10647a9804f082a064406e80db1bba485c7254415809e104c7a68c59082a03744e88ddc882b11042018f4500ba10647a9860f0826026604c8f4c832324cc1dc8f1b0bfa20dc3748f54808f011c62c819110dd0fd615f8f4e87df3d3c1f78b7b1f66010479e8e95073e3d4c0e4813d1e6d0fbe7a78d5507660c7c79e8f5300e701cc09a43eb8e2e045495e92ef0e0d0fa608a917f1e3212dc3a4915f0b4d00ce1b880331cb50f863108520876f018418dc2bf05790a26333831a80d7123c15940438d1e0edc1dd811506de010c1448559097a07040e385d300d649bc1eec59f2bd21bcc1ee4043808604a41db4043876e0eec08a874900d64ab40228042876f0eec08a83b707c2152c7d684370de611e478c858487c30f841dd811505d50f868bf83b687b70a2c2c9824e876f0eec08a839d0235096e12d9246848b1d6c2b08245025e49521d0c28b2cbe093a1cec0090ab1028e5b480a31b72036c68d403b80760ea2081ca5b14ae2964395875b02050e3622d871086970d0c56743338bfa254a09fc333086904261c68c5481830e64250408f811e04fc55c835f12be2aca047c7fb06860dec3f1834b04ea023c127847b1575023e13a8437097e152c16a8039000e1ad407d957909b61c9c9eb808f00963c644a080c10f3a447c189935d02122aea1a5ca07097e1fec1a1837b15720e74145818d05aa227c1cb80850b5200e442380e501ce03ec05d809f0a7e0d2a13ac0090af504fe1d082750012001400393b5027d09d61af8a3f04ea21221d0cab30b1e0d7c3f1893b03ea2f44b0a867302260454826439d868616741af85ab12be063444c90e1100e1adc54b80d50b122aca1cdc0090ac905ae214816a86d31534215421b8922086a1b3c0bf0b821aba1b1c5e507410cce2248d69062e3fd218dc5fb07b50c1ea00801703290c0e0ce8d0085bb11a480342a18c4211f2089c1130e6a1cac55d4289800a002408a865b0979092607984772396011c28e41e3a66e03ea0c8c47701f5034629480d102ef3ecc02292ad0b4204a2068c72901a20c941cf902b00e249c476481c702ed034679681311d8249c40388363038e105a033c06707de034209fc2971de903463258191033a31a403f8115027e097c0e281af03c6121c242847f01a21abc33583750491078e004819d18d206ce89983b7086504fe03f80090829019e50c813f00fe0c0c03381b30622078a0d9c11500fe0c0c09f806722e2002405c81e305d206cc1848673051245fc2394289890e0c6c14482dd054228b20f1c1150d621aac0f18009226614a41db843325061f2c437910f26ad04fe08a807f06061ac403391710ce6283c3198a15093a0714125813f0b1e002487291330a521c941db87cb250610ca09fc009022a285451a80b914fa1af485f813f20950c0e08a8a15141e04ec33d8a18855f286438a8af6818f210406342298452423a134c4cd014d08e600484db0ab1089610c8fdf03e9086e72081fa82cb157c7c740cfa7124e643c540cb8a9610dc41d85a68167371c2268dd0803f344406c80db1a3900665b182ae800b4fa4002401396062c5c9738abe800b02cc002825d060e11642d985fb07d100160598659019e0024262823900260c242d987cf2516126c3928751049e007c2bd85652296160c00c814f23ba15fc4198b19160a00140fa934907ea446c5554019879200242bd83710cb20c242d984c50436055404584910196547c0d68164800b001455e4013847202cc262800901d6033c56f8add06e24dfc2bd8565049e2b542ce84d50a66004c0ff8007155e30bc00c8ee280272b540678add0cb20024262830304d216cc3e7928b0e4a1de4009822503ea446c54d423994160b9450d80cf141e162c059835f14322f445078a1914361a142c78c9f03ea181c11c8a06816702cc50d80cf141255bc1cd824e865b055c50542e5801215e2148c291000d0a1e0f882f10ab502ce32c8009098a14942bc822501661f3c945914b0c560f143ca42258da6035495c40b3801215e432c80cf098a0e6c18780b32a3e1c1c31482590d8e0f1c9cc87950b3102ce18784c50736196406780090166170c112848d0b321164300896c81671adc1878007019e13141cd824f001215e432c82e512660ee436f84f9168e318c12c853301661c5432340b381660a1c68b42e585ca1314004896d07360a4c1e4830f000e15e47918c0902563c52172c0090af21964ac884910dbe4e42163c34316250af6114908f0c6e416a114c63504510a9e338866906720a6470a42a388aa190c17f82991c350a0612c870e845318bc837416182e645941e8410d821652e4a2a40a396d2036406e8d288107426485983551b5d01f622285ea80f71654004c2bf00121f0c3df87c50aa6153c3cb80830dc2028c114807d054614f40b0828100f612ec0868317074e01947e1410d85ca366a03dc2bf00121f14041810d0e1e08a403d82a6821b154c00487c5057e028c2a7808304520a8c0b082e50a9e154c11482bf00121f1404182a31b36028c00487c5057e153c2a9808304520a8c1f084bb02c24b1c0058017062e0432140c5e30bc20a0418b906280cb183431d91c300c9058605180090f8a)) (q (ReplayFast.packedGroup 6 0x1564afe8f8f0e0e0482023c633008d016e004863300720e9c18b906700ba1a842ac403f800200fc6d3805b006e0e7401f8da7006e002423e80730e0235b2039c03f1b4e01cc6cd803700ee364401c8165006e00fc6d380730106366c004847d00ee36443868099092e03140e2817c813300e414740839b3601dc6c8917f1b1200e468e83b1051e34aa03bc3bb22fe1302039c03f1b4e00dc6cd803900ee13042fb807280ef00dc004803f1b4e11f401c80770169016e31186210c3e357c6c880830582140412d403f806e00fc855805b24861e0a03bc54b0c42026403b926680b7000409984d1038a3ffa01fc0370002016c01f82eb001218841508391007204b40998ed909a206fc2af8f9100ee142424b907b01d604ec63080c51c3903ae3808fea816b18842a58585086e1bcc25b84ca807f00dc01c85f722fe00fc039c0090b4e03ec19a8239106500fe8bf80090542152c01c8099007e1c04039409980120a842a586f300e73c64957405b8722056c02d805da30a198202dc037008f00242ac84b500721a8201bc0370077128c01d804700b642ac1be8da680b70c7c17f8d9a808f128c01d84a51b3d00ee2b2854b22fd00de01b832f026a013c14b832f022a367c85d836d010a423c50a8401058a1b8c1324037806e0eec0398432806f0a5c84781150542367c04284bf00cd00060008f4d097e00047a684c300023d341fa80371ea60e7c18f8f3d0252355201bc0011e9a00dc2118f171e7a00ec7a7832507de3d1201dc001057e3d3201bc0011e9a0afc0008f4d098635547a783b3013100060008f3d006e017401d805b000a000479e802d093a03ac023852302363d147a780370b9e1b7c127810d09f63d6a02dc0011e7a00ec016849d008e43ac08d8f53006e174c22f8fe10169011e01d80011e7a101c0168f53026a00ec0008f3d005a016c2cb8037008e17d405acddd1eaa1ba4128405b8076000479e84071aaa00b47a78037093a1b8409a804f268a011c7ac8ddd0f4a03741de8911119e0f4c2b2845122d23d5201dc03700023cf401d8f53062e0d1c17f8d551e8a09fc7a7403b806e000402e8f3c806f000479e8037007617dc02d8f4506720d547a791b91aa9016e01d803700023cf462c8621279a35541be8f4f001223f402d86f30795016e01d862100023cf401b8c59279a35541be8f4f001223f424e8f57007e1c040dd813b1e323c6c6308ddc807f152c087870c807700dc0008f3d1ea60c5c1a38d5525ee3d1201bc0011e7a00b42bc4001807600dc2a58001074a127414c83910cc63d3c6aa8621001208bc337847c807700dc2a5844100020e9424e8c5900763554018803f081a3d1402d8f570c3a161421b80fb0be64aac2db82b30e323d6c7ac86170bda3db491a83a880b700dc22080010c263db44598f2b227206ec7ba8f1a807f15e401b403b806e00042128578806f000424e80b5006e1094208803b00b6165c579819d2bd211341208f548077000432e8037816a0a6401f8f4e80033d4c01d8f2b006e392c1d88ddd00021ba40c84037807602d424e8101006e103c7a983a52b223d5c37395991bba113c1ff8914806f00ec24e8101074a00dc213403b874a147401d849d02023d4c00086e10dd21b9c7aa8f2b1eae08342bc80ed0e92055c0f640ed8922103c72580db1aa900ee076803b000103b61d2851c80773d4c79586e91eaa178c24e810118b2083405b844101f60f5412488cd1d2a44e401d4001893a04047a980ed088200046aa803108410006076857901da11047a9849d0202103c0008f4481db00dc05a8f4f1e56070c79b813d10de3a5205acd55016a377407680db1c96485c01b813481db3554507844d1eaa02d46ee80b7041a3caa05ac0dd089e283a02ec037093a159478b85f7028615aa01bc03700ba355418b83911ea602668bf8f3c80bb00dc01fc49d007e09fc79e968b020100fe24e8f450cc60d1c78b8f52806f002424e854d005a3cf401b8425081e3d4c7a2805d000211342278f551bba00fc795820d09fe02d421f849480bb3d14307849d0dc21ba43738f551e563d5c95581b9035a3c6c79082cb00d203b46f58a11056a1d7c7ad86250f221e3c1449455243e202c1b34037805a3cf46aa805d081a3d4c01b86e90dce3d547958f570922392c06d8a0f089e02646ee40378bc6355401b8ddd008e3a5479585e3006e37740d780db1c9612441028f571e36182c0f583d0835f178c01b8ddd05da06467aa8099841a02da02ecd55005a12747a281fb00b63cac02e8e4b0932036c37d8a1480bb016c02e81af1e42186c1e180dd1bba485c0e282c880b71b84795812100b63d5404c802d081a109479e8f451aaa11342f48031141e44ac0d78f208133026479e8f170bee0ee40a1c04f026902663708f2b00b63d543728f57074a113450781c7093a35540b580db0922392a02dc121093a02642b28577033a09043588493041a081c0d784050822377478d8f211e7a016c6aa40998be6048424e802d081a10940d78f3d255635546a286af041a081c6ee802b1e3500b620d8d5508063d1402e84131e9a10647a9802d0882026406e8ddd1c8210bc7aa4099805a100c20d8419082611046aa8f4500ba3d4c3078098805b106c6aa84151d2a00b42af84031e8a017420c8f530c1e104c7a6854d18b224cc78d85e508da) (q (ReplayFast.packedGroup 6 0xfc08a8061042201dc0384211852e083401f81150cc906a60d494871065029e00282af014e14d4a19817080e3083401f8005022a0e742ca83b7046e01c40c1851d05464b1caf58281055e14d439583d8807f045401f420d822a083401dc03b006a14541ce420d822a12d2028c39d006a145402841978602065a00cc3130031082e32e83e880a30afc02840b1801202c2104c115050901a62618210808301a4020411f875a047a103c1150911058e08a816283c306740f0420580121afa0fec65d0c99041e261810683e7067448141f18a320c1a0f5c54d0a59079608a84f0834f152c0d341e3898646320c0c115030107760ce89c483b7067411141bf8986546a0dec4bf255d06ee08a8706835f0674637419180121f3a0c7c0090fa105de18e8474800b09d40024173941e09640fa83ed0d0a2964a058a7c81ef03dc18a9254825329ec4248a7c800b002400280670cb600d409487cf25060af20b8c1f1141505bea158c7a82cb0a6c10541619dd604f481b403d823600f41b54099a806283c04c84c306de021426180670ac600e48038d9f038e04343e7862b0a4102662dd809902420dbc8514099898601ec3a78af701322be4ab78ac4813316ec579858d188e0584b328099156505861af874f15f104061c283832956437417e84ab15662b143918af4816b283c04280b481c7130c08040c786a61f6c1f2941e8153130c49c40a1898638aa02bc67f01522d6425483412aea226c44f886d108e20a40f980a101c6039c37880ff03ba015c30586c5018e24820adc7f7004e1e74198933c8277169c21b854b0276189433682b2805b0dcc0164143873a15e209dc71d086e12fc24a85a70af2002405892bc826f168421b84bf0a9631141e68085072e04dc9378bf526ba301428d8249049904de2c485a10c4e10dc25f854b08f248fc4a981a909b64a0206dcdaf20fe00c40e281ab036e0c4c86781fb1fa63eac13b84910c220fcc02e40d99a0e05440a78e8501b603648098daf1c7e53a410f80f50411037636f80dd1266002c8c140dd822a089a00fc137003e344406e8d2a826f007c6dd413193a6286a094c067001245fc4d187d0821f484435a41018c065292075ca5b088e28b2046c1150e1d019e004806701d6040408d84bd007f0114046806d007d0406004806701d60404086c17705790406004806701d612740f240eb81d6019c080810d061200241eb8b7b001e53a401a410d81d6040425f8d0282030024086854b00ce040407480eb021e11bc2308c050b5e047e007800b2be1043e075810d0202019c00486d101d104360048067020203a40758d02820303ac03380091f6601c40c1926f258e0c440e1851d125e0a2c03d8de906de26d431c40eb80ce03ac0808fb300120a5c3324101801203ac01d40ed823e0232075c0eb250600d2075c0eb00ce00243e384bf1346002419740eb80ce00243e384bf090a121c1e68115061e070c0de8c2924e2158c07593570fb6329401a40eb843212c45798a150b4607f2070c04b01c1019e0758067039200242bc8085007200d4343826281d70724004803a80cf0724004803b05ca019c14b8d9e81a3022c0448026818b0bf41c2889f113a2304429882700431514042839705f2052401087b2812306740488341006a044450d8085024e2b4417893cf113a214c05ac297028d026639181f481071f7c26f80fa808346a4878861b008101de28a803480e70a7c04e405d8bca058202dc5490b4a05c2023c93308be0862020d29302320f0201ec037085600f401b82dd006a173c127403d807a00dc01a90eb0002070c0208137085632a427e828b049e0f6c33b838f071615cc485859a808300d401b90eb0386109c85d903f008242f42fe856b0b2d010637485df006e423c3078001006a0f4448681ad21e230847e7403d806e0a4c01a4037806a102c20884070082011c01e906f214619dc01b8fcf035a401a01bd0bb0bc640fc6778035000200dc610875510c6078c89c886f122a38ca01ec047000204dc7f18035080e011c00081372042102c81b8411208e19dc02081b9035a3e247e08611007a178c2998007142209dc0c78172808f00d4203840b12da3fac01a8407081625b402384e71e2a49948084047806a101c205896d200d01061e28034806f184415c8527240d00d6023803f006a00dc02d81c300820afc78a404180822dec18d405b808e00fc01a80370002016c0208b7b03b604dc15f822880b700fc00082bf04d604dc3a14047807e0afc01b81c900b60004023826a80b700dc0e38041007e2dec01f8035057e143a023c13701a100fe01a8037007e071c023927100e23ffc7f583211fe5011e01b803f039200d400080471d0609ac02d805d025e3b841908ed880bb40ac190902080b707240e38633007201c48f4926f0a3a0a3c791816f141e04bc156403f806e00d4030807124e200fc1a68e82807f00d4000803700c201c4938803f025e016c1c0902103863faa02dc035006e018403892710aaa070c805403f807e3b62023c1311db20a64775403f87023bf201ac03f006e3ecc01a81c303923fcc80583471ffd00d601b8fb3007e0004023841d00b6091c2a8803480b73b84097902a808f461401b80451f660c8a01fc037097e04a201bc037057e00dc01c803f0c6612d402d8d9b07023624023855f0012) (ReplayFast.packedGroup 6 0x8e02f8011007600bc32e808d00ee4fa400280230ada081c12780dd0092055c02c804f890201dc127800500020464567804f1599016601d865d000a07340ba8b62809f01dc127800102322b0401b852b07f5008e02f8011005e00ec13d865d0302023401b855f00ee008cb1291e1273217f42708049039e034421f8c910b01012601d865d022a0122011c05f002200ec32e802f011a09ec08a869701ba008c024d1431cbe07ea011c01100761974017808d00be09ec34b80dd27d2001403b878f022a1b8402483270b9a013c1458153016e0164189802304ee01f439d80730c12189c1c68003235e01741864059802200ec05b865d005e074c658808902b5013e01d802f04f61974046838904aa1b3403e404982aa004401d865d005e023402f827b0d2e03743ed8181006e157c03b8005012e123c10480cf01160cec8b98353069e07ba016c1fd007500460278049077601dc1d0802f02c6110401d865d0302023401b855f022a1b849e0804100ca106c0168001061a0164280801080cb00ec32e811503f6024c068404f805e058c01d865d011a020c4194049805e00ec02781fd005e00ec32e808d0c4e01dc24880370806103c13d869d074205e435b852b27d2001408a82050a3a025406181cf03a60ba4024818713420c2c1ac8fa703ea040c1a089870251017e01d802f03f9013e01d865d005e058c0c0808d006e157c0209099007619748498115210e00bc0b18441011a00dc2af86e1086e20cc1da919f11a2425c48984648083189421b82b2805f00dc01d80650836100c03b865d27d20014370812f021600bc6c88da70c1e010449983b91ab600a4027805d1a8209dc141837f1b59010600293e9021604ea017c00500ee00ec9f4812f021600dc0328403005e0b24027813b077100be06d8001025a001403b803b27d204bc085802f006e019420d825304b2157c32e81ab036e0c0416882cf026601043758cf500bd04ce2af8ea5174e017e027829d06c210e41dc4041825a00ec370805f121a01040038eae825f000401b803b00ca106c201807704ba0a2c32e86e1061a00b409980db0a0241440d581b70a723eac020890d00bd036e0008133025a00bc01b803b00ca100c770902b0602001a017c0370076019420d840300ee0974145865d27d200143c78001061a00b4099860504ba00ec00286e12132414430781b706263eac13b802f00b9004600890b280cb019428e8065086e04bc12e80370abe1f7c2c08721233e019408a85b90d1a1a642e582b304e61a7412980950dee01dc12c803b0926092424b879d081e054ca2f833b06ae560c11e803b27d209741458005022a120406d412f80ca04542dc86f70076205430c406584b202dc03240cf866e3922053d47f055100c60188a5e80cb00ec32e81150dc2019400080a705d204cc067817d1b4e34746c48d9b03c2397437b860b1b55033e01b803b0cba045437081ad081e033c71190871f92424caf9905a819f0004053812f00ee0974145811700ca00ec32e8115019e38747158e371bae178c43281e10dee38ea067c07704ba0a2c9f48042814f0004032807704ba0a2c01b803b0cba045437080cf035a070c20780a71f82411c81b902118ca40aa067c03b0cba04540fd811927d21b840218e1d1c6e050c2f183d104a61824308807d019e001c0d58dc1025a343a0a1c253121e24348b090f1240e033c0d581b71a1e377c09683631caa3702067cd131be604b48a1819b1b8a01f400340a78076197437081ad0386103c6f98e0f1c123764705861b0bc60104216406580ee096401b855f007619749f4800500ca1e3c067810b014e06ec2e585d10566123c97040a7807619749f48005019e4af40dd406580764fa403b825d0516010c01b865d0dc2029c0a180011c7e387471b85010bc601947118df7081e06ac68e81331c25050e9f4825d0516010c087c03b0cba001471f8e370f421e6470984af1c79029e9f4807704ba0a2c0218047a7d200142408e3e806f01dc01d93e9000a04542e38595049e029c3c7803704b2010c01d85c7016e4fa40028533090238c201bc03b008e04542b2865d04f602340878333006e03a2053c1150aca00ec32e80a704f60234087849125c1043e01d865d022a109c8759168808f04542ca803b0b8e19742e185d1021e011c12c86b303760dc40aa959109221b7c08d4047821e04542ca803b0b8e197413d808d27324b84ac884911c6a011c08d410f8b86045401d85c70cba029c04686d301ba03a401b8426814f00ec9f48077022a165412785c704b2010c05b85331c6501de01d8115078a0da2038c25d00c30014283404384ba096401fc0050a6a09a40b8403b807e00ec02180610df60152030c04300c200fc32480710abe01dc21b8115044216e203bc03b00c204541758071007600fc08a81c90382444c03b84990de6055c0218005022a08949fd8f230e7d01de2af8043007600fc324865100aa123c0d440718076018401f81150af205ac0e09113052e0f72021c03b00c200fc3288005022a0e7402185950af205ac12782bb0392070488984eb054e043c9f48157014d00ee01f8649022a01c40c1803a80e300fc08a8071038e00ea038c297006a14548034061807e19248bf920d1e32152c0058061079e10dc11081bc80c300fc8bf854b0c92082c0a1403f841a)))) (q (q (ReplayFast.packedGroup 6 0x16d48334031806207d401b83790b82286201bc03103ea00dc50d800506e20bf450a835f0076055405d80d5140a1af40bb83851132226c87088751102200c11586790ea206247b48a068077044409382e3142100de50d803705fa0d7c0c2813114123334130835f070a2e7c44c4037800a0bf450a8a1b1412281487795308063001450a800f141e07a417e879706f628640188a1b06be1334a02828b1132227c870887510520f7c2a683c501c6015405d80d50d6e47fc5024031852a001c9da8016805f0434289402d897e10dc674879d0aad00a625f8029005a4e7c28e82370c7d00b6002854b097e0e6c01685a7066a046a016c005097e152c1cd82a101d24c0c0d3811f0a3607c44bd4029800a12fc3ee82430aea3c6402580290a26069c0b680d309ba0f340708bb704be04fa014c575046e15d4121804b0645009e2d480d5280603246318026801f003c2bc4027897e499c36d86d7086e12542a583c9176e020c2a186950756090a00ec26f019d005e00280b927da3afc76681ed2b364f4a008c531083d003e00284bf086e00242a5800f00720e742d48f8b26ba169c19a80b123ea0142007c54d142210dc2a5800f235602c49f682d327a5003e50d8009065a502c50b400d85ea03da005c2d5006900160028253005900160058157001a093c007809f0022053c9f48115000a3c8c00b8042800b004408893e9000a285c50d82e31415005e2bd8011029e00ec9f48005022a007c045841b0ace10ec43d878f0c0a0364859400f801e003400881510076197408a801705de007405b8c0904b2081c095827b011a025410989ad1065007608a8011007619740078017247600340ab8151029e002c002854b02f215ec10f801d081e090c93388610d921a6404a86f70082254c7d389ad03ea0d5c180823d10be059c553840914ad007636a8010802f00ec720827b04b202dc1f8857a801f003c28e800f007615ec008814f08061682007c00b001a00440a7803b0cba003c353806301de46649d68007009a0c040e882db0076197408a8e371b7638fc70e810f003e021c68e400f80160034127801102ae05440a7803b27d2001408a800f2bd61ad493b8017244209ec71c8173003e070c0d69177008d005e002800b001e57ac00693e924ee1ad412786fd008d003e008814f022a003c12c8bf31bae3c8c9da400f801a004401d865d001e384c00b801d1c6e38f43cc8e3e803b4fa40028546802f002c0ab8005002e285c0fa8b1312762bd2007c00b001a093c01d85331c66375c2b4813908363472006c011029e00ec08a81e30d05002e0ab81cb002200ec1f1814f0ada02dc08a8595051600340059199001e007401d8005020a2aec03e86cd037d007601d865d022a1b846d88dcf1b960ef44868913235220d42e28dc9081e100c68480311b8d005e0028ada801f004401d856d03960f8c145800d00164664007814f016e044432e93e9000a045470982fd1c6e375c07587a103fe3c8c00f8e3f06a606e43c782d9055100369f4803e801700ec045801107c6318c006800f029e072c2b680b70cba002c00b81bb0d16079c00e80238fb6057a00ec03b07c60a2c0e58011029e15b405b93e9022a007c038400b8076022c005800d0022197400281151a3e07540a0817b276a09e46e240178076022c00883e318c605442b680b70fb6067432e93e9000a1bdc0f085eb034202fc194912907d60b7c24581a3003a005c68c8dcf0272383a00bc03b011600a4370860d002e34246898d0d04fa017200ec11501464ed46ea40178c1a005c3d08e12802f00ec00286e1077a24348d48a170076045410e808102720efc6e4400f80760f8c14581cb022a00440a7856d016e003c13d85eb0386007c02c400f8022054401d83e3039604542ca814f0ada02dc3ed865d000a1a2c007800d0016318c04581e7059a0b5c180829106761fbc00b86f71a3e4ed40ac8a16802f00ec045865d022a02340db805308061262007c00f002200ec1f1814f039615b405b865d022a582c1778027267a1f6c0ce832b013602b2007c01102a215b43ed8005003a003c00b811d062617ac1a9868b03ce220a008c023002e003c00e8011005e00ec13d865d0302023401b855f00ee07f4366804900be013c03093e9000a08ec970810b00d5018601d865d13ca5804037404f80be01dc01d802f04f6008c32e808d0d9a012412793e9000a0ba41858301009d017e01d802f04f6008c32e808d0d9a01240fe8017001e00740c0807727d2001400386b500be4af441986750bfe079c030857d01f2019411d806e80cb00140848357286a0c4a030c03b005e09ec32e808d0046001c00286cd00921ad402f883303fa4bb44f281570625017e72c8272809301f4318800709be4b92011c03b0022012405b80230112022c0ad402380464b840088049016e008c017803b04f61974046818100ee045424882092c6607949ba81d50d6601f4182828b191201669f480608093008c017803b0cba023401b855f00ee15b402492e106e2123c0678059139a160427081950e320b8417383010362001408a90d91912290202cc011007600bc13d865d1c82566410440498ea201dc2b6824f004600bc103803b04f619740c0808d006e157c002811525c20dc4248848f019e0b9c17085db03620c048cf821b000232242808a41212d) (q (ReplayFast.packedGroup 6 0x26cc01b402780ce092c7f1401b82ae003c00180110026006ca0180b70136381c01e81c7005d006e56a804d280604443a7800901320a2ca6c84310202227c44e884710a6033c06980b480271d3c06a800902ae130c03d8013004e2b5404c828b29b200e400d8af680730d7c080838701c5009e261807b016e026c013803900ba01ac0258e388073130c03d803900f2016201cc07d03e9009e04d806b016e024c71c4013898601ec3a7815700262c5c3a7801b0e46536455f828b004e2b7c17b838500a6179c44d40278e9e002404c8bb480371d3c00d804d176a036c5cc401b95be014c0fb8ad08027077c26183752806035400481570cbe2a8c1259151047e1adc36b86db0312006c0558013004e00e40478aae8073500c088803915aa27ac5624039a806044401c8823158100e64f5808100c1009e261807b2806044455e8add13d62b3a009d48f05490046001800f0b520b540138157000616a406a85a10776003ca0181110e9e00440fa805d02ae0b5414584bf00f62b7c2ce8add069219f42c6853309aa1fac89a85048023055c06a85890d6e16a416a828b0e9e12ac072805303ea03542c486d70b5216841e382d5097e01ec3a794030cbe2c5c33e80130b1a1ab40558ad1295a1762001c00f002216c4007801102ae000c261807b00d6013c04a900c8023055c001804f001e00240338085200e3f8c09e80351ada4ac475f4003801e000c0338039001215e401a80c9029e054401e92b1297600a40088563005e19541f081b5038e192c13880ed13ae16da01ec085001215e4064803500ce00e46cd8563005e19541f081b2802300d40a880090af203240088067007244cca5d8c070052158c8b3802f00aa071c10780ec80530584851401180ce31ac1bc943d007e00d43448c630091000e0f4800f0012055c261801118d602e41bc943d05ca067c1cd93ed051632ac2ee802909220f249e995a900c6302407a808d003e080c0e18fb30006175ca5691af234e0a2442e9161115a243c01e82ab1eea3b6201ec05b077a01c40b24029a316053c01e40118986003c0048011078a01a400ec14f0855004600784c300f6055c145801100ba2a6c56e8adf298e25544ab88d511be0e8c2c68025158208c4557401189ee003c261807b00223e8c58b804707062be444d854b086e438c623858d157e52c4187947f291900460ab828b0b3a13dc00784c300f60374008805900c201d43928123188e017a008c1570516167406e8011113243844028751100e1adc261807b26122a64554837112be2a7c2a584370b12053c184801d05c10046261807b031a52acb13831906962af402c8aa90cbe439c37e80ab19cd003e0ab80e100a2004457a8071001e2c541af895f162601e40148aa7014e321c07890dd06322aec56686fd02ea031c2c5886f268a16f439d803704ce015c0f588d304620a2a053c00f162a0144070801115ea01e40148aa70d7a0d7c4af8b1300e2227c41480df0dd90286272814f00d101e603880b70136185444f88470142033a014c37501aa0144070801115ea003c58a835f12be2c4c6668029067e2aec136819280530144070801115ea003c58a835f12be2c4c666826103be500c088837501aa063444c888915462b3417882c30312092c11f400f80222bd40708051001e2c4c03e895f03ea0d741bb8aa6801f0de43fd801115ea0144070874f0b822a9c0fa835d001d004607080e7154e01e458a8011190e437419e82c70b5a2b32008c89b21c6014403c8b15014e10dc2a581570052035c0088b1281af01e458a81a70492014407380a701c22a9c1ae84370a96311c2c6941d29622aec0fa872502ea51fc93c4029873a00a2053c15705aa035c058802880f3039c55380e100a2055c35e8079031a039444f828b108e0b5406b80bf010a02ec039407981c2039c553835d086e12fc2a5805102ae0c6419e833f058e12ac55d87db00f205d407d82d500ae092444c9431014d039e070805102ae0354ad1858901ae2c5435b828b0d4a03945668b41095503961af818d0b3a3172070c15715b5037e33981ae81030d0c04040dd85e205a206dc35b12be2be206cc2ab0cf61a8a02bc6bd21c221d4a638803045a0a2c3a880bb0a9a041a017c067001200bc9418190801f015c00740d7826e003a00fc01f001d0316062800e8043008400740c18182003a002c0050d71034e143800e81a3001423e40cf87f2003a064c0050241030e07f800e817f0e5c0074085810a003a056c00505e5028e06f800e81371c540074097800a168a04ac0050959024e00283fc80d30014034408d9e46003a045cfa7001d022600291c6810f519c0074081a5a2003a03ec93b001d01de002924a80e7039400740718952003a037c0e7001d01ae00286b080cb035c0074061800a2b2a02fc005157101760028ad880b300145874053800a2c42028c0051619013e002825e809b0014579404b8cfe145a024c00900ce46948994047800a2c444af8b16808726ac01b400f82ae003c5054041855e38e201fccab0caa1d040c74031822200d2007c03f033a003c50780310012165c1818040806300c450b403783f20a5c01b404183f20a5c837403f800a28540078a0f143231ec4a788a30062285c7c393cf22ea2824502943d1546185450d4031800a003c5078a1502de00c201dc1f9006f) (ReplayFast.packedGroup 6 0x1bb4006800315ba1cac2a2858d03ea11c417a8ac103b22abc33e9563129620a437686b7108e252446b800f072a0a2c9aa807300de02ec2c48170801f000c56e83490a8a2b7c0138245034a013a006c0030d6e1d444068adf0eb61ff43ff82170515002e0018007000202fc17c800b04ae2b72005c0c50005001e001800100ba016417e95ed2ac50016001800705fa00146698028800b000c00382fd000a000400582d505160e14a05889b162e3e8ca12400b80120012003c003000a00042a2800705aa006402e4007800615140008add00ba0014145800d004a0064557800f002600b437e830101de03cc04181a70065001600180050002001c17e800b00b22bdc1c280710a8a031444e854d10a6401c00880fd029201fc00f80168023003c0018001000e0bf4005805915ee01c42a28005018a1534008811300060d44392900705fa005c00a8371136e0ac200ac00305fa005c3929007070a22644448acf06b64f0c0e181c504c204d485d811124e900460018001000e0bf4005805915ee01c42a28005018a15348038385113a209c3d98633002e070c054400ba84e000a003c003000a000402e8ad515ba151433d872b2a42252442988bf104e001c00581ff0dfa2b0417a801d0041002e001800f15ba1cac02e8ad50cf654844a488d709e611742a68ef100ee3bba003c00300ba2b54395867b2a42252446b80710b1a03f427983a508ba07ac31990e4800b000c000828b000a03f4003800b00ba2b542858adc8017000c00580bd00060bf457b86ef0709002e001800b06a21c94a058011162e05d41f3400b80060bf40058385113a214c00889cb159d00161458001000a1bf40ba800d00060bf4001800b0e4a49e41c28261113222240088acf06b64a1a008c72b00050036001800115ba2b043af81190019002e001853b070a24f444d875f21c64f945674005801e000c00081130d6a3c0c0ff80970d46036417e8c8d07090006001800500160a5456f8011051655bc560802300022b5402e80710a8a0d4c3ed804309860054015801b016e08042f5402b80060174038809b22022a6c1b284f50896114c65782b6802b000c000800506a6002c56a805d00e2010c14a8adf00220a2cab78ac10046075c3ad859d0a8a1f6c0f9801b0136440454d83650d7a13d4873817f08960194ad28975056d0046001800b00022b54002805d00e215141a980430a9a00c2005c00500020a5400a80530022000c1af80c900160fdc00140118006000400a804d000a0a54029854505fa0d4c00b830100c255bc1458011135600ea008c295000615340088052802b000c2a28005052a0bf40008385018a2274413801515f201c400b802b05160c0456884c7111900ae00182fd0a8a005c2a690070386007e2a681c50151005e2749036802b000c17e8385113243840628005052a0d7c005d40b0516153400540058006003c0008007000a076c9f680b7002a005c04b805f009a1514398809b1ba637341bf8089057e02cc0a540178006003c0fa82fd01721adc0038385002e227c15588290185005600180b7000e01740ff8ad502e2151405182bf1b99004617e835f070a2264870800b878a038c06a8055299a0282002c003033a0014295859707310016001800100220bf400380050516002c088801525c202ec00f8ef5057e3baca05805300e22be200fc00305fa0aac04b812d00e2021a00ac00f05160c4c24095ac800b000c00782fd000e0054189903f09d23b342a68005206d005600182fd000e067409380350d06153424e84e9026a070c01340118006001c02e81ff15aa15140388eeb057e3bd2005c00305fa334ca05823502890006001800100160ba417d82f5155e2b041a98393013a17ac39d83710d2208540cd917703ba032a005c0030002151402e92a90fb6004400581ff06a602742f587250ce6005416a80bf05f21ecc49386f0802b000c56f8545051655bc2c38ac115360c0401b839d207d002e001800f00024aa40fa801115be15143ed800b06a602742f5873b0e4a08540528ac10602066c4918fe3006640fc1ce8197009d002e001800f155e001c1a287311d9a0054189828b024e002a008c00f052a07fc003801680030024001854505fa4aa40fa84ab0022014c1c280c50122226c44e84c90516220446a8853104e007c0008119022e2b44970802f157e08d4003851f0e62140c0a48eeb0dd20a34015931e805f000c04e85eb00461c940c582332ab21eca00fc7db0222053c0a3814500fe08d400f808b06a6087c01b804e8023000c17e940b031a0a2c44e88530021009e80382bf1ffd00762a684c3078a00742e94019810a003c05f802f006a009c06880392562049409381c7039257ac93789f3003100e600780d10c4602b401a8027180e01b40e381c903820dc416f926f09dd00de0cb94028063130c851402f800602fc17c814d217500a601880c0804f17546cd401180060b54008800a803738ac15f8e32802702bc1d6851c80230444060400f8f2e000a004d3ed0af202c40d393d30e3a1442001c157001e0024001874f0022004c0648085003600a40178099051653642188101113e211c0378027013e0bc417b815d16c900be014815715a900a600980c906ea500c06a802f03be03240338009007a01b48d292b10496454407680450052455412082bc805f))) (q (ReplayFast.packedGroup 2 0x2c5a004c003001a00140fa80070002002c038800f15ee0b5414584cd00122c5a007c003000a07d4003800d05fa0332006c003000a07d4005800700022b742a283492ac61cac2c6894911ae00340388ad505aa0a2c26a824509da2b7c1d295a30a3a066454d400d800607d456e9563129620a44a190e10cfa) (q (ReplayFast.packedGroup 1 0xc00281f5000e003417e80cd001200140fa80010016171c04a806b016e0102004c003000a07d4000800d00121514013804f0016153414584cd0e9e) (ReplayFast.packedGroup 0 0x2ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36022 : (runProg 6 (evenMask 217) (s36022,get4 s36022 0) p36022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3232 u64 64),(R Z7667 u24 24),(R u1 Z3 1)⟩,⟨Z1131,Z4710,Z1131,Z1131⟩,⟨Z1845,Z6020,Z1845,Z1845⟩,⟨(R u113 Z2556 113),(R Z6975 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u12 Z146 12),Z3564,Z7769,(R u12 Z146 12)⟩,⟨Z1323,(R (R Z5089 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u103 Z2006 103),(R Z6468 u24 24),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2752,(R (R Z7166 u64 64) u128 128),Z2752,Z2752⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z3765,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u84 Z1441 84),(R (R Z5181 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2209,(R (R Z6700 u64 64) u128 128),Z2209,Z2209⟩,⟨Z2879,(R (R Z7289 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z926,(R (R Z4139 u14 14) u78 78),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z5653,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6842,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3041,Z7517,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R (R Z7696 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1148,(R Z4803 u72 72),Z1148,Z1148⟩,⟨Z1862,Z6180,Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z7002,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z250,Z3618,Z7800,Z250⟩,⟨Z1349,(R (R Z5109 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2042,Z6517,Z2042,Z2042⟩,⟨Z2776,Z7208,Z2776,Z2776⟩⟩,⟨⟨Z554,Z3825,Z554,Z554⟩,⟨(R u29 Z1475 29),Z5431,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2236 u111 111),Z6737,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u113 Z2939 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z988,(R (R Z4166 u14 14) u78 78),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5702,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2456 u64 64),Z6869,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3061,(R (R Z7551 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,Z7719,(R u65 Z63 65)⟩,⟨Z1196,(R Z4836 u72 72),Z1196,Z1196⟩,⟨Z1924,Z6244,Z1924,Z1924⟩,⟨(R Z2653 u20 20),Z7039,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3656,Z7830,(R (R Z322 u15 15) u39 39)⟩,⟨Z1380,(R (R Z5127 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u103 Z2059 103),(R (R Z6568 u64 64) u128 128),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2805,Z7238,Z2805,Z2805⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3868,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1502 29),Z5527,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u42 (R u12 Z2255 12) 42),(R (R Z6763 u64 64) u128 128),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z2987,Z7363,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4184 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1789,Z5760,Z1789,Z1789⟩,⟨(R u113 Z2507 113),Z6904,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3092,(R (R Z7587 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z7743,(R u1 Z100 1)⟩,⟨Z1254,(R Z4864 u72 72),Z1254,Z1254⟩,⟨Z1956,Z6380,Z1956,Z1956⟩,⟨Z2675,(R (R Z7094 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R Z375 u16 16),Z3721,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1409,(R (R Z5148 u14 14) u78 78),Z1409,Z1409⟩,⟨(R Z2133 u106 106),(R (R Z6628 u64 64) u128 128),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2840,(R (R Z7264 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z3979 u14 14) u72 72) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5586,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2298 45),(R Z6818 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,Z7491,Z3011,Z3011⟩⟩,⟨⟨(R u93 Z1076 93),Z4512,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,Z5871,Z1826,Z1826⟩,⟨(R u49 Z2524 49),(R Z6947 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7641 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3237,(R Z7676 u24 24),(R u1 Z18 1)⟩,⟨Z1135,(R (R (R Z4756 u14 14) u72 72) u78 78),Z1135,Z1135⟩,⟨Z1849,(R Z6053 u24 24),Z1849,Z1849⟩,⟨Z2575,Z6982,Z2575,Z2575⟩⟩,⟨⟨(R u84 Z177 84),Z3572,Z7776,(R u84 Z177 84)⟩,⟨Z1330,(R (R Z5093 u14 14) u78 78),Z1330,Z1330⟩,⟨(R u103 Z2013 103),(R Z6481 u24 24),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2757,Z7177,Z2757,Z2757⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3773,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u84 Z1448 84),(R (R Z5185 u14 14) u78 78),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2213,Z6714,Z2213,Z2213⟩,⟨(R Z2888 u128 128),(R Z7308 u24 24),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z936,(R (R Z4144 u14 14) u78 78),Z936,Z936⟩,⟨(R u80 Z1638 80),Z5663,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2332 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3045,(R (R Z7521 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z35,Z3335,Z7701,Z35⟩,⟨(R Z1170 u24 24),(R Z4811 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1866,Z6192,Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z7014,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3633,Z7806,Z263⟩,⟨Z1354,(R (R Z5113 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2046,(R (R Z6532 u64 64) u128 128),Z2046,Z2046⟩,⟨Z2780,Z7217,Z2780,Z2780⟩⟩,⟨⟨Z558,Z3829,Z558,Z558⟩,⟨(R u93 Z1485 93),Z5464,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2241 u111 111),Z6746,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2953,(R Z7337 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4170 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1735,Z5708,Z1735,Z1735⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3068,(R (R Z7560 u64 64) u128 128),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3397,(R (R Z7726 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1200,(R Z4840 u72 72),Z1200,Z1200⟩,⟨Z1931,Z6260,Z1931,Z1931⟩,⟨(R u84 Z2661 84),Z7054,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3679,(R (R Z7839 u64 64) u128 128),(R u79 Z340 79)⟩,⟨Z1384,(R (R Z5133 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2067,Z6576,Z2067,Z2067⟩,⟨(R u103 Z2816 103),Z7242,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3876,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1509 29),Z5532,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u12 Z2261 12),Z6768,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2995 u106 106),Z7371,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4188 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z1798 103),Z5782,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2511 113),Z6908,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3100 u128 128),(R (R Z7604 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,Z7748,(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R Z4872 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z6408,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z7120,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z406,Z3735,Z406,Z406⟩,⟨Z1413,(R (R Z5154 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u42 Z2151 42),Z6644,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2852,Z7269,Z2852,Z2852⟩⟩,⟨⟨Z900,(R Z4012 u72 72),Z900,Z900⟩,⟨(R u93 Z1581 93),Z5595,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2303 45),(R Z6822 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3023,(R (R Z7500 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z1095,Z4538,Z1095,Z1095⟩,⟨Z1830,(R Z5981 u24 24),Z1830,Z1830⟩,⟨(R u49 Z2528 49),Z6952,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3181 u64 64),(R Z7645 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3260 u111 111) u128 128),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1140,(R (R (R Z4762 u14 14) u72 72) u78 78),Z1140,Z1140⟩,⟨Z1854,Z6092,Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6987,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z218,Z3589,Z7782,Z218⟩,⟨Z1336,(R (R Z5099 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u103 Z2022 103),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2768,Z7182,Z2768,Z2768⟩⟩,⟨⟨Z512,Z3795,Z512,Z512⟩,⟨(R u84 Z1457 84),(R (R Z5189 u14 14) u78 78),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2219,(R Z6719 u24 24),Z2219,Z2219⟩,⟨(R Z2892 u128 128),Z7313,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4150 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u80 Z1649 80),Z5669,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2357 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3049,(R (R Z7530 u64 64) u128 128),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,Z7707,(R u1 Z39 1)⟩,⟨Z1175,(R Z4822 u72 72),Z1175,Z1175⟩,⟨Z1871,Z6208,Z1871,Z1871⟩,⟨Z2626,Z7020,Z2626,Z2626⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3642,(R (R Z7816 u64 64) u128 128),(R (R Z294 u72 72) u78 78)⟩,⟨Z1358,(R (R Z5117 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2050,Z6540,Z2050,Z2050⟩,⟨Z2784,(R Z7227 u24 24),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z569 12),Z3855,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1490 93),Z5496,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u42 Z2245 42),Z6753,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u42 Z2962 42),Z7345,(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4174 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1759 u106 106),Z5716,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u80 Z2476 80),Z6884,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3077 u64 64),(R Z7570 u24 24),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,(R (R Z7732 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u84 Z1232 84),(R Z4848 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1940,Z6276,Z1940,Z1940⟩,⟨(R u84 Z2667 84),Z7084,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3694,(R (R Z7845 u64 64) u128 128),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1393,(R (R Z5137 u14 14) u78 78),Z1393,Z1393⟩,⟨(R Z2082 u72 72),Z6592,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2822,Z7249,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3880,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1531 93),Z5556,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2276,Z6772,Z2276,Z2276⟩,⟨Z2999,Z7383,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1039 84),Z4458,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1818,Z5788,Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z6912,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3104 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,Z7754,(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),(R Z4897 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1970,Z6436,Z1970,Z1970⟩,⟨Z2731,Z7130,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z3756,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1419 12),(R (R Z5160 u14 14) u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u42 Z2159 42),Z6656,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7275,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4038 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5611,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2310 45),Z6830,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3030,(R Z7505 u24 24),Z3030,Z3030⟩⟩,⟨⟨(R Z1118 u24 24),Z4568,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1834,Z5993,Z1834,Z1834⟩,⟨(R u49 Z2532 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3205 u128 128),(R Z7654 u24 24),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z7690,(R u65 Z26 65)⟩,⟨Z1144,(R (R (R Z4766 u14 14) u72 72) u78 78),Z1144,Z1144⟩,⟨Z1858,Z6144,Z1858,Z1858⟩,⟨(R u49 Z2590 49),Z6994,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R (R Z7796 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1343,(R (R Z5103 u14 14) u78 78),Z1343,Z1343⟩,⟨(R (R u103 Z2028 103) u111 111),Z6508,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2772,(R Z7203 u24 24),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z522 12),Z3809,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1470 29),Z5425,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z6725,Z2229,Z2229⟩,⟨(R u113 Z2927 113),Z7318,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4154 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5679,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),Z6861,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3054,(R (R Z7545 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3361,Z7712,(R u1 Z43 1)⟩,⟨Z1184,(R Z4827 u72 72),Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z6228,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2649,(R (R Z7030 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3649,Z7821,(R (R Z299 u72 72) u78 78)⟩,⟨Z1368,(R (R Z5123 u14 14) u78 78),Z1368,Z1368⟩,⟨(R Z2055 u39 39),Z6556,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2789,(R Z7231 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R u12 Z579 12),Z3860,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1497 93),Z5521,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2251 12),Z6757,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2976,Z7354,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4179 u14 14) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1763 u106 106),Z5755,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2491 49),Z6899,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3082,Z7579,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,Z7736,(R u1 Z90 1)⟩,⟨(R u84 Z1240 84),(R Z4857 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1947,(R (R Z6292 u64 64) u128 128),Z1947,Z1947⟩,⟨Z2671,Z7089,Z2671,Z2671⟩⟩,⟨⟨Z357,Z3713,(R (R Z7852 u64 64) u128 128),Z357⟩,⟨Z1402,(R (R Z5144 u14 14) u78 78),Z1402,Z1402⟩,⟨(R u45 Z2096 45),Z6608,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u103 Z2830 103),(R (R Z7256 u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3884,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨Z1553,Z5580,Z1553,Z1553⟩,⟨(R (R Z2292 u76 76) u106 106),Z6799,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3004,(R (R Z7396 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨(R u29 Z1044 29),Z4499,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5814,Z1822,Z1822⟩,⟨(R u113 Z2519 113),Z6921,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7635 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,(R (R Z7762 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1309,(R Z4901 u72 72),Z1309,Z1309⟩,⟨Z1974,(R Z6452 u24 24),Z1974,Z1974⟩,⟨Z2746,(R (R Z7151 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z452 65),Z3761,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1426,(R (R Z5164 u14 14) u78 78),Z1426,Z1426⟩,⟨Z2189,Z6680,Z2189,Z2189⟩,⟨Z2872,Z7279,Z2872,Z2872⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4134 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5616,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2316 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3034,Z7512,Z3034,Z3034⟩⟩,⟨⟨Z1124,Z4608,Z1124,Z1124⟩,⟨Z1838,Z6004,Z1838,Z1838⟩,⟨(R u113 Z2552 113),(R Z6971 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3209,(R Z7662 u24 24),Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3233 u64 64),(R Z7668 u24 24),(R u1 Z5 1)⟩,⟨Z1132,(R (R (R Z4753 u14 14) u72 72) u78 78),Z1132,Z1132⟩,⟨Z1846,Z6024,Z1846,Z1846⟩,⟨(R u113 Z2557 113),(R Z6976 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3566,Z7770,(R u12 Z152 12)⟩,⟨Z1327,(R (R Z5090 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u103 Z2007 103),(R Z6472 u24 24),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2753,(R (R Z7169 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u12 Z473 12),Z3767,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1443,(R (R Z5182 u14 14) u78 78),Z1443,Z1443⟩,⟨Z2210,Z6704,Z2210,Z2210⟩,⟨Z2882,(R (R Z7291 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z927,(R (R Z4140 u14 14) u78 78),Z927,Z927⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5654,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2329,Z6843,Z2329,Z2329⟩,⟨Z3042,Z7518,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3328,Z7697,(R u65 Z31 65)⟩,⟨Z1161,(R Z4804 u72 72),Z1161,Z1161⟩,⟨Z1863,Z6184,Z1863,Z1863⟩,⟨(R u113 Z2605 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z251,Z3619,(R (R Z7802 u64 64) u128 128),Z251⟩,⟨Z1350,(R (R Z5110 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2043,Z6520,Z2043,Z2043⟩,⟨Z2777,Z7209,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z555 79),Z3826,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1477 29),Z5445,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2237 u111 111),Z6740,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2942,(R Z7332 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4167 u14 14) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5703,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2457 u16 16),Z6871,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3062,Z7553,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3393,Z7720,(R u65 Z64 65)⟩,⟨Z1197,(R Z4837 u72 72),Z1197,Z1197⟩,⟨Z1925,(R Z6248 u24 24),Z1925,Z1925⟩,⟨(R Z2654 u20 20),(R Z7041 u24 24),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3672,(R (R Z7831 u64 64) u128 128),(R (R Z324 u15 15) u39 39)⟩,⟨Z1381,(R (R Z5128 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u103 Z2061 103),Z6569,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2810 u39 39),Z7239,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3873,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1504 29),Z5529,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6765,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z2990,Z7366,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4185 u14 14) u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1791 u39 39),Z5774,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2508 113),(R Z6905 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3094,Z7589,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,Z7745,(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R Z4865 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,(R (R Z6400 u64 64) u128 128),Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R Z7110 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3722,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1410,(R (R Z5151 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u42 Z2144 42),Z6632,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2841,Z7265,Z2841,Z2841⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z3980 u14 14) u72 72) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5587,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2299 45),(R Z6819 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3012,Z7492,Z3012,Z3012⟩⟩,⟨⟨(R u93 Z1077 93),Z4514,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,Z5964,Z1827,Z1827⟩,⟨(R u49 Z2525 49),Z6948,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3158,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3255,(R (R (R Z7677 u24 24) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1136,(R (R (R Z4757 u14 14) u72 72) u78 78),Z1136,Z1136⟩,⟨Z1851,Z6057,Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z6983,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3574,Z7778,(R u84 Z183 84)⟩,⟨Z1332,(R (R Z5096 u14 14) u78 78),Z1332,Z1332⟩,⟨(R u103 Z2015 103),(R Z6484 u24 24),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2762,Z7178,Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3774,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u84 Z1450 84),(R (R Z5186 u14 14) u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2214,Z6715,Z2214,Z2214⟩,⟨Z2889,Z7309,Z2889,Z2889⟩⟩,⟨⟨Z953,(R (R Z4146 u14 14) u78 78),Z953,Z953⟩,⟨(R u80 Z1640 80),Z5666,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6848,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3046,Z7522,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R (R Z7704 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z1171 u24 24),(R Z4812 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1867,Z6196,Z1867,Z1867⟩,⟨(R u113 Z2615 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3635,(R (R Z7807 u64 64) u128 128),(R Z269 u14 14)⟩,⟨Z1355,(R (R Z5114 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2047,Z6533,Z2047,Z2047⟩,⟨Z2781,Z7219,Z2781,Z2781⟩⟩,⟨⟨(R Z562 u76 76),Z3830,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,(R (R Z6747 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u42 Z2958 42),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4171 u14 14) u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1750,Z5713,Z1750,Z1750⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6880 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3072,(R (R Z7566 u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3399,(R (R Z7729 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u84 Z1228 84),(R Z4844 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1934,Z6264,Z1934,Z1934⟩,⟨(R u84 Z2663 84),(R (R Z7067 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3689,Z7840,(R u103 (R u79 Z341 79) 103)⟩,⟨Z1385,(R (R Z5134 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2068,Z6580,Z2068,Z2068⟩,⟨Z2818,Z7245,Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3877,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),Z5538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u12 Z2262 12),Z6769,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2996 u106 106),Z7372,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u84 Z1036 84),Z4326,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 Z1808 103),Z5783,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2512 113),Z6909,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3101 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,Z7749,(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),(R Z4873 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z6412,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z7122,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3737,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R (R Z5155 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u42 Z2156 42),Z6648,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z2863 u24 24),(R (R Z7271 u64 64) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z901,(R Z4015 u72 72),Z901,Z901⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5598,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 Z2305 45),(R Z6823 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3026,(R Z7501 u24 24),Z3026,Z3026⟩⟩,⟨⟨Z1114,Z4542,Z1114,Z1114⟩,⟨Z1831,(R Z5984 u24 24),Z1831,Z1831⟩,⟨(R u49 Z2529 49),Z6953,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3182 u64 64),(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3261 u111 111) u128 128),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1141,(R (R (R Z4763 u14 14) u72 72) u78 78),Z1141,Z1141⟩,⟨Z1855,(R (R Z6100 u64 64) u128 128),Z1855,Z1855⟩,⟨(R u49 Z2587 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R (R Z7786 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1337,(R (R Z5100 u14 14) u78 78),Z1337,Z1337⟩,⟨(R (R u103 Z2024 103) u111 111),Z6496,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2769,Z7186,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z515 12),Z3799,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R Z1462 u76 76),(R (R Z5190 u14 14) u78 78),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2223,Z6720,Z2223,Z2223⟩,⟨(R u49 Z2895 49),Z7314,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4151 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1654 u128 128),Z5670,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2358 109),Z6856,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3050,Z7532,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7709,(R u1 Z40 1)⟩,⟨Z1177,(R Z4823 u72 72),Z1177,Z1177⟩,⟨(R u45 Z1879 45),Z6216,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2628,(R (R Z7021 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3644,(R (R Z7817 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨Z1359,(R (R Z5118 u14 14) u78 78),Z1359,Z1359⟩,⟨(R Z2051 u39 39),Z6544,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2785,(R Z7228 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z573 12),Z3857,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1492 93),Z5498,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6754,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u42 Z2963 42),Z7346,(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4175 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1760 u106 106),Z5721,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u80 Z2479 80),Z6887,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3078 u64 64),(R Z7571 u24 24),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3434,Z7733,Z87⟩,⟨(R u84 Z1234 84),(R Z4849 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1943,Z6280,Z1943,Z1943⟩,⟨Z2668,Z7085,Z2668,Z2668⟩⟩,⟨⟨(R u103 Z345 103),Z3707,(R (R Z7847 u64 64) u128 128),(R u103 Z345 103)⟩,⟨Z1394,(R (R Z5138 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2083,Z6596,Z2083,Z2083⟩,⟨(R u103 Z2823 103),Z7250,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3881,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1533 93),Z5558,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2285,Z6773,Z2285,Z2285⟩,⟨Z3000,(R (R Z7387 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R u84 Z1040 84),Z4470,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1819,Z5806,Z1819,Z1819⟩,⟨(R u113 Z2516 113),Z6914,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7632 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3534,Z7756,(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),(R Z4898 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1971,Z6440,Z1971,Z1971⟩,⟨Z2734,Z7145,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1420,(R (R Z5161 u14 14) u78 78),Z1420,Z1420⟩,⟨(R u42 Z2160 42),Z6668,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2867,Z7276,Z2867,Z2867⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4130 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1592 93),Z5613,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2312 45),Z6831,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3031,(R Z7506 u24 24),Z3031,Z3031⟩⟩,⟨⟨(R Z1119 u24 24),Z4576,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1835,Z5996,Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z6960,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3206 u128 128),(R (R (R Z7659 u24 24) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,Z7691,(R u65 Z27 65)⟩,⟨Z1145,(R (R (R Z4767 u14 14) u72 72) u78 78),Z1145,Z1145⟩,⟨Z1859,(R (R Z6168 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u49 Z2591 49),Z6995,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z7797,(R u65 Z239 65)⟩,⟨Z1344,(R (R Z5104 u14 14) u78 78),Z1344,Z1344⟩,⟨(R (R u103 Z2029 103) u111 111),Z6512,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2773,Z7204,Z2773,Z2773⟩⟩,⟨⟨(R Z538 u15 15),Z3813,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1471 29),Z5427,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,Z6729,Z2230,Z2230⟩,⟨(R u113 Z2928 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4155 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5694,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2385 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3055,Z7546,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,Z7715,(R u1 Z44 1)⟩,⟨Z1190,(R Z4828 u72 72),Z1190,Z1190⟩,⟨(R u109 Z1906 109),(R (R Z6229 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2650 u20 20),(R (R Z7033 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z300,Z3651,(R (R Z7822 u64 64) u128 128),Z300⟩,⟨Z1369,(R (R Z5124 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2056,Z6560,Z2056,Z2056⟩,⟨Z2792,(R Z7232 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R u12 Z580 12),Z3861,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5522,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u12 Z2252 12),Z6758,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2979,Z7356,Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4180 u14 14) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1765,Z5757,Z1765,Z1765⟩,⟨(R u49 Z2495 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3086,Z7580,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R (R Z7740 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1242,(R Z4858 u72 72),Z1242,Z1242⟩,⟨Z1948,(R Z6353 u24 24),Z1948,Z1948⟩,⟨(R u84 Z2672 84),Z7091,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z360,Z3715,Z360,Z360⟩,⟨Z1406,(R (R Z5145 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z6612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),Z7257,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3885,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5582,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2293 u76 76),(R (R Z6805 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3005,(R (R Z7397 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u29 Z1050 29),Z4502,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1823,Z5816,Z1823,Z1823⟩,⟨(R u113 Z2521 113),Z6925,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7636 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R (R Z7765 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1311,(R Z4902 u72 72),Z1311,Z1311⟩,⟨Z1975,(R Z6456 u24 24),Z1975,Z1975⟩,⟨Z2748,Z7152,Z2748,Z2748⟩⟩,⟨⟨(R Z455 u77 77),Z3762,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1429 12),(R (R Z5178 u14 14) u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2197,(R (R Z6688 u64 64) u128 128),Z2197,Z2197⟩,⟨Z2873,Z7280,Z2873,Z2873⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4135 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1606,Z5619,Z1606,Z1606⟩,⟨(R u109 Z2322 109),Z6839,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3035,Z7513,Z3035,Z3035⟩⟩,⟨⟨Z1125,Z4610,Z1125,Z1125⟩,⟨Z1840,Z6008,Z1840,Z1840⟩,⟨(R u113 Z2553 113),(R Z6972 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3211,(R Z7663 u24 24),Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3234 u64 64),(R Z7671 u24 24),(R u1 Z8 1)⟩,⟨Z1133,(R (R (R Z4754 u14 14) u72 72) u78 78),Z1133,Z1133⟩,⟨Z1847,(R (R Z6025 u64 64) u128 128),Z1847,Z1847⟩,⟨(R u113 Z2558 113),(R Z6980 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3569,Z7771,(R u12 Z159 12)⟩,⟨Z1328,(R (R Z5091 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u103 Z2009 103),(R Z6476 u24 24),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2754,(R (R Z7172 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z3769,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u84 Z1444 84),(R (R Z5183 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2211,(R (R Z6708 u64 64) u128 128),Z2211,Z2211⟩,⟨Z2885,(R (R Z7292 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z929,(R (R Z4142 u14 14) u78 78),Z929,Z929⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5660,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6845,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3043,Z7519,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3331,Z7698,(R u65 Z32 65)⟩,⟨Z1167,(R Z4809 u72 72),Z1167,Z1167⟩,⟨Z1864,(R Z6188 u24 24),Z1864,Z1864⟩,⟨(R u113 Z2612 113),Z7009,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z259,Z3620,Z7803,Z259⟩,⟨Z1352,(R (R Z5111 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2044,Z6524,Z2044,Z2044⟩,⟨Z2778,(R (R Z7214 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u79 Z556 79),Z3827,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1483 29),Z5455,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2238 u111 111),Z6741,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2946,(R Z7334 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4168 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1712,Z5704,Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u64 64),Z6872,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3066,Z7555,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,Z7721,(R u65 Z65 65)⟩,⟨Z1198,(R Z4838 u72 72),Z1198,Z1198⟩,⟨Z1927,Z6252,Z1927,Z1927⟩,⟨Z2659,Z7045,Z2659,Z2659⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3675,(R (R Z7832 u64 64) u128 128),(R (R Z325 u15 15) u39 39)⟩,⟨Z1382,(R (R Z5129 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u103 Z2062 103),Z6572,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2813 u39 39),Z7240,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3874,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5530,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6766,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R Z2993 u106 106),(R (R Z7369 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4186 u14 14) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u103 Z1796 103),Z5776,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2509 113),Z6906,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3098,(R (R Z7596 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,Z7746,(R u1 Z102 1)⟩,⟨(R u29 Z1260 29),(R Z4866 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1962,(R Z6404 u24 24),Z1962,Z1962⟩,⟨Z2705,(R Z7111 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3724,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1411,(R (R Z5152 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u42 Z2147 42),Z6636,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2843,Z7266,Z2843,Z2843⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z3996 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z5589,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2301 45),(R Z6820 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3017,Z7494,Z3017,Z3017⟩⟩,⟨⟨(R u93 Z1082 93),Z4518,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5968,Z1828,Z1828⟩,⟨(R u49 Z2526 49),Z6949,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3179 u64 64),(R Z7643 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3258 u111 111) u128 128),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1137,(R (R (R Z4758 u14 14) u72 72) u78 78),Z1137,Z1137⟩,⟨Z1852,Z6060,Z1852,Z1852⟩,⟨(R u49 Z2577 49),Z6984,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3575,Z7779,(R (R Z189 u72 72) u76 76)⟩,⟨Z1333,(R (R Z5097 u14 14) u78 78),Z1333,Z1333⟩,⟨(R u103 Z2016 103),(R Z6488 u24 24),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2763,Z7180,Z2763,Z2763⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3793,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1452,(R (R Z5187 u14 14) u78 78),Z1452,Z1452⟩,⟨Z2217,Z6717,Z2217,Z2217⟩,⟨(R Z2890 u128 128),Z7310,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z954,(R (R Z4147 u14 14) u78 78),Z954,Z954⟩,⟨(R u80 Z1644 80),Z5667,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6849,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3047,Z7524,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,Z7705,(R u1 Z37 1)⟩,⟨(R Z1172 u24 24),(R Z4815 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1869,Z6200,Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z7016,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z3639,(R (R Z7811 u64 64) u128 128),Z283⟩,⟨Z1356,(R (R Z5115 u14 14) u78 78),Z1356,Z1356⟩,⟨Z2048,Z6536,Z2048,Z2048⟩,⟨Z2782,Z7221,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z567 12),Z3837,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1488 93),Z5480,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u42 Z2243 42),Z6748,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z2959,Z7343,Z2959,Z2959⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4172 u14 14) u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1751,Z5714,Z1751,Z1751⟩,⟨Z2472,(R (R Z6882 u64 64) u128 128),Z2472,Z2472⟩,⟨(R Z3073 u64 64),(R Z7567 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3403,Z7730,(R u65 Z69 65)⟩,⟨Z1229,(R Z4846 u72 72),Z1229,Z1229⟩,⟨Z1936,Z6268,Z1936,Z1936⟩,⟨(R u84 Z2664 84),Z7082,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u103 Z342 103),Z3690,(R (R Z7841 u64 64) u128 128),(R u103 Z342 103)⟩,⟨Z1389,(R (R Z5135 u14 14) u78 78),Z1389,Z1389⟩,⟨Z2070,Z6584,Z2070,Z2070⟩,⟨(R u103 Z2819 103),(R (R Z7247 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3878,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),Z5541,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2273,Z6770,Z2273,Z2273⟩,⟨(R Z2997 u106 106),(R (R Z7376 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u84 Z1037 84),Z4336,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u103 Z1809 103),Z5786,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2513 113),Z6910,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3102,Z7614,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,Z7751,(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R Z4874 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z6416,Z1968,Z1968⟩,⟨(R u113 Z2719 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,Z3739,Z429,Z429⟩,⟨(R u12 Z1416 12),(R (R Z5156 u14 14) u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u42 Z2157 42),(R (R Z6649 u64 64) u128 128),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7272,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4016 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1583 93),Z5605,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3028,(R Z7502 u24 24),Z3028,Z3028⟩⟩,⟨⟨(R Z1116 u24 24),Z4555,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1832,Z5988,Z1832,Z1832⟩,⟨(R u49 Z2530 49),Z6955,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3183,(R Z7652 u24 24),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3263 u111 111),Z7688,(R u65 Z24 65)⟩,⟨Z1142,(R (R (R Z4764 u14 14) u72 72) u78 78),Z1142,Z1142⟩,⟨Z1856,(R Z6124 u24 24),Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6992,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3596,(R (R Z7790 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1341,(R (R Z5101 u14 14) u78 78),Z1341,Z1341⟩,⟨(R (R u103 Z2025 103) u111 111),Z6500,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2770,(R (R Z7187 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z516 12),Z3800,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1468 29),(R (R Z5191 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,Z6723,Z2224,Z2224⟩,⟨Z2916,Z7316,Z2916,Z2916⟩⟩,⟨⟨Z962,(R (R Z4152 u14 14) u78 78),Z962,Z962⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2363 109),Z6857,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3051,Z7533,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,Z7710,(R u1 Z41 1)⟩,⟨Z1179,(R Z4824 u72 72),Z1179,Z1179⟩,⟨(R u45 Z1880 45),Z6220,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2639,Z7022,Z2639,Z2639⟩⟩,⟨⟨(R Z296 u72 72),Z3645,Z7818,(R Z296 u72 72)⟩,⟨Z1360,(R (R Z5121 u14 14) u78 78),Z1360,Z1360⟩,⟨(R Z2052 u39 39),Z6548,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2786,(R Z7229 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z574 12),Z3858,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1493 93),Z5505,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2248,Z6755,Z2248,Z2248⟩,⟨(R u42 Z2965 42),Z7347,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4176 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1761,Z5724,Z1761,Z1761⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6889 u24 24),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3080,(R (R (R Z7577 u24 24) u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z88,Z3437,Z7734,Z88⟩,⟨Z1236,(R Z4850 u72 72),Z1236,Z1236⟩,⟨Z1945,Z6284,Z1945,Z1945⟩,⟨(R u84 Z2669 84),Z7086,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3708,(R (R Z7848 u64 64) u128 128),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1395,(R (R Z5139 u14 14) u78 78),Z1395,Z1395⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6597 u64 64) u128 128),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u103 Z2827 103),Z7251,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z3882,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1535 93),Z5574,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6778 u64 64) u128 128),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3002,(R (R Z7391 u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R u84 Z1041 84),Z4476,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1820,Z5811,Z1820,Z1820⟩,⟨(R u113 Z2517 113),Z6915,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7633 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7757,(R u65 Z126 65)⟩,⟨Z1304,(R Z4899 u72 72),Z1304,Z1304⟩,⟨Z1972,Z6444,Z1972,Z1972⟩,⟨Z2743,Z7146,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z446 65),Z3759,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1423 12),(R (R Z5162 u14 14) u78 78),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u42 Z2161 42),(R (R Z6672 u64 64) u128 128),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2869,(R (R Z7277 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4131 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5614,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2314 109),Z6832,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3032,(R Z7509 u24 24),Z3032,Z3032⟩⟩,⟨⟨(R Z1121 u24 24),Z4578,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1836,Z6000,Z1836,Z1836⟩,⟨(R u113 Z2550 113),Z6966,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3207 u128 128),(R Z7660 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,Z7692,(R u65 Z28 65)⟩,⟨Z1146,(R Z4799 u72 72),Z1146,Z1146⟩,⟨Z1860,Z6172,Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3616,Z7798,(R Z244 u77 77)⟩,⟨Z1345,(R (R Z5105 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2030,Z6513,Z2030,Z2030⟩,⟨Z2774,Z7205,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z550 79),Z3821,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1473 29),Z5428,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2231,(R (R Z6730 u64 64) u128 128),Z2231,Z2231⟩,⟨(R u113 Z2933 113),Z7323,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z979,(R (R Z4156 u14 14) u78 78),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5697,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2394 45),Z6863,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3056,Z7547,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3384,Z7716,(R u1 Z45 1)⟩,⟨Z1193,(R Z4834 u72 72),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6231 u64 64) u128 128),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2651 u20 20),(R (R Z7035 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z303,Z3653,(R (R Z7826 u64 64) u128 128),Z303⟩,⟨Z1370,(R (R Z5125 u14 14) u78 78),Z1370,Z1370⟩,⟨(R u103 Z2057 103),Z6564,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2796,(R Z7233 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R u12 Z581 12),Z3864,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1500,Z5523,Z1500,Z1500⟩,⟨(R u42 Z2253 42),Z6759,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2983,(R (R Z7361 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4182 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1786 u39 39),Z5758,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2505 49),Z6901,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3087,Z7582,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z7741,(R u1 Z92 1)⟩,⟨(R u84 Z1245 84),(R Z4859 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1949,Z6360,Z1949,Z1949⟩,⟨(R u84 Z2673 84),Z7092,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z366,Z3716,Z366,Z366⟩,⟨Z1407,(R (R Z5146 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u109 Z2122 109),Z6616,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),Z7258,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3886,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5584,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6809,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3006,(R Z7489 u24 24),Z3006,Z3006⟩⟩,⟨⟨(R u29 Z1051 29),Z4503,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1824,Z5859,Z1824,Z1824⟩,⟨Z2522,(R (R Z6931 u64 64) u128 128),Z2522,Z2522⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7637 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,(R (R Z7767 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1321,(R Z4903 u72 72),Z1321,Z1321⟩,⟨Z1976,(R Z6460 u24 24),Z1976,Z1976⟩,⟨Z2749,(R (R Z7157 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z459,Z3763,Z459,Z459⟩,⟨(R u12 Z1432 12),(R (R Z5179 u14 14) u78 78),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2198,Z6692,Z2198,Z2198⟩,⟨Z2876,(R (R Z7282 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4136 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5640,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2323 109),Z6840,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,Z7515,Z3037,Z3037⟩⟩,⟨⟨Z1127,Z4684,Z1127,Z1127⟩,⟨Z1843,Z6012,Z1843,Z1843⟩,⟨(R u113 Z2554 113),(R Z6973 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3228,(R Z7664 u24 24),Z3228,Z3228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3235 u64 64),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z1134,(R (R (R Z4755 u14 14) u72 72) u78 78),Z1134,Z1134⟩,⟨Z1848,(R (R Z6028 u64 64) u128 128),Z1848,Z1848⟩,⟨Z2574,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R Z164 u20 20),Z3570,(R (R Z7775 u64 64) u128 128),(R Z164 u20 20)⟩,⟨Z1329,(R (R Z5092 u14 14) u78 78),Z1329,Z1329⟩,⟨(R u103 Z2010 103),(R Z6480 u24 24),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2755,(R Z7176 u24 24),Z2755,Z2755⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3771,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1446,(R (R Z5184 u14 14) u78 78),Z1446,Z1446⟩,⟨Z2212,(R (R Z6712 u64 64) u128 128),Z2212,Z2212⟩,⟨(R Z2887 u128 128),Z7307,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z934,(R (R Z4143 u14 14) u78 78),Z934,Z934⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5662,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),Z6846,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3044,Z7520,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,Z7699,(R u65 Z34 65)⟩,⟨(R Z1169 u24 24),(R Z4810 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1865,Z6189,Z1865,Z1865⟩,⟨(R u113 Z2613 113),Z7010,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z260,Z3632,Z7805,Z260⟩,⟨Z1353,(R (R Z5112 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2045,Z6528,Z2045,Z2045⟩,⟨Z2779,(R Z7215 u24 24),Z2779,Z2779⟩⟩,⟨⟨(R u79 Z557 79),Z3828,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1484 93),Z5462,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2240 u111 111),Z6742,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2950,(R Z7336 u24 24),Z2950,Z2950⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4169 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u42 Z1723 42),Z5706,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6873 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3067,Z7559,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R (R Z7722 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1199,(R Z4839 u72 72),Z1199,Z1199⟩,⟨Z1930,Z6256,Z1930,Z1930⟩,⟨Z2660,Z7047,Z2660,Z2660⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3677,(R (R Z7836 u64 64) u128 128),(R (R Z326 u15 15) u39 39)⟩,⟨Z1383,(R (R Z5132 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u103 Z2064 103),Z6573,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2815,Z7241,Z2815,Z2815⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3875,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5531,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u12 Z2260 12),(R Z6767 u24 24),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2994,Z7370,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4187 u14 14) u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u103 Z1797 103),Z5777,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2510 113),Z6907,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3099 u128 128),Z7598,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3505,(R (R Z7747 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u29 Z1266 29),(R Z4867 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1963,Z6405,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3733,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1412,(R (R Z5153 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u42 Z2150 42),Z6640,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2846,Z7267,Z2846,Z2846⟩⟩,⟨⟨Z883,(R Z4003 u72 72),Z883,Z883⟩,⟨(R u93 Z1580 93),Z5594,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2302 45),(R Z6821 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,Z7495,Z3018,Z3018⟩⟩,⟨⟨Z1091,Z4530,Z1091,Z1091⟩,⟨Z1829,Z5980,Z1829,Z1829⟩,⟨(R u49 Z2527 49),Z6950,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3180 u64 64),(R Z7644 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3259 u128 128),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1139,(R (R (R Z4759 u14 14) u72 72) u78 78),Z1139,Z1139⟩,⟨Z1853,Z6084,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6986,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3579,(R (R Z7781 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1335,(R (R Z5098 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u103 Z2019 103),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2764,Z7181,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3794,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u84 Z1454 84),(R (R Z5188 u14 14) u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2218,Z6718,Z2218,Z2218⟩,⟨(R Z2891 u128 128),Z7311,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4148 u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1646 80),Z5668,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2337 45),Z6850,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3048,Z7525,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,Z7706,(R u1 Z38 1)⟩,⟨(R Z1173 u24 24),(R Z4817 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1870,Z6205,Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z7017,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z292,Z3641,(R (R Z7814 u64 64) u128 128),Z292⟩,⟨Z1357,(R (R Z5116 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2049,Z6537,Z2049,Z2049⟩,⟨Z2783,(R (R Z7226 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z568 12),Z3854,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1489 93),Z5495,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u42 Z2244 42),(R Z6752 u24 24),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z2961,Z7344,Z2961,Z2961⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4173 u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1754,Z5715,Z1754,Z1754⟩,⟨(R u80 Z2474 80),(R (R Z6883 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3075 u64 64),(R Z7568 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R (R Z7731 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1231,(R Z4847 u72 72),Z1231,Z1231⟩,⟨Z1937,Z6272,Z1937,Z1937⟩,⟨Z2665,(R Z7083 u24 24),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z343 79),Z3691,(R (R Z7842 u64 64) u128 128),(R u79 Z343 79)⟩,⟨Z1390,(R (R Z5136 u14 14) u78 78),Z1390,Z1390⟩,⟨Z2073,Z6588,Z2073,Z2073⟩,⟨(R u103 Z2821 103),Z7248,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3879,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1530 93),Z5549,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2274,Z6771,Z2274,Z2274⟩,⟨(R Z2998 u106 106),(R (R Z7382 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u84 Z1038 84),Z4356,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1815,Z5787,Z1815,Z1815⟩,⟨(R u113 Z2514 113),Z6911,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3103 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,(R (R Z7753 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),(R Z4875 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z6424,Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z7129,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3741,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1417,(R (R Z5159 u14 14) u78 78),Z1417,Z1417⟩,⟨(R u42 Z2158 42),(R (R Z6652 u64 64) u128 128),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7273,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4036 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1590 93),Z5606,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2308 45),Z6829,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3029,(R Z7503 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R Z1117 u24 24),Z4556,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1833,Z5992,Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z6957,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3202,(R Z7653 u24 24),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7689,(R u65 Z25 65)⟩,⟨Z1143,(R (R (R Z4765 u14 14) u72 72) u78 78),Z1143,Z1143⟩,⟨Z1857,Z6140,Z1857,Z1857⟩,⟨(R u49 Z2589 49),Z6993,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R (R Z7795 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1342,(R (R Z5102 u14 14) u78 78),Z1342,Z1342⟩,⟨(R (R u103 Z2027 103) u111 111),Z6504,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2771,Z7202,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z521 12),Z3801,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1469 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,Z6724,Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z7317,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4153 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5676,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6860,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3052,(R (R Z7538 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R (R Z7711 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1181,(R Z4825 u72 72),Z1181,Z1181⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6224,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2645,(R (R Z7026 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3647,Z7820,(R (R Z297 u72 72) u78 78)⟩,⟨Z1364,(R (R Z5122 u14 14) u78 78),Z1364,Z1364⟩,⟨(R Z2053 u39 39),Z6552,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2787,(R Z7230 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z575 12),Z3859,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1495 93),Z5508,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2249 12),Z6756,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2973,(R (R Z7352 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4178 u14 14) u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1762 u106 106),Z5750,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2490 49),Z6890,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3081,Z7578,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z7735,(R u1 Z89 1)⟩,⟨(R u84 Z1238 84),(R Z4856 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1946,Z6288,Z1946,Z1946⟩,⟨(R u84 Z2670 84),Z7088,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z354,Z3710,(R (R Z7851 u64 64) u128 128),Z354⟩,⟨Z1396,(R (R Z5142 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z6600 u64 64) u128 128),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨(R u103 Z2829 103),Z7255,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z3883,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R Z1552 u78 78),Z5576,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6795,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3003,(R (R Z7394 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨Z1042,Z4492,Z1042,Z1042⟩,⟨Z1821,Z5813,Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7634 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,(R (R Z7758 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1307,(R Z4900 u72 72),Z1307,Z1307⟩,⟨Z1973,(R (R Z6448 u64 64) u128 128),Z1973,Z1973⟩,⟨Z2744,Z7150,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z447 65),Z3760,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1425 12),(R (R Z5163 u14 14) u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u42 Z2162 42),Z6676,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2870,Z7278,Z2870,Z2870⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4132 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1594 93),Z5615,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3033,(R (R (R Z7511 u24 24) u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z1122,Z4588,Z1122,Z1122⟩,⟨Z1837,Z6001,Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3208 u128 128),(R Z7661 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,Z7693,(R u65 Z29 65)⟩,⟨Z1147,(R Z4801 u72 72),Z1147,Z1147⟩,⟨Z1861,Z6177,Z1861,Z1861⟩,⟨(R u113 Z2603 113),Z7001,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3617,Z7799,Z247⟩,⟨Z1348,(R (R Z5106 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2041,Z6516,Z2041,Z2041⟩,⟨Z2775,Z7206,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z551 79),Z3823,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1474 29),Z5430,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,(R Z6736 u24 24),Z2235,Z2235⟩,⟨(R u113 Z2934 113),Z7328,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z980,(R (R Z4165 u14 14) u78 78),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5701,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,(R (R Z6868 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3060,Z7548,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R (R Z7717 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1195,(R Z4835 u72 72),Z1195,Z1195⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6232 u64 64) u128 128),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2652 u20 20),(R (R Z7036 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z306,Z3654,(R (R Z7829 u64 64) u128 128),Z306⟩,⟨Z1375,(R (R Z5126 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u103 Z2058 103),(R (R Z6565 u64 64) u128 128),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2802,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z585 12),Z3866,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1501 29),Z5526,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u42 Z2254 42),Z6762,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z2985,Z7362,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z1030 84),(R (R Z4183 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1788 u39 39),Z5759,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2506 113),Z6903,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3088,Z7584,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,Z7742,(R u1 Z99 1)⟩,⟨(R Z1251 u72 72),(R Z4862 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1950,Z6368,Z1950,Z1950⟩,⟨(R u84 Z2674 84),Z7093,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3719,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1408,(R (R Z5147 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u109 Z2128 109),Z6620,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,Z7259,Z2835,Z2835⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z3978 u14 14) u72 72) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5585,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2297 45),(R (R Z6817 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3009,Z7490,Z3009,Z3009⟩⟩,⟨⟨(R u93 Z1070 93),Z4504,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z5869,Z1825,Z1825⟩,⟨(R u49 Z2523 49),Z6946,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7638 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3563,(R (R Z7768 u64 64) u128 128),Z141⟩,⟨Z1322,(R (R Z5088 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u103 Z2004 103),(R Z6464 u24 24),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2750,(R (R Z7162 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z462 12),Z3764,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1440,(R (R Z5180 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2199,Z6696,Z2199,Z2199⟩,⟨Z2878,(R (R Z7286 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4138 u14 14) u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5648,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2325 109),Z6841,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3038,Z7516,Z3038,Z3038⟩⟩,⟨⟨Z1128,Z4698,Z1128,Z1128⟩,⟨Z1844,Z6016,Z1844,Z1844⟩,⟨(R u113 Z2555 113),(R Z6974 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3229,(R (R (R Z7666 u24 24) u64 64) u128 128),Z3229,Z3229⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36022 ok36022)
