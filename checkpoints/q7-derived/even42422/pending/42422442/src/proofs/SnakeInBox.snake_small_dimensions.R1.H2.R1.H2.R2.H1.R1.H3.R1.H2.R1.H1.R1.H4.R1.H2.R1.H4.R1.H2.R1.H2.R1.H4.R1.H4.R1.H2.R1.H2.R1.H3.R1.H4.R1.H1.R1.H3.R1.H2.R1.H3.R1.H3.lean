import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s37344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 9003074032256896827400) (lf 57349)) (node (lf 8486322024707362447522) (lf 963882481382768716) (lf 9076870059731589120088) (lf 8486322024707362447522)) (node (lf 614467) (lf 7379508371979579588652) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 8855446078252865290324) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3375457) (lf 7969885230639977381902) (lf 13490004101)) (node (lf 61026049777679) (lf 7527046286976412385308) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 95662746632238) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 1062934733740933134) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 1144003926019784732) (lf 7305739397988488773654) (lf 46731190509587)) (node (lf 134702591025301) (lf 9298167905236374257692) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 8855446060660679245876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 129752774836272) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269899) (lf 963865988708352046) (lf 7969885243834116915238) (lf 1269899)) (node (lf 12416630952) (lf 1144001175227056158) (lf 12416630952) (lf 12416630952)) (node (lf 1826971) (lf 1080981565829988416) (lf 1826971) (lf 1826971)) (node (lf 8389533761) (lf 639585917098639368) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 729663413244969092) (lf 3440955) (lf 738667310071709708) (lf 729663413244969092)) (node (lf 92919941079177) (lf 1008922875703066708) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821735768226848834) (lf 94563235004460) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577847527) (lf 118757658681432) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3482023) (lf 7305649324896429572116) (lf 42333143932933)) (node (lf 26941189365801) (lf 7379508363183486566428) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192783) (lf 963865983540903982) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 1062934734143586324) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954862087519248530) (lf 954852741804097566) (lf 9076770944255903072278) (lf 954862087519248530)) (node (lf 93696104730989123407855638) (lf 7822194193255813709854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 8855337975369133785142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974965) (lf 1130534360702631992) (lf 974965) (lf 974965))) (node (node (lf 10671546511) (lf 1008905279020490804) (lf 108857020432432) (lf 10671546511)) (node (lf 1564851) (lf 7379472340983537303592) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 1144024264971239496) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 6789077433839769534472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3457353) (lf 1062926485121794060) (lf 1220741)) (node (lf 1417261) (lf 1080987066810892384) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 8265060173910305767468) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 972862740790706184) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 3383707) (lf 8781478922788425629716) (lf 112711552966797)) (node (lf 3557187603) (lf 954848888547180572) (lf 3557187603) (lf 3557187603)) (node (lf 16309199059) (lf 819754092523339828) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510795824) (lf 1130512369127571492) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100615985488007) (lf 918826693899681832) (lf 1107975676205858852) (lf 100615985488007)) (node (lf 135801968320663) (lf 8264952079822667284510) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973385289) (lf 8855446061760190873654) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 1107994370387132486) (lf 2089211) (lf 2089211))) (node (node (lf 1466531) (lf 1144014371850010678) (lf 9076689898154307928120) (lf 1466531)) (node (lf 4094074909) (lf 7379517376979811090472) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1144026463994495052) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 747672310303211528) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 9002749776382260445198) (lf 13355786375)) (node (lf 130303739125901) (lf 7822131141761518780444) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 8855446056262632734764) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630434348) (lf 828747552983023628) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 96217938911367) (lf 819740898585133084) (lf 738672805482364950) (lf 96217938911367)) (node (lf 64325255864357) (lf 9371864809538799108124) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 9298059832039456702516) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389566517) (lf 1062940781927301158) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825377289) (lf 954857684640227372) (lf 1107975676206120996) (lf 3825377289)) (node (lf 3825655849) (lf 1080950779504230430) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 1008918473160097856) (lf 761939) (lf 761939)) (node (lf 1148555360443678942) (lf 1130538760896692312) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 131948912074816) (lf 1107994367903793222) (lf 1368103)) (node (lf 8523358271) (lf 9298113868637915480104) (lf 8523358271) (lf 8523358271)) (node (lf 15101321433) (lf 1080980466318344270) (lf 15101321433) (lf 15101321433)) (node (lf 3195173) (lf 8781478916191355863048) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3309873) (lf 666609713886167052) (lf 90119)) (node (lf 1384489) (lf 1135019267223158860) (lf 1384489) (lf 1384489)) (node (lf 14295834757) (lf 7896017206044386557996) (lf 14295834757) (lf 14295834757)) (node (lf 7852564517) (lf 9372026969911710318676) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3514795) (lf 8707836058382994440206) (lf 1006739467)) (node (lf 91277957943849737030778894) (lf 8264916049926136627228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806735) (lf 1080959575597252654) (lf 61028331806735) (lf 61028331806735)) (node (lf 61030076637231) (lf 747682760227078164) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5704687637) (lf 774706001822973982) (lf 9002839852772854530070) (lf 5704687637)) (node (lf 9002857885867424759956) (lf 9372080982320913285148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415315) (lf 9372080995515052818484) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310421719) (lf 134150821412912) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020038606868) (lf 1135002774548742190) (lf 1071947978161913894) (lf 10478164998020038606868)) (node (lf 499755) (lf 9371900839435329765406) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 1135030259721961536) (lf 2056395) (lf 2056395)) (node (lf 794689) (lf 5534689829625983565832) (lf 794689) (lf 794689)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 891789696731316236) (lf 2483101701)) (node (lf 12416524453) (lf 1135023665269669972) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768159698950) (lf 1080958476085624876) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 698139315229851656) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121271134789636) (lf 3375481) (lf 9002749779680795328532) (lf 9887797121271134789636)) (node (lf 62125695688745) (lf 8855247889082935050268) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901350691461298487368) (lf 1144009971320078382) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1144046262788341934) (lf 85222217875478) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1237015) (lf 1008895937332641822) (lf 6789149506826970382372) (lf 1237015)) (node (lf 101717107957911) (lf 9371720695450234617886) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 8265060179407863906358) (lf 1777753) (lf 1777753)) (node (lf 974905) (lf 1107986671658254392) (lf 974905) (lf 974905))) (node (node (lf 8191210140077751713934) (lf 1144013269854871604) (lf 1107994367903711280) (lf 8191210140077751713934)) (node (lf 1466539) (lf 8264916056523206393896) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 9371900862525073948744) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 8707538817509052563464) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 6789068429939049660430) (lf 1543577607)) (node (lf 26941055082509) (lf 1144037461594194016) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646791) (lf 954857684640317484) (lf 1646791) (lf 1646791)) (node (lf 15906726059) (lf 1130534357481406472) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 3506559) (lf 8707754996888236507156) (lf 43432789794827)) (node (lf 12148170899) (lf 1134992876326354972) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 900818886352961588) (lf 16309182611) (lf 16309182611)) (node (lf 111830139851395719213236274) (lf 1062939682415673380) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 819742003734659206) (lf 1134999476013858856) (lf 8707691955289546227748) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 7379517371482252951582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 9372080996614564446262) (lf 6510288969) (lf 6510288969)) (node (lf 8389566573) (lf 129752774836304) (lf 8389566573) (lf 8389566573))) (node (node (lf 88255274378863047984037892) (lf 112161125400640) (lf 1098979471933440056) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 1008898681950699560) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 9298113888429124780108) (lf 8523604047) (lf 8523604047)) (node (lf 3391773) (lf 9002758780282980319240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 747675608838094862) (lf 11208417415)) (node (lf 1062952877763674276) (lf 9297870667660967264284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285802504266) (lf 810743594733699118) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507057873069) (lf 1062934733606715404) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171593) (lf 918820090991370268) (lf 7969732112650693017622) (lf 1171593)) (node (lf 93091568025198314593337380) (lf 1134992876326469660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368533) (lf 9371864822732938641460) (lf 14564368533) (lf 14564368533)) (node (lf 139104664576213) (lf 1107976778201088038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1261038683465875464) (lf 1008900880973979692) (lf 828753594659766310) (lf 1261038683465875464)) (node (lf 4362543157) (lf 8855337962174994251806) (lf 4362543157) (lf 4362543157)) (node (lf 1007711) (lf 116553870327872) (lf 1007711) (lf 1007711)) (node (lf 9408965512754617893054) (lf 1130538762238869612) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88858040197222780681601030) (lf 139646432993344) (lf 9076770970644182138950) (lf 88858040197222780681601030)) (node (lf 4228243487) (lf 8855446054063609479208) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 1080981565829988430) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 7969885227341442498568) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 6051207673089068548108) (lf 1204357)) (node (lf 31339370061863) (lf 116553870327875) (lf 31339370061863) (lf 31339370061863)) (node (lf 13691846788) (lf 7379517379178834346028) (lf 13691846788) (lf 13691846788)) (node (lf 7449927719) (lf 9371954913417183887446) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3342691) (lf 6051207677487115059220) (lf 13624254603)) (node (lf 131403384938639) (lf 783712101364776988) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 7822320302841473335342) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 137998641790996) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670547) (lf 810734798842003486) (lf 8707754997987748134934) (lf 117108525670547)) (node (lf 1499191) (lf 7379454321087469649950) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 954863182198341686) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 1130512370469748792) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8117414155484147122316) (lf 98960543318068) (lf 9076861025044543668262) (lf 8117414155484147122316)) (node (lf 417835) (lf 9371909846634584522782) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1144052852273938496) (lf 6510321749) (lf 6510321749)) (node (lf 3219847) (lf 7305577260705321746440) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 7305739392490930634764) (lf 9463472261)) (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 117661167575174) (lf 900814488709169196) (lf 117661167575174) (lf 117661167575174)) (node (lf 15503794345) (lf 1130494775062216712) (lf 15503794345) (lf 15503794345))) (node (node (lf 10537246853) (lf 3219847) (lf 81369229557780) (lf 10537246853)) (node (lf 62126769446957) (lf 819740899323330588) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078771784) (lf 8855401021365870575662) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856946225) (lf 85222218137622) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838659591) (lf 1134996726899245086) (lf 8707610890496253411364) (lf 5838659591)) (node (lf 135802505339063) (lf 783713201815928862) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348809) (lf 963870381587415094) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852466233) (lf 972886381565771846) (lf 7852466233) (lf 7852466233))) (node (node (lf 1843357) (lf 954863187500105782) (lf 1062968266563715120) (lf 1843357)) (node (lf 2056363) (lf 7895990182247599030312) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 9371909869724328706120) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 7305649318299359805448) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 6125057700878335901710) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 1144052854756982908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1777865) (lf 1135001672419491884) (lf 1777865) (lf 1777865)) (node (lf 1941613) (lf 698136016963354636) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105863866925062) (lf 756694358065217564) (lf 1098959680724140052) (lf 9961593105863866925062)) (node (lf 16308920467) (lf 8265042150715703230492) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262711230546) (lf 963869282075672628) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577880275) (lf 137999849750566) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386419851398) (lf 810742495423397932) (lf 7969885242734605287460) (lf 963870386419851398)) (node (lf 35737953558581) (lf 8855256897381701435422) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 963880277192015936) (lf 119311441764553) (lf 119311441764553)) (node (lf 1139548161054703804) (lf 134150821412944) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 95119098552453) (lf 116559171977280) (lf 9002983986652628320312) (lf 95119098552453)) (node (lf 12684992669) (lf 900812289685913640) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 9298122895628379537484) (lf 17114603743) (lf 17114603743)) (node (lf 3522845) (lf 972852292208689160) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3539287) (lf 972855590743572494) (lf 1122313)) (node (lf 1062952877763625100) (lf 8855193845887406506012) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124504285601153036) (lf 7379517380278345973806) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104396091565) (lf 1107970729880502284) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 963859940924637212) (lf 747680006884605974) (lf 1543675923)) (node (lf 101716973740181) (lf 8855392004271011168284) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1135006070466002996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 138554908754132) (lf 101163324604464) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1261056277933621256) (lf 819750800632234030) (lf 1098969576328527910) (lf 1261056277933621256)) (node (lf 4362543145) (lf 7896125284738862252062) (lf 4362543145) (lf 4362543145)) (node (lf 1827037) (lf 138546787237952) (lf 1827037) (lf 1827037)) (node (lf 8523849793) (lf 1130538762775740532) (lf 8523849793) (lf 8523849793))) (node (node (lf 100617059377319) (lf 963880277192015939) (lf 9076897071433748742214) (lf 100617059377319)) (node (lf 12819292319) (lf 9372026945722454507560) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 1135030259721961550) (lf 843843) (lf 843843)) (node (lf 3506473) (lf 972852292208951304) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 6125057699778824273932) (lf 1335431)) (node (lf 26940786647049) (lf 138546787237955) (lf 26940786647049) (lf 26940786647049)) (node (lf 47834058006599) (lf 8264961094718503436332) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958119) (lf 9298240000213807661152) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 3342701) (lf 7969669061156398088212) (lf 1155085)) (node (lf 1071952929991475342) (lf 8855220867485170778140) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 9371846805035894243374) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058031) (lf 891797948303196180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136348821) (lf 900806791725080606) (lf 1071939182068891670) (lf 117110136348821)) (node (lf 30239992635415) (lf 6641602572536254922782) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1135007169977516086) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050111280365750) (lf 138001057972280) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10551960965571011592206) (lf 954862087988478004) (lf 1062950674377408560) (lf 10551960965571011592206)) (node (lf 1548467) (lf 9298239963929923944478) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 963880277192065096) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 8781316786604770230280) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 8707754992490189996044) (lf 10000375941)) (node (lf 15772000427) (lf 1135024762163740739) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 9298059827641410191404) (lf 1646665) (lf 1646665)) (node (lf 131956832010408) (lf 1130504670667014152) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 13758603405) (lf 3441021) (lf 7305739396888977145876) (lf 13758603405)) (node (lf 11216124835161333678120) (lf 9297978754052024352796) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7718215763) (lf 9298167915131978907694) (lf 7718215763) (lf 7718215763)) (node (lf 7584194641) (lf 747687708499165220) (lf 7584194641) (lf 7584194641))) (node (node (lf 47832447049751) (lf 774711505823563816) (lf 90165322580004) (lf 47832447049751)) (node (lf 135801968418983) (lf 9371729702649489375262) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 8855392018564662329398) (lf 5973401673) (lf 5973401673)) (node (lf 1040507) (lf 1071965573368102982) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 1008906383028650038) (lf 891813886658396216) (lf 319523)) (node (lf 4362575917) (lf 7822230227550390878248) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 9372026963314640552008) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 9002749773083725561864) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 738668409583337486) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 711654507326717980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 8265105209906579554348) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 747682759690207244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 783712101566103580) (lf 9003074038853966594068) (lf 10671480967)) (node (lf 31339638579221) (lf 7896125283639350624284) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262711230484) (lf 1144013269854847028) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7852679253) (lf 1130512369261789222) (lf 7852679253) (lf 7852679253))) (node (node (lf 5972877333) (lf 900814494413422636) (lf 972867685371740196) (lf 5972877333)) (node (lf 35737953558569) (lf 86866653610014) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311374647496) (lf 1144024264971190336) (lf 119311374647496) (lf 119311374647496)) (node (lf 2089087) (lf 1062968269717995608) (lf 2089087) (lf 2089087))) (node (node (lf 810742502202319010) (lf 123151745286179) (lf 972886377069412422) (lf 810742502202319010)) (node (lf 1564735) (lf 9371846801737359360040) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 9371954907919625748556) (lf 17114587295) (lf 17114587295)) (node (lf 3473695) (lf 7305739390291907379208) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152082650513412) (lf 3473755) (lf 7969822180245194080270) (lf 9740205152082650513412)) (node (lf 26941189316623) (lf 6641602571436743295004) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 8855256906177794457646) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399415980) (lf 85221681004558) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 972859988790083606) (lf 14161207443)) (node (lf 103916265447573) (lf 8855401011470265925660) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 8855392017465150701620) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 10402529328) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 900815587818102830) (lf 7969822193439333613606) (lf 221195)) (node (lf 101717107974313) (lf 963857187447881758) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810587) (lf 1080980466318344256) (lf 1810587) (lf 1810587)) (node (lf 8523751489) (lf 630578719991365640) (lf 8523751489) (lf 8523751489))) (node (node (lf 127004935774343) (lf 1144024267454660680) (lf 1108004263508508752) (lf 127004935774343)) (node (lf 17114325151) (lf 783720898397323308) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1144052852273938510) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 8781623031379431981064) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 9076861008551869251592) (lf 90117)) (node (lf 8486285992611741450374) (lf 963882476215304259) (lf 9076870070726705397868) (lf 8486285992611741450374)) (node (lf 680003) (lf 7527082324569524437036) (lf 680003) (lf 680003)) (node (lf 133056612319394) (lf 9298167936022699835476) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 13490266249) (lf 3408225) (lf 9076689875064563744782) (lf 13490266249)) (node (lf 91276186993368266130636814) (lf 774704903049543708) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523139655) (lf 954858784151830574) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574799) (lf 1071941932995690510) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1946329093) (lf 1144000075715338268) (lf 828744800177422358) (lf 1946329093)) (node (lf 134702322458773) (lf 9371954881531346681884) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 9298167918430513791028) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 65428660084791) (lf 138004547862576) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286173) (lf 963865983540813870) (lf 9076689888258703278118) (lf 1286173)) (node (lf 12416614568) (lf 8265096195010743402526) (lf 12416614568) (lf 12416614568)) (node (lf 1728715) (lf 1135024762163740736) (lf 1728715) (lf 1728715)) (node (lf 8389402689) (lf 6789041405042750504968) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1089541) (lf 3473723) (lf 7969732107153134878732) (lf 1089541)) (node (lf 11342766245) (lf 1008922871206674499) (lf 11342766245) (lf 11342766245)) (node (lf 98530627489893313900199942) (lf 954857684640202796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 129752774959212) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3506547) (lf 738671708118220820) (lf 42334217805837)) (node (lf 35737416622125) (lf 810733700068573212) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 1008901980485697582) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017710) (lf 1071941933398343700) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087049461892) (lf 954849988058832926) (lf 9076861016248450646038) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 7895981169550786134046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 9298059833138968330294) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913369) (lf 1098979474550980664) (lf 7986913369) (lf 7986913369))) (node (node (lf 12819095703) (lf 1080962877555081268) (lf 972886377069330480) (lf 12819095703)) (node (lf 1564843) (lf 7527046293573482151976) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 8265096218100487585864) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 7305586267904576503816) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3375437) (lf 8707836057283482812428) (lf 1351813)) (node (lf 26941055131685) (lf 1080987063388209219) (lf 26941055131685) (lf 26941055131685)) (node (lf 1477229061658452038) (lf 8855355984270085161004) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 109412288176133265261412394) (lf 1062934733338279944) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 9002839851673342902292) (lf 7527046286980775231620)) (node (lf 3691405331) (lf 963856087936139292) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 7527091336166825705524) (lf 14295916691) (lf 14295916691)) (node (lf 16175194349) (lf 90170356006948) (lf 16175194349) (lf 16175194349))) (node (node (lf 118208171532423) (lf 963862690173468712) (lf 7305739405685070168100) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 8855247890182446678046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 9298167919530025418806) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 1130538759688732742) (lf 2056435) (lf 2056435))) (node (node (lf 1351717) (lf 109955995140131) (lf 972878680488017976) (lf 1351717)) (node (lf 8389107765) (lf 8264961092519480180776) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 7896161338824648720460) (lf 6376054863) (lf 6376054863)) (node (lf 3473689) (lf 7969741112153366380552) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 9076536752677232869390) (lf 10134610055)) (node (lf 130304812884133) (lf 7895918118056491204636) (lf 130304812884133) (lf 130304812884133)) (node (lf 128656552321162) (lf 9298167914032467279916) (lf 128656552321162) (lf 128656552321162)) (node (lf 110016824881924623227781164) (lf 891797947766325260) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 783713206178758790) (lf 89620667170844) (lf 6789140491931134230550) (lf 783713206178758790)) (node (lf 64325255864341) (lf 954848888547295260) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832836821) (lf 9371846808334429126708) (lf 14832836821) (lf 14832836821)) (node (lf 7852564533) (lf 1130533259983028262) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972860937) (lf 963864889196724268) (lf 8707836070477622345764) (lf 5972860937)) (node (lf 466999) (lf 1134993975837982750) (lf 466999) (lf 466999)) (node (lf 761931) (lf 1080976068271767616) (lf 761931) (lf 761931)) (node (lf 1148555360443678910) (lf 1130534364192292972) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 30239724216359) (lf 138549404860480) (lf 8707836089169320017990) (lf 30239724216359)) (node (lf 4228309039) (lf 8265105207707556298792) (lf 4228309039) (lf 4228309039)) (node (lf 15101305049) (lf 1135023662652096590) (lf 15101305049) (lf 15101305049)) (node (lf 3227941) (lf 9002839845076273135624) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326257) (lf 666609716033650700) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 1135019264605519939) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295867525) (lf 8264952087519248678956) (lf 14295867525) (lf 14295867525)) (node (lf 1892455) (lf 9372081013107238862932) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 3162467) (lf 8781623034677966864398) (lf 80396297311661228071944203)) (node (lf 131403384971431) (lf 8855211860285916020764) (lf 131403384971431) (lf 131403384971431)) (node (lf 43435743043599) (lf 1135002771931004974) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438291503) (lf 1130494775867523092) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190509573) (lf 783715955963707422) (lf 9076626829067826954262) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 6346436652957855711262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 900819985864589366) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 135250333057072) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020038606860) (lf 1144009973803499566) (lf 1107976775717748774) (lf 10478164998020038606860)) (node (lf 516147) (lf 8265105202209998159902) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1144037459110920256) (lf 1663131) (lf 1663131)) (node (lf 3162371) (lf 6051198663690790535176) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 76971183046668) (lf 1409392645)) (node (lf 11342749833) (lf 1135023662652096579) (lf 11342749833) (lf 11342749833)) (node (lf 127008023060679) (lf 1135001672419377196) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 698140414741495816) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246859) (lf 3424633) (lf 747678907372978196) (lf 10537246859)) (node (lf 62126769446959) (lf 9297969746852769595420) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396644407632502292552) (lf 8265096203806836424750) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1144045712696983726) (lf 828747553654112278) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838659603) (lf 1008893184392585246) (lf 7305658340891777351716) (lf 5838659603)) (node (lf 135802102669491) (lf 783713200876404766) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603593) (lf 8855355989767643299894) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986683961) (lf 1130538758749208632) (lf 7986683961) (lf 7986683961))) (node (node (lf 1302685) (lf 100066497396790) (lf 118753162035248) (lf 1302685)) (node (lf 1466523) (lf 6715398561528040243240) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 8265105225299742343240) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 6125057697579801018376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 9002677718788222386190) (lf 2617319431)) (node (lf 59926672416805) (lf 1144037459110920259) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512009) (lf 963864884029276204) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1098963530357309448) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863667727) (lf 98966985793588) (lf 9076689878363098628116) (lf 43433863667727)) (node (lf 16308936883) (lf 1144000075715313692) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771796639890) (lf 918833285130879028) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577896691) (lf 1071946881670430756) (lf 16577896691) (lf 16577896691))) (node (node (lf 963857191810515078) (lf 1144006675268616232) (lf 8781478931584518651940) (lf 963857191810515078)) (node (lf 9076653869361651826838) (lf 7527091324072197799966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794713) (lf 918844280247222336) (lf 794713) (lf 794713)) (node (lf 114852565098911132447113276) (lf 129750627352656) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 112155286855744) (lf 1107986671322398776) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 1080956277062369320) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 9371900864724097204300) (lf 6375989279) (lf 6375989279)) (node (lf 3440925) (lf 9076545756577952743432) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 7969741115451901263886) (lf 13355901063)) (node (lf 1062944631225090188) (lf 9371657643955939688476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249052440094493458444) (lf 7379508373079091216430) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104127639757) (lf 1071941932861472780) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155209) (lf 85767142006812) (lf 9076536757075279380502) (lf 1155209)) (node (lf 93091568025198314593337364) (lf 1144000075715428380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 954862082686828596) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 1130538757541249062) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261056275651919880) (lf 1080958479508570156) (lf 91264834207782) (lf 1261056275651919880)) (node (lf 3825639465) (lf 9298059819944828796958) (lf 3825639465) (lf 3825639465)) (node (lf 680011) (lf 117653516173376) (lf 680011) (lf 680011)) (node (lf 1040509) (lf 1099009161364930670) (lf 1040509) (lf 1040509))) (node (node (lf 88859811084653856798556166) (lf 918844280247222339) (lf 9003074066341757288518) (lf 88859811084653856798556166)) (node (lf 8523341871) (lf 9298167911833444024360) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 1135024762163740750) (lf 827459) (lf 827459)) (node (lf 3227943) (lf 8707754990291166740488) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 6789077436038792790028) (lf 1335429)) (node (lf 26940786663433) (lf 117658683621454) (lf 26940786663433) (lf 26940786663433)) (node (lf 14228717700) (lf 7527091331768779194412) (lf 14228717700) (lf 14228717700)) (node (lf 7986798663) (lf 9298239994716249522262) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3391851) (lf 675621311187435540) (lf 11476787339)) (node (lf 131404458745999) (lf 7379481341585722294300) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 7896107279136445759534) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735787) (lf 828743699054944276) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117110136283283) (lf 819744752982736926) (lf 9076689879462610255894) (lf 117110136283283)) (node (lf 31339772698647) (lf 8264898036627138740254) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 963870381587300406) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 101160438923291) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 900818886352986164) (lf 891813885987192880) (lf 1302559)) (node (lf 1007659) (lf 8855446048566051340318) (lf 1007659) (lf 1007659)) (node (lf 6510321741) (lf 7822338331533634011208) (lf 6510321741) (lf 6510321741)) (node (lf 3227907) (lf 666607517010395144) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 7969822179145682452492) (lf 10000343173)) (node (lf 3154485291) (lf 1080981569252753494) (lf 3154485291) (lf 3154485291)) (node (lf 126457260597382) (lf 7822320301741961707564) (lf 126457260597382) (lf 126457260597382)) (node (lf 16174882985) (lf 85221278351368) (lf 16174882985) (lf 16174882985))) (node (node (lf 11610988677) (lf 3375485) (lf 972858889278455828) (lf 11610988677)) (node (lf 62126769446953) (lf 7896026204447548293148) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716473473078755400) (lf 9298122879135705120814) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211025) (lf 1062934734277804054) (lf 7584211025) (lf 7584211025))) (node (node (lf 5838921751) (lf 1134993975838007326) (lf 9002758795676143108132) (lf 5838921751)) (node (lf 101717107859607) (lf 7822203200455068467230) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 1008906378532208694) (lf 6510288983) (lf 6510288983)) (node (lf 729145) (lf 1130522267014070342) (lf 729145) (lf 729145))) (node (node (lf 15033680028) (lf 954863182198366262) (lf 1071975465952673840) (lf 15033680028)) (node (lf 9224227824150015983770) (lf 8264925063722461151272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 9298167929425630068808) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 738665111048454152) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 738668407435853838) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 1144052852273938499) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270217) (lf 1144008871808450604) (lf 14564270217) (lf 14564270217)) (node (lf 68726792478765) (lf 698139315498287116) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961593105864873598982) (lf 774708756574732316) (lf 8707836061681529323540) (lf 9961593105864873598982)) (node (lf 8929043885775664726162) (lf 8855337961075482624028) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200349672429731860) (lf 1008905279020466228) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577880243) (lf 828753601303609382) (lf 16577880243) (lf 16577880243))) (node (node (lf 7896026205551422750854) (lf 819749701120606252) (lf 8707755005684329529380) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 9297978755151535980574) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 1008916274136809536) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548161054572732) (lf 138005084799056) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 99517145063557) (lf 116553870237760) (lf 9076770962947600744504) (lf 99517145063557)) (node (lf 16980091053) (lf 7896107275837910876200) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 9371909871923351961676) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 1062924286098276360) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2751537159) (lf 3359067) (lf 1062927584633159694) (lf 2751537159)) (node (lf 1433647) (lf 9297915703657241051164) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504204) (lf 819750794927980590) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132507057627309) (lf 698140415144149006) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 963856087936163868) (lf 828744798566744086) (lf 10134659219)) (node (lf 99517816152213) (lf 9298113862040845713436) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1144013269854961716) (lf 1761367) (lf 1761367)) (node (lf 138554908754100) (lf 138001057775664) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1269787) (lf 95668450885678) (lf 1107976775717486630) (lf 1269787)) (node (lf 4362543145) (lf 8855355976573503766558) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 139646433083456) (lf 1810643) (lf 1810643)) (node (lf 1040497) (lf 6051162634893771505672) (lf 1040497) (lf 1040497))) (node (node (lf 96218610196615) (lf 1008916274136809539) (lf 1062968266563715152) (lf 96218610196615)) (node (lf 17114325175) (lf 9372080988917983051816) (lf 17114325175) (lf 17114325175)) (node (lf 843811) (lf 1144037459110920270) (lf 843811) (lf 843811)) (node (lf 3391789) (lf 1062924286098538504) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 738667307924226060) (lf 1204363)) (node (lf 31338833158153) (lf 139646433083459) (lf 31338833158153) (lf 31338833158153)) (node (lf 43435608825863) (lf 8855256905078282829868) (lf 43435608825863) (lf 43435608825863)) (node (lf 2023655) (lf 9372026976508780085344) (lf 2023655) (lf 2023655))) (node (node (lf 24740957888523) (lf 3309935) (lf 6125057704176870785044) (lf 24740957888523)) (node (lf 1071961176664260750) (lf 9297942725255005323292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434573) (lf 918829986730311726) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735727) (lf 1130512368053829652) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283269) (lf 918823944785068062) (lf 1107967979624726550) (lf 117110136283269)) (node (lf 65424633258023) (lf 774706001621647390) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1144014369366474806) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280234678) (lf 1130522266074546232) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10551960982613777399830) (lf 963869287243235380) (lf 1071957873766367280) (lf 10551960982613777399830)) (node (lf 1548459) (lf 9372026940224896368670) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 1008916274136858696) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 6051207670890045292552) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 9002902897670079692812) (lf 11074117765)) (node (lf 11745452171) (lf 1144031964036055126) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 9371846803936382615596) (lf 48933703852103) (lf 48933703852103)) (node (lf 15436677288) (lf 891797947497889800) (lf 15436677288) (lf 15436677288))) (node (node (lf 13758734477) (lf 3506557) (lf 828743700665794580) (lf 13758734477)) (node (lf 11216124835161333661736) (lf 900805692213428252) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5839151123) (lf 9371954891426951331886) (lf 5839151123) (lf 5839151123)) (node (lf 7584194609) (lf 90170355744804) (lf 7584194609) (lf 7584194609))) (node (node (lf 100615985488019) (lf 783718705078321192) (lf 972867685371478052) (lf 100615985488019)) (node (lf 135801968418967) (lf 810734798640676894) (lf 135801968418967) (lf 135801968418967)) (node (lf 729175) (lf 8265105215404137693238) (lf 729175) (lf 729175)) (node (lf 1007731) (lf 1130534361642156102) (lf 1007731) (lf 1007731))) (node (node (lf 1351843) (lf 1008906378532118582) (lf 7969885253729721565240) (lf 1351843)) (node (lf 4362575901) (lf 8264952085320225423400) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 9372081006510169096264) (lf 6510338135) (lf 6510338135)) (node (lf 3326223) (lf 747672308155727880) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3342673) (lf 7969732108252646506510) (lf 9597689991)) (node (lf 90673421238059478307602444) (lf 7379409283991684235292) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 8855401020266358947884) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429613) (lf 1130494775330652172) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222791) (lf 810737553593761820) (lf 9076861015148939018260) (lf 11745222791)) (node (lf 29140480991253) (lf 8265060165114212745244) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368595) (lf 7527172400960118521908) (lf 14564368595) (lf 14564368595)) (node (lf 7852679221) (lf 91269867634726) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825393673) (lf 918828892922937388) (lf 1062939679261327396) (lf 3825393673)) (node (lf 4362543159) (lf 954849988058808350) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 112155421147200) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800687) (lf 1062968267570511960) (lf 8523800687) (lf 8523800687))) (node (node (lf 774711505958748292) (lf 123156241842240) (lf 1062958370958999622) (lf 774711505958748292)) (node (lf 4362592311) (lf 9298077839840896450600) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 9298239989218691383372) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 828737103596027912) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11342520455) (lf 3490139) (lf 8781478919489890746382) (lf 11342520455)) (node (lf 61026184060967) (lf 6715389547731715719196) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906611405) (lf 9371765740242601426990) (lf 15906611405) (lf 15906611405)) (node (lf 1080994218401956012) (lf 891797947900542990) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 1080949679992627228) (lf 1071939182068629526) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 9298122869240100470812) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 8265105214304626065460) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 118757658394672) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286299) (lf 95668451000366) (lf 8781478932684030279718) (lf 1286299)) (node (lf 101717040857256) (lf 1008893184392675358) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827027) (lf 1135023662652096576) (lf 1827027) (lf 1827027)) (node (lf 1024113) (lf 8707493781512778776584) (lf 1024113) (lf 1024113))) (node (node (lf 100617059360903) (lf 1144024264971190339) (lf 1099008059235991632) (lf 100617059360903)) (node (lf 4362543153) (lf 7895990184446622285868) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 8265105231896812109908) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 9002983960264349253640) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 9076870015751124008968) (lf 286725)) (node (lf 8486322021408760414342) (lf 1008918477656555596) (lf 9076897092324469669996) (lf 8486322021408760414342)) (node (lf 14295867593) (lf 810742496161595436) (lf 14295867593) (lf 14295867593)) (node (lf 7852630117) (lf 9371954912317672259668) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812293645844612) (lf 3440993) (lf 972855590743834638) (lf 900812293645844612)) (node (lf 91277957943850287122169894) (lf 7822194192156302082076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806791) (lf 963865983540789294) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574767) (lf 1130534357884059662) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3557007381) (lf 756694358199435294) (lf 7969822184643240591382) (lf 3557007381)) (node (lf 6936804533563976614036) (lf 9298239962830412316700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 9371954894725486215220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975031351) (lf 130852286480432) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478020865789331144716) (lf 1008901984982138926) (lf 972868784883367974) (lf 10478020865789331144716)) (node (lf 516157) (lf 8855392005370522796062) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1144031961552699456) (lf 2056403) (lf 2056403)) (node (lf 925793) (lf 7969633025762309292040) (lf 925793) (lf 925793)))) (node (node (node (lf 872488965) (lf 3506491) (lf 9002749775282748817420) (lf 872488965)) (node (lf 12416524455) (lf 1080980469741125716) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 963864884029161516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 698134917183275016) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997285959254020) (lf 3252619) (lf 7969732111551181389844) (lf 9887652997285959254020)) (node (lf 62125695688749) (lf 7896017197248293535772) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418185) (lf 1080959575597367342) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080995317913796782) (lf 738675561106538518) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822230220957683957892) (lf 963859941058854942) (lf 9076870023447705403414) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 8264916051025648255006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 9371846809433940754486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913337) (lf 1130537659237564472) (lf 7986913337) (lf 7986913337))) (node (node (lf 14966579351) (lf 1135006073083625524) (lf 1062958370958917680) (lf 14966579351)) (node (lf 1564827) (lf 774711500119310376) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 8855392028460266979400) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 675614716265152520) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3391821) (lf 9076861010750892507148) (lf 1105927)) (node (lf 24741897609229) (lf 1135030262339436640) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101460473106039095304) (lf 9298077842039919706156) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040960235) (lf 1130533257969762312) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3441023) (lf 891794095449096212) (lf 1171471)) (node (lf 7717969971) (lf 1008892084880932892) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 8264961099116549947444) (lf 16309215443) (lf 16309215443)) (node (lf 16175186156) (lf 137999715794980) (lf 16175186156) (lf 16175186156))) (node (node (lf 118209782210711) (lf 1008898686447255592) (lf 828752496758816804) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 9371756724247253647390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729173) (lf 9371954895824997842998) (lf 729173) (lf 729173)) (node (lf 2056427) (lf 118757658394704) (lf 2056427) (lf 2056427))) (node (node (lf 29140078370853) (lf 109962102112320) (lf 1062950674377605176) (lf 29140078370853)) (node (lf 4094009373) (lf 900812289283194920) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 8265096220299510841420) (lf 8523604055) (lf 8523604055)) (node (lf 3490073) (lf 8707610875103090622472) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3539285) (lf 747675606690611214) (lf 11208351879)) (node (lf 130303739076749) (lf 8264852999531353325596) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 9371954890327439704108) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 85221547048972) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722761) (lf 85766403784732) (lf 7305649325995941199894) (lf 9597722761)) (node (lf 64324987297813) (lf 963856087936253980) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007239381) (lf 7896125296833490157620) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852433461) (lf 1071947981182058534) (lf 7852433461) (lf 7852433461))) (node (node (lf 5973155861) (lf 963864884029186092) (lf 9076770951952484466724) (lf 5973155861)) (node (lf 35737953542185) (lf 1144001175226941470) (lf 35737953542185) (lf 35737953542185)) (node (lf 1007709) (lf 1135019264605519936) (lf 1007709) (lf 1007709)) (node (lf 1148555360443547838) (lf 1099008061853302892) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 30239724199943) (lf 138546787147840) (lf 8781623065464292442182) (lf 30239724199943)) (node (lf 4228309023) (lf 8855401018067335692328) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095064) (lf 1144030862041055310) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309861) (lf 9076626821371245559816) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 7969660049559096819724) (lf 1106053)) (node (lf 31338833174565) (lf 1144026466477916236) (lf 31338833174565) (lf 31338833174565)) (node (lf 14228750536) (lf 9371756731943835041836) (lf 14228750536) (lf 14228750536)) (node (lf 7986864231) (lf 8855446079352376918102) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597722763) (lf 3195235) (lf 9002983963562884136974) (lf 9597722763)) (node (lf 131403384971407) (lf 9297933718055750565916) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 1144009971319963694) (lf 61028197523471) (lf 61028197523471)) (node (lf 61029808201775) (lf 85222083657748) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 46732801187861) (lf 783713201077731358) (lf 891795194960723990) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 6420223629252828135454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 918834384642506806) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805995245751) (lf 138005219033136) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85837127663780156267462668) (lf 819754099167117364) (lf 8707836071577133973542) (lf 85837127663780156267462668)) (node (lf 516139) (lf 8855401012569777553438) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 1135039055815114816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 666607514862911496) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 972854491231944716) (lf 2483134469)) (node (lf 12416524425) (lf 1144030864524427348) (lf 12416524425) (lf 12416524425)) (node (lf 118210990497927) (lf 1144008871808335916) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175128777) (lf 738675560167014408) (lf 16175128777) (lf 16175128777))) (node (node (lf 11610988683) (lf 3449251) (lf 9002758786880050085908) (lf 11610988683)) (node (lf 35737416605737) (lf 819740898383806492) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716465226540220488) (lf 8855392014166615818286) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1974385) (lf 828744803063103510) (lf 1974385) (lf 1974385))) (node (node (lf 3691241495) (lf 1080953531370700830) (lf 747687703466000420) (lf 3691241495)) (node (lf 105015777091751) (lf 7379481342685233922078) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 9298077847537477845046) (lf 5973401685) (lf 5973401685)) (node (lf 958553) (lf 108862053679174) (lf 958553) (lf 958553))) (node (node (lf 15100797085) (lf 100060054945846) (lf 129749620490288) (lf 15100797085)) (node (lf 2056371) (lf 7379481348182792060968) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 8855401035659521736776) (lf 14832804045) (lf 14832804045)) (node (lf 3457291) (lf 738665108900970504) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 6051207674188580175886) (lf 4764803079)) (node (lf 59926672416781) (lf 1135039058432458864) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564270279) (lf 1008900880974069804) (lf 14564270279) (lf 14564270279)) (node (lf 16040943787) (lf 1107970729612066824) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879698046982) (lf 734173611149213724) (lf 972858889278717972) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 7822320292945868685340) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 98961281515572) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1107975678689460260) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419851410) (lf 783720904101576748) (lf 9076626836764408348708) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 819741998834958366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729161) (lf 109956397858880) (lf 729161) (lf 729161)) (node (lf 139104664527037) (lf 138004547862608) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274414894044026257412) (lf 10939383872) (lf 8707836081472738623544) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 1134999473396121640) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 8265105227498765598796) (lf 8523603999) (lf 8523603999)) (node (lf 3473693) (lf 828737101985349640) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 828740400520232974) (lf 13356032135)) (node (lf 1062952877763674252) (lf 6641584557038233780252) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124497688531386380) (lf 8264952088618760306734) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127639725) (lf 1130534357749841932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9530605704) (lf 954852741669879836) (lf 747680004737122326) (lf 9530605704)) (node (lf 93091568025198314593222676) (lf 7896161312436369653788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832803989) (lf 1008905279020580916) (lf 14832803989) (lf 14832803989)) (node (lf 134706483601589) (lf 101158828245019) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1261056277933637652) (lf 1135001675037114412) (lf 972868784883105830) (lf 1261056277933637652)) (node (lf 3825639465) (lf 9371846796239801221150) (lf 3825639465) (lf 3825639465)) (node (lf 1007699) (lf 123151745400896) (lf 1007699) (lf 1007699)) (node (lf 8523849841) (lf 1108016360619688046) (lf 8523849841) (lf 8523849841))) (node (node (lf 88859811120682653817520134) (lf 109956397858883) (lf 9076861042636729712710) (lf 88859811120682653817520134)) (node (lf 8523341855) (lf 9371954888128416448552) (lf 8523341855) (lf 8523341855)) (node (lf 827427) (lf 1144031961552699470) (lf 827427) (lf 827427)) (node (lf 3309863) (lf 8781541966586139164680) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 675616915288408076) (lf 1138823)) (node (lf 31338833174537) (lf 117653516173379) (lf 31338833174537) (lf 31338833174537)) (node (lf 14228750468) (lf 819749695416352812) (lf 14228750468) (lf 14228750468)) (node (lf 7986798631) (lf 9372026971011221946454) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3195245) (lf 6789077440436839301140) (lf 13624270987)) (node (lf 855780147877691534) (lf 783712102304301084) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644899552838074382) (lf 8855337970971087274030) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 828747553519894548) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 89620801388574) (lf 972859988790345750) (lf 99516339626117)) (node (lf 65424767508519) (lf 9371702681051725103134) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 1008906378532094006) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 101165472284728) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 34636696838159) (lf 918833290969448500) (lf 101160438923312) (lf 34636696838159)) (node (lf 94905178124558540946620442) (lf 9298167906335885885470) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 9298077857433082495048) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 7969660047360073564168) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 8707691942095406694412) (lf 11074084997)) (node (lf 11745468587) (lf 1080981565829988419) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789254) (lf 7896107278036934131756) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16108011720) (lf 137997836484616) (lf 16108011720) (lf 16108011720))) (node (node (lf 13758472325) (lf 3391869) (lf 1062930883168043028) (lf 13758472325)) (node (lf 11215908654132681343016) (lf 8264961085922410414108) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728595) (lf 9371909855430677545006) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 1071941933532561430) (lf 7584210993) (lf 7584210993))) (node (node (lf 30238650327059) (lf 1144003926154002462) (lf 828752495148138532) (lf 30238650327059)) (node (lf 135802102669479) (lf 8264925058224903012382) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 1135007169977630774) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 1062958374113345606) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1335331) (lf 963870386754863158) (lf 1108004263508508720) (lf 1335331)) (node (lf 1548349) (lf 9371729708147047514152) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 9371954905720602493000) (lf 14832738461) (lf 14832738461)) (node (lf 3162383) (lf 7969732104954111623176) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617434119) (lf 3178833) (lf 6789140487533087719438) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 6346391615862070296604) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646729) (lf 8265096202707324796972) (lf 1646729) (lf 1646729)) (node (lf 62129722662989) (lf 698140415009931276) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10671480971) (lf 774704902311346204) (lf 8781623037976501747732) (lf 10671480971)) (node (lf 1482805) (lf 9298059818845317169180) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 1080962874132135988) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 1130504672680280102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675913) (lf 94568939257900) (lf 8781541981979301953572) (lf 1543675913)) (node (lf 3825655861) (lf 900806791725056030) (lf 3825655861) (lf 3825655861)) (node (lf 123709622493385) (lf 1080973869248479296) (lf 123709622493385) (lf 123709622493385)) (node (lf 1139548160517701820) (lf 135250333057104) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 99517413499013) (lf 117658683621440) (lf 9076861034940148318264) (lf 99517413499013)) (node (lf 16980091037) (lf 8265042157312772997160) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 8855446073854818779212) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 1071931485487235080) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4899020807) (lf 3391835) (lf 7305739393590442262542) (lf 4899020807)) (node (lf 26941189349415) (lf 9371702679952213475356) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480331) (lf 7896026214343152943150) (lf 15906480331) (lf 15906480331)) (node (lf 139104127393965) (lf 738675560569667598) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 891795194289455126) (lf 14161191059)) (node (lf 134702322573477) (lf 9371900838335818137628) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 7896161325630509187124) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706416484532) (lf 108862053597232) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 237595) (lf 95662008434734) (lf 7305739406784581795878) (lf 237595)) (node (lf 532537) (lf 9298077834343338311710) (lf 532537) (lf 532537)) (node (lf 1810635) (lf 963886874261880896) (lf 1810635) (lf 1810635)) (node (lf 1040481) (lf 630578717843881992) (lf 1040481) (lf 1040481))) (node (node (lf 127005338443943) (lf 1080973869248479299) (lf 1071975465952673872) (lf 127005338443943)) (node (lf 12819226783) (lf 6641611587432091074604) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1135039055815114830) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 1107960283043332104) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 6789140486433576091660) (lf 1335435)) (node (lf 31339370061833) (lf 963886879429279828) (lf 31339370061833) (lf 31339370061833)) (node (lf 56630687948871) (lf 900814488306450476) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892551) (lf 9372081019704308629600) (lf 1892551) (lf 1892551))) (node (node (lf 42333143932939) (lf 3342703) (lf 738671705970737172) (lf 42333143932939)) (node (lf 1071961176664227982) (lf 9371729701549977747484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 9298077843139431333934) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485231) (lf 85222083919892) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810733704834072708) (lf 918821190502998046) (lf 8707836062781040951318) (lf 810733704834072708)) (node (lf 65424633159703) (lf 7379472335485979164702) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 900819986267308086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1112522164304265398) (lf 1062950677531951160) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551960982613777399822) (lf 963869282075697204) (lf 1098979471933243440) (lf 10551960982613777399822)) (node (lf 1548443) (lf 9372080983420424912926) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 1080973869248528456) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 6124994647185017716744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3375433) (lf 9076689873965052117004) (lf 1155205)) (node (lf 15772016811) (lf 1144031961552699459) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 7822338316140471222316) (lf 44535120453641) (lf 44535120453641)) (node (lf 16107765928) (lf 1130512367248523272) (lf 16107765928) (lf 16107765928))) (node (node (lf 95118293049477) (lf 3539325) (lf 7969822183543728963604) (lf 95118293049477)) (node (lf 1466419) (lf 918820090991345692) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 9372026949020989390894) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722499121) (lf 828752501791981604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118208171532435) (lf 92369916002344) (lf 1071946878650023972) (lf 118208171532435)) (node (lf 135802505322663) (lf 810734799580200990) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 8855401025763917086774) (lf 6510288981) (lf 6510288981)) (node (lf 1007723) (lf 1098987171132375110) (lf 1007723) (lf 1007723))) (node (node (lf 1368227) (lf 1135007172595253302) (lf 8707755016679445807160) (lf 1368227)) (node (lf 8389140541) (lf 9297969753449839362088) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 1080976068271784012) (lf 6510338127) (lf 6510338127)) (node (lf 3375385) (lf 6789149491433807593480) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134560903) (lf 3293523) (lf 8707601871202370748430) (lf 10134560903)) (node (lf 95119232770189) (lf 7526983236581629083676) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 9298122878036193493036) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 85221546786828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745353871) (lf 810733699330375708) (lf 9076870022348193775636) (lf 11745353871)) (node (lf 64324987412517) (lf 8855355975473992138780) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 7822320306140008218676) (lf 134704738771155) (lf 134704738771155)) (node (lf 8389566565) (lf 972868789379727398) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972877321) (lf 94568939372588) (lf 1071946878650286116) (lf 5972877321)) (node (lf 4362543159) (lf 963857187447767070) (lf 4362543159) (lf 4362543159)) (node (lf 123159866671304) (lf 954875276826345536) (lf 123159866671304) (lf 123159866671304)) (node (lf 115457101795695841518534718) (lf 1130534362850115672) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 810740302977712260) (lf 123151745310784) (lf 1071965570347958342) (lf 810740302977712260)) (node (lf 4362592303) (lf 963862685006020648) (lf 4362592303) (lf 4362592303)) (node (lf 6510288977) (lf 9372026965513663807564) (lf 6510288977) (lf 6510288977)) (node (lf 3522847) (lf 7969822176946659196936) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13490004103) (lf 3539291) (lf 9002839848374808018958) (lf 13490004103)) (node (lf 61026184060943) (lf 774704902110019612) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738445) (lf 900815587818078254) (lf 14832738445) (lf 14832738445)) (node (lf 1135037413930401964) (lf 85221681266702) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1220629) (lf 1134996726765027356) (lf 1098960780235505686) (lf 1220629)) (node (lf 101716973625493) (lf 9371909845535072895004) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 8855401024664405458996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 118755510911024) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302683) (lf 954858789453594670) (lf 9002839861568947552294) (lf 1302683)) (node (lf 101717040857256) (lf 1080950779504345118) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827019) (lf 1144030862041055296) (lf 1827019) (lf 1827019)) (node (lf 1024097) (lf 6051171642093026263048) (lf 1024097) (lf 1024097))) (node (node (lf 127005875364007) (lf 954875282128011340) (lf 1108015258624950352) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 8264925065921484406828) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 8855401042256591503444) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 9076770936559321677832) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 6051171644292049518604) (lf 548869)) (node (lf 8486322024707295297670) (lf 1008918473160097859) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758963845) (lf 7822230229749414133804) (lf 13758963845) (lf 13758963845)) (node (lf 7315693605) (lf 9298239993616737894484) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3473761) (lf 1071934784022380558) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 7895981168451274506268) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 1008901980485582894) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 738675560972320788) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5704491029) (lf 774708756708950046) (lf 8707691947592964833302) (lf 5704491029)) (node (lf 9002857885867424759972) (lf 9372026939125384740892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 9372026952319524274228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113039213249465437307715638) (lf 138004682096688) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10478164980977407000588) (lf 1008901980485607470) (lf 1062940778772955174) (lf 10478164980977407000588)) (node (lf 499763) (lf 9298113863140357341214) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1080987063388209216) (lf 1728667) (lf 1728667)) (node (lf 925761) (lf 8707502788712033533960) (lf 925761) (lf 925761)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 828739301008605196) (lf 1409359877)) (node (lf 11342766217) (lf 1080980466318344259) (lf 11342766217) (lf 11342766217)) (node (lf 98531217821732469624815622) (lf 1008900880973955116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 698136016694919176) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 3342711) (lf 8707601874500905631764) (lf 9887797121270128132100)) (node (lf 35737416622121) (lf 8264952078723155656732) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192781) (lf 1135002771931119662) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374702) (lf 747682760361295894) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 954862087519248516) (lf 963857187447791646) (lf 747687701318516772) (lf 954862087519248516)) (node (lf 101717107957927) (lf 9297933719155262193694) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 7896125297933001785398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974937) (lf 1107986673805738040) (lf 974937) (lf 974937))) (node (node (lf 105014031999119) (lf 1144013272338382900) (lf 1098987168514752560) (lf 105014031999119)) (node (lf 2056383) (lf 7895981175048344272936) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 9298113886230101524552) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 7969669054559328321544) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 6051198666989325418510) (lf 1006706695)) (node (lf 59926403964941) (lf 1135030259721961539) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564270279) (lf 9371864818334892130348) (lf 14564270279) (lf 14564270279)) (node (lf 15906726091) (lf 1071941932593037320) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750411) (lf 3473791) (lf 7969885233938512265236) (lf 25840603750411)) (node (lf 12282405043) (lf 1080949679992602652) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 8855256909476329340980) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 972867689868099620) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145159) (lf 1080956280485314600) (lf 7969822192339821985828) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 819741997895434270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 9298239977124063477814) (lf 6510288969) (lf 6510288969)) (node (lf 2072701) (lf 138003205521488) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 109955995164736) (lf 1071957873766563896) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 954855485616947240) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 8855392030659290234956) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 8781397851398063046664) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 6789149494732342476814) (lf 13355835527)) (node (lf 846771849111306380) (lf 8855148809891132719132) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 9372080991117006307372) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 972862741059141644) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171597) (lf 900805692213452828) (lf 738672807629848598) (lf 1171597)) (node (lf 93089501971846011145191444) (lf 1080949679992717340) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443449557) (lf 8265060178308352278580) (lf 16443449557) (lf 16443449557)) (node (lf 68727329169461) (lf 1130534359494672422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5973155849) (lf 1008900885470511148) (lf 9076861023945032040484) (lf 5973155849)) (node (lf 4362543157) (lf 900806792127774750) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 1144026463994478656) (lf 778323) (lf 778323)) (node (lf 1148555359906676926) (lf 1108015261108060268) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 56628540203047) (lf 139648916504640) (lf 9002983994349209714758) (lf 56628540203047)) (node (lf 8523341879) (lf 9371909852132142661672) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 1008923970718318670) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 891787498379329544) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 9002677717688710758412) (lf 1138821)) (node (lf 22542605918217) (lf 1144026463994478659) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924391044) (lf 819749694476828716) (lf 116561924391044) (lf 116561924391044)) (node (lf 7449927751) (lf 9298167937122211463254) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3309923) (lf 9076861011850404134926) (lf 11476770955)) (node (lf 131404458746023) (lf 9371720694350722990108) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 900815588220796974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 81372115238932) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516339626131) (lf 810737553727979550) (lf 7969885235038023893014) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 756691603112132638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 100060793143350) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323415) (lf 891813891691561016) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312397) (lf 98966985769012) (lf 8781623047872106397734) (lf 10537312397)) (node (lf 1007679) (lf 9298122870339612098590) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 1144046255204073536) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 6789068426640514777096) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 1098955282677366796) (lf 2483200005)) (node (lf 828755251310133384) (lf 1144030862041055299) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 126458200129735) (lf 7527172396562072010796) (lf 126458200129735) (lf 126458200129735)) (node (lf 16175128745) (lf 747682759421771784) (lf 16175128745) (lf 16175128745))) (node (node (lf 13758472331) (lf 3187075) (lf 828743699055116308) (lf 13758472331)) (node (lf 62125695672361) (lf 7527091322972686172188) (lf 62125695672361) (lf 62125695672361)) (node (lf 12396716473473078771788) (lf 8265105211006091182126) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946257) (lf 891797948437413910) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838725143) (lf 1080950779504255006) (lf 7969741127546529169444) (lf 5838725143)) (node (lf 105015777091735) (lf 7527055295275178770462) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401685) (lf 954863182198456374) (lf 5973401685) (lf 5973401685)) (node (lf 958521) (lf 138001997496390) (lf 958521) (lf 958521))) (node (node (lf 1843359) (lf 100060793167926) (lf 130849266335792) (lf 1843359)) (node (lf 1400987) (lf 783718699374067752) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 9298122893429356281928) (lf 16980353237) (lf 16980353237)) (node (lf 3195149) (lf 6789140484234552836104) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3440975) (lf 6789077437138304417806) (lf 1543626759)) (node (lf 59926403915789) (lf 1144046257687216240) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512009) (lf 1080958476085739564) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 1130538755527983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593097067773902854) (lf 711654507528044572) (lf 1062930883168305172) (lf 9961593097067773902854)) (node (lf 16308953267) (lf 7896107269240841109532) (lf 16308953267) (lf 16308953267)) (node (lf 48933972369429) (lf 954862082686713908) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662515) (lf 91269867372582) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870385950048390) (lf 810742501865848876) (lf 891802891542118436) (lf 963870385950048390)) (node (lf 1515577) (lf 8264961087021922041886) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 954873077803057216) (lf 123709622509781) (lf 123709622509781)) (node (lf 1139548161054703836) (lf 130852286480464) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413531813) (lf 5235040320) (lf 8781623057767711047736) (lf 99517413531813)) (node (lf 16980091061) (lf 1144006672785080360) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 8855401037858544992332) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 74772159791112) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 78070694674446) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 7822176177757792567324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 819750793988456494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 1098963530625744908) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 954848888547205148) (lf 7305658333195195957270) (lf 1204243)) (node (lf 101716973740197) (lf 8265096193911231774748) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443416725) (lf 1080962874132250676) (lf 16443416725) (lf 16443416725)) (node (lf 139104664330421) (lf 101165472088112) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261056277933637640) (lf 1144008874291871788) (lf 1071947978161651750) (lf 1261056277933637640)) (node (lf 466997) (lf 7822338308443889827870) (lf 466997) (lf 466997)) (node (lf 104576584825608356753915930) (lf 131948912164928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849825) (lf 1130538762373087342) (lf 8523849825) (lf 8523849825))) (node (node (lf 88859811120685952352403462) (lf 954873077803057219) (lf 9076870049835984470086) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 9298239969427482083368) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 1080987063388209230) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 9076689871766028861448) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 7969669056758351577100) (lf 1204359)) (node (lf 31339370061861) (lf 123151745400899) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 7896026213243641315372) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 9372081014206750490710) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 675621313334919188) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 8264925057125391384604) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523156041) (lf 9298059828740921819182) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735783) (lf 828743703551475732) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670533) (lf 86865915412510) (lf 1062931982679932950) (lf 117108525670533)) (node (lf 65424767508503) (lf 6420241643651337650206) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1080963973643763766) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050111280365782) (lf 101163324801080) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10551816850382935736334) (lf 98961281540148) (lf 972878680487821360) (lf 10551816850382935736334)) (node (lf 1564861) (lf 9371954882630858309662) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 9371864833728054919240) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 8707529810309797806088) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122437) (lf 3227975) (lf 7969885229540465754124) (lf 1122437)) (node (lf 11611234443) (lf 1135024764781297750) (lf 11611234443) (lf 11611234443)) (node (lf 126458200121478) (lf 8855337969871575646252) (lf 126458200121478) (lf 126458200121478)) (node (lf 16108011688) (lf 828747552714588168) (lf 16108011688) (lf 16108011688))) (node (node (lf 11611119757) (lf 3416479) (lf 1098959680723877908) (lf 11611119757)) (node (lf 11216124826914795126824) (lf 8855256896282189807644) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167571) (lf 8855446057362144362542) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 1107970730551590934) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832446984211) (lf 1144001175226966046) (lf 891802890870849572) (lf 47832446984211)) (node (lf 135802102669463) (lf 8855220868584682405918) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 8265096208204882935862) (lf 5973401673) (lf 5973401673)) (node (lf 1024123) (lf 1130533262130511942) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 963870381587324982) (lf 1108015258624950320) (lf 303139)) (node (lf 4362575925) (lf 810740296198815784) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 9298239987019668127816) (lf 16980353181) (lf 16980353181)) (node (lf 3211535) (lf 8707601867903835865096) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764917767) (lf 3211601) (lf 7305649321597894688782) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 6641539521041959993372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270217) (lf 9371900847131911159852) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930637) (lf 738675560435449868) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 9002983966861419020308) (lf 11745222795)) (node (lf 31339638579237) (lf 9371846795140289593372) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308436063486623764) (lf 1135006070465888308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 891803996086911014) (lf 2007157) (lf 2007157))) (node (node (lf 3825393685) (lf 94562496806956) (lf 9076689887159191650340) (lf 3825393685)) (node (lf 3825655861) (lf 918821190502973470) (lf 3825655861) (lf 3825655861)) (node (lf 123159866687700) (lf 1135017065582231616) (lf 123159866687700) (lf 123159866687700)) (node (lf 9335178535360133824700) (lf 138005219033168) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6641602578041397330052) (lf 117653516083264) (lf 9003083065844430651448) (lf 6641602578041397330052)) (node (lf 1135011022027194524) (lf 9298059825442386935848) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14967038111) (lf 9298167931624653324364) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 1098953083654111240) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4899282953) (lf 3440987) (lf 828740402130911246) (lf 4899282953)) (node (lf 26941189349391) (lf 6420241642551826022428) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980237) (lf 8264961095818015064110) (lf 13758980237) (lf 13758980237)) (node (lf 1135039063399416012) (lf 747682759824424974) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 12013723795) (lf 1008892084880957468) (lf 82468741185558) (lf 12013723795)) (node (lf 103916265447589) (lf 8265105201110486532124) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 8265096207105371308084) (lf 48934106488855) (lf 48934106488855)) (node (lf 138554908508340) (lf 138001997414448) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 253979) (lf 900815593925050414) (lf 828753596270444582) (lf 253979)) (node (lf 466985) (lf 9371864810638310735902) (lf 466985) (lf 466985)) (node (lf 2056413) (lf 1008922871206674496) (lf 2056413) (lf 2056413)) (node (lf 1040449) (lf 6789032397843495747592) (lf 1040449) (lf 1040449))) (node (node (lf 100616656707719) (lf 1135017065582231619) (lf 1098997064119550032) (lf 100616656707719)) (node (lf 17114325167) (lf 7527055302971760164908) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1144046255204073550) (lf 1925351) (lf 1925351)) (node (lf 3506477) (lf 8707836055084459556872) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 7305649320498383061004) (lf 1335443)) (node (lf 10920724715757726105608) (lf 963886874261880899) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 47834057990151) (lf 918828887084367916) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892519) (lf 9372081028500401651824) (lf 1892519) (lf 1892519))) (node (node (lf 24740957888517) (lf 3457393) (lf 6789140490831622602772) (lf 24740957888517)) (node (lf 8781505959233624260750) (lf 810733699129049116) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 9371864819434403758126) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452463) (lf 972858891627593748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954848892909928580) (lf 86866653634590) (lf 9002983967960930648086) (lf 954848892909928580)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 8265042165009354391606) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050110474928310) (lf 1071957876786708536) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 86441664369572064459407374) (lf 1008905283517022260) (lf 1107986671322202160) (lf 86441664369572064459407374)) (node (lf 2056381) (lf 6420241649148895789096) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 1135017065582280776) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 675614714117668872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 972854491232206860) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1080987063388209187) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 7896125292435443646508) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 85221278613512) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093893) (lf 3359103) (lf 8707691946493453205524) (lf 112710479093893)) (node (lf 3691421747) (lf 85767141982236) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 9372080992216517935150) (lf 14430150867) (lf 14430150867)) (node (lf 7583965233) (lf 891802896575283236) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782145171) (lf 92363473551400) (lf 1098968476816900132) (lf 118209782145171)) (node (lf 135802505322647) (lf 7822230222052832739358) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288981) (lf 9298122883533751631926) (lf 6510288981) (lf 6510288981)) (node (lf 2072827) (lf 1130537660177088582) (lf 2072827) (lf 2072827))) (node (node (lf 1400995) (lf 1135007169977540662) (lf 8781541992974418231352) (lf 1400995)) (node (lf 4094074925) (lf 819747495453573160) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1135019264605536332) (lf 8523620447) (lf 8523620447)) (node (lf 3408153) (lf 7305658325498614562824) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 8781388847497343172622) (lf 11208302727)) (node (lf 130303739125925) (lf 711654508266242076) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 9371909854331165917228) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 137998104920076) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911371) (lf 819744752848519196) (lf 6125057705276382412822) (lf 96217938911371)) (node (lf 31339638464533) (lf 9298077833243826683932) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916693) (lf 8855337974269622157364) (lf 14295916693) (lf 14295916693)) (node (lf 8389566549) (lf 1130522264866586662) (lf 8389566549) (lf 8389566549))) (node (node (lf 5973155863) (lf 954857689941966892) (lf 1098968476817162276) (lf 5973155863)) (node (lf 3825655849) (lf 1008893184392560670) (lf 3825655849) (lf 3825655849)) (node (lf 778333) (lf 963882476215304256) (lf 778333) (lf 778333)) (node (lf 140204310388927) (lf 1108004263508508699) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 810742502000967812) (lf 131952334995520) (lf 1098987168514834502) (lf 810742502000967812)) (node (lf 4362592287) (lf 1134999473396236328) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 9372081008709192351820) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178789) (lf 8707691939896383438856) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342520453) (lf 3318163) (lf 891790796914212878) (lf 11342520453)) (node (lf 25841409253391) (lf 7379472334386467536924) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480269) (lf 918829986595995694) (lf 15906480269) (lf 15906480269)) (node (lf 1135039063399170220) (lf 972862741193359374) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1946329107) (lf 1134992876326379548) (lf 1107967979624464406) (lf 1946329107)) (node (lf 134702591025317) (lf 8855446047466539712540) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 9298122882434240004148) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8523800631) (lf 138003205521456) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269907) (lf 954858784151855150) (lf 891803991053746214) (lf 1269907)) (node (lf 12416630964) (lf 1134993975838097438) (lf 12416630964) (lf 12416630964)) (node (lf 2056415) (lf 1008923970718318656) (lf 2056415) (lf 2056415)) (node (lf 1024065) (lf 6124958618387998687240) (lf 1024065) (lf 1024065))) (node (node (lf 127005338427527) (lf 954875276826345539) (lf 9076861052532334362712) (lf 127005338427527)) (node (lf 581699) (lf 810742495222071340) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 9371909876321398472788) (lf 1925283) (lf 1925283)) (node (lf 3506479) (lf 8781713103371979554824) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p37344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104996463f809a1c0c03c87a910fe1fb409b8311040e44b440493352679081e0dc861703d904de026870300f21ea443f88090fda1eac413883b0f4a22c43c783ff0c7e439c98191610c36081c89681b90c2e4c6c0f6842703d6056c89c813709e609cc13c91450016416404380e3035e0e04319855a8c7f4cec8a2932b0c7e44b499fc61f25054cae3d4887f10121fb499a8513225a05340dc861703d644e413c932aa6774cec99ec72922c14cee30d85130e3a4ce636593378e5e457a999c8b71106177a103c61f037a0814103822504e644e49999144a66b187c0de928306824514103827322724cce35d932f87f60ae2381c023004e4cba31fd1610c2e06e41ff8ec50f4a1eac3d488b1104e21fc446883b0fda109c0f681eb09e61c0c139814d0bea18fc320915d0c321aac1fc85d90ec94cc603c815500464cbe85184e9265b1144209532b83424162993d1590e664514993912d0c3e4a0c98f5327a2b2453c0d2931f22721ccc8a28337264d4ca6396915ea64f185c0dc804d07fe058c29d90a3084e493441c81a110fe41643f6932584f207aa991c1f10d4d4c861ff81b90c2e07b4213831109e61c7298fc15d21cd4c7613980e2a637185c0dc83ff0f4a1eac3d488b1104e21fc446883b0fda109c0f584f304e64c6c38e41a5a29e185c0dc9159009a458498b8839106a21fc45787ed0f4607b403c8311063a058c011930521ce428c0c780f3249a4a640a781a509be147298dc5fd0d8e1a942fa864122b94c660c7803925314c5e1ff861309ea109a98ac4e9023d4c4e006801709d60c04091531190fe1fb2987c5fd0d454c362fe86aa800b1434285858c800301a4896806b229e185c031905900060004002800704f24bec0f581930fde209c41d842709e613d40a6833722c14c2e01390a301e611448ac80030412059c8a28225066e44e489681490326068497d9058a61309ec0f5452583420532291c5230af61492929c06d24a54c1e25f8520a567139c95953058052009481053038c2613ec2135301834a4b9297fc87f0f510d2e02e808486930d241d0834aa5fb013c044800aa5f706e413c81eb019a4be63f592f7914a1ee297ac011001a0522979c00d02950c3e0e9811b06170c3c1cc830aa47301b491c450f8a1e10ba0a8c5770ae20fcc3b2414d82a2005c0a652f1837600ec0eb52ef81e604723b3c39f072e1d9a3fac8a10fe94bb637086e51af54bae1198286a5d3137c2c643318d961bca195c33106560eca973c3ef06854b96079814aa5c713242c641c9836e00b412781c8a5c303cc09152df82320c2238fc6450cf91c6e38d85f90e3d22ae1ca88ab11654b763148206a5b716942d38414903322b440c52d98dfa351296bc3370a3d4b5626086d4a5a706fc11b8020a573013495c52d1862a07b2967c617084b0ffc21252cd87fe016421352cb858e0eca964c041023d4b1e0de86250c054b1635487a2a58710f495a52c189b64aca95fc0790fc31f8445887a4900f229440352bd915e200a95ad2af256a01e295dd2a510a94ae61ff8425256f01e441a92b5915e1e8a431c8ad10c54ace22992b1806e104a957c3ff03721f9c41a81ed0e02109a956c4510c694aae30c8636a5530d8c1ba8d0aa54f0e5441488ab918220723ccc799115510861ff8420a54b22bc41a52a3836e0722950c2950d494a7e30c8634a53b1d0c366858ca5371bbc3a9529981e6047a94bc5d907f21d9a94ac7410baa1c4c3b2529382ee0f94096819aa52305dc1f480cb03394a3e374860288e71914944446d88da158c239528d8a024a2e91b87d68eab16cc3aa52898e7e1d4c093c6cb0c0504860908011024d1e4600587910f1d4a1e32584628f8322b43e0528587ee1da231cc2230c714a0e0de8333044a0812940c3f30ec549fe2758556a4fb0b3c1d9527b8b5a120293cc2c7068949de2888436a4eb006c0a5527381e6053a3b4c7410ed149c60dd8043004149be25f858ca4db1124930526b88f61052742c23504cd3a0e7428e830b1949a60218410a4cf22c43f052658d961c72931c2d506fd498630e8432812f060404b525f8c4618ac14b524b8b82172c62647d3a4961f4a92ec49124b71e6c3ec52598e821d9a92bc6450d4149563a082070c4a18a43b452538c5610ca928c6290409493e0de8206a49b03cc0a4524b91822202924c11702220082923c235053549163138436a48718ac21b47b1914a1ec2426c8c11099225e4528896a4831b2c378523f8b5248f61e7923b8e7e1d5291cc62b0409219e460886690a31f24441479b8f3621423f9c8b70fe521be444886ea46f1e644355235902222b43e547638e821d8a919c235052d48c630d8634a45f17e42fe86a0a45b1e7445d489f8f36227a915c1bf03820eca914c23504d9489e062829ea44b117c2c6488b87b6222a911c82b0f9322dc3e45221839e487e1e58266901f22dc407521d8a5a12dc26a521b80d610ca90cc2c72429485e1de83bb15a9485611a83cb0765484e0ba85a303111e863d088670a01222e15f832090631f7c354c8af0fcd1a9e35385f70d511e7e3cf883090031e7c400478d8f1a222c2fa47fd91421ff23fcc8c10ff148460798020a41f12fc27848b5916e22d2906c829241723043e9520991921f6e44487da917f230445f47cf879609a23cec79d0f9d481e32783af0b19) (ReplayFast.packedGroup 6 0x84c99887a910fe1fb499286150a1e4582302c61d269d000609b914f0c0a000402f912d00b6416489c8279008a01748738617037208b41ff878f22b213dc213883910fe1fb40f7831d22c2186c99b47ab81d640823c7c05f225a016c82c913904f2011402e90e70c2e06e4116845701d640843c790a326be07bc18883808f1f03c4015878e800304dc8a7915f225a185c7d986050f56000489c470387960c32000c06320b2011410993250fce22bc3d180790e0600048ac53258372084c99247ab9f66439c0ae91590e06457c8a7912d008a4d7403c861707fe1eac3d4882710fe20ec3f684270266081a060c0c1023d4d1e3658716a2bf3ecc03490e722be4d6a9a2c48d26b24db28afc06921ce1814112815521464c4c8af83808c0b18148a2805d21ce4d140af9158a68b017c02e845700f644b48a290e706264d1a993c4f7268918168a78fb3264e4514022800d265601a489681612146185c10a81b90e0601e430287a922c221fc28987ed09d2081c94c8557062206b40a6532ba65645129b7c6450d8619ea9b6c60f091a10929b5c5fd0d494d161ff82150c2e4d1497dc313040d04de09b8fb325f64da630e9367889e10ca91cc1bd24714d9697c80d0a5f704dc7d992fb08aa4d36116803701094d26279814ca5fb09348ad478f8c2e01640dc83ff011209e497e87970f2a1e3c413887f116220ec3f687b7084e07bc09c80cca2bf0cd48af872122c14bee8a7914525f64d9422b915902be439c075902101d244e482c934d26914d9604280330062428c810815721ce03a489c905926724d26896821126914bee113912d25f644e29a2d30b084d4bee104914525f6439c075934520414d7e30b805907fe1fbc413883b084e13cc2748558a5f7185c02c83ff0626081c3f780eb01d2209c81090591076022497d812f084d4d660689355a5ee20da9a9c61b0c6d4d360de861f040a0d049a95345a68a4d2630b805903720ffc13c808903d64bec3f487ef032622c4413878f1076109c27992e50296428c077802b00154d1e896914501d244e482c821104f22f045d692e707de0ea414a5327a64e45129a2c0e920b14d0e0f582b9257b4af43f3534187360a5299cc61f044e4cde22a863aa55b00f4956532d8a260cdc0a65329866e0e02178c2f905e20eca968c1b925a14c86390915ea4ef187493b531f8bf60082988c3ff063a4c0c103930ba62220e2982c03d08924ab623f8410a50711f431fc4770b19145628a858c834b17842ad4137826e06949af81a50412187c31d9355228a4a0c873845126b51816025831503da1f9c45787a300f2059c99c45eb809a4c5a0d2c5eb034a18fc98245ed8d9e0eca2f5c5e70c0a069431f91590bda17ac896804b268517ae0d2861d037a4d3499681a4867b0ce419e83b2834b17b42f3914f009a17ac30f86190c3644b48ae81a50e0601e43d4887f0fda4d140f545eba29e4ab42f59305a68245622f5c04d0c0a1c0c03c85eb225a4ca489c45eba2c201342f5870300f21eac413883b2606439c94192b58e524512956d14f0c0a4ab48ac92b5225a4c848a2931f070201342f39139265201e40ae8023260a439c23f930b08214ca62f685e70f5221fc3f681eb04e609ec8ae86c3255d4c7e19b931ea6434ab499352b5837a4d340b39158a55b013430285ed0bd6179c38180790f561ea4413887f10761fb421384f3256a44b40f5932925594ad60de934d266e1b2c9a4871c8c0b49b42f3914f009a181430f861b225a45840d2870325691816026915b0c0a457c2f585e726b245649a387ab104e20ec98b91610d964c829a3c07902ce05740b18023260a451487390a3031e0c0497753218bd6179c3d587a9104e21fc41d87ed084e4c8427984f7268e44b29acc04d0e06114427380790f56209c41d842709e6156209bd359026d4d8e0de8204a6c31874224863a913720e4348887f11354d669aa914526b24d7e896935d842644e29acc61f2506439c9ac935b82ba45629acc15521464c6e274931aa6af006c0615355843a44e209bd26d026d4d0e9a187a910fe1fb40f5932904e6187489c827b255e4572968c61525a14d4e3959160a6a3191433d534f889218d29a6d145044a4cf619a8204a6531b0c9a2915ca55f191435252738d8620d630c86a4826f20d409b488d8d5a4cba41ad14f24e6451441a912d111a008c01393050e06428c8ac847f082a13bc994488d8c2e06e4026933d03d609cc1ff807925721e943d587a31162209c457888d10764abc8b0861b264217f436385f50d1245749a5c6c30d494cf602683ff0fde1f9c41388af10761e8c21380790a764ce63819158906b01341ff81bd0c3e4a0c11290e7040a0cd48b093030e4e20d48ac88af0f464cc2939c04d0e66456438180790f561ea43d1882710fe22bc41d87ed24e644b430b92af22c2186c99c9320a4e71ccc8ac933d2692056c0b090e72146144c939534986824caa9a3c71d0682439a09bd26d026d4d1613d9138a68718747628ec300f205740b18023260a439c85184490826104421a84bf09da11dc28c858ca6831c9c8b0533b8f921f5299ac23d07654cb631f93278e66456231fc61d089a10ca09bd15b229e0ffc02693270e0601e43d587a9104e21fc41d87ed026e0c44103912d0c7e451419a833322c24c0c873463f8c7e4cae0ad90e6a637)) (q (ReplayFast.packedGroup 6 0x1d2a0e6c1b70399071e0db81c6839706dc0e5418b82ea062a0c6c175031906160ba8184830f05d40c3483386a2222a0cfc177033d066e0bb819a833305dc0cc41ef837207ba0f4c1b903d1109e1ff842683d706e40f5475d8e721d72211c3ff084510a61ff84288fbb20cc3ee47d190661f42411c8891045209e44488488f8b22243e24797904e1e5a405c82710151eee41387ba8f67209c3d944bd90fe12f23cac87f0f2920e643f88388117228404548479142211a420c8a11081204645688108c8722dc3214821916e20823c9c8b70f25211645b8844904b230441248159182205242cc8a510b11ebe45887ae8f1722bc3c546c991461b22321c8930c8517d644885f490eb223c2fa456f90fa15ba439c8770add217643c856e904b21cc2b7482390f615ba410c8750add12f642e84bc872b20941ca481f90420e523d6c82307291e4e40f839481171eb4045400b8f26002a3c5c78b00151e563ca800a8f2f1e5c005530f8c2e01642438424a613188c21752fd80a64db2103c059040d17ae21f85eaa5ab1d0c96a41c98c0e0722967c059259d1d9e2e887668eab1cfc3aa52918b964a4231cc61f0c7103ee0bf80fa8dab1d0c36a423f837e08fa3b0c7410ec11d963a08764840706f41014201837a08020c8c17b0321077e0dd81de83bb06ec0ee41d9837607620edc1bb03b5193e3a2864e8ea71cfc3a947518e7e1d423a7c73f0e9d0b4e0e082d283af06ec0eb41a982fa06a23abc73f0ead456e034915a913b189c44e52e980d24cfa94ac3f325294a5e3a09296a5bb014c02c9050a56b0a443535277897e1472929c33724c909c606a802084d709ac1cd8270a4a30184921c6230865488e3228676a437068c0a4521987de48623f7c8270fdd458622f8480a2bf0c9c1d9515d806e114c1a5515b837a0d049285159866a0e028a7c1bd066a18a410047a9837a1ea2287c6270a1d218645b8860a273488c1fe4ec587fe3b12896d30f0e2d439e27692e883db06e40f650a380d206f41a092dca0b301040105021831e04727d9c5a50bc93b1627b84269d8706e49844bf1a4a60d22435c4fd0ade21ac4568876914f019c21b47e7a66621823d4c6292679145e43f87a900f106960369242826f1e8c03c4001826e18740008439034a1f9c7d945158a2e1452383c7a9056e21fc40444e380d649da0d2c1370c3a000421c81a522b2057490d90e6834b1c1c8b08137034a138c03590e702aa428c98993208e0f000421c81370c3a2274873870726b52276035851b08691c1e09b861d0e0e000244ac5ad09e1069609b861d000210e40d287e780c210ca383c4390a1d069609b81a50c3a000421c822f0c75138e09b8001087249820d2c1370c3a000421c806d086504de09b8045229e0ffc0d28fb300ba017c02d90e7225a41640dc86170e0e186430d915d22c20a0424684fb063a138a383c70700021ee621c863a8e0f04dc0d2807b1f65069609b8045001a453c00084391d8a3b0c21f91592636104420990a30b5a136c383860b0c3e1864896915d037244e4109827b02aa07ac87387eb00c6229482c87b9091a0344044902108ee0692383d14f000210fc8ac8137001a10e420984db082216b498d90a3008a3b14761863b0c6a08243568707044a44e4896861702aa439c031905904f24c943f388af10060adc0d2847708ea4bf481047b591622252383d14f026e457c034932a89c707bc9858428826f453c0008439026e138c8ac843f269a3eca286c8af0f69138e0008439269a138a285c7490cc5138e7d980012636428c383861f225a44e4109815521ce182c02681b90c32457413d81eb0fd622943dc8439113a00f481084e30326068482c80890199138e000843922723ecc383861f225a18648ae931b2146186c8b0821302aa439c44e80110bee17e47628ec325ea052c197850d0a161da4271840d0aba178c0d288a708ea1ad43ad83790d8a2fc2453c6f52641138e00784e30816118c0d2489d84263b147618411082616b426d81a508ea456c35892b48e0f44e47d9889d000210e431d8225225a18d43568209009a4ad401e902101da004c008800f225a185c356913903424bd4996814b06220cbc8b084f3040e1fbc3f38827115e229c40180e304e60adc126915b0d86457414b823d0eb6180c3638706a56b185c0268ec51d86104420985ad09b6069423b84752042456c12692b520b209e49929343a57a0ada95ac1a1256a1f9c4578803012a038c998c273056d069600281a50b194ad630b81b9040e07ac18882730292451600d80e2913b4c6c851815521cd22360dc9342826f04dc8a747ab80660212348c6910fde209c44e478f8342052a09bc13722be3ecc89691452272084430b80590372000421c878f20b209e40f587e70fd622bc45288030f72223431a861922ba123406880890f551e3e09b878f22bf44b48a2913904220164000843900e208bc31e86ad0c76186430d915d22c209ec96887e7115e200c9974137a2be04dc8ac515f800210fc99c8fb2826f451409b90e7228a000421c915f1f66089c042803302ae428a8afc15b2289207601e80ec826f04dc95a91608f1f03a47d94205918220741ca41378c3e06f400084390a260d0410282271f6605842ac84e92145000609b800100ce41640308fb300d6439c036912d008a4d6c89c844d0c3a) (q (ReplayFast.packedGroup 6 0x1f1a077c051116d034e0c7812080174c4400540cf822603ea005c00b01de000444980cf20ae034c456861903de4cda10fc54b096507be449905720a2185c8268055041208b482a88770fda20e421384f720b615640ab904709d64c4a069c0cf20a6224c82b905101de41340058001259e20dc42c80d317a24d5496184ad02660acc6a840d3841208b492a9054819f002c07780710002230442d83ff090e014c06990df224e2f440759019011207bc10f87f10f8a1fbc06787b725ee20dc21284230be613dc0958791005605c23f7c08900a6121c0978423106e4bdc42c80d10552366c98141ef82be055c897931b2135034e42d8001090e03bc00588c1261e20ec3f7901101d6034c6cc861700a613ec09c81ef04f24c848a05011a61e20dc97b8053090e438413c80d1011203ac808485b800203bc00588c11126439489b80eb203e022442d48c1841208b4850848726e2417c894815702be230498d912ca0bf014c82f9255226942861168209112643948959143009e4282831c1ed2616109a82ec0892655406e5e9812f16211eee13c81ea8017002c3dd931120a11eee077800b209a459400080551126415c30b930308ca1eec990855b0c7a4cdc83185db0d5a186427d88ad08524aec25747bb81de002c82691652636411c116815720a9002e988916501de4174005838307020b1c959931b26420c34315c3970699002e0009165112603bc075862b001644a498d81572135002e00091651126417407780eb0c561eec000848707fe4acc98d800b253644d2005c1b9009e09e480d901d213e0224078802b0016034280dc21120351eee02780eb000244ac89b901f04f21afc044855b0bb64d543dd91550c324cda3ddc7bb01a14d562329302a1430c4c850462ba1ca437c8709011090e014c98182790d7e022423280d10a1a215431584aea60700dc208505da2ca4174116912925661cbc899505d800203bc4498209045a4d540279303228644d4243861720ba4caa981c00101de224c104822d26aa013c18990a1090e406e00080ef26aa013c18990a110ee1fb441c87eb25ee185c21480eb2606013c80d8089025e033a850d13704f21afc1fd90a0a6ab439487190df21c2014c981532b84f222928b2c0012622459482d88930876415a988c037240f017c1138084a2cb0004077920711264c44116804f01d64d6c99580892642216c21d8487225e459430b827909f603449aa842890b74c84027912b04f2216c8ab831d03de1fac97b80d122aa4cbe30c863aa643186c31d485b8c1618ea3ddc4af0f76216a903c00101de224c9889321009e481c9ad80eb26560224997843b090e44bc13c936510ed4cbe044804f22560c4c13c81e90fd64bdc40380d1093e4cba9b8c05321c6437c870821120bd4db627d9164a6bf43a427a90eaa4ab0c4c92a535d98e204e4649535ba27610ec89b534f994204e4639534d8af6179299fc61b268d002e97b800aa67b13dc27c9156a2ab12242439154a66713bc209489380c2224a995d01f0876408a903d321240e10ec89d8211225d4c9e2ec81a8a64b17442f25321a28610ec8a35311a1d210ec8724ec19d7e3b042c652f987520d3296ec7950fd903be01b80eea5874b748289255259e185c41b883b10b21fbc25682a903dd481e8959143042244da069c053261e20dc97b80cf01a6022413c901a81df017400080ef086202141048227045a44d489490552286185c0288279090e481a6d5c53b1b55481e0f587eb25ee034482ec08901d64072803c55b228d366e23284ac86974b3c95d84b085c7014413c81eb25f2034a077c05d000210c46cd834b0412089c07580ef05c6481c24388ad20a61afc1fd900720a63554361826b20ba093460e52078412481c1889255224e0fec6a65255a59e4186985820685c7415c895913700a209e435f925481df0174075834b044e0824218834f01de4b0c243841920a64acc98d83fb20c20c2c82382e319a14b0e1a592c326364c42981c6bf26054c4602e84310412089c07580ef25ba4c4495993138e5e4182988c22704120d3c35f930321364acc1fd830b22660b8c66653038c2e09e497dc3fb11194b0e959929b8e5e44fa077d057225644dc077805104f2127c92ac55b035e05341fd831121430ae495e81e89b37000402e8431010a03ac104822724aa42846cd84870e66416a6cdcd99225a14d40b28d9b118206bc97250a18862415c8959137203e014413c80892536428292ac00124aa10ec96e905b2276408c897848704f2022430b88a4a53703cc972814f03260c4406692f903d14956399915081df415c80f8089225644dc13c805101de034407992f7029e1fac18881e8a40f34741ad8d4ca14345440b290a0a25b4b7482d913b225e417e30b82791147228c96740efa26e415c89590a1203e06e413c80510056022406887b725ee1fac0f481eb062217c40a780ef0f2102ae055802091834b7484e9047213622de987861704f2228a458d22f0e2d22be30c9256915b121c242905e914b034497c81ea914720ec3f781ea91431894101462b8bb6156a21ac62b0869224e30e843491231854961488f8c4244b2445c059264d22260de925490ff1d14903487d80964c9243dc059262121e61ff930290ef016497d48498e7e4a6a0c4c1750311065e0bb8196833b05dc0ce474b8e6e) (ReplayFast.packedGroup 6 0x490c96191ec89bf0bf409041a789be436c04381a723da2284921803f009e400c226939326d114460b391d489bf22840d391ed010e188c21b804f2006058c8ff85112759069e450844b225a069c84782f70086076c93892d3011a09b20d3d12d009e400c26f90db010e186422588a103763da47b3801103ba0bbc17f82f7275a006c07c86d50c0619341d98293034e038a896c04f2006137c9d790daa0c7114431d44df810e2284225887d232200fc9c984df01e6185c02790030096457422581a10f1e4934279831120c5423e02181dc91430034225806322464cf40ee487d80ca228226fd1d5009e4e84801444b90fa010422584df2535112e43e844b2322013c801820f042a459c9c991d489bf21f48fe9375225a137c822887d0082013c801908f008e01e40ae81670052448c8ea923922cd44b63d192a510fa01042259191211e47f49ba930f23da1124999872d240913b62fc936a89bf423c0279003004a21f4020844b23224c6c8ff84df23da185c21f91fd090e4ae4107912c89bf21f498d80870c320104224841309be13b42be9261085e01ac29044ed90fa0104224841309da4cac04c848090fb013c80190db10fa4eba9d4c03b03b54dc616f81c690fb436c0279003004e112c8c8908f008e21f48b3820f26e247b430b91b70f761fb497f92c300f121f68db8229010e18640279003004e112c8c8908f008e084c9b891ed0c2e21f431d93878fda10e428b444b809e400c9c391d525d2448c9d4844aa76b1f840e553a9a70e475497493a8a76700fc9c953a9a246013c801931b27514ec611181dca75f05848ea53ad82aa448a9b1c06906664d8a9d5c03f060607729d4c15d23fd103e01e840e8a33146421b53a780861052943c091250d4e9639991fea74700ec076512da25a459a9d0c15b22454e7e40382b6a73b193411f539b8bfa1bd29ccc025008e01e29c5c043082548e60c780f324070bf408e4087809e400c91c91ed2586480c91c91ed236e45740439191114647f2043d203247247b4307804f2006021c8ae8f691ece01949cb916700524e2a9cbc0431d854e360209332a7174ae424291fca71311bc423885ca6ff18248aa5375809e400c220929ba63647fa91cc08700ce49b2761c223253503463088ec2810f46dc8ae9203009e400c847804704fa4e1c8ea9395272e1aa4952850d2716464430f8225271203440438089208a4e348f6806d2472080c196829b046a4dd40c78039018611948fe86b726fe01e425688590f4d4dd6847938723aa013c8019203236e4e5c354938b23224ba49ba5397a70e47549ca804f2006011c8ae87a300f24e3e0279003262647b49b890db26364e3c8ff5395809e400c0118029004e459c86d939384524e4617e81dca6cb4c6c9b2538f888247f29c6d31325f94e2e308887ca71312248fe5387809e400c0b3816123fe4c6c86d538580d649829bec611004a4df29bbc60f004a4dda9c1c45d0c9d4e061638346a6ff013c801843d26c247b29bec28126f701e49bcd2c503d54dde24292b8a2bb45740279003236e084c10e8219232247548b392e9007e4dd62259122a6e71874226863aa6e3013c801815502c6448c27191fea6db013c80192e909c64da68ea936582ce47fa9aac06925354cf6027900302b605548ea82fd21b54cae2248410a627013c80192c3887a47f28aec04f200644b48b38219236d44b6027900322ba47548969191042646da8aec04f200608748db512d8412013c80192e903ba448c17e844b82aa436a027c04f0896114c31e863b0c321b12027c04f045a4752027d2c323fa112c22b912d236e03a48479355009e089c8c8805126560224989404f81d2423c22580eb009e4574891404fa08a02248fe844b08ae4d548db92c3225a013c995919100be1eac0ab90daa58746dc7b48f67042e08448b3933d23214176028905ca25b112c22b860b225a4644113863aa25b112c22b86172259455601682492545112e961844b22a94d6e2b88520a2ab4b0c030935b22aa459c01a8084a6bf0f2c914535ba2aa08ac8b3530b80be0212961d1ed23fe4b0c21d91fca5874b0c8fe915522ce08ac22a91ed01d64c2a99ec22b006a017c94d530b890e46dc822808900a64cbc90152c381d2423a8aac0e923fa46dc99e91232616423c02e84552586121c244915523d94b0e22a805d23fe46dc93091ed087603bc9618bd0a6b303ac240533d81d64cf29aac48722594cf60e191b7208a09ac124845523fa4cf4030803723fe057c98891d4a67b04a48ff91ed0a4613dc21d8c34a62703ac8225311845a0212985c20b042e464497491d4a5ef13dc21d8426a587089c8c8529b8c3e4d8c10181dd2432076a92ac3a304d945960309368a2ab490c901512da3da018493048a38c2e016413d8485114543961488625249d09c6079827125c9228614888a0a1bf4d7c27b936ca1430fc41a34ec580ae3b1284dc1930365366e35f84ac84c309843248d9a8f5b1fd43d6405380a64bf413e9358a0bf0b1c18250578c52080a82ac2cf25a9413611e8602a08f13bc20a50198bee19da808c64d1b37023c11f4d31a67a439243bc21110ed22c631088b08017115400548c1832622de2ed81b290b7186436186369077174c2f247f18b4e17923f7c3f307651ede5bc812d1a61108e2d4874e83df188c21b4113904a)))) (q (q (ReplayFast.packedGroup 6 0x6040be80e31cf91836a22839d075e09b40509433018e50b42bc85810b16161c43f80231cae3894303821925461f7c354943f0c1a396402580d08c1b190472b86070046086495187df0c3e08949278e611cae06dc009839d0756010472983050c060b7c363895117ea1e34306868b1ce21c2c6064e559ca6055472a543f873a0ebc136818102fa50fc5cf5445806e0282a21c27d056d031ea168ecb018e2fde01b8e46818f39ac011821903921f8c3d88e6b0b1615e42408f4f08ce162c2c085790b0e06040be8bf7163e029c06380e31d05510630f8202a57b09ec308804b056e4af40f5543f84fa038c728542da87e50b4734543f84920934764543da87a09f413c8ee4a87b162c2c085790b0e39dc13d8e82a87306040be80e2a86f038c73c40a1873a0ebc136858b0af202847808e5d2866120475d824f0caa119c77c543382fe0604938495b82fe06044ad40a1a86e05fc0c080a104960934a18d2711cad4dee0c0817d01c609cc9bd495b8376008232ac17f0302256c01040a1a86e0e741d7826d2866162c0bf8579030249c401085fb12ba50e4240895b287a24e4a1a8083127210e40bd88d30c6625ac32a849b1cca38fc0008f2d014250c2a1ec455287750ec10582191c5d50ee75c82131c5950e62c58579287150de1ce83af04da50cc2c5817f0af206047348ee1004206ec7648249041624e44ae9437287312042085437873a0ebc136858b0af250dc240895aa86f18cc4b5849b1e9150d62248432a86705fc0c081bd004150c602692bea85f05fc0c0894d004150b61258e56a85704bc0cc48498b5e0f3c42454298146062aa13c699086550963338602a82712642c980a30316400ca095423903220b2a10c745283f192c2c6541d837e06f414a541b8b2e4642a0cc13d02860082a0bc5230a4e12fc2ae541584760a6aa09c59327a550463328602a81f1bac301540d8bf21bd2a05c79b10d950269c68413017f02fc0c8425b8b0615f4290425584b60e2412a540784920bb2a02c24b05d9500e0f88298a803191c23153ff87aa1d4a9fec5090b194f5e2db93d684af0ee41518256a6d30e6c1cb81f326d14fee0338526a7f315ac269429d8baa1d9214cc29d07460a6212bc23304ad4fde25b8824a7eb1a6c9f853f38ba24fc61fb9258850f032c347828688df026423753ef8c5208029f6c4c701f548262e683ed0e0a48229f5c89d086a0d129f4c3bf038a0db4176480181960a1c4008492a7cf4e6c33d53e584860b9a904c1390eba48240cf53e3813209623ffc7ff050d4f863c98817063d1ffe3ed87fea7bf078c141522da7b248b40c653dd83e20a5a9edc233054a095a9ecc65d0b3e1d2a9ebc3d524754f561c582eaa7a7116c23753d1896e14b428053cf83f64b9a9e6c79510e94f2e3348602a79316a41e985d107e648ec3b292590cda4dd29d0c3d327414f0e05993c2a78f073c18253c58c3e18d29e1c0ad00414f060e7822ea77f0b1c18453bd8afa120245dc23501c5208e41188baa7771be439a53b98b0612029dbc5a90ea54ebe22d8468a75b0f942e381390e02067c19093a590321f5a9d0c5a923fd4e563128200a7271a6c1fb8297271f019414d53758c424a229b5c1fb26d3036c14a53658fa22192989c5cb0196067a961c1dd04cd498e0e78306a48712fc28f521188b6124a902c065004147fe338923aa3db19cc05d826ca3ab0c0437b51b7a4b6124a313c627085d46460828188a2cf0ea4134515d90c6134226ec4dd0b1944b620c8504a24704cc19050ef821a063286dc0dd0535411630f8200900320044295003908e1f32627c4630b19224e3e487be911717f433b41d7807e075a288c1f10529113e6278dbd01462b9a225c06b08610156225805500b2015c7ce405588963efc02a8fa288970124025804d21dd069e01a81da810f113c449404f8896013c801915d26d24e3c4458087208a44b48db4087810e436c82285110c124e349024087834e144494f8086834f46dc82281a722ba013c80186ad271e4da444580790f4e201c15d82492485069e043844b0a2222848f681a72246475411291910c2e46dc9c7904511164da48ae804f200601e43d287a324ce1aa410381eb06220a8c93181c6a247013c0b09002a08b069c8b3822923aa013c801904502c2436a822c1a70452475402793652005222e043844b0a2222848f681a7009e400c0118029004e00949ca916721b641148ea81bb04464c6c0469313232247fc445912323fb018c908451188724da48ae804f200647f403c845123fe013c80193950a2147f622491ed0f461aa49ba92a523fa11448ff843926d2069c8ae844b26d6475411291910c2e081c97b92c2a6eb4da48ae844b010e09cc148919126db185c0f5536b88a24e92961c4272586448a921d24320894afe95f9154a5870c4427992c2a6d3013c801804900960134891919126da47b299ed39d07654cce03290e4a58706848a2c063228a054a3c7c0630f1d4a6e0998206834f021c22581a724731124450452587f217643b241a7834e114491c41a7a3da021c225887d2322185c9c7804f2006069c8b38029009645748ff80790f461aa49528207084e3b1418884f322461494225524381ce112a91cd32f010d44b603c87a524ce455407390449ed317443b248a180ce490a0d3c087009e400c45081a70872) (ReplayFast.packedGroup 6 0x89497487a91d4a21e4766487f809a50ec757468b80921e8c95280c70492090401280a124da0874345887f26ee50cc76586c326de256c757ceb9261e185c9bd8e7492b718640bf8181037a0084203863490ff09240bf818124e23afa345d26d009a3afc4ad803f28910126063824924da1a2c026804b00923b5c75f8eaf12b64ba401f887ea893058474c468b818e0924012926d00f2084c10e868b1dae3afc78792e92766511e75781551d311a2e06382af043a084c12480a102fe060434584ad10aa4a94212860f24e23ae476594471d791a2e0638213049205fc0c08485090e49c475c8ecb0d160a4473a4f1f9d963c7c9d98ea2a88f089442d543f8af21604a1cc5e5286f05ec0be81b2a85b38a410482251c6e4dc43f1880707f60aea99bc0411d394c7e74e81611e29281672c8ee51dae281473b53178432087475e52b7844a18da91cc029004a395a762c04d256e17aa746c6190d4139c6111863697ab17f433e4a058112123402948cb880e00820dac04125dd054e32292c6826f075413340c782fe06040638021026e3bec1ce83af0376099c0638e5d1df206ec75d802d1eca0e740bd83ab26361144746841309ce3c24186860905ca236c4a7809b20c6232c0bd88db037a3b3c0dd8ebb036a082473881cb1c661f940748e7901fe01443ca41379cba06ec75d802d018e3d940508bd50412281421c844908aa3bd4719804d02a604da502c1bb073a0ebc1338e5d0c6a3be4294817b0b020e942bc86c30bca49642ee88f512ce2924051876b140a19bc5224bd58a522f5471980c71eca4cda0a9c1bd1d9e016430b81bb1d7605fc0be86a9254a3b1498b84271d523c2c2798153066e0c44777820d040d2f5672e81bb1d7600b40de8ecf00e2083c0258bd5087203b422489511de93d960bf8181263d392e14b80e2912f17dc33e40c7804602841ce83ab008600dc0208ebb1c663a34063889708a2392c77c8e711d9e18d431d82251dde0c147b284e70dee3d9e337840c9ecb1cbc7844f518d8618d2738c04b1ce23bd430b843d2572121c9bd8e789ce3138c0aa8ea89c973a3471983af074a06040be860b0c32187c30e8f051d9e0a5c77a804b02aa3aa472584f325ea0c4410387ed107210a424694369c9705fc0be814a97ab3bec2c085790bca3be42ee844117a9031e104821b041e3bbc76792e90c3e3aa483181591df5028605080c7112e010c02084511cba3c0475d824f1d1a0e741d7826d0b1615e41d584811df2103423384e71e120c341728c02912f00dc71980411d1a058c77d40c78142031c0118043006e0104a168ec91c863a8410c88971c96058c7ac802302aa3acc2718f35009a01e421e8f489c9708643d292672546071c30482d51eca392c0b18f589c970e74273840d0eaa1bda44bc0371c86010c764821900823a840118409112e1e943d19267254a4a8c0e3860905aa3d9422484511e6a3d642f586f50d963d9a44bc43900f2058c0268f59088e3cd23d8c17b0a17142c61e40c7814200dc063450b820e2a02063c0c70142142ca1f8e41049a0e741d7826d0b1616042bc84811c7e119c2f285dd1881031e05080c70a1650fc126858b0af200dc2408e3f0d7a119c738860708a21ec43f188970cc6103427387491c951ec60e181c9041250ec312863a8a1705fc0c092710a16399435e80710142008ca168e570c0e08643d8942d2546395a5fbc04d030205f407182911cb2084c4a8c61726f51ec63f18807056e09cca1c80ec8a17093406380a100460e741d7826d0b1605ec2bc83ab12a2070c0db8607043245543ef8bf70902142c1ff804d257e10f47a88041061a3a741728a791806027407f878a8a172fdc10c860722aa1f8c44b824d00e2008c3d8843901da22847968f3d0d7a119c28547b18432181c8aa87e525fe1f8c3d8824d257e4e6400480a708ce39f491c8f2c97ef086430391550fc6201c3d88897049a008c5fb80a700124afc21c8619049a18d43568663288b1dfc15d4e879d0e3cb42208f309d0f10f421f8f4497ef0864303802308ce01045fb843908924afc0268f2c97ef119c232840d09ce3a740b18f4492a3031c0bf818112a249c41268071073a0ebc136858b0af22fdc240800101da1af46218633114230bc21e8ebe97ef119c000495192a20934038839d075e09b42c58579286650ec240800108ce2e8a4a8c0c70d8e06040be829101c51b1e03880ec818f02841d783a5018e0a5c4a88bf70432010c3634bf792a208241d783a5018e0a5c14d85810b0e02841ce826d17ee3a1c712824d1ce2085c71b861f25d21ea47158e4d0c764d842288e3b0a3e38fc27d848518953a1e1d783a5018e03a414d4bf781d2391a4a8c0c704e602844a88bf71d0e50fe01b8e249d0f1ac412682b7100a499c0e48e71808600dc7164951875e0e94063829704e602840119433285a1b1c30392a30fc6201c35d82b690ff3a640b08f0e8d8f0104743860d82fe05f40b081551d7a3a941998148818f02841ce83af04da50cca1680c70d6251143068e2d0d161b1c95e8eb88d8f50cca22860d0d1638b41ce83af04da0284063942d0d8e089475e81610f1b010474346c7830205f45cf827d01c639d2306d44528661834345c209288250ea306c60d073a0ebc13680a12866031c320942d0d62181c0e487e3112e197c23388072886)) (q (ReplayFast.packedGroup 6 0x1ab415d8e3f090248ec233877f18891ee6004800d1c661ebc7138065073a0ebc383826d0ede390c712824d00ce38ec71780631c5605f458581db1c5a07243ef86a9025a081a3b7c20903b650ea383ce330e0e1dbc35a8e468edf00243d7887f1c4d1c1e00487af1c4e019c71d80651c5e185c0318e251c660114006876f129a09243838e2d045238dc43d8e2f1c66391c13d92fa8edf38bc71d8e33001a0ebc2c083a5041250ec0ed885b1c8e0a5c13d87b90c364c8431b84390ce238fc92c848519520d2c3b78ca6929b00243d78e2700ca38bc71980451196391c43fc61910fd21ee3d8843910f5232e13d934301a121ee71f80090f5e389c0318e2b00ca38bc0338e3b1c6621ec4518e4d1c8e186c43fc6c30c8a036c35248098c42049a3dcce2b1c5e38ec2c083a50756161c726834d0a4e13ec18e8c748e0f090438347af818a03b2383c24903b638b2052c17f02f6009c91c92031ca5002600480a5037a1eba063d39f0fc5029638383af018e02841d28295014a50f43c6c64524e50296063878d074a0ebc14a80a5073a50cc13380090f7217ec4a6824926ce3afa3dcc0090f5f05fc0c0803700411e361d283af052a0294a198009018e398c72c8e511cae082c13c817f030200dc7b280210866020c49d40a5a866029400480c7075e05fc1d281810e0e0a543c68e591ca2395c105848704f22ebc4bd807f00411e361d78707073a50cc13380a50012031c05083a5075e0a540bf8181006e3d9401085ff269650f44a6897b049222b2383c0e900110296004817f030202940dd80350041029676d8e650012031c1d7839d074a099c0008249041603a414a8e7d04f22e7c03f942e80130ebc1d2818102fa0294004895a8cab038c0764009801238fc936887f018e39941d7817f073a06040de943304ce19541129059263d195600082491e5a195430f81bd02fe16042c3818100421c1c97487a90a4e3ac47aa84fb174d1c1e0008f2d009a3c543dc824900f21e949339371266d195610c821d00023c549d992e9089f3a740aa8eb0814b002471f80a1018e1b0c0528209042621e476d40a5814a0284322926d0d86186435280091c7e3cb4026887f075e0e94227829512a23b6a227c0a10c8a1b0c30c86a5052203b2052c0a108721ec2024c2130c2e4ae2004c049119621fc227849b092e031c232926d0142162c1d7817f073a16041d285790b0e06040be927104ce4dbc32a87071d823ce410c82490f1a122440288091cf61ebc93392ff01c6071c03c8297001206f40528021020a010474c47078b1616042bc8587030205f40268485090e3b2c74182190492038c03c82730e0d195632a8e6290ff05fc0c092712471113e465926d089e398c21e80c710fe183c7358bf701d921fe95c82130432087472c8e571cc24ecc9748e54889f232c01280c70092119493680a1075e05fc1ce817b030249c4133936f10fe113c35b84a51d963ce410c804d2572179c95f487f88ca4dbc0c0817f24e2162c2c085790b0e21fc7608f39043209243c68ba512d620143198e8724ce10348aa84e7174521fe232936f074a160492c818102fe49c40bd843d12d609240518ecb10fe2bac3ad820928764c5c3d48ecc92d706040bf92710b0215e44ae8c31004218cc2288409174a17946248219189a14f476348cb80921194063926d01420ebc0bf839d0b020e940c0817d1c4a38ec93882671c5a4dbc01682491c8e1adc242895d004203b492c804101c6314c71482970eb6232ca168e4d042e1ea471b404982fe0604024896b24e238b24b5c0c7009238949368e3b01420ebc1ce85810b0e070c124826712d6082410b943b1c6e4ba43d48e2b0a4e393427d885b18961214723496b873a0ebc0e18267009238940638249014249b40bf817b119638a44b586c30c324dbc0208635080a047a4b5ce3b02fe0604723848512ba4162465c39d075e070c1338e25018e0924016926d1c760e940c0817d01fa232c72386b7090a2e94a16895b9c9603b2465c39d075e070c1338e25018e0924050817f03021b0c30c936f0c6a101c4b5802080930284063926d0b1605fc2c085790b0e06040248439087a3a1c731931b24e23a647608219049218343c68f390f631b0c94f478d830205f435b9443056e4c7473d460d804a2014054c7af24ce02a408281c68093031c936817f03020124731860d043250c232ac4851cd518360bf81812862013405080c7075e0e740e1802904ce01e43d187a7254a21643458e6b0d864dbc4ad8e59261e185c9bd8e5080930124063860d04320e741d781c304ce1e34936817b17422a0432a8c2f01da01042048c3d0f62232c74c4ba1873a0ebc0e18267018e05fc0c08ba100422564319896b8d7e25aa5d1c6091e792e861ce83af0386099c063926d02f60104203840b14fe30cc07688cb020e3a62465c219004a06040be804d26ee4afc03c85e70f4a499c0e380e326f604347448ea303e243923c6c17f030224e45d188cb17411836063926d0142162c1d7817f073a16042bc8587030250cc1338ec110fe50ec0de860d0f1a008243fc04d004a4ddc03c8ecb0f461b0c9b792a512b621fa757c581074a1b0c92c8f6b267e3db243cc61f0c6d1a2e35b84850959012601280c724da05fc0c0824900921e8c952868b24e2162c2c085790b0e3b0475e804d10fe) (q (ReplayFast.packedGroup 6 0x1a9243bc61101a207ac1408e78819b019c07640a59cfa3ac47328edb014a009404482790199029603c939901490d2e76d82791cf90806050803184122f440e5800900621c1c100887706950806100820917a2072c4049352840328145e882090396002400681db03ba00c438381bb0756161c1008f0b043a084c7938ee905fe187c5e94a05806208245e881cb0e0e0024034806b00c6216c03b8ba1001201143dc82131cba39e41408089268a3bd23dcca051d9d08061048bd1039600c438383a50756080430f834d07020d2a100c201287d0d2e1a587b91d9d0d2e10982151ddd08065e882090396002400681db03ba00c438383af0b020e941d58bf7068e080431b885b0c761ab414b9259174210e4226875b17460d2c6544201875e0e94032820110b60a6a5fbc1bb0756161c17f8bd38daa4f2c31b41cb8076072a5e8c031041216041d2858712f62f447198e2d042e38dc9748e2b10b6391c5e992591c7e39343ad8bf926e638ec2938bf697f339343938e4097a300c44bd820917a23aec98b92e90b020e9442d8bd31d964964766875b17f24dcc3938ec697f33b340008ecb1d4a162c2c085790b0e149c7608bf789f612146f64bd18412086c10c8eef10b62f445e9c3af074a453c9c787a897a30e942c0885b24b23c2c974861f256e18ec3618f050eb62f4422687271df52f467828f0b1d5216042c38ef50a4e2d9c27d8dec92f750ec7678ebb041e38ca4adc75b1bd920c66b787771bed1dbe389834c8573189495741cb84ca076a072c0e5001100c610480310882017c02e8ea71d52082c75281cb034d00c615c800d00620022363c17f030217fc010444181d6002215cc2b90412110422a8084888304a410483af0b020e942c3805b00be018414a845510b64c84293800b0a1a082ca1e8edb1cee3b5c774897b088114362c081290b0e149c1d283af052a3be473c8ef51d9e3c14785897b0502110627d8ca0857308240e581da83d3188435241cb88aa4c0c339863c814302847a440cd819a1e8a0b9c831254502860b980a101d639a20b9ce43088206040508e69007a05ec1d7850d073a09a406184651d923c0410c86c71d02011c0148e2302e60e9403c87a50f461e9c93386a9100e21643b78f350d7e12cc4528ee1052a1eec13c85e703d20ae415b844903960afc1dc83db04862a4c10285970f8e062a452c17f030206f403680208edf143476480291e0208643638e81008e01e43d3885903020284734803d02f60ebc1ce8269018611942438d9a8a1b05fc0c092710a1a3acc5e88f008a1b229479a850d0ede3b8409486c71d02256c7804bd1914a3cd4286876f1dc2018c02e8e811c86084c077495b875e0e94062848704f201bc14a807d191d22960358eb300ce3a040308e430a1a1dbc77083af074a2294780829504f2084c5d6844702ba3d62452c50d0ede3acc7408ee1075e0e941d5844904523c0414a8f1d068609e41898c708a1b256c7218441888214347ac8eb3263622924adc439014239a401d822b03b602ec981476fa866017c0348eb31c861dbc9d988a582aa3a82363c0a101ce39a2050c09901423a044ad8bd10d8e390c45282131e012f4677080650011256e3638e4301322f42452c6c71c86012c01280a11d02162c2bc8099090201e43d186a9254a256c452841092b705f422484511e6a3d6430b820725ee109c0f583111d6613cc13991448d8f0284740809912b5028604c86c71c862f4c2438f3500c202825e9cbd31dc203142c58579013212041d7839d02f60e941368f01052a09e454a8c9b01462fe25e9c6c71c86026402f80a08d8f031404c86c697a3162c2bc8481087a3cd499588a5801a0282286c43d08823cd42718f58826b0a043088489114903360dc850d0d5207ac0f480cd0be204d43c54ba78b9a06724adc05b0141253603280e290f71ddc5f6480992b600240318065074a0eac4048439129920264ad880900120194033805b0e0e018c062887b0c5a2e9a5e0cef91e9e2ebe0688eda974f05ec2c0857902fa06cc83185e4974b16041d2925886970d2c6b94ba396ce084c76d84851dad2d9e77c84851de90d2e15387891df23bd4767848506952c4609c8ba290f716041d783a5052e0eac2c3817d264249641a68527162221ec5d08b67165a31c4649935d17471c1475b4b6782fa1a3c6a68b671b32347415381391d512e8678282131dc92c465d68b1117a22f645e08bd30d1e48225cfc96b12f712242438f3892d7162c2c085790b0e39f474184851cf5256e004895b00be03b24adc0ed001201741d283ab00fa2536990834d07012026004800d101250fc076943700fa25341c14951890e2eba4a6c94d12a2104a404c5810af250e4004806500c600640068645073a0e941d58383129a50dc4a884150ce60e040ed834d10120c324a8c39d075615542738411061a19cc0ed494d82fe05ec98a487fa52a1aaa43dcc991ab20a9c76781e31a4921de03280ec8fd7201ca2247b9843a3b4a3d7c43d26ed1dbe0ad8f1c8e0f002400683af073a38cc3d78e2700ce01940318e3b1c5e38ac383826d0ede1ee443f82291c6e21dc43d87ea90ff00240068e330f5e389c032839d075e1c1c136876f1c86389471681c90fc621ee403887b1c4a390c126858b0af238fc24086bd08ce310a43dce251c8609342c5839d0af2) (ReplayFast.packedGroup 6 0x41c1e4818892a307c497348a58ba20fcc3b247b9881a16d4a0447b1a356057487b47a78d364a5a398d28d03351c1e1d1839704d117ce2e3812f033514461f785108bcf116c2cc856e8a2f0ea41cc81cf04d1023614b829b011a4812286c3cb22ce0c1a23dc5a303150d2e339826c864b01048738412864719d43aa42b98efa355a10fc3f70d361d8a100c3f9264d049623a847b0b1903c6192838b064503be2e5925d033103960209046819b3dfc1058f7c814b414c832820f1f0101862a6854b1b5501260068432808b018c07140038142000c022870700924c1471d4049808a000c71f80611c4e01247208e330e0e0804050817f0b02161c0c0817d082e121c21d80ef1c5e06f401e92ad004201a4715851f09ee2de45ee863303ee07cc9a7827304fa09e472382b91c5d018600180cd008b011402d80e4808b0e941d780490882017c14a807b00c208040228f311df639fc76e827912a23d12022c0a50882017c03d805d00c216042c380490a3e0e941d782950872080405092ad008a3cb40788eb109ee2ec2022c04508720804050843b1cf6398c76b80890f6204d479c40a58092080422083af0b020e942c3817d00c201f402f805d00f60a5428f8bad20363aa475382791ce50126052804900c21102052c0a5088e0122078c34b1df101262288048819b039c38340538c3e4ada024c04900a6029403d863c814b000c05092ad0e0d014e05280a08093000c10080a1075e16041d283ab0b0e1b0c92c80530c3e186c317829700920024383805b00ba149c1a680cd287a143475440cd82fa2c345da8bb116222eaa029c0a100a60296956800880a7028495680030e0e01ec31d40038006014c74380a10006014c21c8071255a4c6c00480ed00c6113c21e944680a701c402980cd0011014e001843900934ab405040038006145c62580a10092014c79680a50f723afc01480f11e721adc0de8201014205fc0bd818108fe0084061804500ca090403c8e7b0f4e09f49cf40f181420124052861f037a1914361847f0bcd029600180530092312c05080a5038630c2052c05300063b5c0258517009202841008ebf005201e43d186a901a23ce432286c30c32039c1d783a52541014e0249305014101260388009019a08046258517000600240298049008a006405080711cc6009403c87a30d5203b40328ed701a23ce432286c30c32179a029c0451e5a229403580671d6202940ad8f1480931194004807100a6033400480450006145c10080a11cc61ec401280790f461e9c35488590091014e2328009008a000c28b8201089211447318f31004a01e43d388590d7e087a024c0451e721adc06884ad1dae01945cf4003989605fc0bd8049004a009c00192391ca64c6c9d98e671cc203c4092830300a503c60018049004a009c729931b1cce48e49d98e6109de014e3988e6e8007028462580490052000c28b820101e2000423f80e7185e03bc24380531d723b2c0de861f0c8a1b0c2f3c6a10bce19da078c0a1189605ec0c08bf6809303c4024804d082e145c6258201014217cc3dc80e700f21e8c9528a0512d62e7c97e8f4e940b01341008079014205ec0c08c4904822f4a3dcc223039517ce0738b67082e4ae44b58b9f17823b6a078c0490142191436180f10cee02ec33c40f18c320284361864500920ebc1d280f10d4a039c963829481e3186436186450c022e82024c0a10012006402486450d8618645d080f08bcf19145d140f18012028402480f100ca186432286c3009a080403c87a7100e1e8c3548517075e0e7433c824104ce1a9413982b526da216c11483fb1da503c630c86450d860ebc1d292a110b618643618645140a0022024c04d040201e43d186a90f4a00241ff85170b1616042bc858700921ee40348baf0bce17cc3078e6b1d063ad495f80890f2203c40ad8f1e975f162c2c085790b0e4ae45d78e83090e3d3a5d7c485091a39f2024c04d00f21e8c354800900ca01245e88485175d2f4602680790f464a94004806516ce109c03186a91dca4a6c75a4b678c1e185c77247b9882e1ee4a1e936c8093012495c860f1dc921de0f982948a2f028428b8f050c322d9c7a8451781422fe428b8ef510ee08043078bd097f300945fc8e5c96cf114477c80a10a2e3bd443b804d04020e742bc8efb16ce002472e8019004a4ddc03c8ec51e0a1e9c78586450d86186442c92890bba19dc23284ab090e1a9406d8e7896cf3be40508c4b0a2e3bd443b804d00e208040bd818117f211fc061824104ca3aec03c8ec50f4a1e8c7859267254a186c95185e70c124bdc95c84271e123aa45b384f30d963c149298eaf0c6e1914963822e90ef10f477c45178a2e10e46cd80671cf2312c4528ecf0096080405087b11e0a4c1472e8089026a3be228bcd9b00ce39e462588a51d9e012c10080a11b323bec22687b11e0a4df443b8e5d0fda2fe428b4d999b3601ac6cc4d9b81424c140044d9982ba3aa2625c00d007a0022624c7a50f46499c95284250bce183c9518eca9887039c0044ba1873a15e45d086a09783012c0f080790f461aa495280d117824c3c79c4bf982f606045fc4c318b1605ec2c085790b0e06045fb8ec0985f05ec0c08bf71ce92fe601180291d762fde23f826501852f4e23f80c297a32d9c95c4ba3873a15e45d0d2890b020e943b24a0583e6))))) (q (q (q (ReplayFast.packedGroup 6 0x35129ecc12f02d94f3e3bb8d04a79b1f240c24ed78f0e34023d6c7591efd1b8e36b87ac8db70fcc76b45f58db61b8c2fa53a58dca0baa851c61d0c053a9e3bb8b028f5b19443a742d987e2428a128c2df05b21eb412842d7877e0b5a5bcd3db1d4e2de29cfc811103d4e7616d8250a5bb016496e8bb0a4a7494c3e54093851a024a9ccc7c70f96081440893e485af1f1c3e682050fea0e4416b82508f8b1f14409424384860e529c7c3df07f94df616683b290674ddc419537b901e0ba29bbd42307f94dd61e0859d021a0622617c3e5185d4dce3e5881105cd4dc60998caea6db04e42e38321274a066a9b3c23104090d4e1a98cc506ca34521a9c35306b2334a9aed23505d53c7e2d183c91e3e11ea9aac26d04d200ec0ee53538dfe1c047084df78d3a37da9a7c14104014d2e3bb8d44a68b003408f533780820c1299ac309007e0c1a91cc18f24714cae2e683ed03354c9e1e786ef0b5e1d5a5d3c3ed174d4c7e1b183751a29368e2a685451b4520be417816ea63b17e431b53179d0234541af8bc8a62b3e0c2438fd8a61f0f6c1fe53058a7235fa97fc133025a2e2a97ec5fd0bee1c7297dc7c10fad4bde314871ca5cf06fc0de8296a5bf07ec9e7806305314afe8cc9135049e409a95cc3cd1c46046491c52b783b60c120fac1f505314a863a293348cf317dc33c5273828204ec0104e478e86391a75fc03900760c2a754cebf1d523622937c5ad24dd024e049939ca46748cc939529ba4564a6a6fdc5451bf54a6e2db93d71ed6191494b528d8b661d543358f6a9d4b04a475240bf8b6a0f3405f52739c3a1ddc6c452338ed648ca891c701224549c625f84f10aa24ab2936c4c70b1939fe3778e7e850b078414252638fae494e3e0816ca49f03f490e5239a7520c12919c77f1b1531261638c48a42708cc8504e619cc239fa7a4c5c70a5e3d22904d2951c1948163ed839482d31f5c3e08168a40723243ae51918a8613448b3c56b08d141ce839824f20a545562d9866f0ead07960f381e52799453e0318148a28b187c92750e78bae06a27bfcec11efd43962ce81070a8a1362851c5d7028a06a2850c6870ffd419638084b70a5a04e428050599d4e094278fc7d11e3d080e10183469da71a4c769504d825205b2760c7771d813c2e30c8f0aa08f1c0425b87318b8e1cc2449c89302e13e062ce8f80a03716741dd8f81820e06227bfcf591b0d3df61d482f504d13db612f83069ed714949ba92969ecb0dd41bb8bc884cb0f2c181826503213d663b98d8a9eab041c90e4f51882a4e9c01e82669e4f3c9c3eb4f4f8792484a7a4c4b70e613ce62ea93f09e6b0b1c1a14f278f8205ba716c05d1c593c7e45e874a9e3b3bcc76882151c693c2e30d87689e13078c1b091689e0b0ea413342038c52019410144cb89961632780c8150f8d3bee02e814e9df321843df4ef581fa0c32731c3f71cc53bbe09482009dd304b41904e238b62388a772c12906993b862e692929dbb08e41344ebf8efe3afa444c5d907f2222275cceb91a853b6e1d4830c9daf1c4c3b44663879e3aea330d139030917a633185e90cc1145e33885169da7199c9c14ecf8df21a043ae4ecd839e09aa731c69f0d3a398a765c1cf1d9319cc1354ec78f0e2e4a762c67127ad39d63c38cb69113222473a8e249d831e1c70d4ebf8f0e386275dc66f0ea93ae65f581e319713ade20c853723453ad60e08e649d6707f49194eb18ae24ef2757c74504720eca72ec17724161fe472e820481c305fc164921481bf038406f4ea98ef6361a05fc115017d095e12b8ea78fea1f32752c0c504013a061b98e809d4746643a4919c9d4301a41014e9d8de20c22744c10f022a0082743c6f106153a0e2e592929d030d745e14e7f879a4b7a73ed20d033939e6322826885e70f2c1d482f304cd2226851888900ca080273bc82924164a446f74e75a666222403481a89ce704cc0b640c180720302737c3a907360ebc72840df81be0082735cd3b025e2d3a734c2cb0da9399e1838309007e076a417c7c5105d290652086029ccb0b240104e63879648549158e618596180a3ffd29107d21ffa72ec2830632065a72cc45b1ad9395e0e5830c9b571c446d54e55879a05ec1638e5387ee1d04388870b1ca348ac82683b29c9b0f7c1ed8b4e9c970f7472547a980ca1ea2725c3db18ed391e16583b29c8704e40cb4e41876648ac11c86029c7f48341fe4e3b807a1052719c01b029d38be36886029c5b016c1004e2b812608fa714c1d504d50bbe17783b29c4f1a04712c5d907f21da2711c119032137de34f86029b571c2c3014d9b87be06726ccc69d2705312e3d38b4098930fc41d94c318fba179a617c1390b8e066a5fcc3cb039e145c186482784761442142c68105091fde41387f697ef0b1c8504bdd846a09a209ac6950d32180a028c0510269158e2b193f897a70f14a094bd1887e3b125e0c22326a91eee2e3942a8e7b0f048c8473b8796498a017c02f26e11b2602887ba897b100c25e46438e761b220bcc73d0c85022e0bc808a976b0f145bc447b879211ea5d8c05926d914663118518975f01749724bad878e4f625d5c04303b52e8e2db93fe834f08ac0d3443588aa4c0a036c06d08692e8602181de973f0fdc34f81f524652de62d0942896cf168489c9428962349a49568266940b045c0c8496b8b36) (ReplayFast.packedGroup 6 0x18f41a593a9073e0ec48f6434b875a2eac1d8839f069532f60dc92dc98f706ec77943ad84460eb2465c4e9299520e631487168bd732f43bb8c88875b08a41d6443f8d62232a1d6c8390bd60e9c1d695070c5e186c3188619068a10fc3a08c7b1a4a1dcc6904c7b8e7e0d7463ccd550ef6355a21fc3ad074e0d140dd8ef30afe16149c5843f1e86542c28e87251c7110fe21f8c7909ce1ca43978f7098f31ca47b04c75a0c24b3241cc5eb045606ec7798e3d2a0e38c430b80591c6a08241d883a70e820eb4317861b0c320d1472782971c924b4418a827b0fda31e463a8c7b107213cc34184289de71d143a190a29c73139c79f45ebaa0e17ac30e8f108bd7541c1158e390412105c30d86310c323bcc795938b2a121fb441c85eb1e36139c3908f24aa170ec41d382970e823bdc76c8f3b062a09ec63acc750dfa31eaa84ced51e42034478880591da9541e3a287430376180a951c24b2545408e1259022aa0b0f7c1db82bf07fa09fc41455038b9a0fac948868f0fb6480aa80c10724a63e02a7fc6730d89484e06592129cc71d0473154fd825a4a4c1aa9262a9f70f2c90a8eaf0d4953e635b88caa9ef012c1098078a59b185c96654f5883235c28e4c001239253ce17290ba913b0e5c1cc889d00da0d0aa78c1c506d644d29a2c017268953be05d826a9ff73fdc3a48ffaa9db061ca75c8510bbd1f9e2c885bb0fce4872a74c5ab0321483e2d2854f241d539e7a7933b0335539639e933b0be5538e1fb8762a9c3187421753838cd64e0a8dbc0cb236d428606590a0a9bf0194a2054dd87da067aa5ec6fd0a0941962e39064a85b0eeca5e4e4387ca390a6ccc23d1b31506e1e0941a8a330b44a16406b80d61462a6dc3af000619441ce826ca5cf00a4000408da5ce0232138c06304e1224602c889096cf0f145b353eb80d64faaa6cc409019e0082a15c17f285546ce7e184caa31f5364061506ba31e41ac845827b20e1463e8c791b322d9536600d811ea9af0f140c554d5872e0d1aa5ec3c52979534e00a800d018553465da8c0ea99f3f3c107916aa99b16fc2e085bb1721532e2738308a9930f7c2f954c7a9020d1aa62c03d0821530e23f8e3a8b07160c2ba84f0a1a70f3c3ab500da1a6093480640f581ea047aa60c20b04323f02a5ac1bb296952fe2db8756a97b0f246154e23879a388a067c4c3019d525e1659496989305f462454bb8ce24c9a446c27b111952e601e8412a96f0eec0c554b5837e09a2a59c5930b223572a58c7751ab152be1258249208108567e7821522d552b6094851e911b184444654ab8b2a16446bd54a983a6010418554a7820e05b27bec3cb1ef952961e282ad16cd528e1e7940f0ead132e89d916d041e3f42164c2c909955286337841489970eb416584caa25f0f3475a8309060e06ec7444fc3a25e3f0c1058fb4a25f0864109912ea92b06eca4a549fa4d20c2aa4ecc2f13a9526e05a8020819f0b240675499829a03eaa4bc6ed25a91396376830c89bb139426e4e4187963902a4ac1bd045d524e3e48bb4a05b0e841cb830c96172c2c816549187760ee41de8a8c85ef1f4c0cd42ef85ee0bba3f7c741058e1fbaa47c3a907360c32a46c5330a7a35d2a45c5950b263592a44d20b2525521e1e6817b1ccb48ac73283b2a31f09f413c918ea3670a048d954858bf21bc2816cb0f16560a8458d4b17a05a093c89d4b0da32e45e413d91ce96172c5c58682a316152c5e15382ad162d520ea3e8fd102c242caa40c3090d963a72a3fd0f91fa2055485947b18f623f3aa3ed1971f9a058c857547b8546465a719c0151c6509fe1f4817704fd4a361fc928ca8f30f841ef8b9696f3028c32c8b78a73305d4086939926e951de1f485f285a705f416981a8a6a34d449eb54758b5e4a3c3a954738a7651c609792630be54d76372935c84ff482c40a8205032e09fc18f52ff825e3c9a735d2ff1cd551862db92889dd30f94774543ba8c250ec68154618dc25182169c2d307654cf600d82cd26790d4e1a98bc317760d445e4529b87f205ec3a083d5253551be19b837e85a70cec169546d86de0dd4669483387b620ca717ce2f0b1951ae0e0801f0032052c1a6528d82fa1d04915928c85a703dc36982d2a8d30afc9b6c3e526d90b5e1e082d6a1df07145e442d78b3a43ba128c17505ae09440c64a058b620f4405e8a04a8cf06449d58266a8cb171425b85e71ad9504e0829412a8c7175c98354618dbe33da0b4c1690335517e15f935ca8bb0edc175545b848a0b9aa2cc4c50b1909d613a831ea8af042490e54559dc21bfc774c7d710323ba2a29c233077e1e4a774c2bf06aa3ba2a28c07102dd513e1e1874aa61b17e4986544d8ad24a4aa25c80f05d551261aa82eaa88f1fcc3c982dd04a551163678df6a8870f4c1d9483386a220ca9aec3c126ba4dd2a1fc09508c53dae1fc874102fa48ac7b5923aa87b0d541904f6b8cda3daa31fc5ad0c7d50ee3728e02a87302641334e738a7639ca409c3c102ea203440982050f3a159439e539f820a0f040ba937305ce15949cf5437a46a1cf29b9c3c1020a4dcc39e5433a866334c1ae8cc4a8670da41ab8d14a86303f4173542f859e0d12a16c4c90da950ae3a182d1076550a61aa82e6a8471ddc669541382122bbaa04c3d306454d76086935ca7ff19bc3a752dd87fe4b729fcc3db07c2)) (q (ReplayFast.packedGroup 6 0x23b2a9dc5ff0bf61d94a9d8760aa7f058c7d047058e0a50f2a9ec52f1e7554ee1fb86a4aa73169471c53bd820e042446d538982ee172c9c450df8b521fc433793bc9a63437c6989150a93b52744d5553791c64dd44e8538988b64e22a9ac35506b6263aa99c17b0e7e0f5491555318bf606f430081c106860d241f9871691a7253c08288d292971ddc3c4894b128a54be2e893f4aa5b17042e685cb1be554ae3bb896eaa531e243be89e2a87b0afca1e55278cca549c92c85710afa48ec1cd864eaa4f0e5c1d1923b0aea193aa92cdab2501548e38794eca8bf0d44a2f552189364842a8fc69b0ed150760f89278988705fc0c0802118865072a8ed51d1f4a440c0b09096aa3b54747c9815b217554760ab81551fb5546e14d8153052954669298f4ea08f14b482355178e6e166c41055158efe345aa89c7d50f92406aa60d4c10f8d544611e9382aa1f06c46a0950d8f12345a8c8c5992321542e263813d0a41542638787090c05098e90e82630be553e611a94f8aa0f08d492394f9852a054c91454f78a8a0dd4a8054ed8baa1d82a67c3df24c7498c0cd54cb879e1d4aa60d20b2521526e2e885a90eca11cc92c51b7a36e4a4277fc59d021a3bfa7a4c12f1e91098e43187d682e700a4107804b02e607b212fc25f04c60eca8b9c5a50bca15ec0dac1b509e143b630d86d30c050c5e2e886a686270c5c1899172862b43fc18a90ec81a3084c06844738c4211cc91d527780ce10c2845c6450c46180a810c5cf24ed0bde2e082f70bbd3a4638e87ef0e2d0246323809108c53016602908b090e4792602c485091242025fac0351d212c665fa8c0501962c623d5c0f32041017e02f82270f554f4ea29882aa78f00947794ca199424f1c658868319694f1e34786871c2932866f68ca10d0a37a29c8c61b0e2d48b61e480a324594de61d4839b060909560e28254976f02bca4d40ab816202aa345c36f06ea2eda256c68b09594b46a4692d0a5e7004497952dd8eea1e246b352d19aee14bc6bf50db87ea436a967c5d10ec14b364248556a56f0fcc92c52a3816e099a8ffc3c51f0146d61f685f2a2bf093c12491aca2670004a6094cea25344a489a82131f5d158e25b81070ac62092851c123032138fe71f94c89d3714fc74d5043818a02640765029878a09340c54b79878a2de27dcc16121313dc62cb88509edf0eeca804f63858e4ada7b0cf81020e224a76fc3f71dbd3d763e48f809eaf152c2ef48878f36221c2ef47d38fa64a427a9c10929f921462ef885128351f4e3e985de9e7f0fa4a724f3b82665402795c10502d93c9604c94d69e3b19bc9eb4f1b8b3a1b9490e4f0d87a619c43a84f0787a647fa781c1c5055a44d277fd37526ca13520b8c54300ee05c277bd4c9025e498a775c2330fff032c3ff4ee789364f4a771c0b91c453b7e34d829a97bb19c45ee4c318b9605dc25b8c3129913b6e2da80b9032129063c38a409db30f540c84ed5857e0d5c380936c9da344fc89982131f713a6e08394ec9d2308ac0ee4e8b8b425392736c5cf0a39397e2d493249147228c8d1451f8b9e147a72dd1a5226e093c8144e498c0e4a8a71ec5a91c73173c2f246918c1e1a4271ad13b049e46c2718c249208532962ea858c8d23016413d869101a1323e1e581cf1db6488263dc2c707964f1a537c7cb10c6134a536c5d10fe1228e8da84fb21f1226e07587afa07e000412491aa8e570cb48af465f8bee19ea2f7c6c90bde197a345c109020a29ba256cbb9020e29b221fd4c301ca06421d6c24d087d0e9e91d93d70b5206ca1a5c3a706963d1ca8383ad211e1a2c78c82ff1ea61c8c256468b8e5612b630d8f56874f541c1d68bab0c32114493494ff0c790d2e1d3845524d20eb41a543a7875a0e9c2568e4f0d1631eca83860b1c723a6c30c861f004e3bdc79d8f1b1db11a2e1d3868a895b0e9c256868b98f638f2256d5070c3e12b22c2c183036512b61d383ad17560904a838c7b1dee3c4476c8619043a012ca7c8f3a874f0e9c30f9506874f541c1d384ad1c6a1adc30c8e48895b0e9c2c295071c720eb425686b70d163d8c7738eeb191d1a2e30c9506895b0e9ca8386190d663c1a1d3c5852a0e38e41d683a70d163c0c76881cb0c32397c78387af090a3c7496793b3106e3a4442c8163095a3bfc2328ca48d1738e4a8383a70c320134a83860b1c72228c773889b090a08742128ed5106e4ecc42c8e8b0d16058c2328edf194b114493448a38b0a541c1d68e390426228c7b18c8f8396186c72d8f6f004a22421d3c3b1074e38d47188619052e3924242827b191e18b46524e5b9cbe228c736489b8b0a0eb47718ee703961ebc72d46af9e1a2eaa2c2c3ad175619441d8839f04da1614a83860b1c7231ec30c861f0d5e226c05d8434913738f471a8e491c621904242827b11364b3a2c2c6510b0a0eb45d583b1073e09b4a83862d1e1b02ec9344eeb9e0e084c77345859e4a0eb45d582412a0e31ec357857f0b0a186430d861f0a3a3cac7758f3f1dfe3bdc786848509ea37a2775c57f0b0a147476c8edf090a3bac6f44f3f8096084c21f4f2b8afe161428e8f071e763dbc7ae8ee7042613d45f246af8d7a1abc30c8f069e4b114432883ad175616242bb92690176120278dc27b1de7084c025937929ed3bae27a8eea9c9f00fc9c84e39887249a41d684390697) (q (ReplayFast.packedGroup 6 0x5d41ee82a30466427474790b707fa0b74953492d91ae24a40d5871900a20d3c1bc81af148a259c47a898507720a8c4da882b0f92406c510884912411dbe1f881bd038205143b749298f121c6248dc5b327fd244e1ef83db1225242e1518b6691af1c64028834f11ae241c3c4877f0eee1e1c4948931126a24b40d885a9132a4ffca9788cd1236242c1ee8b66934f1a6c14b499585620a8c4ca49a38b9e153c2f24995921654bc49649638a9e54e246bc8d703621c645d1892091af1c64028834f0032007c0d988d706f205244b1896f8b4a17ec300877f0eee1e1c424896d137a2944526812d0ba254bc2f289890a9e0a8c38e8a370e0243fa4b1c013003e07040dd811f061a0ed41e788fd0efe26f4514895d825a452246bc1b30e3201441a78013003e0dfc08e88d705c6236c4ae85451372258c50e495d80a20d3c38c82e311b6007c009811d06fe25744ca8777252a25ba4cac71912c7004c0dd801d0efe1ddc3c39295149e269c52890b7215216a43a782490cde030c807495d85c6007c009811d1336287437290d70f0e15643198a3291b714ec77b48d78e32253c00f8013023a06cc1ef8051069e00640dd920f0296234c4ca88db11e25324097853b0eee1e1c90589f9120223e441485e127ea0ff415188d691a7234c4ae8ef712c5265690785a5132a041451d8529269a13c24cac99b29921dfc3c387d5134a268c3e493ff176a265251dd20f07be3bdc81387c910560ff43bb8787054628ec519952f1301409e90785a50bf62ed47a78a01146e10149ff86348e3301441a780130032007c0dd8955204e245438c89db0362238c1e290e306f2263c08e810522d6483c4ea814b025e14ec849909102da09249e687bea2d7238c4e895370dca1f2c43190e4a1c70f1448a834f0032007c4d5837f029204b487189d122931514a8050e3935604b42fd801921c603f487585cf0a9e50d492150eb93562754a4e92fb1ce5438e4d585fb0c0207040dd830d241e0f3c38e89d5293a278c38087d50b4643fc87587c90492535a38cc5db0e3206ca84cc28104fa45aa813c34f037a07040d781ab13b6238c2a5900906f20fc44c7941b020a1f2c3e0879902da1df409489e3069a1be439a86e50f0a1dd44e889df13ce16bc94b86c30e9d40260be837f0eea279c4ac83cf2a5129160de81bf07ea45224a7c3b70772253a4fcd099223e0b9487449c58f0626924dcc54512bd26663bf8787149923f63bf88fc931b0f34a7449778a7628da4aec53b12c525663a083f9245524863c4877f14891c665d1952886274274804824f21690b8e9de95411331068e3bf893080a352540d1805101062712028c37503460b8ca4a82090bf606f404180eb01d218d402882a312ee0a6434d877713f101460de81bb22d2465481392bf20da0224361805123350b8ea4a808312b1068ea4a8071034625542a683130e320b8c48347198e3204b4097895312c61c4ca95471987be0dd438c431386ea0b8c48383df06261c660b787bd2416066c2e5895c862706f4094812d0692254a171c1af0f12259a0d1d49501d201c40de81bf03820c4c09482e307721c640d781a3052a24841a283750a9a05bc3e0882d136a0a8c4c649b587fa262e3c48e4a924310e44c682a31242226e289855a8e3304a4a4a801901d201c40de81bf003e07040a581490a221c641a285130e26226c417492186ea15348cb489b86ea1534a3d471987e61c64151882f8eee262a38cc3d907720dd42a6882f07f90b8e1898129292a00640748071041206f40df801f038206ec2a682e30296052448a851112e61c641a2839707e6279c99587d70f8205bc0b5836f01fa0c144c747198df21c4c49089e685c7153421c80e9037a06fc0dd8193035e068c4ed829512e61c6417181450ab6226c24e89cc85c7153407485fb037a18040dd871d1356144c1b19197113645e483c849d03ce0b8a38cc7750a4a279a189d49501d203ac0de81bb0e320d2418989ab06c6438c0968915035e08044d8c9db0eea279a189c1bd069217ec21c863503760dd487189b1137226d4189812d0546242c34d8298936b06ec1ba90e3037a0d242fd86350032244c09789b50baa54c42199416aa6306eca97876112e21b0c15192be937326e43bb89c09db316dc76c4a0d837a06fc14c82950d860e5c1d349b9825a1ddc49a49b1837a0d240df81af13620c4c151898d07ea0a524d8c789137126363c489848e33525421c80e901d617ec31a8071037a06fc0e087190a220d0ca988713072e0f641f8898d06ea1e243bf87771492262c52881b105463aec4808b671419263637c89e7122a25cc490d50313991c662fd860103761c7438c8201124226ac48a8363025a438a490c3b90baa06ec1ba854d0f121dfc9fa898d0362438c490812d137a237c72f8f610a9e26c2490c8cd12623d8472f854f1241438e87990e30492404a4c6c9b91252261409682a321e50c56a9a898d06ce26aa189d54706260c548794313863a0c4c8b45547a33e0c4c87f49a7934e1b9451655458d561b128ccc4db250540be08290c2a04b4094127824d227d4096812824b205d3f5e7e489a50dca28a27e4c6e10dbe2662768ced11f9245c41078fd6a293037414a5035a29246641249034aa8744a486ccfcd041e45a2853d0bf21b20b848534fc98432082c7e45541820a) (ReplayFast.packedGroup 6 0x24d649a89de936317ec3008e5f0e3a154c31a45ff8bfe277c3c289da91af235c4d8436586ca52922ffc7890bfe17ec3008a4084af028c12b8bb491fb23f44714ec3841217ec31b4eb58e820fcc91549999332277c3bd89e29d1f1c643b589e694a31694528431580260064300801d0de244bc18a4e8787961fba739c3f512dd2486a94892113b5253e0de81bb2252253c86c4e6fa72a4fbc3b04e5d83aa3ad25f9c2cd27d9031e724824b018d2f762cf845b0add2f061ea94be956f17442d2863b14a315542f24a4f85fe0772008c011001a053a526c03526150c9e199832701f529260bf93c329b529163bd8bca947728ec5e7877f17e528ee3b58777179928de1f78235052a07ec39f83d3146e4f0c0bf937c946f0f4c39f83ef046a536c93e9506946742f40aa8fdc945b457c815434b8b8a52f212fc34b04bd254e1f28952945316849164a25821a3c6a510c2a5242528761a5939694270d2c5e04a0d86963b0a068c04b01a128260e090ec9403153c81049fd8bae542a4fcc3f72a3d1eae01c87aa80bf115c02f49cd8b9a53724cac3a3132911e6a878ab6812311e404849c9878a4e62128c3bf288d07961e28250837306e40f249c587c639724e0c17f267926f60e0944493730f44a3349ab879a48e2164c3ab059120ce1db8832934f0f94a2a49a586c6448a4cfc3631ce50bbe1a582ee93370f4c7b54995876239ba4c4c5d5250a5444a8449858baa54243b24981859e1b524bec3cd1db524c61e9893092ef02ec764497193a2278c0de86010376115c37886df1da125be39f944292db168c0df81bb08f61cf404c921f131d257e1fb83b292b30f44951494f837a06ec4a3d129041608647de49358ee6279a498c67129691c0e0de81bf0e0524a61e98bdc924b44e40c5491386020dfa487c787128d241e1f7834c92031ddc48048f58eee1e1c52748df877616840c442e385c6263a381c3f7134d0b8e0d189c5133d068e1b481a305c61c0c18ac013003e18040dd811f1d0d0b8e0d1836905c60c5494a871885c7004c00f86010de604749078fd705c51c0e16e871883470da438c929506fe0da438c92950026007c46f8963023e1c0c0d1838091bf18044b186f086d31dfc1b448d3803e004c08f81c103760e5c1f9830d062a0dfc7e482e385c6430a381c1c103761c0a1b4c8df134a0da451b88fd12ee041477b88d291e312dc77f48df946e1c6447e88df079620bc49888f111ea23e63e3920b299123d650485a1077606fc0dd9439031523c646f83cb037e06ec05d826691db0de4a0e48df8e3225b44768a3711fa0eec4cc83752a5e26241ee88de91db0ac41518a4d2a5e262246fc3fd1052482ca6488d3835e24c238cc7770efe294216ec5a50a9e4c92028c1a303620b74028860111a61bcc1bf953307e626c438c81a30362234c16e86010de601441bf953307e61e244d848d3834606c40d582dd00a20de418082fb1db6234c4d589db122a27242a5812d07ca164c17b84991399234e0d181b11242014416e82fb03460c042db819101d6039c37781ab06f23b6c0d885ff27ae19ec3198a0d0aba007c00c8149125223362a58da28edf0a8c1fe41a385ba1b5c0288019003e18043b786f30de20de417d81a3032606cc0a488cd12aa278c3b589e70ba2234c5d689c909ce1fc2469c9ab1166482c94985cb1399233630086f112de1bca0d1c1a3122a06bc41789b08347068c0d78920905f05f44ac476f85ba0144009801f0c021dbc47a895f11be0de40d986f5023a20bc48388cd121e249408287770a7624d44ca84e7216520be47a805111be0de44a7895f0ede0b7436b834f11a60f7c00f8019029606cc47683f307de20bc15183fd1052482ca649291142523b62fd81bd0c0207041a686f90e2e174492c878711da0a8c47894c90a761f5c3cc873491e328cc34d898091db0f7c00c81bb003a0ff4414882b24161f24a6488f1133628cc5b381050d3628040c2898101c6284c33780cb20e5237e4af88f50ede0b740288913069e0dfc17d86ef11f2233446f88ed11e2254e096904691f306cc48983a70eee1e1c47c890712a624d24afc8f50ede0b74028834f0366259c1bc82fb0dde244c1d387770f0e23e44838935119a254e4ca892c91f31cfc32880032456004c4a994a111f1254e1dd895312fa25c41fb89c112ba28b24a9c95312be26e44c2497d854624b24b8c97112ba25f2496c3bb16ce0ff441587c92036289475d89fc91eb1dbc16e805112aa06cc2d488f50a5214ec71c89d491eb06cc47183c5122a1cfc1a785fb037a004c0df8019003e18040e081bb137a263c37a837f023a041447a89730a220fbc62180e71ca21d344b3831328d64cfc806952f0aaa18d247ac8e3131e041436b88f50e6a259c49649bd869e0de437789ab13a22616096950092cf18044b186f4925b1be44ea90eb0dfa22944f348f59152482c94889cc8edf0b7436b8051069e06f40e081af0ede238c4ed854b20120de41f8898f283604143e587c10f3205b409493bb06991dbe52281af02fa0b7402885ff0bf6004c00f88f512b20fe42ec82fb0eca0dfc08e9259066e1dbc0d480e90d4a18cc2ad8061125351fc3c489670546261247ac1af11af1e2438cc77714910b76028834f0e32235c49481ab125a253c009801f037606bc5228967133e23d408e8985020a)))) (q (q (ReplayFast.packedGroup 6 0x1004412856f0f8e1f749498bb7252a27543b58a2e93ab15144ea4bb791c225ac4d94a1982ee100c200856f14171f740cd49bf936e05dc2018bb71472173c2f289630b4e16ac5158a0b11fe041c4f288df0f8e1f449058a190b96179c9498739137e4a545294bb7976e294c2e889b70bca27940d885a5299223fca898a2a976f171c0bb873907da17cc3ea87d712e248dc4e8852f145606c447f85a1080a282a5b6c5c7299214ec566c7d7246e274255bc177080610042e3853b1042293643489d0935f285494a89ae9483545c3ea4a2d8b96173450d49e78e020f9409c873093b7166c4ea49b78aaa154c2948403136e21844ed85c713a221c43ee94c913ce28b452089e9149223942ce810709a529262e389d110e21f741ea88fd07b217ca520c5c713a228de43887dd236928b62a98555136e21844ed85290b8e274443887dd2992274a4f3c5530aaa26dc43089db0a52171c4e888710fba53244e9817708061004a8b89e493b714a42018a1f13b628e436f859b09a1276e4ed85990b3a280c47983d513ae3aec3c38a34936f15542a985290faa21a44f3855f13a2287c2cd859d147223cc1ea89d7252626dc4f187771479279e2aa855313ce172c2e38a1493cf21a43ea852902ee100c20089d1143e275451c89db10be219441287d10e7228f44eb901b252623cc4db83d513c70fcc47e49db8a52100c26884d30dae041c5d188f293ab100c20087370dbe457443949d188060ffc09784fe89af135c2b084d893630c740b94999a4661e24919877d0eea36424c7c25d05dd262637681bc81bf037c0d44985a64e1bbc72b497b858e4efc1868379275125ce39e8f01287925c62008403104125b62b0855f0dfa13f24b3cac715921db45654955a95e28b24a7c4f9129713d48804935a50224d24a4cfd9128b46ec0b190b892873f641088fbe928302ec758493d835e2db249dc0dd053124e6880910b09ea441249ace2529da0532498c931020a042456649319542041c66e422184422932009c013146d24b60098a489243004c4c2491580262622487c0132a492416009908a9203004ca844473802611ca47ec013293502ae00980aa91eb004c5db48e3802647f246bc01329b120be00994a28f9f004c71747b3802651d23a6c0131d111c6600994608e07004c93946d5802637da301c0131cc1037e00980de8c03004c6d545ff80264f2a09ac013026917ee00994188bdb004ca0844cb802650921b4c013281d0c56009924885c7004c9e1427180264f2210bc01304e1049e00981268383004c94741bf80264a220dec0130c05008600980208377097c0ed41a38bda1d4a028c3990e9a1b5200fc043149d007607582668027004c761805080331a3c775401385c6007c49880510346004c1b9894e8027007c49881a3037a06ec028897b041206fc1c18381079e1fbca958013003e1cfc498805104120e0c1e781bf003206f40dd897b003a39941ec83810fde21241a781a30d5a0ab446b81b1125a24020d1c1bd037601444bd801f0e7e08242fd8013037e006400e895506ee253c1c1838110920f3c7328c4913a21fbc19583ef065e24542a289730542068c46b863b0aa6243c4ea812f21fd068e02881bd0376132a066c0cd04260864828401f803e1c62018c211042e3eaa00fc01f1242276c4f18051041217ec31d8ab70f6625c44e883770dbe15148e8401f803e014410485fb002606fc00c8601038206ec00e87190e8224844cc870307020e0c1f99487034625cc15089550f9e00c4720401f803e0da4028820907060be41c0871900a206f400c81bb1d6a0024075897a803f0da402882090bf6248438c8ab70026007c18a812286d30da402882090bf606ec49087190bfe238c3d98ab71fae20bc89f45ff80a208242ff48e383761ecc18545ff87020cdc45243698bfe0da402882090bf618ec22b8377129d0da602882090bf607040dd87b312421c6431d8ab70aa625c41c18369079a0c322ffc051037a06ec2ff913b22da083c7e882e388aa0b8a2ffc5ff0f661cb485b48d38b5617923d9c051041217ec30087b2905f01440de9171041a46723d9c9210e322adc378478382b2058c7cf45ff8e5a014410485fb0c02248438c8ab70de2056487e42e380a20824009801901090146171878300a21ecc49885fe8f672484171c2e30f061ecc02842e38c0220bc37982e313b6278c4c789050362004c00f88fd023a041485b482f8f0601444cc81bb037e1f3c33980130c661042171c78300a20b8c3d9c3d3126220bca5a86510f6520be47a89348f67000c2ff85d11d6a26c4a9d42e38f06014430089210e32266438189db13c606c441783cb05c61bcc48288e30b4625cc3c18051037a004c00f811d020a25b485687d104f222f482580e70f6520be47187410f0601440df81bb105e52d413389150ca202640018f1f08f648ac75a86d70f8e234c4b1920b2939243e4f386fd13a92416370898e8f6706fc0dd922104d6263c32886e1289d1e0e49e8783035e1eca468c105215d1e0e49e890507be1e0c4a288d107761ecc487894b126224ec49c82a306ea0ff45b388291282482c75d891b29920f3c4b38942928b06c43d9c78912891e0e4a4893d0f661e0c0d889448f6724f44a481a30f062512053c5e9014e1ecc44c49df879e1bd238cce8f0e32278a4edc1b10345) (ReplayFast.packedGroup 6 0x1004221883d24162134949848f135a1a0434186db13d1111616e83ff080211144f48469035e245c4e785cb107e25d494a93f3135a1a04761483f87d22b32234c2dd088a27a42348a6d139511a616e856f138e125c4e7444585ba15bc4e3840308021ce446a89cb088a12944f081b1035e239446789170b42173441287c7176a255c9d089e512d6258c4e9444585ba23544e587390ade271c20183ff080206c40d788e5122e05d42d085cd10422174412883f108e1f1c234846b176a1cf4328809912ae2644766893f00ee153422248d58b4e38e2469c45d0379233e0ba88e49087100c1ff89708ecf1b9426b46e791a6066a2a0cf0b0c690b763c3856f0dce0b744f585a713ea150429487670a9e27c45b68e8e8f73502c24a4767880627bc493866f0eaa1d3c9eb83cf0dae239c77f89928a830b742b786e713d629b43bb89fa85bb06bc16e86e7080624742a087770efe24dc4998a6d1d76246c294839b07aa0f3c3b386d71da6233c488869703823bfc491454185ba1e1c49742dd85ba06c4475854d1d9236ac50a896314210b762a085cb05ba15343dc878710851ee646a896311de1ee475d83d5079e237408494fd11c24a543bb88d88f731dfc3dc48d5836223ca16ec54d0a8236ac16e88d50f0e27da46ac5411b560b7446a444387fe127c22148d592c61e1c51342dd8776172c1ff84010eee2354a978b6d11d20b744bf929101961f643cd877f092a28ac34087671d7523a62e583df03260ffc200898306ea4a4406587d924161e6c414849507fa1a0415194ff121123565178ec911fd150637388d50a8236ac47448d58dce23544ff85a5264a1ddc50748e9836223a246ac5290dce27fc2a788d491ff258c51e48d59d92280a469d28b09fd1b9e0d886e6907710c400684108dcf20ec3c386e70ade27d451385431e3d1b9e0d781b10dce17449fa88d311aa397c4b188ff0efe2eda47fc56f13de24644f6897911ce530480d48d38ade20ec0d788d3120623fc4f7852f13e1240e46a86e71cbe1d647208ab712c1234e37388d50ba2234a47fc5430a72287a47dc42f0c4e26ca41dc6e70ba223547d946e78dce1ddc41d8963126e2db451e483b8dce169446a883a908706c447d47b9836223fa373c1af0eee28bc49b86e7120636ac2b7854313f51b9e517856f13f6150c0bb8a2f0b3215bc4fd840308021ee45298737143628b424b88251086217c23584d109a6026437380fd131a26a23dcc56f07aa1ee45d148d591aa1ddc4868a3d0a523b2475a48f39d9223ca486cf6b146a28e49d085d127ea2354294856f0ab206bc484890d123e3c0448c490d87ba0f7c486490992ca3b24484491f9092168420080a3176a1f34423846b092e28544cb94e5123d3eae1ee890a9ed706c446a852911e63b240d788ce947323542948a391d921dfc0d7893294731dfc51c4e419c82233a51ac7870a5223544fbca35035e3b2449749b38d2e4b3a4b0ca391d9224ca493c77f13ed10ce219852691ab153c294878711aa06c478f48d58a9e1ddc29489611366235446cc1b1120523562e7929527ea06c447088d907b60d743bf8927274206bc46a88cf07720a8c1fe882924164a4447549b38a5236aa4b0c5cf145e23bc94a93f506ea26cc4bf83db0efe28ac9d0890b12c123be0d888ee9e3f23ec6d58a269e37194436b8bc09e0314a42b78dab1d9227bc2a789f09d93171c4e8928b29913b0e247925b25253ad60d789369d1f06bc48c4e6187760d9c89c873c959b032c5664e57874a0e7447e4bb79456150c493c92711fd15be0d7856e924f36ac515456f9cae17445db856f0362294446789231cc2249c744c52d1b5539862b78bb70aa6397c3bf89329caf2edc2b781af0eee24da720cdab124538be2d485e49bef1b9477f4dab880629be2ce810714de406a66ed3d507f925c64b8886909fd2ede2b789bf835e245a4dbd3651f0126be433885e8adf26fc2b789af136e397c4f449bf935e26dc72f89be959b0ffc20085cb24ba067250cc651178126fe1ef856f135e16a44db89bf0be638e451e49bf8ade06c448189af0faa1f2480d8a2f109210144d48a0f020a237a4cec5cd07da26fa2b7c9b7135e16a42f285cf0b9a0fb40d8856f133a167447989bf8be614bc566499d936e26bc2d485e50b9e26744df8a0316da272a4dfc405136e26bc2d485e50b9e287c5b689d28adf26dc0d889af0b5217942e7899d0b9a0fb439c8177080610042b787dd137e28642f98405143d286639c8177080610042e6856f0fba20943e383ed0b5217942e785f313ae406c47949bf8be6280a4cec9b7135e16a42f285cf0b9a0fb439c8177080610040d889bf0b4226744128a19079e212442f812f0ea6287c4eac6d721c926fe4798b6d11c926762e683ed0e7205dc20184010b42209450c87c7025e1cf44ce49af937e26dc4d789d5156e16942f285d1176e167c2028a0e976f26bc4ea89b7137e2adc2d285e50ba228f409785b90e6e28641ef89e8956f1cdc0bb840308022edc55b8a1f11e6166c4b587c7104a172c50a4ab78e6e293447785a3156d29362e3817708061004297951714992ede39b85ab0bca16e42e88a2f147a27a42cd812f07be28624eac76b137d26be4db85cf0bca16ac2c7896309e626fc4ea85cb145a23ac50889af020e15141b1812d2a31275639b81770806)) (q (ReplayFast.packedGroup 6 0x1d8ca9385d5122e1be44eb83ff0c0226b2003c80d022615bc3ba89e9139e1df44f280070d2e1a4c22285af0382141c783891b0ca2255c5e989ca888b044c2b7880d0d02273c3be89e513a6210c08985bd000e165c2228539132212641e78ebb139520363c481128a0f16bc0e0874e8807044c3c48397022615bc3ba877d13d227941fc83f7122e25d40898ebb1396100c24c89ce880720fc4e74401893a177a1ffc1130b76100c1ff85068227044c4ee84010eee292a200c11308022772222c007080637da200c1130802288c2228a311d12001a200c113107a291c2d784010dae203449583f90bb2044c41e8a4713ba001c3c3899b0e9e496452189690ca219bc34d8a0704ae261a406c113088a28c45b689dc8fef16bc3a9874f073219ac300890f25aa1b52200c11313ba044c1ba8a170fee10044d044fd843e1a6c388870b0bda1b12200c0070776044c2228a31107a291c5b6853b020a24ac2ec84010f8e2034414878711be0bac5218a0707164fd4a0483fd130e0a8c4b444018b86100c1ff8401109a219c27f8129040213f406286f91c4e12523fbc113107a212452345f1898a39a2222c4450baa044c41e8a470eca53b4292839707ee24ac4ee8987106617c432286930eaa290c50b87f7140d20ce0898525125620f452387530b66281c3a88007022620f4523865104ae25a47868a43142e1fde24d883e8be3044c3fb8a23000e11144ee9295137653b441e8a470dae517c4d085f106d11fde08984450baa1d944ee83a5072e53b441e8a47097e16bca1087b30be31a5c432451b8c8e48ea222c713088a146c48080070226288c2ce89bb0be226843cfc2bf06ae4d722f8c1130d261a744c38a1714861934322875f107a291c3a0800708020f3c23987510eaa15e450383b309363df44b483c50146196423587f727b5146e089883d148e27743c38a432a4e2402222c7090e1e044c41e8a470b5e11142f6874f038212963499526888b044c43289dc80bb389425f85d9040221ac290401581ba0802003c8410226111400385451445001e0898841088a001c29d8a30800f2104089879f14964a54420811313760d8c252892b025a11142a689f30f3e292c2ea88f702f616c43a084bf0b1a2774003840511c21dfc523876706fe005484a80eb2a7d0056089884113760d8c222879f149614a41bf80150a364a1c49a401587fe03ac4a4400782262104252892b13ba26ec1b1812d088a15344f9879f1496175447b817b0b621d0425f858d0a52001c2f883ff022e04644d0837f002a0c54216851d24861be402e806911c620cc7ec917520ea09e477940158baa0054230924d12024c1a169c2d30a492386420811311ee3b643bf8a468f3f21043cf44a58226210425248dd87a202dc0c848d98bae17ec0d448d5847208dc6274507827230bc945850690bb240449094ed07ee188c35248438a7a274a420c54b088b11143ba84450f3f044c3bb89dc8ecf217499392ad1c4511163b38445022621044218a471462292c08989dd0f3e21963c38a42904b3b642db927117811e7e08989dd0baa0f542018ebb1d8a233c9fa882512d22e8c94a8a23130e0ee436b89bb054613441ae88650f3e26d2421c8430ece21043c488d513d22794467856e91ab1e244f487891082279442185d50f121d9c2018ba325361b5c2b789d3122e4fd42c884d112ea217c9059291139d233e9eb8ba30cca0704443c6972a4521b62ea84bf07f217ec71281a928c621ae2938551114121762db84bf0dde04642a884f0908711143c489d690831df441ec1130efe27723b3c1130ece23da412c113104a288c2cc8a06904b16442c989fe8dcf036406a80208adf1e242b7453987fe1004443848e888b111447287890a71111629c86e7025e1112373c5390dce1d9c222c78908891d9e3c488e48dcf0ffc20185bb09fe21c43ee81771d92066c1c788430b26165447289e513960f5475d856f8f0a278229cc11311ee044c29c81ab125514e60898ec913b914ae71d8ed900821052252c1ab11ed11160d589168887078c07842dd82121d9a089c44302260b744eb856f138e14ac201844511ca05d42ce810709a6217c432920b0fa212944f4896b23fe06244f28957070a16a44cd85f3122d129620184010e72171441244458886044c16e89d70ade271c29581ad122e267452689e914922792221c2dd137e044c16e89d70b8e11144f4856f138e14e44e8886d10e221043ee85f307d225d4a9789e10886273a234c68f0eb91116222811305ba15bc20183ff138e275c47285c5035a245c1f6812f0a721b9a222c17505ba11a425289d3088a272c2d189e5137e171420183ff0dfa0b742b789c70a6e13f443388a9246e23142d283ed0eba1dcc340884913c2264475d866f07361d3c9c186d703821cd4317836d127d129608982dd13ad11a60ba85a1088b044c16e856f138e275c29b873908060ffc20085c50dfa21aa089c2dd088a153c4e9811313ca166c29484030dbe134443287d1036225ac47241138226111416e854f13a615bc4e38529080606c4472859d020e134c43287d123fe255c9d0940913c212944e5411385ba273c16e89bf05ba172c222854f13a614a40bb89db13ca15bc4e385cf107e25d423489e12a5e4e844f489570e72044c0d888e48227100c200859d022647fa234c5cb07fe) (q (ReplayFast.packedGroup 6 0xf5438c4b2f87ba0f7c5974dab87ba0f7c59b4bd3894a0f3c59583690ae61d442f689011cd10a763c4829c9783039c0c846db820a539a14ec29d0db627bc24c89e4939f2ed461046db8db6273c3ba8d6696570f3c1b48752939f0a7436d88418932293236dc29d10821b6c94a85db0e1e2cac5ab8d0d1b56152c09683630fae1f040b689cf178235724e7c10702122af44e78cca9657176c387929509322d642a58d0f252604b41b187d70f8205b45958d691783233c0d94b2b820e042455f8ccd139f273c5d1484187f22f0436dc29d094312846b184991add128625084a71ab50a763c486db053a31fc595859317a64a5463783e510811b6e3c486db29160a742ed89ed13320fa494a88411bff1df468c46db9c4e1b6c3ba8d670b2617042a58dff0bbd25c65da8c2c8db74a5471383e912e22adc686854b025a1b6c17b49719c4e0a744b848418a9621024b8c54b0b264a541f485c105ee177c0968881241625c2713c29d1c4e1dd45b24e27853a2d5c94a8b4707c6164c2a5878506c62d8445b8ba31d8a2c6c4f582330e1e1bac2ef8b3b06fe220415f83bf1e263c5c1024dff9102482c9488d729bf702dc7114463846e08e42314daba526343236dc5972966233c55e411582f60fcc38985d50db61d0416387ef022a043ca7d92d30c4a051c4b04971968e4a44687470f8b7a17045ac44d9976a1cf45ff42f5a9a22ab214ec78909b109be29287090e1e4a5c1fc817d07a625c4588899b121a1d4414e85af0c9a4e6c75782f504dd2c461fc8bc089b306ac26c89e509b227bc26c8b110a9616f4a4585df11061f2467acca5176a313e3be8c2a962313642ed89990a961364a4589d70b7a177c44187c916223294a45873d13b92c464b88403189d25c61fc80b3015a039c46c4403879625c4588826d03aa08dc11c8402989f13646278cc18efa35ea627d48b189e32963be8ac8989f0f2c4b883f91d3602641368bf38472248226cc1ab09b22fcc4df92dc97e7136455b4bd38eea32325dbc785191113665e98bb709b221463ba8aca89b3152c2c98a4d0b7a177c42888830f9221845da877519b230b4a5d8f0d1afa1b5c08384d897a7274c5dbc3f9176e2f062528920977f041c6674bb78a4a4a5c38792af02262edc3c28d6e976f152c94b8681252a164c2de85df1102221442687c1145e031410081290f0a2b1c68b8d7906c6529a5b6c3cf06d21d42588c97104d52b368b384d2956f1e146b14a538d0a35ba526c7751ae5292e3a68ed89493077c01f803b1db115462a89306948f0514389805c92af255c3554a43806e10524cbc1bd121a265a51ed269162209a24d8c6151361068e39f93d70b6e068a51cc693037928d67e790f702aa42c2518c42b0c6d068e0d1890c945f16f49084a2da5a6099a167c2cf069910a630b842892af08e473c429d8d4e07a414e45238a46147497a84bf12ad28ae91d87510b5e5032513c3e312e5288e17094f2943f1d046524a1b82b64452215c42b0c36148a50bc3a901f64b4a501d2af140528569d5826a9423175436d4a0f898a049204ac0952801281e0e793792441280e4cb86a493ff1c340de4215898a0852216c42d00dd27ee33b826c932704fc5f942158e1a2602108c993042a087410849f7a70a14724fad48328fa059c0b28f8c93e73f440af8f9e842308447e049f1a19a3fc40aa911493df1df46b249ed8efa2d8a4f5c4a5120206f434b94ec93d30f0c1e08ac893cb1df46b849e18efa322a4eec77d19ad276e15f81052891275e3c487850efa36324e9c7750f0a363a4e8c5d527e9273e252888706d1272e11c8ed2938f2404a7649bf8bae0fe43b292970d2624024ddc5b3105d26ce37285671dfd26b636a89148a37146c0df45958b2a165c56449a98b2e164456049a1846a39ca4cec17f24d9265e11c826c92bf1d0411a895e93273f6c8bb821323292646336939b178126368268200930f192ca1f497986ea0d8c4bc4983828e04fc010497f90fa25824bcc36f198125d69768cd70dbe333a4b8c3f90cd224824b4c363177d25962b9935a92c30b1c1a644d58dbe13524abc573098e428a06fc3f501bd252600781231db124fe3389228926f078c18f40918122163249ac72b11de04d414b4933802e0034091492f8df215ba495c54b1bf5249e09a86c492471ddc62f490783fa241a330c367020a198248fc7771c2924761bc871a8fdb1e543f649198fe60edc1ee8233273a514a48bc2cd0041244634392ea921b19b40de49098f123602482c6872a41240e1f793dc91ff1dec6c0433d867a1b4c97b48f7a52235aa479c77915f923be3a1927c91d71de45c848e98ef237fa2fac6010a49001e00385f48373001c0dc4797800e1e5a3c5c0070f1521d600388748f2b001c3ca4791800e1e42473c7810ee23852472c105020e33d2471c3e5025a041ca7348e18b461cf246fc3e32879160e202855b0b0521ae7238e9090cb172c6f34843a452099ca7c82cf04bd210609682f684eb1f543eb8793103209d241fc5cb101920f61e988fc9067078c1ac82a722d1203634380cb2522496ca90456f9dd24a4a29cc3830691053e034814e888b188439f81e929f60b1c97e4403920221b21ffc473120a1472089c5d5097e16bc39f923b072e0e74490941f24b1001e089856f080620343ba877d13d227940039259252e) (ReplayFast.packedGroup 6 0x2afc6668a271a1d16f66b585bd1d2128be94b86970d2614943388f0d20a2141c4e7c6cb0de925264e78abe910b210421f829d0a4a1be494b86970d021e9c2c9854b13ca16f424c85df1102220c442884d102a1f243e08a2f018a080409481ab19ea1c3c38e8dff0d961b4c82589dd07963bcc4a4830901fa267a4a4c3cb02520d3c994816d039e3bd2387d2970d2617d211fd2970d261e9c29283f902fa1d0436586d31e1a0ecc11f8e2b154910fe45b870f079a25242db93d71746212421f4949853a210445b870f129240ac10f85350b2627b44f2812f09320bdc1f28e551bfd40ae14e88410e1e40ac4a44fdd8e9a06424a4c5db16ba3f740a68d13025a1df46c192cd0a9635ac24c91148e1f0a7442088b70e1e25242dd90872056087c37c89dd1bfe15bc4f650879df227060a685350bb60f54252897906fe44142ab855b0c5a1eca4a4c70f0a6a16ec2c989490d36087c27e86f913ca27b424c812f0bbe220490588670f761414062848d05320d0488c494987e605ec3a0902b1d8a12941ea93d711df243c34b89c10f6617b44779011129208fa815c5350b2627844f2908713d91c3e5ae8cd10b823f74689856f0df2087c3874fdd9de613f4387c54b0e1d3be6099812f168d289e0998a268e1f1c3c2c98b5d1ad6321424c87d29de71df46c14e91958633447488d6a9d9b18040a8456390c605d42b14ec98d020a22420cec903560a74a6687751d9a42447eb829d2116152c8398ec927ae19945d18ef919b221241b4884117461b5c9eb86510b26177c441884510c218b47794ef98b260dbc7ee8d7d021240ac77c82549fbb2e8c36b93d70cca164c0e0884106de0efc09785df05ee428c44083e9038a482c6468fdd0f7603140fa50a38bbe0bdc441838b26f53b2614e909120e6422c2dd85351d9142660d080eca1230a7484590731e0e16bc78686d70ce24f5c3ba8acb1afa041c42087e6a1171dd46c25087825e0fa424c82f6a0e7176c4cc40f186b603c2837c13316a541a697e94e29cff0aac545414f87f205f43a0823501c2037490c8201029e0a52552ce33040102f6007800d017a292a46fc13311bd261616381191c4639fc1bc898491cb2394552810915d90d7e1f1835ea0a33c342528525252e18841b44edf8e820fdc070823507963b7c9c980d7125a0b8c09b8e64a09b04cc380904ba83650f41f18a9092ff073c3a083cb189208dc1f982c702fa3abc0ea86010e0638944bf8200a08f08e43004117822e01e2815c6e528ad3d5e310886a9e030ee41db8c0c99870f5428881f5047a1eca413c111104e3c020fbc0b706f2073c9109379046e1d3403d81f7278124de1d4839b06111e2e37c88ec86bf0d7c49b42558a6a4f62129c3bf055e0dac0e2825504a602641c8878a84ab0abc12a4ab7893235aa253c36706b6330a14ec4a7053a4b742ea93f515031e2455b471987720eec5404709a8a203b2253c7090e32126425390208e330a74384849913a21e2452647098e320a747ab89d30a4a4a5c38486d4a04f1e2456350218f1235ba806c78918513d5e14e87190356274480687750f1209042c985bf12e21f244418f56a01b0fd406e90e7028604f43ba878913a2176c616900d1331403e1b183bf057e04249d245bf8b7a16fc6b94083810603b2806c2e3127d3c067808ba29e2f036c78b50098156292a0fac69903e93f763c48bce9faf1dd43c48c2c9f930fbc9654719853a176c45b8fc90baa0fdc4e88f390eca390434e869f0e313f267e48ecd0f1217042c9854b1082177a7e4c8b70f12293424c85db13324f5c3288883108a164c9d78a4c8cef0f4405b8677245107fe0ff82989d670fbc0bd83d1046a02dc91488ef0bfe04d4759478ba8623b6208bc78b0f45044608b81111ee3035c06d80209ed707c497c851090870fbc0bd83d1046a02dc42192469e3f16dc9eb865f1655245e1f7817b046a004c4b78a0501ae036c48b4ef39afa46446ac497b8e1a17b441748258e7e05ec1ea83ef058e0ecc11d92a103fa07ec1b48a4b0e9a25ea28ac5b70e7e0fbc0bd8ed91326039c07580ab03f6051c14c806f069a4a1c28a431587aa16dc41280d701b6039c18a8190904b0f544128ef30d321a543d94ef387de0a64a0a81fb0629209676c882513261ba477980aa9e2f07ec14c4f13816e24fa780c3150dd2036c779c1fb026a0a62774c78916c13b4e1fb85d527e21a7449049d38f12274a766c7750f122d924b8c97115953b262c98ec910921dd47668ed3176a30b480d8c569d93164c3ba8ecd1d923b4e3e488830bbe12643c48d729d9b1e24565468b86ee1a2a29fc5c10a7d306e440888324161f249498c1a9d931cf45da8c0c8db704b41f286da90030a9411983e908b61a1c40044a3976a128ca754ec3825a0d8c9314eb5a9121f1a754c10529f90c6618c82889d371264a754e9189323dc2747c3c51ec114fe29f8f5297bb0d7c221427b97ba4264837827b20d13a263128ea0983711e45da8c1a9cf30dbc7954e7395ce2a643478b0696732cc43418b3897bb46bc8c48279210d0c6618c839493cb1e244f24985879e2612066c73717b9029606680a4945f126451749db8782276a16ec54505b91c161f387049c83275c75449e9876e27a249fc3d3127d23b61f788ec9c4f0d44a8247e78a6a1f9a382c1330e09310e1d28c428e33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c69481050cf60afc4d649bb86fe4c7c9388cfa935b09144154153879e11cc91d815324f124666cc85070d3e243a48ace830a4917c6240840b08be0082173c7c929ae06142b2891884a3094433589ad12021bac2f842519b3226ec34f8914848b203c3e48189030a0b9c1758565049e091412848658b8e219279cc1f11ed611cc14c4e838cd6180246dc37511b5094e12981c51d053c6e1d9828b0699090e0ba83b9020a090a741cf1b05d9394629795009c4320a42b494889c3715c40d449bd8be63a0a14fc787186226f43c38d4107b631841dc829f17264c7c0d58aff176a2d9c3e39273102a32dc29280dd0df20804094943d1a0221248a48e0098631ddc70d49bd9d820a7c94a878718c22e4c70683b906ea06ac29d8aff0b422ed43e4882b09b232dc06e8201025210fca809190853f3b0423289bd263e0a7c3c38c611a8234046f785cb25261f5490587c9105246bc5da84d91c1a2bfc65b8f390d3a3c7a4decec1053e0f7c23292950f0e31846f78d011c1a0ee41ba83cf109204bc29d8e010aae54047a48c311c422bfc37c87ef1e3e1934940456382f64a8478f429f9d82064c2c2829f05aa119439f856307ee1e1c23c8aff235e05ec1ea93d717464834706865f0dd23ce44de8e50a42711cc3b2456386ce0b543c38c61196e158c9094e839a763a0c6f3521382ee11e4a269212a4e332bc69d8c59029a39ac75690a8853f0f7c14f85a129ca39d69048ec0853f3b0473a83ef08ca0d9c16a873f252a1e1c57f8e0d02f616dc1ea93d71746483429d865f0dd23bdc72889950daa03f49408191067a039c14f4f6b87de3daa73acec11cea49c4939c2ab05463182938c3df0cf620a490585f324131e1c9045253945e33d45a0521f87a619c42528f071e1a15c42d7925306d21a5c90f5253998a33b467b929112a61f5467d87c9211602649295065a0ca4a2c721526d9a8a517c702525384da0e8c4904ecd9e0e16bc16a8f0d27363b32924c3a124870ea4165951aa473254c62a4c4b98963412916d22d043d48ce1ea8ba3281a48aa916c61b2457129410f93f50ae206fa913c77718c9487e30d876095df299455a8aef12a62bda8b6c4a50a0e07048b685ec97a7158c9484887910e2f4a67ac4a51d9a33d2909ccb718c234048548d40a423400c6b64e63990e289641f8d6c8487168405194d70f9620443ce8351057e0b9c1218b66905f1f440c6408d87a608d491483f70e820384046869f0d3a398c2bc882e85af0b5c9b28a24a41f126c9d7490581962412906d3d727ce2e8a1b9c2a706e60ff21ffc3ff2a45481648085f0a3fb0acc1558bb2a35f254c76a91919c022124680518f8a5a35da8c4c52d1c0145c661380a3158945b630090548a5b12dc2968df689ab12dc26a516b8b864fda8b3d2590eca13b431081e90e3a1424a10515f879e23f2400c49b0b962002455c8ab175945769029290a25f169427851298ba2448e1f988a522464962066c7dd0199448e3498600a1fb180445250ed8dd617b2825d04b085d43ae0fa83ef03e2500c288869507520e6c0df834ca1c717b491d50d9879e1d4c91d86eb026a17b430f8298a16f16a459550ad9de242a282cc0a320b22ed2854c3dd06a20afc9e984d883cb168405181e516cd428e3e4908aa007168432c80a3176a400c773444587f24a5c292817d1cc609bc2225091858e0c32845c5a1296d421e7be9354a0a308d40f9828f28560b8a32ac00f001a1952825c62300da0a6406d84309abb0034071433b8676394a4e0caa50fce053c14e85db13de12942db929b11de053481585351696270442492cd165641448258d5d06b6441431783809abb254c6ae49c1829e1f9c55289ef11de4a6c14e902b16962702477d3d71d8a16dc25283d502f61d041f98cf509fa23ba552c14f1502053c552878915792a963f3814f053a22dc94b869713de2a9484383cf047d421e2cb902b0a6a41440998e910f12332a828c7891a192a964f788b7154a1f9a4f7c14f13dd41361ad82a726ee2f72825c78916ad40ae3c48d5e93df1e244f74f2b825e10fa11fc525047e1c72748c355087f10fc39e476f8ede1cf23d0c5610f412d2e099812f169533d62528a271655306e19980ce850b0fcc3b4828506992a9625285f4944f1a5c4874917a67647fa442c3e50e021cc224cc4990f8d1f9e0a792dc8edf04141b792528cf70d9c1db83fc829f1e240a745bd8072463a2b1d20d09b30ee41ee876e85eb0d9c795414f829e06ac17b414f8f0a053c17a8593053a2b1c6c08c290b7614d426c414f8f0a16f417b82f5053a360429a89d31b02266c2d78d79096e4a5c29283f9158e05f46fb8cd5029e111226ccbb50f92220c26c449990ce4f4219cc7c70ac61f2a17bc2f505ee1e145b042f785ea126445b85bd27ae0f540bd829d0fce19ec32486450f0a3604250812f0a6a17043a085930bbe0bdc4408c1b07b20fa49059281076632243dd8339244d1f9e3c282f5116e16f414e8d8117461b5c2c984a1016e3b6407e812f0a6a0bdc3f383e907ca35e464489171a2d210697992e08b7b0bd44eb44d98942177a24cc2f513a510fe082925285eb2214420843f145e0a74420843f0a96221494d85250df24a5c34b86930f4e164c300871d047e0f3c2de85bb144e12642ef8881110620543e484d905ea413454f4a279902) (ReplayFast.packedGroup 6 0xb9e1ea85b709fa03f408481911c0a039c66142c191ea17c20c6cac522e216840c642a58e421f543e4880f280e06120f2c6650f65027ea3682a5036605f40f2873904120c4439f877713b2309c6698c87158a0efc1f58233020a0b6c279814505b2175c06280d91ada172434782e70b5e12fc2c68459013e1d7437c855124c2149a04fc17504660efc46188c70f921e4c3fe879b030a0b0414484950136027c63a820708361fb2173cd6d0d1e172416c80c507d62b1466981211aee264c37285451ec24dd43738eff0f8e008c2b588bf0ff22134249875d0512224424a42db99a62b141f58d7f050e171437e853b1ada1a3c3ae88c3118a1f2491b8bb50e7a25b42b18d60855f04140b68471087d0a960d581e504120c44003829f184e334c6438b5f04660fac2e682a51ada032c34792910fb23c743fe879b1ac20a2422d91b7092a125c63a42a582ee0fac1df823307aa16dc39c91b528e61f5407e87f328a64f5c0c882db0ca24f8a14fc77703c90a1e6698d7f231e2b120f2c00703ca0d3c1528d8b197631946828f0107ba0a8c26c882b0f920a1c5cb81ab160605d40828b6705ce406c6ec80991c0a19bc2028ba11b6a0c4c2a684e91c69079600382a51b160dd465d8c650466362c15183dd1e023414003829f172e13640d58eed1de220ac58181e505ce376404c866f17424afa152c4a511de17d40d9429f800e064c0d988ef19763194143cd8b04a72f4c6f9408387d60a1a003c083000e361a122cbbb057e2f0a0f4c5372259050625f8a1e8107001c6138f7f04a6020c1e7928d048904ee38081330a76269440b881b0f2621bc2b685008107001c669836f01060e0c5e482af038a1b02041c00719a60dbc12981e906fe04ec06e81ab05b22b146bf853b053e35b40418f7e827707a40038c87054a1c9c7bf800704a6334c1bf9295035635b4562836f1afe14b429d8d77010635fc20292771aa6156c75b40838b8604141008129028204ec0b6843f11ea1ef42b0886709fe10640418d5283d3001c669825303d209141a08f7e88e70e6c239434183562b1406e836f077e05f439f85d9040235b409491491aee0d0468a87671afe49bc0a1813d08be23d4010807f01d91d9e082853b133e1c042e18e9108e31e843de424584a6001c6b081ab08e107a67bf800719a6094c643872703562b140828175054a0dbc1df81e91a2a0afc1f1879f048a35dc3df87fb080a35b46a989110a9a03144c641e984a617640038cd303562b1408285b306de05f439f87671afe14b429d8d770a4a4a5c74181e90e9e117426e91968ecf291c09090ae8e4f094c0038d6116f206ac562410d8dca04349ba923527d11b060ec9134867b4a4c2b794fd0faa1c8c19e468da3fe2ed46e2446f8e4e4502129c0071eb2001c1298c2685d704b41b19148850b14ec4954253850a094c0038b5f1a2a0f9409682eb190e11bc6b082511ada21944de8d7f0fae14ec4a98701246e35dc2828563883210146a9446f800e19642378471a4222b12237c0071a2a04b41f2931f08e235fc3b38d770b3215146b6845b0936172c94992630faa03f4422846f1db111c6096853b12a630bc4428d770faa15ac2b08e23108a026423842eb800e2d7c5108d6c850b094c00382eb1ada06cc5af8a21190e09446bf853b025e172c1f983cf02f6261405f8edb050a1fbc6bb80fd021e2f247b2823b096e0084157816d03f61ef43e1920b10ce227c3dd93d109fe123437c848724f21b041808a1885d7001c5af8253058e0fcc1e78d611ada20048018c870ac62b12142ce5511d9094e0038c27050a001c12982eb19a50cf640789da85d72d7c68a81b3057e0d541df83d51db603f46b685cb252615bca7e87d5101e1c8c1754253800e334c2c2800716be0a145628d6d1442321c94a836f07aa3b6c07e80b9077e16cc6bf812f0a7605b43de87bf24161fcc40787bb04a603145e48f39175e03b2142c007184e001c142829fa4223582142c007158a001c5af828519a6358468a93511ada20042e58c870ade1be4a714285800e04c4562929507e61cfc0bd83d526a24f5c5d194e30cbe4f9c3748e53132a0cf414b41319cc63582003c7871862001c3c38c61053e37540988d4106ba0a145c980dd0356080457f81290d1233ec680468982ea0f6c1dc82bf020a149437c943d12e6205c40c85650f92203c40f945b03090bd61ed83b907fa26b441542859bde172c1fb91af1c1a17541288765125e3402098c787053e37540038c61077216cc0988b9301ba06ac16c820115fe0dd47068129028204ec29d88f52a02380448a85f082631e1c14f8dd5000e0a1490488db020e04c2142c787053e375457f83d51db603f446d920882633804095c9190fee19ac37486d5121d001e3c380071a82318465b927307ba0ee41ae812b172606ac57f84d910561f244d691ff232104ae1ae8ada800f3b043c38d99172632dc9398c61053e37540d58cfb15fe0dd426c882b0f9247fc7008a471c1a14ec41687990f8220a43fc81750bb208cc1ee83b9147e340408282e705ea37bc122809f013604a4098812b057a08041428797018a1be497586890d1a001c39a4d998f0e318465b837515b739dc26c49ad82ea26b2253cadb02ea129a1a0c0dd04020fc4946852507360d0414a4cfb879e4a324d6c105057e0912253cadb19ce)) (q (ReplayFast.packedGroup 6 0x20ac26c8cbb01ba386c86c41478d8a1bac09a413f848a04fc68a8b5f028e362c37f8d61013e4c7c77087d50fae1f243cc8849176a35dc56285451746096636b8734828f027c1e78007110e21246bf8d7720ca03146b680cb190e087c34d922b0c520a6209fc24516be06cc04f89851aee16dc0bd800719ea362c16383cf0e7e094c6bf8259190e0fbc4128fc9254208ec09f834d0e2a25ea09fc147027e402212cc007013e33d46c58ba327ae1bac2f68d6d0c5e00641508bc884a70fb437e8f48848b027c0038253263e09143bb8e4d0772212412c8a65172e2e0c4438e6b2291096612c8d45160625747024259910e2bbc4de933b0d190916129931f048a1ddc2db8e4d013e0f3c003828710922e8c9eb86eb0bda09645cb8d451c0a04b42a2952d24c603f40c880e721b10a1e59a8cbb18ee221c4248caf12a632aa122c777263e027c003884917461bac12289eb1cd6393426c88292416219c4de8b4f16f62e0c5c585c30e024f42129c1b304a6027c0038ba327ae1bac2f6862f1eca1ddc003809f19ea51e41dc8b9719762fb44128135055a0a641fe952d018a39f212bcdd916060dd45b34253800e027c67a8777048b2e5c1ba8252848719bc2528ebb0a0e0e5c34b861b0ec5075e2d781d6840b035ca0a41d78e9e1ba4493419da81a0e5c093418f933a23d2093ceb1024e1d9209ec3c505d5027e04f8007031e04f46138a891832302c0d992271622313462c814382661d9a09ec18f013e001c09e8cd3154e33140a18cf703661ddc0c98aa7198a0f6c1dc8d0518960a1c63686510cde0a8c12b84a682870d6c1dc914923fe04b43e487771056312c26c8c6c827b04f40c78ac5020a05d404f8d15057e0d5412183bf000e0dfc3cf8d7702861e9c06e83f51b161ce41f386ff033a439c094943d102e075c4d6419d9a2a362c37f83e70e720afc1aa871b1afe467c38281d7102d050e562810502ea345415f8355077e001c643823307c64e7c0e181431b161ce410287c7031a06146b08099049219bc95f4143a52e1b0c143413d8486063c04f800706fe09143bb8367053e0b6c06e831305ea04140ba83f50f4e0f6c2d7831521ce04a409e814306d6067433782c086d70afc1c98565102625cc39089da862b0afc38d93531c223ca44cf81d70f7d0c4e3d38ea685b70afc1b382db05ea0a8c3bb8cbb0d122c449b842db87b62a5c26c8829102a269457b8b111d4d0a7e1b38ab5053e1e9c9a5429f9c9631dc1518b671a5219bc143934a848b0d9c09094131d263a5c12283db057e42a414f87a7215e3a9c4e487771c090a7e54b879f19550916a098121156a34dc2a2935d021a42f412286330ab90a1e2528525252e18842834243831e06ca0ebc3bf101e4f943c9419d9606090c6ec418f87aa063c0ce8c27000e1ddc9168c64833b063c04f8007035630646058c27164a05dc3bb8ed518ca26ec467924b18aa15147a9418f813e29241ea8007031e06ac0eb922d053e0f5498f837f035648b40ce82871a2a269c6c542879e0621ea12cc61b043d075e0c7809f06fe4c7c52481d7033a05dc12c8c8717920a84a78419d833a2d7a12ccf03059e0a1c8568bc283af063c04f8cd3177631b45a08e4b07720dcc0eb8828831f0f54003818f245a096414fd4231a090966003809f263e06ac0c7825924660a7c3bb8d15134e2d7a14fce05172e35140848545025a403c3e2816c831f027c98f837f0356063c6698cc518da2d041dc823309b20a8c4148ef1138a032c676418f800e063c12ccba327ae1ba433282038c5e06f20c7c0071492027c98f837f27ae18cc3618da30aba465c8a391cf049240cc0c780e7217a41e4084827d1955075e905929119d9027e0eb829f158a309c669809f179207141b58007040613f46c583ef070604340d98d7701ba0b646bf85c50dfa14ec1578129035209646b0866f1d621014978900684b32b14613810d1aee16bc08281c506d60efc5da91710b421f343e593730fea20441c882590dc64fa214fc1d7184e334c04f8bc9038a0dac003820309fa29241c1829f062a3c74295429f9b1635fc37e914d267e2e8a0ebc007040613f49138007040613f49e7809f07063d9414f8007040613f443d82ad1e063a9c0eb88d0853f001c10184fd013e29247b2838310f63c0c9e74203853e0c4c5628c2719a6027c5e481c506d6321c1198007070604340d98d7707e20d046c583eb05b64e7c0a282d9057a080c1a14341894a289c8b64313853e309c04f8c87000e23bc6c58bc9054206ac5af80191ad90b3e15682a317650a1e6368f03176506765898f031681027e003809f03e20674167831301ba24ec0fa851105b21a541cd87b3050d0c4e003809f033a0b3c0d942e787da0c4a167c4fd1b1635b42e481f105ce13f46c581ab16be0fb41ea85b719a651b41f78d7702121514931812917464f5c9cd940d0bda06fc167419d8eee0672189d20b117e2e9c99580c50252500c7678f6a833b067404f81f1000e13f46828b030626037449d81f50a220b6434a839b1c2214b43d98e04862706cc0cec09f28da1ddc0ce42e787aa16dc4138bc11985067600384fd035651e45cb8f1d09fa341417388db1c2254b41ea85b707de07c45d193d70dae19940ce87d5101e517415e8515104e3814a068545037e3b94931419d833a066c062812921d5) (q (ReplayFast.packedGroup 6 0xf3c16c4355854639fa18cc09903f10c5600b8405019e021484c42db879647b411b8673048a02ec4e589770bb20fe4201890111b24e2c16d86e7088e27f2189c5d90e8205f4937845f08ba2404205886c83531b9c0768efb03510b6e46c85fb0a4e131c37342d9a51a3aec4e942779d362ed20cbc177025a09d40cb827904ee4f82169d08f12ed0aa61ef8e3e853f1e9c4cc42878b463982137c7110e1609a626581f884cb0fa498942578b9a0fb4390875c83f3234c93d41b5873218aa0d1c06324ea011206fc041082101f60078d5c8027020403e8020800f001ca048012817b02f406f816502ce3e6206fd0d502c23fe205ed1cf2182058c7f0403b81e64b22009c00707a61cfc01d801302fa02f411a90db01ba0fd44d08e4729f20a5407080b305c618940f98069121a037c843857121a50636a3f8783212605747c64147a60a354a05ec18d000e004c0d5803b07a61cfc7b28849028e19c45178f0d1e0e3df42b98571048a068c1c09045017a06d40fc83a304da02b42fd80fb05c61b9c07586c5085a4cba0fcc17d12de07e411b85fa836b1c6c2ab8285036a34ec96c91d283f303ec37381a8817b4eac94c826904d60e8c05e41a3848a312411b81a303f109160598e2883f308dc1f885710ae61c0c50b80d90351068e1f893ab04d602cc38181a2836b1c6c9a98557050a474a0d1c2c70602047c9c081a306850636003803b039e004c0be83d3028e19c478685170e0e1bac7578202828f00ec0038013088a3dfa05ec0e70351004e003803b002608d405e81b2827f19c40a38f0c817b02dc2db8ba3244226e2009c0130365027e1d18bf2802702f40098381262e001c2db8f07031a04fc7bf800700262e8c01d93d70b6e0994336809f12b243cc1d18921029904c631081bc817b001c01d80130366073c05b8ed9017a4f5c5d1810f12b219b4489836925a601ec0fc93c0813f001c3388013025a04c2009c03b000e004c04f41a3802e415a009c73f0026486406d892c831b068c8fe8cb7054e2fa204fc09f031a06ca0d1cc871b0e0aa45e4418d8076001c7bf8671016e3b640fb8a151745027e04f81b2822b15e42c092131749027e01d8cf5000e0f4c05b8ed903ee3d9407e8115013e04fe7638b5e813f027c46d947307d2321a098cc77048a2d3a02ec00d023900ee003805d02623c4c0d9893f125200ec11a83d321b603741fa8695052a077482892c682633dfc098805d07ee001c11a83d30e7e06cc06e85d905a504c602e8f7f000e02dc76c823512b200fc0ee817b07a62e7c1fb81a280bb04c409f8c871ac201740c68ac50b42334c68a818d158a001c33882bf07c60d541e981b51b161ce408283c102ea4dcc0c481c30f8e4d9c13441b5800e19c41e98a2f074d0176098813f190e358412b80071a2a361c56285a119a62b1408283c1057e0f8c1aa83d303121e7c3e387cb1aee205440885af0ee626944ed8d8b1afe1b5c25f87570cda24040d9805d025206d4294843e84af361c0d58a2516bd04fe098813f1dae06346738aa718da4f3c0038a2f243e2d02122cd411a5220fc699413f86ce04c4003837f027e3b147868f070dae16bc12b877724da2c0a09fc13106fe0d9c003813f048a3b04763899b0b5e095e0038121282606cc1378557050a42f2122d09b027f04fc00380b71db203f42db81ab02620dfc1b383d3048a3b049eb8ba30cda138427581c10dd2236c12b85d507fd095e6578e0d055605347358d3b195e3ab47134245a7ae001c09881ab016e3b64499924d132203f42db837f06ce0f4c7608ba3281a06fc957876129da16e4735809f086e533c4a5910a8263001c098867128da091412b8c8719a635845af81ab145e2b146c58d6d078204142d0873d0d1e17241f587c70f9622fc408875d0dfa1c846bf82ed05b2070c073826a84af1ddc1228131000e095c9298d0484af04c4003867107a63c347838a2b0b5e4e6caa28ecd000d0916098909b031b3b1400341318f5a51b4098818d1b16361c6438cd31ac235b45af868703562b142d0873d0f8e21341228d7f05b2291c0628d772a4215144d942458b421cf43e3884d0a76170c21f8ea52a4106360988007027e3b043c392091a022e4c57f899b0b5e462209fc1ab1d8d04c609f81311b0d04fe1ef813f1d821e1c9048dd51a023a2c57f413f800e02dc76c80fd11b639d204fcde710ca32bc706880d1b99001e003809f079e3aec09f8c27000e027c9138cf5110e08fc4248c1918b248e4592413f813e001c09f82451ac208fc4248d770a8a095c68a931f050e06ac56283c5020e540404f81ab158a0f140c687c70ff21e740ba8007047e362c1f38739053e031406e8d6d190e1a3c1198318853f04a404f81ab158a0f140c687c7117e001c11f8d8b0dfe0f9c87383f5190e35b42e48468850f362c68a86ff1aee15142cc87390e3635fc2ab85c5026612dc7af93d110d239644104257813e21246bb8007047e362c1e7873f035631245628175078a041c0c687d1050e095c6bf42878e72519211fccf5047d09163bb824484af0b6406e8e2b012619943624245813e21241dc813f000e091498f81ab047e4fe47028d451606095c1518cbb01ba0fd48a481290266439c708423f879e4a5c4438697047d091604f88490772001c0d583f119ea2c0c6ec8e05176a0dd48a487c90252) (ReplayFast.packedGroup 6 0x19ac25c927f0a6a04bc3938e83093213bca0642f785ee1b3c66694fd1a1d1b3e36794fd17fe288466a46cfaa1e288460746718ac20b6615c8f1d13810ae64eb85db133203744f781ab088a0ae406087890a7a0fa42f987d510c210144ee89752956515c66042b9835614f406e84f30bb603042ad854b025e1c9c34689e5085e0b643c482b885ef0f9ca7e8c6e81bb1e2433886fb0e064f5c5d183d507ee1d040d5817b09e6176c17b94091db619ac06e84b90a6649fc09787270256180448786f512661d9436793011e351c9e0a6897906fe4412382c7851af10bde38181ab05ee2a02381c3d524591bee3c489d70ce206ac2dd821f0d361be429e89c101ae2774362856f0cce243c6ff46718bb626643f385db1e3a1a92250c4a10ce22cda1ffc40307fd0b4e31982d28a63105ca56408d8e820fdc09b80e1011a3dc432892490006485216cc53105b11b9e0ea8baa858316b416041e98b8607a214fc29f1c811b8e1e2905889ab166c26a437387ba0dca36cc78919491b062e591b68ac70f8c2b146ab8b3a3d521fac66307e91a964e98f7e8c870f7c3214137816604da08ac39d02291a7e2e088648d1b17dc51340c185aa0302234c2d508d1053e232814e8aeb0fbc49a427587c609d228dc5750a351a264aa800086db07141b691468ce3128459c464f8c9e199658b824d2045193e8b18e31236119262dd85c116b9190e1f683e9191918ae15f8357275918a614d81fd13290b6624e82d88c4b23dc64243e187c22e022fdc3f3069917c64a48d5a88e3446c8fc84f723c10d561aa84708baf265432745b7807a3ac22dad2fd0cf9166632880030249164e1ed8b52832b065424584fe8b23136c092456da4164caa2a3c4e70a8d15964b88d6681af035c1e582d5018208d42ed8565281247b47204565938215820ffc74107ee03841e580bb03fe536c4af41ff879608d405d80af026e09b42b2802081af03744e080d71dc6035c05f82d5018225f405780b90e9a036c209845501d9037606e89ef01ba0b5406083cf0fce07fc16383f7022a4a8478f8aa483ff03743f3829d05aa03045528f1f26a241a206ec5db1c820b5406083cf0eaa16cc3358b2b015e035c05c89d314961a7c06d81fe81af037445b40af8476035c22f80af012d159606d92428aa3195c7734547975613a4185452b9ffa3e9c27d8fe886d715cc9dc43699bc2041c5734035806a4e8a181d11509f6476212ad4970379064631881bc82d7412c8ec40dd82d6270416a80c102d603742ed829f079e455437581352a220a6430f836882d7176c0b58e40826f08d41e5813682d706ac1b58aa4819b033413241539f723e9a087cdfb036503060a9846907ce06a43c480c10a562702060c5db036614d42a383e9025e27042f987d70f8213cc2ed85b512fa03f4087825502d601c40c880c10ce612042ab897708be03b418180450e5e447a0c8c54713821df42da866307d235ec7a486f9079a05ec2ed899912a61ca46ff94730fde4a0407e90110321151e2a889c082a7275c0a994090ac1054e4eb89d30352176c0d983cf08d206a40bd85b709722e8c9eb86eb0a8e0fcc3f782610c923b64487830102a5151e279884917460f3c0a685470ac3053c54045479db602e418184f30bb6155c2a5812f0a8e405c87482490f0a40322a3c5db0a96155c87c44b98f0a3ba217bc46505ed1286250868f0d0e2e6a250cb810d0a2df2234c78908d2164c25083e703522d742e0877d1b062124a4688f72416220455b85de88d31284234902a89430a74234c78908d212843be86631b0511a62b084a107ce12e433185db1332151c3c4866313ca170494887d524161f2444084688a8f0f2c04f91ec88d3198c6528595285a11a4202877d0803151c2008d5688d311a4652456384660a849ef44b98cc6176c4cc92950f12198c6ff854b079a0fa42e084b88a8f151c6ab4561894206a42a8c6630a7b1e244f6452b8bb613aa28bc6190d55145694887d50f9240a477544eb9dc606ca250c3e7035212843c2890889431e1477487890bb639044248d790b2214f427585c1204212843e944eb8bb639041f489d3252a345c4248d790a7a13ac56394092042403448b929089d717041e7829d09733b6c096836301fa498a253c6d909721bec162864289330fcc3528762892720e479a43e787ce1e2463443e787ce1e245db447194ee0ac454c43e787ce198c222c78913c10f9e3c4814f18fd0c562fc86f2835306a43c483130f1206a418a814f19950c560d48789062a0fd44ee431583521e2416d43138f0a335216dc77519b10b6620c91d883530b643c481ab154a0c4c1f381ab154a02ec1e585d907f2176c11f897705b647b44bf81cf03aa0ea41c081a90a960c542ab8dff0a4a520401d877d06c644140998d82862706ac55285db06261c3c22244699f023302189c1ab154a176c189844599f63902189c1ab154a17643a0817d0bb608fc6528dff252e14942cb942d0d261a5c23485ad0626152c38e87cf0d96160c07e811b031211143e581290f820d8c0b64469a52e1a4c0d58ca507f2152c49083630efa35ec79d8d82888f12647c044458402106e06786e688071a3c52943ff8d0e35ca16cd073079e0b643f343f58a4a246c12189ce87d74e2c4bb40d981b24d3a1f3c0bb0796149494b862114050e9e0e7897686d7)))) (q (q (ReplayFast.packedGroup 6 0x4a6437c8e9f1e920ce41c28188899f095c18943519aca363424d8c2b285a0d4433f80a31e963b9c8f993891096133c4174257802a36242a580151b1214c46bd825712c6360a14dc1350535095e00a8d890a6235ec2aa84d71b220fb46b885cb0326095c279853b025e17cc37e87d70fb61cc491b88c9096a0d2c3ae862d090a123488a91f9210a018c972934709e115260d88ac88a63005426b8d9104ae36241298d830b9e154c2f244d7802a095c6c485d1036254bc56485e514a2322c2a98d7b07d2360c2ce810704c5095e00a8d711b12169c2d585a51aca2b246bd85b316c6095c6c185491b2254bc645810707d2165a12bc0151ae216cc5b185cb1b1216946bd85ab1592041c12b8d912a5e4a546458d1907d215147614257802a36242d58ac90b662d8c2d28d7b020e154c6b885cb0b4e359422d85790aee15c42b983ed0a8a16ec3e3885f26ea3e0466b942d1d86346490c8c8b0d1e14c412b84d68b7700542d98b6307da36242a98d710b9615c42b9920b117e3b849488ba72656346464580c502520fbc31685210df21c343ae86810537265414d453191921f6c463879b0b96032c34782650a6212522d9c015035e36222d7c7db0b9a480a2cbc0151b1216946bd858f04c7171c097852f1e92098c39292628b2b00540d88d888b2704bc1a54561802a36242d385a5087210322a4c0151b1215242a5c1af16c5152625b85c50e7205dc1f685e70fba17ca29fcb630eda2d8229ecd830eda3602299c7430e8a06f2291cdbd1ab61e046df44fd96ae1e045b944b9877644e480d446987ee3da2222c39724a9100681a824b049a40721f3c01507cd0fd63bb8e1687cf001c4cc43d58b8e4a4422d8419092e032c92e4395802a309c8778cd2871b0e345f086e117710e3636f86e517790d9600a877f17290ae63bf82b886a3363461586591ac90c663bf877b0ed6363a17bc2f70efe2912189c3130ee61ddc6c643139b221e1c70f42f797de1e1c5e642db802a345476a8b5e85731ddc684429d8f021dc45cd42778ed62d920d4c4030351094670482b118ad07163bc8b84835332243418c80832b260c290414f87be164a088c8dd0222210a066c177019904fe26584808227187c1a440dd86a20edc98740d7930e1632005c0e90015014660287ae802b1e2402880150bb61a944cc814f0b7e3c744288319080a1524a584051802a176c3528999029e3c74428866305b6506c3e58863020a246c36b86fb0a96135a00ac7890bb6035c720805101ba005409f831304a211a200ac05101ae037494a8195002a12e42e087850a96409c754950c802b06542ed80d71c8204fc2d982d500a2037494a85d502fa14941fc837f12f206a408981210a9619c485e91670a2600520d4c66b1201065609f85db01ae3904a0482d500a2037494a85d503560f549eb80b909723b6c33585c101fa217448089210a460fdc29482f6827f035c2b040dd8f0a360206bc78900a2065406e84a5027e274444381a907ce333459d92910faa1f2406b82431d76246ca048f1d0cde0e5ca068bff153e26a47928126827f334423487a7027e198c42487030c9230946af948d1ad609dc561419580a2065425281c501ae3aec1cb8920838b035c12183f51e3a35d45ae8ac326ea1e7c3e38d13241613f4312419585aa014477989d1252a11146ff82bf07c6053c0ca859513d21b640ba897926e6506c0e187cb0f921e744bb88111106313c4ed823312ea0e5420287370ad210044f24195829e014477992951bfe274422285d50e8205ec0d5853d0b8214fc2b78cc10df249bca76876513ca116434083970d823b6c2ee80fd29f9053e02880d681bb17d477989d108d103661568365038a0e3437140d7853a053c6af40518bb60ae4352878500a20ae406b878919a903061e48737025e05d425b81071f02539c3e3920b10ce45ac0ca87ba80a3030415c80dd0f0a176c72085612812409c80680d92a1a04ac81085db1c820fdc2dd853304ee2a042d9859711e21b5c3a787531d064a043b286d50af601422cbc7890e0909de2cb82768a6b2d648018b1a81b3165c06c40c18f0a1e2406040d98a6a1262060c0c10b5e0ae406e85db19aa2b1c6448535154a165c79f849916c2345c352817d0b660ae406e8ac70bb2149494b80d90e223a0c296874f0e0a070416084c328411b3e1cc94d48bbf241492d82648b5f0ae44eb44a3aa2a351a16bc6e90bd90abe1b782ae8573037436782b90cc62a9215cc7890d9e0ae406e85bb0a66214416b8aa506330c6420294b0893b19c45df43198b5e3c1c7eb84a325ba0c6424e8a4c863316bc337874f0dd2165c7838fd70bbe220c3e486c529ae186418c44a38b2e128a3aac6fd0e02346a393c21322550b5e36782b901ba13cc16b85b30cde1d3c36b948d0df6214425b872685af1b3c15c80dd09e6523437d84b710a20b5c7eb8f0d0dae1c9e77f82da85af037415c88510df64b74051877505ae336237dc7751af91b3e2ed82b9133119c60828109158117d63c489dc85b3132c36242b98572037446042b98f12037416c85f505722a922fac0dd05b2165c299853d0f4e4a5c0d48693093217d46ff449982663a4216cca59154a0fd436c419d833a246a15cc66307ea090c59d852d16b5037616c85db0d4a0ae494d80dd01820b649eb8ba307aa13cc2ed86711db6) (ReplayFast.packedGroup 6 0x1cd608388da8b2b04ac26a88db020e14ec1ba94c9020a1dfc3eb81471c0e1e648af88c707e61b5c69c87010e69135623c8595035e2e14533853b117e1ddc80d8107101a2e6c29687cb07e6051c431915f09aa2e622cac183025704ac23cc0071c8104ae2ca812b08f222440d88a6691233b544a9814703620c644248af0825716540d88a6711b614ec1ba8777160e0fcc18c915f02560d560a3810915e104ae2d283f30ba21d0409783df1cae23f441e8765256e0ed41cd88910df20aa43988355055a12d40958a710b1a261c2884595835e06ac2ca47e7800e1f9a263c4bf098e048a463c5a92995231600386ad1c81230e0d780070ac21e043a148c18f0e1dcc6ac48bf877653da45bc0070dc5221629788848bbb224452a81af0bb9227e2e683ed1e4e066a448ca7d116e2a142ee88910a9e2a0c44f8a8681bb04b406e8e211c4d22de1ef8777151e22dc543877f151a151445f8787151522fe94a8a7b110e29e454185cb1ea5227e1ef85dd025e53243eb92370eee2a3c45b8a850aaa29fc0f486f90e02227a45bc5dd1e92254c37c889f914a29ea448ca7d11221dfc546489194fa177472f8777151d22161b381091ded220e0828849028d054e441815302ce05947c448839f4244140b19094901b04bc0998b5090030afc082942886770f9c0038e41101a20041ba836f0e0a0d3c39492950b7e1df43878767025e0cec2d582650fae48dc0f486330e850cee1f9869b27ba0e6c1d782c712a20cec4764881800e26fc720487b8dc61dfc360485187960ecc7328e5d016621421b0c3610f4121b63bf85f490cb521431d485d8b56078c3d0485187323c12421d38b29dd209600388250f8920e6905882fa5221702413c5cb033520963bf85da8e071dfc298c5ab252216fa267c4552561051e3818147035e2d0a0a3c531155233541ef81930e06051c29484cf19fa171c09785f30faa1f5c3e487c1246e406c67c855519be1ddc1ba8d0702de2094663814d06fe1c04881843d0a09209638188a50df207a467744cf8e0614c45548cd50776258c67c837522921ddc0968d07252a331a0a3ccd5104a33542988aa9028e33e480d87c72416532467e9295198e133c94941478e06169466a8147104b1ddc6834147a64a1c0a00ac015028d0b3e00a82ce800f0054003481f802a50ea40bc0151cd50d4e00a835290270054a19480d802a4c7a400c0151ec91fee00a8e4c8ff3005474047f7802a3ae23fac0151a751fce00a8bfc8fdb005465c44ab802a12aa3f3c0151c311f4e00a8dd68f8b005458044b3802a12ca258c01509611f0e00a8cc48f5b005468f47a1802a34523cec0151a851e6e00a8b828f2f00546bb4789802a380a3c2c01517151e0e00a8af68efb00546bf4775802a383a3b3c01516bd1d8e00a89d88eaf00546c44745802a35823a1c0151aa51c4e00a8d868e0b00546694703802a340237dc0151a051b8e00a8c628db3005462046c1802a309a352c01517c51a3e00a8bba8cb300545d94649802a2ea2311c015178517d600a8bc88bbf00545f545dd802a2a222edc0151589172600a8ad0895f005425744a9802a12a22e0c0151be116fe00a8d6c8b77005465745b3802a328a2d5c015190d165e00a8dd48b2b005457f4593802a2e522b0c0151b65152e00a8e1c8a9300546da4531802a06c468044cf8b9633ba12bc77704ad0c663bf878716090c4e18c831288971dac56543518eee1dfc58442578efe36ea0b8d223245105ae0b5844b062505ae00a8d890a9600546b88d8902d60d446c1854f1af6095c2ca8ac902e247fc61583eb099d135e007800d026e038a0b8c0151b1205ac1a88d830a9e35ec12b8d570b2a2b240838529089636442e483ed1d8634643e387cb24161f04948817119160b9c5e644cf802a36240b583511b06153c12b840c889700546c481af16c605ac1a88d830a9e35ec29492951ae234642e583e51d86041c2a44351802a36242a582571aae53d46b88015025e0d446c685c702d636242678d912a5e112c64588710fba0992267c16b0a5228dc2c9435186a235c2225c0150a52362428286f90dfa1c046c888a51a310d4609784f304ae355c20c849f099e112c217862306a24462267c2571aae127c8d086ad0d6a4a7c8ee416b802a16cc5b18d8902d635945368d9107da133c6c18d7104ae355c20c85f309ae04bc1eac7d7246e0d2a0b5c5b316c6133c6c182571aae35c420c849707aa322c0b584d784ae15346ab43518d0e0d44645417186ee05c20cac7130329133e00a82571aae36242e785610bc90d4600a8d890d021a0c9f98d908673172c2ef4257802a36240d880151b120ce44b180151b120ce42a985cf0fe200545648d7b020e362419c855304ae36346b283511ae2126c2a290cc8027025c0094351824235ec56484cf002a15146c483390aa6095c0d78b63025a34646b88d650b3a363424d883f06a23d1c7a292191915133e00a8d7b0a8a35946c483390aa6095c6c6803b09ad0ce600a8d89099e360c2d98b630b8e04bc19c85551af612dc29481b113ce2b2468c859d020e229413186f9070a111a19cc0151b12152c00a8d89099e174419c8fb31af50ce600a8d890362133c2e882570bca00546c1852f159204bc6c68d890b4e359419c84d7a22a126c6b84339820e167429784cd0b8e064c0a692f3114a)) (q (ReplayFast.packedGroup 6 0x2d240fa81ff1a424e84a978c1118e24aa45e98d1c83ff1e1c68541f59a161ddc69241ef9c121ddc6bc41e98efe36da0cbc73708b6208c5d6417181ce388a09dc1af110104de0fa829a8223068420d40e18efe16aa04bc06703dd02361e587411dbe04dc1fb81ff046a02340708f71248e0a5404b869d01e219dc0f9838900d20804088813b02e205ac55c8a6914e62c1456f82b3093604b487b41719dbe07fc04683f7026e1d040708f71248e1a7433b81110632053e3bd8ac682772afc573878115d1044604681ff1dbe04442918111026e1d041fb80e11ee208d414a808d03fe0f2c76f809701e201a4100838903e6491c0b880990b4204ec0b58bdf029e37d469a83bb05660d64492413b82223b7c3bd877f1add044609b874107ee03847b88235011a07fc1e58edf012e03c41c4924702e2026408885cb0276168c0cb847b0f9a211c2a8847b0f8e482c9499514832f07fc11a874107ee02341e58edf026e03847b8809701e20e2492381710132044409d81971a1a172c75a847a832f1e042cb413b8222172c09b874107ee03847b88235052a02340ff83cb1dbe025c078806904020e240f9816b029e0eec09d8bdb1bb634b4159835907fa5224414413b822202340b585cb07ee08d409b874101c23dc40ff83cb1dbe025c0788389248e05c404c85a121161f1c3e6920b108e04ec9498d468277116c04683f7026e1d040708f7103fe0f2c76f924702e2026424d846a822304dc3a083f701c23dc411a8295011a07fc1e58edf012e03c40348201022205ac3c38b98822304dc3a083f701c23dc411a8295011a07fc1e58edf012e03c4034820109fa3b7c0ff83cb011a0fdc09b874101c23dc49238171013208d414a809701e201a4100811111a62d82088c5a30cae3b9c42587d108f503c6496885081930ef41e386c08107001c3ab80830b261c4c06481ab0f8a03c43bb854a81e30eec3ce8775026605f41ad83db0bb24a5c29287a70d261a5c2e086f90fda41342ef811111be0c8437d82bd02761b8c07881cf0796219c13f413b87761e741ed877502661d041ad8e510f120a8c26c8b67105a1f4c3e085ad0e3a267c3e786ed01fa160a088c3bb07b604cc82685df103621bc078c63303d21582064c0830b261c4c4df8998811750dc4ed40838e261e340038999000e1e74096816b06b60f6c04182731dbe4fd44e8821f02221b8c2dc87750df2170415692930a7651cc4f3936d0fb21f5c2b584bb07221f0440c923702de03c428281e9004e107465e93c70192022a041c00702d61e741ad87ed032e20a426c813b0dc60eec3e280b71c461e244a98775013e170491085df054e020a09dc00702d61e741ad87ed032e20a426c812d07b604ec1c882bd06e620bc2ef887b0fb2073c1e587fd04fe1be4380831b0eea1704a7680cb1d9109fe45487bd06b6001c31985610a9a05b407e82590619065e00388388277001c3f6879d02d604ec096835b07b6065c13f8829136904ee00387ed0f3a04b40b5835b07b605dc1c98569252604ec3eb920b0eea206441485d5063e0c8426c87f70df221ec0e794ed0eca1b0c383478d800e05ac3ce835b07b6064c38986fb057e0edc4d38ed50a961dd44e885d50fda03740cb82a30ad221ec2b781b3016e1be4a7687650f1a1112389c7e70efe1c4a00ac77d0b861d0c00a912c92f74a543be4971a5824a0a4b7c22d0c7925b69e2822e92d33e7c1258f9a926704bc0998b4c921f243c5a58d268fff16a4003467b88024afa1c4c3ef26d504461ef93f513a2087c2b887750df20aa47a4838707760ee43c4936d0f8a1b8c088879c81070f7c3f680cb25222f4c3ec920b0dc61ff4414867b271e1bec1c483b50776020c3ff82830f8a152c34087f702f64a0482387ee90ff19a443f46718e7e24ca24ec49d0ce22a7a1aac147020a0d524b0c2571aae1dac6ac495f9a422b4c6aa8da507b612e24aec95d221e46ec0ad8fe892bb2574880815d1fb125760af81671f4523362ae88cd23a125661bc8c7a8c4b173c3128b5c92ab1dcc5b2494f8f0229a24a5c779173925268818fdb02ba470a49fc4891fd924ee3c38c80926b4adc73749338e820c4a497cdab07760ff4414882b24161f2480d8b85195a4a446f048f191e2165a1ffc0cb152106a61ff81a91b1d24ae1ba89688a730fcc30089610a7124a61e59090924f0c3416383809233253c8e0491588a218f2489c12f1b0924460978ac2921f2d2c0968b70921b0b940a349098b2a37f2482c8b3241614c247bc29d173123c64788c9f0d0e3702478c6850d06326a477d38b266e104a46cc77b0b2d23563bd8b6091a71e1c3bf8b988a1f143c98492ce8ff71fec2d583e90ecd0ffe0d483ff19190ce66aa8d4b18fa353419c8b5488c30ebc46a40ad8ee6359a04bc237015a025c23089fa919f2b1c0958af891230dbca394883935e4f422cbcd630b2e233c29488d911a6371c2a78dcf06ea22445b988831ded234e46c859720361f1c90588ef1b9e532446948ef91b20eec3bb8ddd0b2e06bc94a8b7305d634aa46ccadd0362165a467c8cf0eee3772469c1af16e5233e2cb88cf1b8e169499248cf91222dcc4678597252a06c46958add11a30eec17548cf9b9e04ac2ca889116e6236c441c77f1106376a448c1af0b2d19861dd86608b2b04ac23c859511221ddc704489189aa) (q (ReplayFast.packedGroup 6 0x10da0f4cfd92202055485c419d8a6651620c9ce5b0326407c12590388327092412691528317283c26541898e7a0414449414386ee24aa03bc07701b904f60928410822f06bc003829e821b14142b3850282070f347ee40dd833a1d0c0818d5112c606746a781e901ba050c6ab83c90e8604340fa82eb027904360ce81031aa2043494a8d58820706743a1813d033a04346ac87430206045c23285d1032604bc0c49123067106260ce810d1ab21d0c0a1952f18f1040e0fa819d0e024aa429d810304ae2d52081c19d03d203740a18d570b4604cc7488cc92a3203fc0818117079204346ac89c30b8e30bc3ea87d70f921f0440c9237176a062c0b78505183a0274026808d0f2231f43d28bdd00f1045e0ce8d4b05ea1f543eb87c1103248dc0ce81431aae07a406e87c911c233241e485a3031203fc0c5802b01323e046a7810d1ab21d0c3bd8d55022e0dce13788a4822f06743a1810d1ab254bc63e853b013235342e189c303d203740fa92a90e0204cc282844302de107c5e281171d96307208bc09b022d0bd60ce8d4d0e8604346ac82f52a5e06bc63e929116a90bd60ce8c79028707a406e819d0286352c2d08743021a356417a884919920e44294854f1aa20dbc24c8f2b03ea2d541a0837285eb06746a7839305ea33221c9c19d02861d0c0868d5922be0fdc1f983f903ea2d544a98d51110e04b419c4391833a1d0c0868e5f1ab10bd60ce810d1ab207a406e879f0a5a07d494a8d50828706743a1810d1ab2397c0ce8d4d0e8604346ac8e570b5217440f480dd05ea21242a78cc91aa2050c0fa88a5256e3a0c388835d89b6508428342f5833a353c294810d1ab207a406e835d19920e4425b8d51252a0bd21c8c1e901ba06741ae8df719910d760ce8d4d0e8604346ac9409183a198c8af8d5507ee0fe463e8a2116a90bd63cf81f483fb48f4090410d833a1d0c086813d835e2d52086c13d021a07d43ac819d134e07f44b0413d833a1d0c08681f503d203746a7813d077904363ac8961033a095c5aa85cd03d203740868d51025e1bf4129853b055e353c0fec849199104360ce874304ae2d542e782f50a9e353c2d481e901ba0d747838c1d23fe1f1c9058ba7021a31f40658d4c821b095c0ce8b5524162e9c06287430b523c1c60e85cd03d203741738bc503fa043434c8695216e33221aec19d1aaa1d6446042f5833a38bc3a14257833a06bc3a141ff820a22420f4c19d03621d0a0cec78703d2106c3bb83db03fe067464c8da907ba06c420e80dc833b07fc1ae81e907b6095c72f81b10ab2037494a83bb03ea4aa41fe882b0f92257c2528887084624c45da81850726026475d866f033907fe1ed835d07220dd412b81e912c606bc0d880dd07760ff4414920b03fe36b42f98b6883ff0f6c0d880dd10920dd420d93a104860d040fa842305ea07fc635439187b616a43bb89a3072110761ba84b886bb07a41ed835d035e06c490b896306ea1dfc5b582a91b5d0d761ae877f1b4d0d761ba83db0362037425c825787ba0d720f4c41d03d2106c12b877f192d0d7620d83db07be06bc596425784ae0a8c153877f18722f5c1ed8433225207d40d880dd0ba20d7429287650ec2367c5b5839707461b0c94891ed04da1f546ca8099214510ce33486930d890d7637c862f06ba0f6c0de890114121b2c6d781af16d630bca3487d719c21f041e581cf1dea267a20ec41b0eee0f6c20e93a1086607d42358c3b05463262235ce5f06824a542ac443387b606bc20d842307720a8c59681b101ba0bac648884912c631ac76a8c9288470f6c9d081af163a06c406e83bb05d630cc424896318023b5461a441d88361ddc1ed8c951b720a8c72f8c37035e06c4294827128122da406e81f50b2e04b42d088bf1d2236944248cde88371e1c1ed81b101ba106ca97841d1b3a172c20d83f707b654bc2118cdf22be07a2211c41b07ee0f6c2e887650df254bc20e81050ade236c0fa92951b59106e3bb84231b760f6c2198d970b520e4420e83df08360ee44b18da906ea06c406e91ff05d622fca5287c703ea04a45ec920b03e236842e58d9b018a0a647b584730a2110ce3bb8433118236e2219c77707b6108c6dd839106ea173c20d83b91c7a3c743378ebb12c6198c48d852901ba1b146d48ce3281a54046fb863b025212d409a93690d9610ca211c74704ad10763bb841d127a0f6a20ec3db035e0f6ca97878716d1106e3bb841b187625841ed877727421e1c6dc441b87b654bc20d8787186d106e3bf83db07ee20f4a9787871b6d0f6e003877f0ac10ef63ac87770ee6258460e93a11aa907f614c81fd0c750e4e66d93751b250e466d8839101ba35642a4893d0efe236c39a8dbb020a36a44248ce2872306c42a44373918635521adc40d082616dc3f843598ae64d32190c5ed08450c7e7e584f91f390ace0d7800684ff4e84003423f8846001a0ffcc011216336a06ecabb04fe07fc56a85c915761e1c569952f27422a4c2ee82a3056607d411f8acf110e2a8406e81af14b508fe15981f50b9207fc56a8abb0f0e2b4c9d085dd06ea54bc54984d9105220549058701185e237c52d823f15410ace2e481ff15aa2aec3c38ad327421774a978a9305464a5467a8341159e24c409085590a7642ca13fc77715ad07fe3bf8aba83eb342c0fa877f1a4507d668587ad035e) (ReplayFast.packedGroup 6 0x22e38286e1011511c630784850d6e021212bc12104ad0c0e238830309f213d488646e785be4342295cd1b0ed6346218fc31f0a5516ce87685cc85b70b6c382451f8672064a237c0b32031016e02d913b08de147c7d6805b2276059c89a815d21c2058c84e85b3227e0c04a3745b380b61cb489d40f3a0c2109a047c0f300721eac010808f05e21b9c90d451f88aa016c89d9165226e10ec00044a98b9e49ba140c3590a3d0216254842480b71c0c7d6805b099e153c005405b8e063eb422b931b2566427489f800100b644d40ab90e10e4a226c8a0405b8e063eb499c9127006e115c3749137045a418c042861900b644f414c9053115a0a042d947038e060002255d2bb095512a641b885909511c0e374913708a210f2374c4e321c245947d6815526364272373c32f05e11b66285877f0db202cc3e946d9835e1dfc3c3859727422dd43bb8ddf2a5e32740d88adf1b7e4a443ea87d70f9248dc8948d2d20361b646e4870112c6374236cc7770efe377c2e8901b025a372452889630a6e374419c810c8a171b640d886d90f0e165c38c85dd0eee1dfc6238c452a5e0acc58f8b2f0dce142c61e88db05d630fc94a8c128dcf1b644b18849187e07fc60143d5891212141ea89cc8a7b24e429e91bb09f6474a29ec4f712310176373853d0ef20172373ce1711ce3612371c4610a55198609780cc8613053497992e51ec503d6a4b830901ea39a20e2c5531c79049e0938b850f0e2d6a093c1271712198459081c516b519863308b5a824f2d6c0938b210f364e843714661824e1ddc5c441278f3606c4a978a6116660f7415186e3094a0dd45b38b6f1236198c75d866f281a2cfc1cb86610132049a371c77f170d07163cd86e327420712371c771170d1b6e46280828d3f1dfc3b343618ff20d842fa43c787920f1c2ee43618ff20d8234cd20b0e05067e1dc82a8832f1b042d587970ece16fc3be86df0b3605dc1f4869f019604bc25b819f032e1f543a28861249e3b6a12ac60104a91a5696d93248d0b1dac0b541318d9604c233dcf5724b115366fc952f194d12ce1e5826c88730e8c1cb92c280f310e403c44ab887212aa258c439096512a621c84b0884f10e4213442588721092210c4390841127e21c84a881bb127c06e4497892e037229bc54d01b901d603a80dc88c314dc06e443d887a037221dc43b01b90e3692f838c87630ec42304677879e23ba0cac5d5032903362e580cc8aa3167c2a8467587822002336d3f11269074e0e986e68cd31b0c91146498c3e39c22f7c5fd2409176e3ff8b2a8b9b231c0034115874a04522e4d15f000d16de3ff90d28b070fbc78d42e78b9a0b9a2b7c76b1ae515ae3bb877f1bbd15862b385610ad31ddc3bf8cbe8acf1ddc3bf8df88ac31ddc2af8bd30efe2e722afc77f18cd152e2a58783035e298a2a5c1ab03621e1202ec8e71c25005e00b805c8a934bcc97745438ece1c142df87a10bb6172c36d45238a621d9a167c2cf0fe60a9c324411f80fa064408f426784ce2522290d307097e27da21fc54301b90cf608283e5025a10fc2af833c887f0dbc045843f0e4625ca283d23b13be1d3a282c06327f5140e1208ba10cf513f645184f709ea43fa277c24b0c0e09e415b880510061ed435485ee89b343d445184f92351135e2d3848087231d5c3b3847b267614c20afc36b1d621204290845d13fd054e1c8815f02a50d7630c85a90bc2155431a86c306b912ee0008fdb04324652250c07f00f6008224cc06325a504763428aea8037006c08e42e385c628b2236c499159510c63b98d848167502421a80b287a71afc359919a82df1f5c3e0853b06ea05ba1c8c153146605640ae8f8e864727cc0b3815b21f1099e1c88167143508e64f884d902b2058c7d241d18ffe38e400341918036005c07140b3800e0f4c05994090976139c11c40bd9fbe42fc0b191cc8167064405980ed09ae0f4c00380bb01321ffc0d78e5f03624e8491d875312c6194433684ef038227d430f8619053202f40d488f119421284a6487d50f922114845846d0d6e39ca059c007035e0f4c133843109ae02cc0e883230829135e05d8e3a8863099c00381af09ae502420a42679092140c07380b387a6001c0d7908f0166064472f81b1274209ac1338675082208d411b86a701c601143458017129204744fa80bd02a628c435b8430816702cc27e4503800e06bc1e9850301660742281c0e707a60c8c1e9841109761ba4318899683231ffc1e981910ea507460e884fd9d0a01f225dc7ff07a61d4a11ccf51082a38ec25d4191847202ec0598e3b08221bbc374838307a608a40c8866d1db908e61e9823904ce08a400f44d9a19a425c0ae8f928473001c07681af046a08e403e94090822105437786e903220e0a25dc1af001e003445d80ec895b1e1c3b9891316c912660838d7c88e72c3c5e78253178d083e7ea820f22dd11ae8998a4f042110c600393a1084610c4096812f1a7a09c448f4431800e4e845c6880d0eee09c45cd442396c204bc6c043db86ee0f6a0afc15702be056c7ca441d921235e220dc36f028d10665b08d81070a51ca1edc37517950ef649b8e64872708ac31e43919fe2057c7d241fda7ae07f21c6c1a5114e0a5219cc41901b90bd629d8e78853f04140838c0683eb07d421842578dee12b41c690c2833b067426541f58c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c38e82cb0dda05f4078863b0a76465c8e182cf0542097c120825d080a473427c8467206503c605581170efa1fd42dd88330d4900460558381045a022c46287130276004408880ab070226fc076863307f217643a0817d1e16149438e84c10c7e1042008c0ab011623143898381137e001c06a813b07f2176408d80110816074c10086331e16149407380610e3a49946478bd50c9e21ea06ac0ab0116231438982f307020d84143813b022e26fc2ad80d503aa020408d801105423f348798155215d035605588c50e2603544df855b01160bcc1c08361050e14a409d81ab104a1b6c08882010252546407e85470156231438985d907f20e0409d874102fa101412e80ed1c5a03c212ec3cb07f2231438980ab02fa0974723862d037a1c743498e2481e30f2c07883bd08c61372179c8c505e61c4a06ac0d5040226fc7194287918a1c4c14382f38c6626fc2ad428781560e0414342cf81162314389813b0356209405586db061603f408d951902223bba143c08b118a1c4c05583610db6045c94b85250d26216c098850d05423a8a0f1d30d03f1022e0558813022e001c04f808b118a1c4c36d837f07ce222431989bf0ab601848bc8b0d232e470c13c930920f246ec29283310d8603a421e8ffa811702ac36d8117000e06ac41285a303c6027c43682a701161e820f1c28701560dec1a986db035620942d18117000e027c4cc888922d221740f1898b1cc21f0a143c0ab0db606ac41281170d1e188c32c83e3050e17d2142d07902c6412201fc22f007e077a141c4ab084909f63b68c23016635ea123c4b70a5e29ba089c63b2642044a11bd231022618d20fbc3cf024506fe2e393d083731684083843f12d61f343e5884710c62b320cbd231253e1d820c1c3f90b9105463bf8d34824716a4871410b894a06fa081c24d1ee50386945810c817f04b43b340ab87ce06ac383409f81c21fb204dc3b70f7e1f04407882d19b900b608580bf005a027c3a3809b0276032438383cd0676048c1bc80ab032e05441b240ab8d363c5c1e6817b058e0fcc950869b040a1d3430089f90af615c408180e701560c9c14c4123813602fc38382850aae0cec1e682c707e600b404f87470276465c09181510d36081496f83090e9a531a0a8c2cf032d048e05f8707079a0b1c31988ee8217026c09d809f0d3e1dfc3cb877d12a61e82080c7ef079a1c1a05fc09f013604ec3a3881f0dee155c142877f0ece1e5c3be8705025e042488f884121ad00b604d813b017e205c2ab8285029a0cec882837f0702073c874820905aa027c87c82410d5a040441280b7202e00b40e387eb0fc5040609d8584817f1c1c05f81010482027c04d813b07a23acc76d87670f2e1df42df85ab09f212dc33040bf8e0e026c2ab8101013e1d1c09d8eb3017e1d9c3cb92d1067616fc2d580cb0dbe42348ea907882031dfc04f40bf9d66068c759819100fa02dc1e8817b07e6048c1798e8703ee3abc11b894d0a71027e00386ad0106027c09d809b017e1c1c3ba87890b260f7c46d8f4901fa1be40a888dc813f027c05fc0070ead027e04d80070eea1e2409d8593116e027c1ef86ad01060a8c15687ed0bbe22147a4878b0df5027e0cf88b681371ab404d92950105026e3bf89d104fa026c41283cd02761d9c3cb85ab0b361b7c05f80b70a62027c32884d8813f1f5c40c87d5116a1d2c1c39295013e1e84910812d06be17d205fc79704fa026c41289d102761d9c3608101021624143cb86df175a1d1405f841282171b0406485450dbe166c29887d5116a1d2c5d68745017e02e431981db0cc90406228855c813713f413e813b0d3e060c38385a3079217543bf87a10b7e0f9436f88150faa1f643ed87c9116a1ff4253847b1e9e1d2c04c8101021619449fa85ab0196026c36083cb09b1026e04d824d0cb6194c12381b9050520569fa853089fb1dfc3cb44d9813e09b213ec5d527ea04ec3a3881f0dee0cec94a837f119a467426c907d01c209e413e917d23ae18cc9ca44d980fa0644091914f218644240aa80e91fc504ee35681ab02762094383808307920cec3bf87970f4254f43be447d89fa13621e1c3b707861d5a0c7c5a722c1034623e818e8097084c025938701a1200e014821900f120063a4816a88530164214424f849e3dd23fcc53720d51fde3f98e068a17142c60f47f38efe35e23f3cb5d025a344a3e9c04700f10ffe55f83ff14b11f3e49383828f8b1dec0b547bd8eee2c1a3d6cbff18d2288466647a78eee2c52390c77714d50bd63bb8b9c855f04bc2e3853b03fe04141b782f5055e0e2c3df87212895067e1ba819e8f3b1e747fb47a5a21e445421e8fa68f3b10f48f1479ba6763e0214ec29d129623da29fc53f16c91e467c087cb0f0b218c3c286aa87eb1dfc1fa478d8f0e25523c2c6d70b991da64758b8c8c4f4c2431387688f07503431d47718b2a2f923a9c49d024225d48614743a3963f9421e91c08cf719ec3b2472387760ee42ee470f8e1e169c2d2840c8ad715ac0b5876b1acd11b63b5846c8e331ddc705468da0be18ec1cb822724f115ce2b885730d191c3e94a87ff13311a3696b851c85430b3c2d586c1054217d216cc68d25021c2c16c423d920608f4101436586ca1dfc15487748e0f11e438781b28e0705dc8ae46e9872e4d0236cc485090e41ea27cc6d90e89) (ReplayFast.packedGroup 6 0x46021c5d1d906fa1e747998f31015649a49c5847505b218f411491bb12ba058403192e5218d0e1e08d8eb102750df68d191d90d7a19440739037004a02ac144819102763ac4934841122a201f403b8273018d0dee0c8811b081d085628c821502910dce3bf871886cb21241894361a5e6054a0cbc197062509c6137827109d90d7e099812d14c50066082801886bb37b457582af19e50d6e3bb8b8086b31dcc6b943578702323c1bf43538f1e08e219dc461180a118419c91d8819705e40654331837a04d42eb432194461b9a18dc001219a0b7c8e140b7816e08641058fc4862f06b414a851c8303046c0c09224861f234c46a8b62861306b406a81d30819001e190800683ef07dc00341238246001a0c7c18f000d0bce91f800685d30dcc00342818502001a171d123000d07160e2800685b71a5400342d98952001a167c54d000d0b1626b800685870d7400342bfa25e001a152d3b7000d0a8687e8006853b44a4003429586b2001a144c35b000d0a1e287800684f3189400342759c5e001a138c469000d09be967800684db23ec003426593c6001a130d325000d097e528800684bb3da4003423da7e6001a119d52f000d087e536800684372804003420d862e001a102d173000d080686f800683cf23f400341d59cbe001a0e9c7f1000d06ce4528006836309c400341afa5b6001a0d6c5cf000d06ae2a780068337155400341958aa6001a0c8c5a5000d05e62e8800682e3174c0034141835a001a09dc5e5000d04e62f180068237169c003411788de197a088c007256e191487e410f8bc2001a080c671019103c600380b50b4e23d462192e281ab258c00340cd890a183c14140cb87ee1502064c591082502c67368006815706bc003409f8362001a041c29d0a7d018614b8097052900c630493b4800f001c23c402d8062016c01695428063251c10e8030805b083410d8fba802b427c85281671f1500461cc86cf1d120d12003c0cd019202ac03083e70d36001c00a809f005a1ab4058808301e200443b387a10b7e204c382874507861b8415f80cb0b3e4eb43be80d50ca21d2c34c88b281ab175434987410c66080c490890107420e9422292d50a424a1c26e40cd815601841f3869b000e005404f86ad0162020c39b80f100221d9c3d087fb0e0a1d141e1887b02ee1b8415f82331155032600a80f10e0a033403083e70d3602c49ca801501e2032435680b101061b84078806107ce1a6c05885f510ba16fc0038015013e00443b380cb06fa03349ca802d06ae18ac3be917d20ce175425f86f30d9601f40c8876503ba0e5c28282e2819b02c407887a0815702c407887a1002a01841f3869b005a1ab4058808301e216b4003809f0e6e00443b385bf10261c142a1837f02ee032c1e182bf0c5602ac0bd80d48193001c04f837d020217d200ac10f00c20f9c34d86810d5a02c4041873701e200443b387a10b561fec2df86c1019205dc11980cb015609943ea87d90fae1e4c3fe92370ac60a242fa831b019a18cc00a40cd80c20f9c34d80f10b5602c43d080110ece16fc06587fb021e1b041198681015609943ec87fd0512079c0bb86ad01061cdc06487d50f260b0c1628763005a133427980cd09d61d12066c2650faa22d4119865d08b603345d68179097a1b7443a410f80c20f9c34b86930d3600b405880f11bf61e840de86ed292e17bc37c877d00221d9c2d585bf0196390c3eb88190f8204e441280070676110c4cf83910bea03f404c8c8e816f3edc109913080c30f9c07880b10f4200b436286510006004400380ab016e18cc29b8061036616c4088877d029a156c38082db22423b8c2da4061816e18cc05880f101560cec01680110866271c0a68061021e0dfa080c2a11e1102de0588381067600b43628651000603c400881b30b6202dc080877d02230504a768647120104063d080110ece0b6c380936d057a4ae205bc02d016203c400880b71bf62814219843905b624843be406180c2156c88240d584ca1df413a814121e641b422f8044817f145c3624019877e4a44a8182a5003102c61f380bf01e2001c0b580c90e6e1b0438380110ece00b419d80b10b560fa411980d50e0a1b8408086810b7e148c06587030faa1f643eb82bd116a1ff43e08bad05121d140f080b904de17ec4bd8129002213cc29d81a30e1104060088767000e05ac508877d28ee1f5445a811081ab1c1c0bd802d1c46040480882610d8902c638383f3005a1a6c10280d50e0a0b1c0b88e2328060a6405889ab03f6306c01040d5800e4a543be869b0d8205ac37080d502232eb416c874481ab0b540088767025e171c003816b019222cc45c920b1022066c3dd838b018a0ba4a018394817f0f9c01680f10022001c3b3833b0e0e3acc6fd80b70b62281404f88dd07d203f4a39877d0baa2844263869710fe035405f821503f103c63568011000e0f9c19d802d0efe164c04187070b624a542e0877511b603f446e887b17a6067c3f682ad0d36087c2ef870b0479035605b83d1076209b205fc5b1097e458420584e7032902ae00880bf0f41022e07581f880230f9c04588c50e2602ac08b80070276176444483f901aa0cec4df80111e16149438e86ed01e218cc1878061022245e48cb907904f2027a078c08b118a1c4c09d80ab022e222406a833b137e004429285d907f2)) (q (ReplayFast.packedGroup 6 0x55c7ef822906ae3edc1248b23025a305a0d0c0491fd63fcc21d879d0142391407f84e7047e065c36281ab08ca03b40558fd30d7e02a425782e310aa053499992a51f523f14499842881ff00f42089199082502760db80ff014602743ca87e50399012630e81a1009210420d0c11b29c249840d6800d082606ac09d40a78c321b0c0fc40898cde21242064075890a02a2027c53723d24c6c86591e101123fbc03a807702aa0584889874325d246a435f918323c202247f7810f1e863d048d480a7210606840fb8411082603240d584e709b618fc027814d130240f41d681f90c3247ba0fbd31b219600f402192f3207a455c0d58249081a11940d3c07d0c1a4cc2053c0c5103a03147a18f410822104c26d863f01d90226087931b21963d0c7a092b3006e10d48d491f101d211944b880c90d7e420c81e804f011209340158749014d063e30c8645037a09c435041238862360206fc7870eee051c4678b9b055e3852063c37506c6343a045c14d019e0dfa028c35f1565009601280510c3210d4063811b04c2495c267922f0115031e08d86c3031e04ea028c025006e481c074829900a203f40558309010e031c230833b20d62cc446d8c80818f009401b9207086a03a414c821f061214dc8358cb50eee3212028c025086a080407480df024607dc1848179010e08f4a7f86c501d6069c3378537018e0144054423d804a00dc90387f88403009421a80df0afa046c9ac8025006e133c21a80df0af622544b7847f01d2027c09181f702f202ac1848087240e18f431a8393040202cc377823d20d6118400c423d804a03a418485eb018e14dc028893a840319e4503831483ef009401b920701d20a62091c0df004a10d409186c3031f03ac75841238c32009421a80df02f215f408d925726b1037e06f8024818f031c5fd40df83a610d206dc0b3264e2e82012c02501da00f420980d5004a03b41bd92ad007a027c055841129c202ec0e9817901b6037c31e8313047e0bcc91d938d03be00641da818f0f0e080206fd4e1004a03b401e841103a605e405d92ad013e02ac35680bf0bfa17dc31d80df03ee048c00383b5271a063c00cc01906ea08f43bb8dec847b1ddc65a8b9117a6317a00ccd85190a2b0c5ae8c251ad63344a8187290031063e01280ed007a104405d81df29c24ab404f80ab031e080623081f3067242048d191e322a2431c1ff824b020a2ffa0f9cabf16b20abc666418f804a03b401e84110176077c23294e1255a027c0558461031e0ce40e4c35b0eee0d720c7c2092346478c1fd818f044a46ea06fc02501da4ab405f85f70bfa1c5c05580a902de118419c91a31fd2478c8f480df07f6158206fc46102d61d543a491e7271a1bcc863837902c246ea06dc0d529c20094076803d0822074c0bc8477255a027c05580db0c324a7c31d83310d5a075c06f80a902de082401280ed007a104405d8465255a118419c91a323c6063c5d082290dda46ec8f383fb1001063e84091a322a213bc8c0417384ee05aa0b7c3f50d0a361206fc0bb03e60a2c14781f111ea053406783d72855036e36293c50531031e19d8ca90eee3202033c17f09864a0a012c537004900be48e9320804b0c24017806701be02ac20892f3081a00947e88ff10d7e008c9348fb500fa09cc06d8619052218d48d986c3018e1e7206dcfe91fe23fe42428191052a08f4278933f1ffa1b8c4ad4067805e00947e88ff101ce02ac0338ff90d6e3fa47f88ff9090a031406d8d6f1bd22df43dd812f02dd036e10f82010153159c2b7816a80cf019c361838680cf186408d83b104c2120422e86a0804b0094017c06724c10096017843d235607240b98025278a4612012c0e7005e10f406d87af000246ac0e48173207e0094026809f0156185c91891f9031e018c14490cd062e4bcc0a68411062211940f680a90fd10a2601d821b25c9063e3d2823913624e3430491f681b700bc21e91ab039205cc073903f009a02ac93486390236461414491f30902063c1d6845d01b620d48fa4289805e10f48d581c902e618e48c2938b008649a47a28f47009a11d416c8289024a0c942618352851346ac0bc88af23ea1ad495e888d04820fec0ed82292385063e31c918524d2046c81f91ab23e612040c783ad08ba038c8fa80cb1d1907267a28219042600048c28065143905ce017843d2356039c81f804d060647cc12686ad004a0df41c5826b02e6089418d41738d5a10f48d591f3049a00040e487e3100e0aec01280c704e6181c0559185045e185c0b9834f06220dfc1448849032204ec0bc856086fb0df41c5c38724d10df621e91ab207e47cc3568025009a0004063827329be46141d6932f23e90c0e356903f004a46ac18486c323ea01dc1be87af257a461418d82250f524ba48fc826f06061d6c5f3431b800246ac8e183fb05762014933937f038e47dc9c6831a86fb1b0c8fa86ad235649a4021867303b6088c11491850722470a017c0e723b2468c81b837d0f3a0e2c03b86c323ca1ab40178241049245445d58223045246048dd807507230fec446402f8d5a3cc41ca918100ca187c50e91510c7608948dd83fb05762014933937f005e479c9c690c6871747640739037234601dc1c5915104920e421d8c6190c8a22bc0de817903aa074c44543958d6e4af21c8d29f0c6a479430f86b7257a) (q (ReplayFast.packedGroup 6 0x192c117899d256a03b4a6985bd20be05240a9403981664dbc17986190c6a02cc22880ab00722fd432481d903be00fc1b04039813e186431a845100fa02ac01c812102a6030e979841480fb186422a86348073186431a84510072115405580b302a64bcc0a680c300fa03b2061c7ff0e7e261c07380630f1e4aac00484c3045e16340f8820c807302cc9b786190c6a114405581d50a92005c00d8455255603b411782910591006e01c801b01850b263ff873f0c3208343519145111e192c367875109c216341d583a5068d0ad60b5847b12cd095e22d85cb091e282c429410ba28e453427a9142802703ac0748012816b530c0cd92ac80fb030ca699274806b01f401a817904be027c31686330d860e0c345826f24b219b41cb810b016a19cc5d58455005a095a0e5c48920e90686242848d20ed042e3ff810a816b02d4055803502f2097c11984532986195420a407d815618cc03e411f98ba37ac5c78bd3196503d6093810714d102460bc82e317aa225c38f871d04dd01f601a8651000605e404f80b504be08cc3a082e30702047c3498697037a0b2c0d0825d072e03d436692b300fa03b409c809080fb1944001807d024a10520d0c11f0d261a5c0de82cb006a16cc0bc82e3070202d40ca865100061d043af81310da2072c1e581a0839705e433d8f6d1ccd047e0bc82e30702027c05a803504be08cc137925907420e5c31684570b664904a408307023e072c076414386c634445a38f491a2502d60bc813b043e00d412f82330156290c93594c30ca900d601a808182f2114413a4035864a02ac0bc82e30c66050c1c086c50c5a0ad404f8233208a097c1908081006a4bd4076802d016a00e4943815304ae065409c82c91d7e0c141ce929c864f06bc0e6432584660c84055807c864311440bc825f043e105218dc37506c6303a168c4c905a20a84a4c431795d21dfc55f431587da16bc8da4309973a172c6fc430389960cc217ad07909ee41d2172c5fd03824b541cc87b285b31e0c331886485070a0c9c842bb8efe0bd215aca390d890a3e38d86210e2e0fbc986428b8b660bca141c4c10d960afa13bc80d1a7a04b45c6423d847a0172138c321239108f6097808281eb4cd407a42218d061a1c54e4201a1ba44940aa900483f318644ab41f7822e18da0e6c1ad032a04ea0d0c1250cf90326a8e843d03d101de1e082ae80eb0fb40ff406d858e01b49f58f34806f066c087803700ee139c274840b00ea18f483186190d8a53fc4048bab01920e7c3e740a594760dc42b04077a6c201dc0cd932e80ef00dc073810f033603ac35781ab0c7a1b14337863b2642187c3b080a9147605bc19c80a500ee24fc899403783364c0c01b409d98a21dfc6104037813a043c0cd819109ce136c2749269006e53141c183810f9e03b44248929073a0e7c2c689870d8a191c33e4113816605aa04ec19b0c7901463bf8e12806f066c27484e7293e1a2c05581ab08224bcc01b951d1076014203ac10f09d2139c04e80750d16151c49b80bb0ce612ca04ec113033619c420584db02024a0c04e868b00e9044e27484e703360eac1ce88cb211e1a2c0d08ebd1d2a2434791409d89d2139c2a38937096501d608784db09ce066c0c8863d264218ec9b0891b0c3209bc362865108ea000c2c68f191e4201d4788405189d2139c0d5819b24d202ac04f94c50822008c979803703d210f47d08f8f1fc63ebc7bb8113039a015c27d860905ca014404e890e839b4d84990874280bf017c110861f0d1906de0da82a4834f0e7418641a18d5a18f20b2c2190051032e26a8b8c805300a472487e1100502de3198382807b00ac228803d0342032c7fb8fb71fa63fcc01586bf015605640b28fa91fbe4ba47e2861700b202142438f8701ce3dec12480b704e601f40d180d5082900f601e802b03423fdc0d384651fe6032c0b28fdf25d23f1430b80590506121c7c380e7070d069e0d0802b1f5205642288ff6808b011407641a1819600f40b1815502c20134013802b239a44748d880ab25d2463430b821300f21e8c35492a5040e109c188934881973fac01e816323c500f6228802b809200ac0ab938b081a104c232803d0082032c21e91532072432405591a5032603b435f8219034d032e0ab84130082433c01e90412716000420684650056210c055809f235a1a2407682190bba183403e8273056e0ad435687790196041c1284157832200ac02480a1004a4c6c27384db0356055c79b90c923d608fc055810f0b1a1cbc8de807702aa4444979814d265a10440d9905508ba0c4c1018a3a82af00940d584db09ce4c6c01580a1087a3d348fd91ad047e02ac08780ff01da41040ab8001032e1b1430c863b04521cbc8e24157a19e08640aa937f222e05843ef878f029a47143548311064e081c8c3402b80923fac7f9843b0f3a043c7e980491fd63fcc21d879d26363e5c72280a101fe3dec055809f0056055c9348411081a3edc13584e70356092480092f30a16177430482e51f52015c04e4157814201247228feb1fe610ec3ce80ff013e02ac0768f7b1fa61afc98d8f9702ae4e2c2098fb700fa092413980b705223ffc362848506d102de7e280b726862ec20abc0a1009239147f58ff308761e7407f80ab1ef63f4c98d8f9709ce06ac11f81970d8a186431d81a1067205bc171814d1f52) (ReplayFast.packedGroup 6 0x1dfc0e440cf829200d40638559252a03941f5809f046602ac090837f12f2048c5588d0f1a5e30546398107019d048e0918aa3199a33ac4688b3c8247048c571833d024d048e3cf8109157e2a542ee80cf854642ba063c0e5006a05e4055814901aa00dc13682e3018e25e406789770456048a067c17901ca052417180c712f20dfc06a80ab029a054c3a0809d02d23aac87984db17424a0c0928400818f035407280ab02f2052401b82e3029a18bc01a826d02a61d0406783a70312031c04e81692636055c273902d0e3a09720abd31b00d6525c36586d302ae069c8cc4157a6360c341ce812502ae1a240c9843d12d1062601b803502f21d0407584a104d201ac0c040c782f2052401b82e3006a035413680ab018e0dd4091c14d029205a4091931b045203220b4c9330f6d048e1148fa0818f03540558179029200dc171814d006a09b4119852916b232046b580c71df20fa4a3880fd045203247d040fb81f6039604f8169015205e41198189190202ac5ac83e901ca0b8c06340e5813e05a40548189029200d455f816b079207042ac80370c5e02ac5ac81231ad614a4a3885f301fa1f543e485f108f610cc04c80e48383035494a80ab1ad2343c1758b58831300d405f83750efe2ba41678dbf07760f747d58c51086606241538bdf053a18bc69a81bd038203540558de303930bac5bf41c1829214a405585591bd62dfca3882af0e024db407e8cf1057a073c1e584e4831302fc16783dd07760dd425c83fd1bc620a406a920b015637aca3b8b7e82d305a401a8149031206660b88558831300d406f416984fe027c05f8d731b822bac6298bb505661f1c3e58b812416218ca648ded01aa379487282dd0dae173467941318b42062205fc0bf038205a205fc1c90156066404f8759029206b40ca81690cc63aec337891b273650341da86c5017e18ec1019369026201aca138527025207640ef932b0eee1f547ae8abe83bf297c45f8b5883b31ddc6b441c98eb202a413f8199013e1ddc55f8d690be21f2c43190e505ba1b5c2e68ccc83830664159877716b235a41298d6a833305240b4817182a600dc06a80110c5e05c40f286c482e30e740a9873f021e066c01b8191058618bc36285ed00d61634a00800f082105a63ac80a882a73aec337839d05861b120a4c09f004a00d40a481d1015105260a48025006a06640b48aeb1b8237b467985a10a76054c1b78f2b04be05c45c0416982d21ddc55f416982d209d40b8827f03321ddc61083c5024506660b480250c5a0a2a0b4c025006a02a20a9caeb1bca14b4679414983a605c4012811b039a00d405486631d760ed40e4812383e635aa07dcf1d015103964c48c8e81b70f7c1f040d782e2074a035c4c50982156201cc7771651005e2ac8024802318640088533021e066c0c884350822531426d800d0012035c07640138ed630b2008c1910c32009414a813b0c6615fc2c08013002e0e04163801126520cbca4b81bd0c9a0ecc17882fb057d004600980250c66005c1c08191027616e42c0857f006a004430c8455007203f472782f90892036c0b780ab002201ac23e40db866a1c5c195930d051a08ec03788d680d728ec163834f00d60cd429d8fc280d7160c69881f904322c2c321812f02d100e60c8813b0b0215fc14a80250c320a0c15f818d292e112400f82fb147605bc0de8d310c9a0864105872b063d005e0128633006a004401c8017004a18cc01a80110cd215ac054816f00d6112430c853d0e361c5c14786d30686115443e826712ba121c17a406b804a441c8818467202603ac073844912ba121c82740178026064409d80250c6600d405580110cd21864979806b002e085c5d792e500d200e40548a3b0422030c24390671f06084c83640c3a2ea464c1098fd880730ddc51d401781564bcc0c8813b0afa00943198035052a0a0c15f949708aa0cc44fa8ea1034602a451d846b06ee005c24382851f05005e4a28942802700943198035032204ec04f80ab0022423c1c1868b002605340358549040a0a0c3798455261a27d41f780a902de28eca17810b097621f410c9314802700943198383002611540a94013804a18cc3458383211e00d404f8011002e07d422a826712ba02a40b78a3b090e00b443e82f5209d004630c87ff01664dbc01c82b3047e48ec1cc839707360e7406d81230186075c0e082c3094a192c0128295268e18cc008814d01ca004a061c12301b602cc9b787ff24760e6c1cc823f0566141c0fe86cd0292009413a857d0186004e0a980fb00250526228855882471ffc0e680df81aa103206dc0b326de1ffc01c923b073a186414583830c660094161840c8073186431a84510c3218d43ff81cd03aa02ac059936f00724aac30c86350d021a8491786a71162192c32680df013e036a06fc7ff0812141a06dc22501661ffc39f8415264e0dfc28883ef071203147b886c709860b342c683b3069a16e41da812901be036a01ec6bb0d7e00f486740db807e01f41f68199007e1f6c46481230dfa1d7203ec78d16c100fe6b98c2d1596363c8018d66807301f4059936f255600e406d93a6807300fc30c86350072065405581d5016608bc0a492b501d905260ca809f0036054c99194d325ea4d5c0a4403f8ffe186431a8039032a02ac0ea81ad013e02cc9b7873f0b6e2db41e786ef0c6e)))) (q (q (ReplayFast.packedGroup 6 0x21246be86ab013e2b2a09bc0ab16ca3614a3b85f30f7632341ec80c5026d04fe1ba8d8506c6346c1b78cd906ee1ccc3978729069e04fc1898d8f0b9a1bac4248d7d02ea05040b98acb025204f42e1835882eb1e3425681be82e70fc42498bf6827f36140b9812f027d05ce6c28bcf021a18cc03b413f81562d9209ec8830d5504c603e878d0eee2e6a091c5970262051a08fcb3b025e3342081c91114b103ee8788155215501de00b8025006e01dc0c8810f09b618bc2998651000616342cc80bf016a025604a80ec8187248c6124077802e030c05f802b002e009401b862f0a66043c04f80fb233202ec1ce80771d7602a419c80a9075e0e940be80370d8a039c340887702060dd40be80a9023e040e5618123184903ee00b8025021e136c01b862f0a66060404f80bf005613a427380ed0156031405486c5047e0ce434080c901f6070c11480ff2782035c081816f0466047c561812396ba05ac64285a30a29047e0b7877f0466047a081c37502d60d8c3b58d1305d2361207fc0ff06ea0dbc66840ff81fe2b0c668816b0dc240ba07fc0ff0efe2bea07fc06b0b96366c3ea816f0efe203c1748cff0cea34fa07dc0a9067202fc4bb805b01af30943bf8c5c80b700ac344843d00b6092c127405b8206016a064c291129902fe00b8025006e043c03f807b09b6139c27484410c5e10d4116822b0a6618fc1858977027a027c0548339017e121406480fb01ae002a07dc5dd184a04141b3877f21820b0c62e40d78616140c16f82e1204a429a064ccd118120dd428140bf861600043448271181101ae01c80bf006a04ac00b862f01ae01ac075818904d217f427482d080d702fc01a801700724c6c273806a81171dfc8378b8e80d702fc01a801702f200e409580d705c61d0412180a9050e05341ba80c9011618bc03582c101f6036407f406b899601ac2cc40c9a636136c27380c90b3200aa07dc22906ae1dfc5c7851f164d03260f480c906723f8c3a48b8e81b30eac1ce858b24f6039c0378223044a0c344bc8f0f1e2a10f471b40d7817e00e406b86c301ae00d4095862f002e05e413792b724b24bf438e839707461ecc51e8bd481af00d400b80c380221b1205fc777014a2e441dd8039017e066c0938f810a5a1f2c3c28b44817f066401cc025006a00e4052c2bb02e500e60128035013e02940ba827f03a209d42dc80a900722d7458d8b65078a1ce405f81271f0212dc29687d11676179c3318b56817f009404f8035014a00e40e88b5d0a7609fc58d8849167618cc5d5838306da2c3a01cc27f006a1ddc01c80bf024e10144248b77168a03643198b14817f00d40e88247172102963908a5880e72bf40cf8a6a808b082498e802d814a035c10481a7005a072402281230352082405288790c6e182c9558465226646cc06186bf0a7612c442a92a5084e02fc03980591f8d030e0ec82190e4d02fe2428420805b072402281a9080e08240528879005a030c1c082c7013e18dc30d92ab0156035c202817f1756016c8d9820f01f602fc29d8907015e260c70a87771b0103ee0e48209014a4aac43c80d702fe2eac02d820f0d6644ca06bc045043d02e67fa8ff109ea3f9a052c045014a0092016c2090706077401640a5808a035c08d81cd008a087c0e481230c5a1c5c09f84770606132c2028209036a198c37880b901762eac05293452882077a052c30b03be4ba410480fb014a05bc0b5853b1a6208647fd41dfa3661cb476841b5880a011437a82090d160e0c10f862d027e11dc181891b05a602e42b087528353011401240cd883a233c7b79501020e1062022c20908a24cbc10480cd08a218ec30d861f006e104c007931b297204ac16c81a9039200b41c083830f9e523c81681b5052e051402241d99f62082c7df41a9841200dc228938a819b082448a40c38392079c0ef81e5024611940d483770186013406641a9843a030c0ec81a883cf082443c40cda32603348ca41e586ee0724091840508ca3f6c7ec81df1fc2183c2428fcd0d6e127c6b78855254a165421041df84124aaa0ecc21108e201cc02c8fbc83533f8410c8213229619248bd40cd819a466a05fc0bf03520dc449741cf8c86209a0e4c20902a1070614c83ef0c51069e5d5817f81660c4a0b4c11b0399055e77c87e682a70f1ca48816a82a311542678037004904fe08d81bd08ba04fa095c0370ab1048e104936080ef05fc47a800880eb027c03b83df024601d404f8077002e04ac56c877f067a3744693834102a104ae1ef81ff1daa2abc3c380df068204aa03ac09f00ea01de55e80771abd01d603a81518f0e165a03ac09f006a05446b38abd00ea357a0a8c03507be048e3bb8ae103fe374a08ed2910151037e2b5811d006a037c0914149938e14243238139143d048e2b58179023a00d400b801124b24adc13786c5072e0e8c97e8a3d0cf904762cb878711b2359207dc18d25d227d2072c1790625036e11f82f3139d033e1cc83a103cd031e918929f04dd02fe7398221023a2a52054c14901ca031c05f8153015102fe05f80c71ae603940558b8101f62bac1dd837501b605242948de50efe1cd480d81071ec212e46fc8ded0f9601c413f86630cde246c0ca88110056314c67986d72809031e07280cf0cc6052401a80c70ab24a541f5809f01560c5ca1681c102a2048c3bf8de28247) (q (ReplayFast.packedGroup 6 0x5aa011c3730f36366a00cc34f04e6003435685290252144c97a821506f215d436b86f7076a1d1c2f4829f113254040b6880b1846301c15b809a802f009400285590d860062002c0250c0a18f494f80170ab210340d68139004600140cb4023804a15640d686350bf2141c0cb4017804a18d408784db0ce2005c273823f004a043c0cb401d80b6064a00bc599022d00163288003004a19bc0028017021e102c0804005804a19bc31a861f0bf2182c91880c7263602d476c873f08ea046c3288003041206b410d800502020494958938b01560154007800d004612d4076896d01c609cc00e82d506f201fc04480250a520374043804f04021ddc37f8d16809f12143ad804e810f363c5838a6f1c1101fe51a800100be07ac3f49267038e09247bc900b02aa405202fc0fb1f8100761bf86f5036d006606a8025021e04e436286510006103423a866f0cce06744e385f90c5e00b451d400b82a204fc03f84130016017c00c400b80321ab409f813d0a52001c038801d010e1b140528151041208b4115822724a2133c21a80d508ca05bc05f800b014245d48c984ef2379021e00c86c3010e027c06a8651003a04fc0748091147618ec2fc861f015200b414c80df092e09ec2b48a9102d606e4641409181d200643618007045a45940548091237206848e340918db2072c8df4087803204fc09e80070256021c05f80e9041208b411391bf237241d48ba919301d61844244905d2061007600c813f02f2029c36180cf24b209bc1cb83a3264208ac0a0801d01210506053813d00321b0c137865100060522053c13f2606006436286930c3204f405580eb099e4c6c06a80a705a20622067c01901d2459409f813d000e1b0c33389c7025602fc11691bf2372033c83a407b814a04bc0b74019827e04f4294800700e201ec06383130166006404f8142803304fc0638313015604c4059929f028201fc903807b01aa03a4424809f0532051c46780190c8607fa0a1c1ef02861c8c7b087bc82872b1c7478c2880f704fc0a0807b00fe001c988929f07a6465435a91c6828304fc31e40a58156029209fc453027b11540124137804a07342b98380823b04740f64133808606bc11493b3211e2eac17f84f11282105208ec133084d04661b183751a2d0386104863a819f122405440a1a5fe1eea044c8310f0e0d62036cff51f4a0c747e0405f8c6605c40124033922e4caa003c34f000e00cc94a805f01aa25e41ba83631a2e1dec0b587ff019e04da02fc00700664a5406a8979110e0dd41b18d191a2208cc637809f01562ab45a3896b0f8e482c08e403380be001e0368089000e0dd41b180330ee6345a036c00701120c4c3978729069e01b41ba8033083636042e288490b9a35e437580a104a604c2050cd81028205cc0ba8ac680db02243b9806c81130dd40448979014217241ec884903061ca40a140a1800e0dd41b18d190ef6345a044c0e1014202ac003808903620dd41b7841b0f5a2cea070c179256e04f40d940a18156001c1f985c9061e0b1c0bc92b703661c2c399872f0e520d3c1bb837505ee03843e2813d1b02108c64480a1073a046209ec70b0da904660c8817907d21cc425a94210c0102861f985c91b1a1c2c3888119158e168c6c085c70d02095434e86450c9a32246b7886b07d20284a73851501fa2564614411982f60f3408c8e230fde25644ca901081c30c3c0b5877b0fe6360421184b70b36171c280813d10d22b1c43083cd243a03f474e40a3936e1aaa044c00706ea0dbc20d877b19ad001e00387330e520a7401a807704660dd41b180ab1a2631bc77c8b4701c251da003c72f000e04fc1a7814506ea0dbc0be8089004a01dc38d827f0ab221246658bff09ce2e8c11f82a5153e227405180b5207505f601a81d50ab221241a08978828b198c48d8979267e00d40ea83410ab1001e003814482eb04a409e41458e520dd41b1813f02f200d43b081b30a4a1a5c03b8d13029a10bc77c9112827f0dd43428032800f02240128559025618bc17284e7000d0226319862d05161a2a02fc0330ed61dcc1b1837500be25e468c8d17038a0224179405f835a00cc3b9836f06ea1ccc394834f00be051c18983db0e7e1ffc17983cf0ca204fc38a851b00064ff409d413f91da3224179813f032a063c2019200827f08dc0a281312a0635ba02fc0330ed60dbc1ba834f01aa017c6678cd7038a04fc7b387ff27ae48ec54f83b50d9e3e0409481450f8e15b459d413f81aa1c3438a85ed01b5017e16380d506ee0d3c02f817d1475017e019876b06ea18bc145816a80670dbc1b1837506ee0d3c68d8cd9179e01b40ba813f0066035431992412952104a019c34f0e520dd41b18d1b06de33641bb8bcf00da05d406a81ad058e18bc319870f0a6604ec0bf8033263610349c594b911de013c4ac8c2d073a062c02d403380be08ac34683490066027c94c417f869e138c5f8417d838a19da0bac313027f21243ff82c7026f073433b406d86ea0d8c68d836f19b20b1c1bb8bcf069e361409f806d12a2323443887dd015651dc5b2406d827e21c43ee8869116a21843e4837506c6346c1b78cd9058e0ddc5e7872f069e04dc2fc85fd0bb60c4c6c881750dda525c301873b067e2b2c0a98c2d0c66168c3a5902900da01dc8d3417586ea0ddc5e78633002d04de6c281370626) (ReplayFast.packedGroup 6 0x36c1c189f5017a17a412580150216239200ec0070002000c01a816f00f628ec29d91b3003a121c20f90711f0a42240b2905a803b46ec9b1910e8033000c758845103a5005e1f78437248a0e341d489068013046413b80cc800b14bc15891ab0156027c00280092166041c0078a5d0936297a007c2b1033d0026002809f015614bc26682b109e64d1497290f9025e001c15884cd013e09042de80ab0d5a465c26f864f0cfe07540984005813e02ac29784cd05621ab41dc84f3000a053497992992166041c084800b1fa227d40b082a90f02295c07a837903aa01143d340058562000c002813f03190016001813f013e1334090852f056243e409783230f02465c180809f099a048405582470b9a29a2000c0050002002c00b4001800604fc00c800d000a00247f8800f04723e9402093b309ee06bc0008281027605e400e80531f8100767d280571f9e000c0f0820b003a0c4438d806c803b185c079400f803a0024002800d25d23f0402c861700060c4419b800f017203ca00cc00d000a000c01a800b0c6618b400c8017070204dc145807b1476003c7d240198d160e0c7ed4017800e3f6a007c337065e4ba41049133211e010c9d9801f1756003c2c380f900320bbc24c80ec801f0afc734802d0829001600b800500e20024006829501560084188802525d20cbc19b832901624bcc0d7813b004e4b9c899800e804f160411481bb0265003e007918517a2462a012c31100e243dc88a823927660004973821917a2003c88d833521e10086038800d002e0014004801d21ee445414082392766010400092e7035e08645e8813b223605e438d401d8156000c0a692f5064d003e026800f000500664c793a8802f001403880170412084400c915b00d202ac04f8289003a3c5425d80431425007610e81612161006687b821d2205005e00380050006440c00b809f0032066c20491c30c66058c85d92ef0006066c0c8813b1092039200bc0052206000c00b8003003a00d40029103033610248e181632176027c9778849147500768ca800522060024001801d0336102420292ab238607dc43c8637238e058c8e291770c3642ec32086b10d22086c10b81a0803b001400cd1030006005e00b84512385005e0b190bb013e00ea002c003025201c4002845104cd00463198002800b00140948071000611443d8400fa70e081a002c00f0432000402180030022066c00782190002084c1048129013e0e0426f8071089e017c50693b103b60194002832d131d00460078219000204a40388010801f04a4038800f25ce0034008d3b30471003e0018009009a01e43d192a5002e0574007800d23f200448c2401789f6184c2134011844a4562007d2a50d52185c08e4009800646840058fe70012039c83f8047001e4314008910d02b605748dc91d90336034c16a830105fa477c00092e7043200c44014011801e43140058fe70012039c83f8047013e3cbc8d08f2d00061eac98c819b080a47640b391b925d2023c17e917f29a600049739133009602cc01491dd0cd2476a007c00901ce41fc055800b1fce4684001816302c2055401391d9237244340ca932d029a0ccc8f0917f0c2a084c36492c50fa5002600580ed0012003622880028013027c055800b1fce47640b3815d02c646e488690c500c6493419b8288800b002c0764003800a002401280370c5e14cc26d810f0322003432880b50b32000c00580950b1900360028009004a00dc3178533035601dc27384db021e064498d8529001e027c0598bf90022006407694db04d6111405580c524ee16340e192690452088ca7f8459002e1a04054812900c605340a580f701fe0d142e186f90019006605d94c4802310d41158976801f0014004800f004a06ac03b803700161b14015801101ce025c00e8229000e40c41269192802f002c00381e880230014004802503561b14008800b0056139c11f80ab006e18bc29984db021e4c6c076928300ce23d41d2801705c6189c0a680d8802f00940048037000a06ac008810f0c5e14cc00580ed00ce23d426d9283074a0ebc43b80090156001401281ab00ee139c0248f3d000e1584400400f800a009400480370c5e14cc0d5807709ce136c0878191263614a400580ab0d8a08fc34080110816060400782e30d26027418d814d050e080c0f482d1044a0dfc010806f292e036406286f90b1a035c22c85c3092a213c42992370fba04343dd808b1df1003e0048005004a06ac36280110816139c11f810f013e002c01b862f0a66136c00783d7002e04d400c80931ee20a4ca15401981da4a0c23b80f1074a0ebc43b40178012001401281ab0d8a0044007810f013e1774055800b006e18bc299807709b64c6c00b80ed2506012474c8e7b020a2c62007c005001200940d586c50022139c11f810f001600dc317853309b64c6c007801701da4a0c1d5839d061a08a4465401781ce078a007c681000a009400480370c5e14cc0d5807709b6043c0c88529026a02a4a4b82cb0df200bc38d88cb12a207c41ce86e902521634062845901ae170c006c7b90219002600280250ab24e2ca5c84cf081a104c0d6897701da02ac04f813908ca003c00680c50012005c362848100560dac30c88a10192024c2c4845d0152038c0de863b01c208bc769801d0bba006429380db02a602942e580230026))) (q (ReplayFast.packedGroup 6 0xc0168d811b1e07343ff8684805b0014001802f039a03542c787ff02d600b406f83c91f021f34423876d0cae483c6b9402f800a357c6b58d8520061db40898c24805b1db46be4029800a037a013c015000a370c03a884919c900263c38008801f02040014009802a0f7c1dd80050156165c2d08777000e009c0048147020a3984a72873d1c2a1f2c3a08179102200746fe800f117e15143728df70ffe02cc08a827702460bb425a8c5b256e099410c858d0546261c1cd87710a2232c2013c3bb002a000c06a81cd0ffe007c94a87f705d6128a00fc003039a1ffc1894009800e1ddc1dd8015001238540978e5106ca3822004c09f015605e400e800f03aa0f3c29482650011007612f8002802b0054013801f0156000c01c819500d5005600a80ab061d00560138015015600740018029019606543bb81d5173500a6013801f0156000c0e2806a804f005400f80ab003a049c0018b61006a00e45b281950ed62d740b5852d01662cec58d85cd078a1b5c0514015800a02ac3c38b570d5a007c00a830e803f027c0558a59003e1e1c533401f813e02ac52c8003006a1c8200ec003033600740ea80ab007204c200ec0ab0006066c01c80830033000c0cd819104c100560598534800b02ac001801d002a00145ad819b0072007a002c01d003202ac00a8b5d004e00140b5800d8792003200ac01500320074002816b11fe005400f8019004e0074002816b00561dec20e401f800a000c0cd821f0625005600c8027003a000c01a80151b0a00ac2028d7c802b00743428005800605a4002866f003a007c0ea80151b0200742184015803e0754002866f002a009c00e8029005e00ae2e3812f0a76041c2ce8263070a028ca808725088d00a6002866f03aa0074055807c803f007c002866f0156011400a80b3004e0074014802b08e600b45ad8b1b16ca0f142e286fd088d00b6002866f002a0074016802f9af21dcc6be402d800a19ac013801d000614b41298cd90c62176a015c0150166009c00e80ab16ba30946ba80331b0900a600f80050cde00740558423086200540598027003a02ac0978b5b163614b41e28791023d007e002866b003a02ac00f82a1029a055c0018007089a000435986bf21e643ec1bf86190bb5009e00e8005013e02ac52c80270cd6005456080191586094c4a98acb05422ab2013c09f003a000c0b58027006a112a013c09f003a053c0b54025882e121c0004021813e0d4200ec0210006027c002866f006a00741a84021803a1e1c04f800302d2233a00ec787003a007c002866f002a000c0b480ab0196107480d87c72416532448f401f800a19bc00a809f0156000c0bc81d50a5206540888008803b007408d8003039a001c1dd816f00f639442028372803b046c00181cd0f0e05e401a81d30336003a00ac4050005003e1dd80ab019610747c087c724165324028400d8dbe028a002c00d013e000c202801d000a003c0b48aec801f007404f8003080a0014560801515e202ac530811b001e17740598af30eda098457a4005803a005404f80ab003e166c00c80250042299c2a58a69000a02cc2ee4021803a007c2cd8019004a005404f802115f62c14442800f1556177405d802726be12cc54d823105564282010c01d003e166c00c8025002a027c05981d50bba0084467800f013e1de457c4025813e02ac52c816b158607541298aca803f000c0b4801f003a000c2038015013e009457c82db11e50096012801f0052172c0bb801d002a027ca6484b70a5e04bc3ea87d7246e13fc20b80010906208477e8f5b0d7a233a014c01d002a027c0558a670a9600142ee80b3129d009600e809f0156297c00f801d013e009c01285dc804f05dc00e809f016602ec1628ae915ca1164a6484b70b8e2902012c01f003a000c2038015013e0b6c010877915cd008604f8b07001e2bf200fc01d013e2afc04f801d015629640bb8015158e000c202811b0b96009c905886725224a4c5488aad00422b0c08184b70a5e007c2f987bb09fe218c1c7848b10e500860578003080e00944c180e708560082013c09f003a00545638003080a046c42f801f02d22b0a010c5330041007e04f84b70a5e007c268849d0dae16dc0b5876d04c22b2a012c11b22c212044c1815f0e2a096a00ec01d070d007e25b852f09a5007600f859d020e00740558003013202ec0c387c72416087c0138025163630b48da81691849009e00a801d003e041c10f859d0132061c3e3920b000602ac5b08d8f236a05a46c04025802a007400f8107043e02ec0758003080a046c012816b00060bcc0fe84491742000401e86b9216900961e280ab00061d1c003876d039a361411e8e50803f087c00e8003080a00546bc8d7d04fa00740018405003e05a46ba4021835a000c075847701a207ec216401f878a000c20280ab024e00746be83ed0be61f543e480150236027c09d8eb101320ad40c282f3093900760018405002a046c04f83bb000e073409d81791d62026405d801d003e0084a6482a90faa09443e48779062606141798354804323a46fe401f8006073409d8179048e406c02e87cb0e9e218c4ea401d8156049c1238768802b000c2028014803305a40014015800611943568449000212c442b87b508aa1144319862d0236027c054801901ce02ec5d58007039a00743a3866303fa) (q (ReplayFast.packedGroup 5 0x4054800d000606540e8816b002e3d3c3e3920b2522001400380132a3204b400581cd0af215dc06f80d5006a1dac2958d7d191a1b7c90c8a29001d005e0048003000206540e8816b01aa00d404f846c8027002c0028003000206540e880df001a05ac1e481cd0b1e03547a787d1117a1cb4514874b001e19441228414801f00240018001032a07440b580350025002e0048003000206540e880d5000e027c09086f7093a25d405b90c28003002c0068003001200d400a8005013e02ac007816b016600046c28d5f184a2ed43e3920b26562e9c0948157018a03b4a69801d04be212400c82790152006c0ac815d002e00947c8401d8016000c0048035001e05ac0008d85002a00146af800d016630945da87c724162e9c0628e3b01d900660058003001200d4007816b0002361400a80051abe00340598c25176a1f1c9058ba7018a03b4055932b02ae001c04f819b04be212413c811f00360b9c082838321790006003800d0006002401a8015000a04bc29d802b0002359c6be85a110921dbc66c40018a76005409780090d5a000c8da86fd113e1f5c18a92370696105c307804d00020f54042400f8ed600341e48003001200d4002874700f6001c0b78e5101be168c0058015013e02ac6be82af0a76066c66c9519052a02a407e82bf0dae1bb400787d50f9222d42b2847b0e960f2c04c84670ca203b488a92290345003e00a85c70006002401a92930f76073c68d80c5026a0702006c015013e000c004803515960fb405580070ed605ac0e28ac3020646d4129853b0dfa51cc3eb8ac10e6203f43cc819b096a096415f4009813e00240068019003a2b2c3bd800f02d500763b9800c80331e1c006c009013e000c56388cf032a00340ea8318801b002404f801f119d002600a8005001200b400680190b2e363c8da87d50f922ed461480b30d0900660068005001202b4004802d001a0d640028015025e13cc04f883f08b6126c0008417034a03bc0628019007e323411a829900c21a041ec82568033126c0008417002a0fb43418256801b00b40048179001e05ac00c800d003a35a200cc009005a00bc007816b0b4600542e380190052400c0198c230a5e0302017c179001200bc00e8d78805f0054015802d80120054001802d006200bc6b78d810b9606540ea816b006e35e447192951a2d00de00c802c806300b400480050006357c0ca81d501bd00be0168009000600c48018033005e3092019c49b0002105c22d8015107e172c0bc80b302d6007400580331e9e1f1c3e6884d108e124482185508067027c0838c83011a1272018c02d0012000c6b5802f832a07543e2402d8012) (ReplayFast.packedGroup 4 0x90006001c0cd800b01520a540e280b300020dd401a8015013e1ddc00285dd15fa2f4c46d8a9d01fa075c31682d7057d001600087770012002c0018007038a02cc1ba84cd002a0f7c01a8005001e009a002c0090016001c42480b3002a00041ef8003006a0014a6481ff0faa33a4a498c0c8017001c0c880010006002401a8015000a002c006802101be07345da88f907e9002e00580070322005400083df0006002401a800500421ddc3bf80df057207347458e16801b00040018009006a1ddc2af400b800e03540048003000200d404f8351000200141ba8003000e066c00a83bb001a532446d82a901be1f5407e82950b421f2415f94b70132002a006c0090006000401a83f48017001c37680030002002401a800b14760a9c2b4862d0bfe4d7a005c0110011001e003800b0002000c0048035013e02ac3bb8b09016607142ee8073055a18cc53a40078002000c0048035002a00143bb800d0166001ca6487350faa315ca498dca800f0024001800d038a02cc0008777000e00541ef8035000a374c007c0c3294a18cc5f3400d80021ddc1dd800b0006002401a80150156382c80d8735117e0bac3e383f5025235249058195039a259421580a906121c3494880230ad203141f7829a80171dfc000c0150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37344 : (runProg 6 (evenMask 217) (s37344,get4 s37344 0) p37344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u116 (R u113 (R u98 Z2551 98) 113) 116)
  have u52 := (R u116 Z2628 116)
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,Z6875,(R u1 Z3 1)⟩,⟨Z984,Z4598,Z7828,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5433,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z5843,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3758,Z7138,(R u72 Z180 72)⟩,⟨Z1167,Z5093,Z1167,Z1167⟩,⟨(R Z1974 u104 104),(R (R Z5534 u96 96) u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z6150,Z2787,Z2787⟩⟩,⟨⟨Z466,Z4186,Z7344,Z466⟩,⟨Z1349,Z5185,Z1349,Z1349⟩,⟨Z2212,Z5643,Z2212,Z2212⟩,⟨(R u60 Z3009 60),(R Z6474 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4398,Z7598,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R Z5291 u103 103),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2321 109),(R Z5739 u96 96),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3279 64),(R Z6736 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3593,(R Z6951 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z1018,Z4654,Z1018,Z1018⟩,⟨Z1786,(R (R Z5456 u96 96) u103 103),Z1786,Z1786⟩,⟨(R u113 Z2612 113),Z5927,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3830,Z7206,Z265⟩,⟨Z1202,Z5117,Z1202,Z1202⟩,⟨Z2038,(R Z5560 u103 103),Z2038,Z2038⟩,⟨(R Z2834 u103 103),Z6214,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z508 u76 76),Z4226,Z7381,(R Z508 u76 76)⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨Z2238,Z5668,Z2238,Z2238⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6520,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4451,(R (R Z7652 u88 88) u104 104),(R u80 Z755 80)⟩,⟨(R u93 Z1489 93),Z5317,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z5767 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3341,Z6768,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3656,(R Z7011 u104 104),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1095,Z4694,Z1095,Z1095⟩,⟨Z1836,Z5476,Z1836,Z1836⟩,⟨(R u49 Z2682 49),Z6002,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,Z3881,Z7244,Z293⟩,⟨(R u29 Z1260 29),(R Z5141 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2115 109),(R Z5587 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2863 u52 52),Z6368,(R Z2863 u52 52),(R Z2863 u52 52)⟩⟩,⟨⟨Z555,Z4278,(R Z7510 u88 88),Z555⟩,⟨Z1406,Z5242,Z1406,Z1406⟩,⟨(R u60 Z2256 60),Z5698,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6594,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4510,Z7703,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),Z5353,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R Z5795 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,(R Z6810 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7092,(R u65 Z118 65)⟩,⟨Z1131,Z5066,Z1131,Z1131⟩,⟨(R u109 Z1917 109),Z5499,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2758,Z6058,Z2758,Z2758⟩⟩,⟨⟨Z343,Z4143,(R Z7308 u88 88),Z343⟩,⟨Z1322,Z5164,Z1322,Z1322⟩,⟨Z2172,Z5615,Z2172,Z2172⟩,⟨(R u60 Z2959 60),Z6430,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u12 Z579 12),Z4343,(R Z7544 u104 104),(R u12 Z579 12)⟩,⟨(R u60 Z1422 60),(R Z5264 u96 96),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2298 45),(R Z5720 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3258 u128 128),Z6648,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z936,(R Z4539 u96 96),(R Z7774 u104 104),Z936⟩,⟨(R u29 Z1557 29),Z5401,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2468 80),(R Z5819 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3489,Z6835,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R Z6905 u88 88),(R u1 Z8 1)⟩,⟨Z989,Z4614,Z989,Z989⟩,⟨(R u98 Z1753 98),Z5437,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u49 Z2531 49),Z5849,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,Z7153,(R u1 Z195 1)⟩,⟨Z1174,Z5097,Z1174,Z1174⟩,⟨Z1987,(R Z5538 u96 96),Z1987,Z1987⟩,⟨Z2803,Z6182,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z475 12),Z4195,Z7350,(R u12 Z475 12)⟩,⟨Z1356,Z5192,Z1356,Z1356⟩,⟨Z2218,Z5652,Z2218,Z2218⟩,⟨Z3037,(R Z6482 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R Z694 u16 16),Z4414,(R Z7608 u104 104),(R Z694 u16 16)⟩,⟨(R u29 Z1470 29),Z5297,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R Z5745 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6748,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z6973 u88 88),(R u1 Z38 1)⟩,⟨(R u116 Z1030 116),Z4666,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1791,(R Z5460 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2616 113),Z5962,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3858,Z7212,(R Z273 u8 8)⟩,⟨Z1208,Z5123,Z1208,Z1208⟩,⟨Z2051,(R Z5565 u103 103),Z2051,Z2051⟩,⟨(R Z2838 u103 103),(R Z6246 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z512,Z4234,Z7490,Z512⟩,⟨Z1389,Z5221,Z1389,Z1389⟩,⟨Z2242,Z5675,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6527,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z776,Z4467,(R Z7658 u88 88),Z776⟩,⟨(R u93 Z1493 93),Z5322,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z5773,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,Z6774,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,Z7042,(R u1 Z90 1)⟩,⟨Z1107,Z4706,Z1107,Z1107⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z5481 u103 103),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u113 Z2714 113),Z6016,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,Z3885,Z7260,Z315⟩,⟨(R u93 Z1286 93),(R Z5146 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R Z5598 u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2916,Z6382,Z2916,Z2916⟩⟩,⟨⟨(R Z559 u76 76),Z4306,Z7517,(R Z559 u76 76)⟩,⟨Z1410,Z5248,Z1410,Z1410⟩,⟨(R u12 Z2260 12),Z5707,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 Z3169 64),(R Z6610 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z906,(R Z4518 u96 96),(R Z7709 u104 104),Z906⟩,⟨(R u29 Z1510 29),(R Z5368 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2396 45),Z5800,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3452,Z6815,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R Z7099 u104 104),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),Z5071,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1945 u34 34),(R Z5510 u96 96),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2764,Z6082,Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4155,Z7313,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1329,(R Z5170 u103 103),Z1329,Z1329⟩,⟨(R u98 Z2177 98),Z5624,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2978,Z6442,Z2978,Z2978⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4351,(R Z7567 u88 88),(R (R u12 Z586 12) u16 16)⟩,⟨(R u60 Z1426 60),Z5273,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2304 45),(R (R Z5725 u96 96) u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3263,Z6684,Z3263,Z3263⟩⟩,⟨⟨Z957,(R Z4551 u96 96),Z7780,Z957⟩,⟨(R u29 Z1567 29),Z5408,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),(R Z5824 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3500,Z6849,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z6918,(R u65 Z21 65)⟩,⟨Z994,(R Z4623 u103 103),Z994,Z994⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z5444,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u49 Z2588 49),Z5856,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,Z7174,(R u65 Z227 65)⟩,⟨Z1193,(R Z5104 u96 96),Z1193,Z1193⟩,⟨Z1999,Z5544,Z1999,Z1999⟩,⟨Z2810,(R Z6188 u88 88),Z2810,Z2810⟩⟩,⟨⟨Z492,Z4203,Z7365,Z492⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨Z2224,(R Z5656 u96 96),Z2224,Z2224⟩,⟨Z3043,Z6500,Z3043,Z3043⟩⟩,⟨⟨Z722,(R Z4427 u96 96),Z7625,Z722⟩,⟨(R u29 Z1477 29),Z5302,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R Z5752 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3320,Z6755,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,Z6983,(R u65 Z62 65)⟩,⟨Z1042,Z4675,Z1042,Z1042⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5465 u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u116 Z2664 116),Z5980,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨(R u72 Z284 72),Z3868,(R (R Z7230 u88 88) u104 104),(R u72 Z284 72)⟩,⟨Z1216,(R Z5130 u103 103),Z1216,Z1216⟩,⟨(R Z2055 u8 8),Z5573,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2844,(R Z6262 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u12 Z521 12),Z4246,Z7496,(R u12 Z521 12)⟩,⟨Z1393,(R Z5227 u103 103),Z1393,Z1393⟩,⟨Z2247,(R Z5681 u103 103),Z2247,Z2247⟩,⟨(R u60 Z3068 60),Z6574,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4486,(R Z7668 u88 88),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1497 93),Z5334,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z5778,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,Z6797,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7082,(R u1 Z100 1)⟩,⟨Z1116,Z4730,Z1116,Z1116⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z5486 u103 103),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨Z2734,Z6030,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u8 8),Z4126,(R Z7269 u104 104),(R Z323 u8 8)⟩,⟨(R u93 Z1299 93),Z5152,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2157 u34 34),(R Z5602 u96 96),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u113 Z2933 113),(R Z6404 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4319,Z7532,(R Z563 u76 76)⟩,⟨Z1414,Z5254,Z1414,Z1414⟩,⟨Z2270,(R Z5711 u96 96),Z2270,Z2270⟩,⟨(R Z3206 u128 128),(R Z6618 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z921,(R Z4526 u96 96),Z7715,Z921⟩,⟨(R u93 Z1534 93),(R Z5374 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z5805,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3458,(R Z6822 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3724,(R Z7111 u88 88),Z141⟩,⟨(R Z1147 u88 88),Z5084,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1949 u34 34),Z5522,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2775,Z6094,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),Z4166,(R Z7324 u104 104),(R u1 Z408 1)⟩,⟨Z1336,Z5174,Z1336,Z1336⟩,⟨Z2185,(R Z5630 u103 103),Z2185,Z2185⟩,⟨(R (R Z2993 u114 114) u124 124),(R Z6451 u88 88),(R (R Z2993 u114 114) u124 124),(R (R Z2993 u114 114) u124 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4374,(R Z7575 u88 88),(R (R u12 Z591 12) u16 16)⟩,⟨(R u12 Z1430 12),Z5279,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2313 109),(R (R Z5730 u96 96) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3268 64),Z6704,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z967,Z4567,Z7794,Z967⟩,⟨(R u93 Z1591 93),Z5414,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R Z5830 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3514,(R Z6856 u104 104),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z6946,(R u65 Z26 65)⟩,⟨Z1001,(R Z4643 u103 103),Z1001,Z1001⟩,⟨Z1770,Z5449,Z1770,Z1770⟩,⟨(R u116 (R u113 Z2602 113) 116),Z5864,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z247,Z3817,Z7181,Z247⟩,⟨(R Z1197 u88 88),Z5111,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,Z5550,Z2032,Z2032⟩,⟨Z2820,Z6198,Z2820,Z2820⟩⟩,⟨⟨Z504,Z4215,(R Z7373 u104 104),Z504⟩,⟨Z1374,Z5209,Z1374,Z1374⟩,⟨Z2233,(R Z5661 u96 96),Z2233,Z2233⟩,⟨(R Z3047 u124 124),(R Z6504 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4442,(R Z7638 u88 88),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),Z5308,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z5762 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3333,Z6760,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7004,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4687,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5471,Z1818,Z1818⟩,⟨(R u116 (R Z2677 u114 114) 116),Z5988,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R u72 Z288 72),Z3876,Z7239,(R u72 Z288 72)⟩,⟨(R Z1226 u8 8),Z5136,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 Z2089 45),Z5579,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2854 64),Z6350,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z531,Z4254,(R (R Z7504 u88 88) u104 104),Z531⟩,⟨Z1401,Z5234,Z1401,Z1401⟩,⟨(R u12 Z2251 12),Z5689,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6586,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4494,(R Z7697 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),Z5345,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z5785,Z2382,Z2382⟩,⟨Z3385,Z6803,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R Z7087 u104 104),(R u1 Z104 1)⟩,⟨Z1120,(R Z5062 u96 96),Z1120,Z1120⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨Z2750,Z6050,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z331 72),Z4135,Z7284,(R u72 Z331 72)⟩,⟨Z1310,Z5159,Z1310,Z1310⟩,⟨(R Z2162 u34 34),(R Z5607 u96 96),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u60 Z2949 60),Z6416,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4330,(R Z7539 u104 104),(R u12 Z569 12)⟩,⟨Z1418,(R (R Z5260 u96 96) u103 103),Z1418,Z1418⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z5716 u96 96),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3211,Z6634,Z3211,Z3211⟩⟩,⟨⟨(R Z931 u114 114),(R Z4533 u96 96),(R Z7769 u104 104),(R Z931 u114 114)⟩,⟨Z1553,Z5381,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z5810,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3464,Z6830,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3738,Z7121,(R Z164 u8 8)⟩,⟨Z1154,Z5089,Z1154,Z1154⟩,⟨Z1960,Z5528,Z1960,Z1960⟩,⟨(R Z2782 u114 114),(R Z6122 u88 88),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z4174,(R Z7336 u88 88),(R u65 Z447 65)⟩,⟨Z1345,Z5179,Z1345,Z1345⟩,⟨Z2199,Z5634,Z2199,Z2199⟩,⟨Z2999,(R (R Z6462 u88 88) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4383,Z7581,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1441,(R Z5286 u103 103),Z1441,Z1441⟩,⟨(R u109 Z2317 109),(R Z5734 u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3273 64),(R Z6723 u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z972,Z4586,(R Z7801 u104 104),Z972⟩,⟨(R u93 Z1595 93),(R Z5423 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),(R Z5837 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3536,Z6865,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z6876,(R u1 Z4 1)⟩,⟨Z985,Z4599,Z7844,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z5845,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨(R u72 Z186 72),Z3759,Z7143,(R u72 Z186 72)⟩,⟨Z1169,(R Z5094 u103 103),Z1169,Z1169⟩,⟨Z1978,(R Z5535 u96 96),Z1978,Z1978⟩,⟨Z2795,Z6154,Z2795,Z2795⟩⟩,⟨⟨(R u12 Z470 12),Z4187,(R Z7345 u104 104),(R u12 Z470 12)⟩,⟨Z1353,Z5186,Z1353,Z1353⟩,⟨Z2213,Z5645,Z2213,Z2213⟩,⟨Z3015,(R Z6476 u88 88),Z3015,Z3015⟩⟩,⟨⟨Z671,Z4399,Z7603,Z671⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),Z5293,(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),(R Z5741 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3280 64),Z6737,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z6952,Z35⟩,⟨(R u116 Z1019 116),Z4655,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1787,(R Z5457 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2613 113),Z5935,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3840,(R Z7207 u104 104),Z267⟩,⟨Z1203,(R Z5119 u103 103),Z1203,Z1203⟩,⟨Z2041,(R Z5561 u103 103),Z2041,Z2041⟩,⟨Z2835,Z6218,Z2835,Z2835⟩⟩,⟨⟨(R Z509 u76 76),Z4227,Z7390,(R Z509 u76 76)⟩,⟨Z1384,Z5216,Z1384,Z1384⟩,⟨Z2239,Z5670,Z2239,Z2239⟩,⟨(R u60 Z3055 60),Z6522,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4454,(R Z7653 u88 88),(R u80 Z756 80)⟩,⟨(R u93 Z1490 93),Z5318,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z5769,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3351,Z6770,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3671,Z7017,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1096,Z4695,Z1096,Z1096⟩,⟨(R (R Z1839 u34 34) u52 52),Z5477,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2705,Z6010,Z2705,Z2705⟩⟩,⟨⟨Z298,Z3882,Z7245,Z298⟩,⟨(R u29 Z1266 29),(R Z5142 u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2116 109),Z5589,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u116 Z2867 116),(R Z6370 u104 104),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨Z556,Z4290,Z7513,Z556⟩,⟨Z1407,Z5243,Z1407,Z1407⟩,⟨(R u12 Z2257 12),Z5700,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6596,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z883,(R Z4513 u96 96),(R Z7705 u104 104),Z883⟩,⟨(R u29 Z1507 29),Z5358,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),Z5796,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3436,Z6811,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,Z7093,(R u65 Z125 65)⟩,⟨Z1139,Z5067,Z1139,Z1139⟩,⟨(R (R Z1920 u97 97) u103 103),Z5501,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2760,Z6066,Z2760,Z2760⟩⟩,⟨⟨(R Z352 u103 103),(R Z4146 u96 96),Z7309,(R Z352 u103 103)⟩,⟨Z1323,(R Z5165 u103 103),Z1323,Z1323⟩,⟨(R u98 Z2173 98),Z5616,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u60 Z2961 60),Z6432,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4346,Z7547,(R u12 Z580 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5266 u96 96),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2299 45),(R Z5721 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3259 u128 128),Z6676,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z941,(R Z4546 u96 96),Z7777,Z941⟩,⟨(R u29 Z1564 29),Z5403,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2474 80),(R Z5821 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3491,Z6836,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3551,(R Z6909 u104 104),(R u1 Z18 1)⟩,⟨Z990,Z4615,Z990,Z990⟩,⟨(R u98 Z1756 98),Z5438,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2575,Z5852,Z2575,Z2575⟩⟩,⟨⟨Z218,Z3765,Z7154,Z218⟩,⟨Z1187,Z5098,Z1187,Z1187⟩,⟨Z1990,(R Z5540 u96 96),Z1990,Z1990⟩,⟨Z2805,Z6184,Z2805,Z2805⟩⟩,⟨⟨Z477,Z4198,Z7351,Z477⟩,⟨Z1357,Z5193,Z1357,Z1357⟩,⟨Z2219,(R Z5653 u96 96),Z2219,Z2219⟩,⟨Z3038,(R Z6486 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R Z695 u16 16),Z4418,(R Z7610 u104 104),(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),Z5298,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R Z5746 u96 96),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3317,Z6750,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R (R Z6974 u88 88) u104 104),(R u1 Z40 1)⟩,⟨(R u116 Z1031 116),Z4667,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1799,(R Z5462 u96 96),Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z5966,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3860,(R Z7219 u104 104),(R u72 Z275 72)⟩,⟨Z1210,Z5125,Z1210,Z1210⟩,⟨(R Z2052 u8 8),Z5567,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2839 u103 103),Z6250,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u12 Z516 12),Z4235,Z7492,(R u12 Z516 12)⟩,⟨Z1390,(R Z5224 u96 96),Z1390,Z1390⟩,⟨Z2244,Z5676,Z2244,Z2244⟩,⟨(R u60 Z3062 60),Z6528,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4470 u96 96),(R (R Z7660 u88 88) u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1494 93),Z5328,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z5774,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,Z6793,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,Z7050,(R u1 Z91 1)⟩,⟨Z1108,Z4707,Z1108,Z1108⟩,⟨(R u98 Z1848 98),(R Z5482 u103 103),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2719 113),Z6018,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z320,Z3923,Z7263,Z320⟩,⟨(R u93 Z1287 93),(R Z5147 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u97 97),(R Z5599 u96 96),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2921 113),Z6386,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4310,Z7518,(R Z560 u76 76)⟩,⟨Z1411,Z5249,Z1411,Z1411⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z5708 u96 96),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3183,(R Z6611 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z907,(R Z4519 u96 96),(R Z7710 u104 104),Z907⟩,⟨(R u93 Z1531 93),(R Z5369 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),Z5801,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3454,Z6816,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z7100,(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),Z5072,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1946 u34 34),Z5511,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2768,Z6086,Z2768,Z2768⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4159 u103 103),Z7318,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1330,(R Z5171 u103 103),Z1330,Z1330⟩,⟨Z2178,(R Z5625 u103 103),Z2178,Z2178⟩,⟨Z2979,Z6444,Z2979,Z2979⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4354,(R (R Z7570 u88 88) u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u12 Z1427 12),Z5275,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2306 45),(R (R Z5726 u96 96) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6690,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z959,Z4555,Z7788,Z959⟩,⟨(R u29 Z1568 29),Z5410,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),(R Z5826 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3501,Z6851,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,Z6921,(R u65 Z22 65)⟩,⟨Z995,(R Z4626 u103 103),Z995,Z995⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z5445,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u49 Z2589 49),Z5858,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3803,(R Z7176 u88 88),(R u65 Z232 65)⟩,⟨Z1194,Z5105,Z1194,Z1194⟩,⟨Z2001,Z5545,Z2001,Z2001⟩,⟨Z2815,Z6189,Z2815,Z2815⟩⟩,⟨⟨Z495,Z4206,Z7368,Z495⟩,⟨Z1368,Z5203,Z1368,Z1368⟩,⟨Z2225,(R Z5657 u96 96),Z2225,Z2225⟩,⟨Z3044,(R Z6501 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z724,Z4431,(R Z7634 u88 88),Z724⟩,⟨(R u29 Z1481 29),Z5303,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2331 45),Z5754,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3321,(R Z6756 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z6985,(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),Z4678,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1814 u97 97) u103 103),Z5466,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u116 Z2673 116),(R Z5982 u88 88),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u72 Z285 72),Z3873,(R Z7231 u88 88),(R u72 Z285 72)⟩,⟨Z1219,Z5132,Z1219,Z1219⟩,⟨(R Z2056 u8 8),Z5575,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z2848 64),Z6274,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4247,Z7498,(R u12 Z522 12)⟩,⟨Z1394,Z5228,Z1394,Z1394⟩,⟨(R u60 Z2248 60),(R Z5682 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6576,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4487,(R Z7669 u88 88),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1499 93),Z5335,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z5781,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3380,(R Z6798 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,(R Z7083 u88 88),(R u1 Z101 1)⟩,⟨Z1117,Z4731,Z1117,Z1117⟩,⟨(R u98 Z1859 98),(R Z5487 u103 103),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2743,Z6034,Z2743,Z2743⟩⟩,⟨⟨(R Z325 u8 8),Z4130,Z7273,(R Z325 u8 8)⟩,⟨Z1304,Z5153,Z1304,Z1304⟩,⟨(R Z2158 u34 34),(R Z5603 u96 96),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u113 Z2934 113),Z6406,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z564,Z4322,Z7534,Z564⟩,⟨Z1415,Z5256,Z1415,Z1415⟩,⟨Z2273,(R Z5712 u96 96),Z2273,Z2273⟩,⟨(R Z3207 u128 128),(R Z6620 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z923,(R Z4527 u96 96),Z7716,Z923⟩,⟨(R u93 Z1535 93),Z5376,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z5806,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,(R Z6824 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3733,(R Z7113 u88 88),(R u12 Z149 12)⟩,⟨Z1148,Z5086,Z1148,Z1148⟩,⟨(R Z1950 u34 34),(R Z5524 u103 103),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2776,Z6106,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4167,(R Z7332 u88 88),(R u65 Z434 65)⟩,⟨Z1341,Z5176,Z1341,Z1341⟩,⟨Z2189,(R Z5631 u103 103),Z2189,Z2189⟩,⟨(R (R Z2994 u114 114) u124 124),(R Z6452 u88 88),(R (R Z2994 u114 114) u124 124),(R (R Z2994 u114 114) u124 124)⟩⟩,⟨⟨Z618,(R Z4378 u96 96),(R Z7576 u88 88),Z618⟩,⟨(R u60 Z1431 60),Z5281,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),(R (R Z5731 u96 96) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z6717,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z968,Z4571,(R Z7798 u104 104),Z968⟩,⟨(R u93 Z1592 93),Z5417,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2498 49),(R Z5831 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3528,(R Z6858 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R Z6947 u88 88),(R u65 Z28 65)⟩,⟨Z1003,(R Z4647 u103 103),Z1003,Z1003⟩,⟨Z1772,Z5450,Z1772,Z1772⟩,⟨(R u116 (R u113 Z2603 113) 116),Z5865,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z255,Z3824,Z7202,Z255⟩,⟨(R Z1198 u88 88),Z5113,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2033,(R Z5551 u103 103),Z2033,Z2033⟩,⟨Z2822,Z6200,Z2822,Z2822⟩⟩,⟨⟨Z505,Z4218,(R Z7375 u104 104),Z505⟩,⟨Z1375,(R Z5211 u96 96),Z1375,Z1375⟩,⟨Z2235,(R Z5662 u96 96),Z2235,Z2235⟩,⟨(R Z3048 u124 124),Z6508,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4446,(R Z7639 u88 88),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),Z5309,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R Z5763 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3335,Z6765,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7006,(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4690,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,Z5472,Z1823,Z1823⟩,⟨(R (R u116 (R Z2678 u114 114) 116) u124 124),Z5994,(R (R u116 (R Z2678 u114 114) 116) u124 124),(R (R u116 (R Z2678 u114 114) 116) u124 124)⟩⟩,⟨⟨(R u72 Z289 72),Z3878,(R Z7240 u104 104),(R u72 Z289 72)⟩,⟨(R Z1227 u8 8),(R Z5138 u96 96),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 Z2096 45),Z5580,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u64 Z2855 64),(R Z6354 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z550,Z4258,(R Z7505 u88 88),Z550⟩,⟨Z1402,(R Z5236 u96 96),Z1402,Z1402⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5693,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6588,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4495,Z7698,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),Z5347,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z5788,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3390,(R Z6806 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,Z7088,(R u65 Z115 65)⟩,⟨Z1121,Z5063,Z1121,Z1121⟩,⟨(R u45 Z1873 45),Z5495,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2752,Z6052,Z2752,Z2752⟩⟩,⟨⟨(R u72 Z332 72),Z4138,Z7285,(R u72 Z332 72)⟩,⟨Z1315,Z5160,Z1315,Z1315⟩,⟨(R u98 Z2164 98),Z5608,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u60 Z2950 60),(R Z6418 u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u12 Z573 12),Z4334,(R Z7541 u104 104),(R u12 Z573 12)⟩,⟨(R u12 Z1419 12),(R Z5261 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5717 u96 96) u103 103),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 Z3216 64),Z6635,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z932 u114 114),(R Z4534 u96 96),(R Z7771 u104 104),(R Z932 u114 114)⟩,⟨(R u29 Z1554 29),Z5388,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z5812,Z2435,Z2435⟩,⟨Z3465,(R Z6831 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3739,Z7124,(R u72 Z173 72)⟩,⟨Z1155,Z5090,Z1155,Z1155⟩,⟨(R u98 Z1967 98),Z5531,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2783 u114 114),Z6134,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z455,Z4175,(R Z7339 u88 88),Z455⟩,⟨Z1346,Z5181,Z1346,Z1346⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨(R u60 Z3003 60),(R Z6466 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4390 u103 103),Z7584,(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5287 u103 103),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2318 109),(R Z5736 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6726,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z979,Z4587,(R Z7809 u104 104),Z979⟩,⟨(R u64 Z1624 64),Z5425,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2514 113),Z5838,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3538,Z6866,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z6879,(R u1 Z6 1)⟩,⟨Z986,Z4602,Z7846,Z986⟩,⟨(R u98 Z1749 98),(R Z5435 u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2527 49),Z5846,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3760,(R Z7145 u104 104),(R Z191 u76 76)⟩,⟨Z1170,Z5095,Z1170,Z1170⟩,⟨Z1983,(R Z5536 u96 96),Z1983,Z1983⟩,⟨Z2796,Z6156,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z471 12),Z4190,Z7346,(R u12 Z471 12)⟩,⟨Z1354,Z5188,Z1354,Z1354⟩,⟨Z2214,Z5646,Z2214,Z2214⟩,⟨Z3018,(R Z6478 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z692 u16 16),Z4402,(R Z7605 u104 104),(R Z692 u16 16)⟩,⟨(R u29 Z1468 29),Z5294,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R Z5742 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6741,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z6956,(R u1 Z36 1)⟩,⟨(R u116 Z1024 116),Z4658,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1788,(R Z5458 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2614 113),Z5954,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3854,Z7208,(R Z268 u8 8)⟩,⟨Z1205,Z5121,Z1205,Z1205⟩,⟨Z2042,(R Z5562 u103 103),Z2042,Z2042⟩,⟨(R Z2836 u103 103),Z6238,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z510,Z4230,Z7393,Z510⟩,⟨Z1385,Z5217,Z1385,Z1385⟩,⟨Z2240,Z5671,Z2240,Z2240⟩,⟨(R u60 Z3056 60),Z6524,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4462,(R Z7655 u88 88),(R u80 Z757 80)⟩,⟨(R u93 Z1491 93),(R Z5319 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z5770,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3352,(R Z6771 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z7029,Z88⟩,⟨Z1101,Z4702,Z1101,Z1101⟩,⟨(R Z1840 u34 34),Z5479,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2708 113),Z6012,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3883,(R Z7257 u104 104),Z300⟩,⟨(R u29 Z1267 29),(R Z5143 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),Z5593,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6372 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z557,Z4294,(R Z7514 u104 104),Z557⟩,⟨Z1408,Z5246,Z1408,Z1408⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5701,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6602 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z894,(R Z4514 u96 96),(R Z7707 u104 104),Z894⟩,⟨(R u29 Z1508 29),(R Z5363 u96 96),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z5797,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3437,Z6813,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3715,(R Z7095 u88 88),(R u65 Z126 65)⟩,⟨Z1140,Z5068,Z1140,Z1140⟩,⟨Z1924,Z5502,Z1924,Z1924⟩,⟨Z2762,(R Z6070 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z380 72),(R Z4147 u96 96),Z7311,(R u72 Z380 72)⟩,⟨Z1327,(R Z5166 u103 103),Z1327,Z1327⟩,⟨Z2174,Z5619,Z2174,Z2174⟩,⟨(R u60 Z2962 60),Z6434,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z581 12),Z4347,Z7550,(R u12 Z581 12)⟩,⟨Z1424,(R Z5267 u96 96),Z1424,Z1424⟩,⟨(R u45 Z2300 45),(R Z5723 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3260 u128 128),Z6678,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z953,(R Z4547 u96 96),Z7778,Z953⟩,⟨(R u29 Z1565 29),Z5404,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5822 u103 103),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3495,Z6837,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,Z6910,(R u65 Z19 65)⟩,⟨Z991,Z4618,Z991,Z991⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5442,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u49 Z2586 49),Z5853,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,Z7155,(R u65 Z221 65)⟩,⟨Z1190,Z5100,Z1190,Z1190⟩,⟨Z1996,(R Z5541 u96 96),Z1996,Z1996⟩,⟨Z2806,(R Z6186 u88 88),Z2806,Z2806⟩⟩,⟨⟨Z478,Z4199,(R Z7362 u104 104),Z478⟩,⟨Z1358,Z5194,Z1358,Z1358⟩,⟨Z2222,(R Z5654 u96 96),Z2222,Z2222⟩,⟨Z3041,(R Z6488 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z696,Z4422,Z7613,Z696⟩,⟨(R u29 Z1474 29),Z5299,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R Z5748 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(R Z6752 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z6975 u88 88),(R u1 Z41 1)⟩,⟨(R u116 Z1035 116),Z4670,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1800,(R Z5463 u96 96),Z1800,Z1800⟩,⟨(R u116 Z2660 116),Z5974,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨(R u72 Z276 72),Z3861,Z7224,(R u72 Z276 72)⟩,⟨Z1212,(R Z5127 u96 96),Z1212,Z1212⟩,⟨(R Z2053 u8 8),Z5568,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2840,Z6251,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z518 12),Z4238,(R Z7493 u104 104),(R u12 Z518 12)⟩,⟨Z1391,Z5225,Z1391,Z1391⟩,⟨(R u60 Z2245 60),Z5678,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6570 u104 104),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4471 u96 96),(R (R Z7662 u88 88) u104 104),(R u80 Z807 80)⟩,⟨(R u93 Z1495 93),Z5330,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z5775,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3366,(R Z6794 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,Z7054,(R u1 Z92 1)⟩,⟨Z1111,Z4714,Z1111,Z1111⟩,⟨(R u116 Z1852 116),(R Z5483 u103 103),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2720 113),Z6022,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4122,(R Z7265 u104 104),(R Z321 u8 8)⟩,⟨(R u93 Z1292 93),Z5150,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R (R Z5600 u96 96) u103 103),Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6394,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4314,Z7520,(R Z561 u76 76)⟩,⟨Z1412,(R Z5250 u103 103),Z1412,Z1412⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R Z5709 u96 96) u103 103),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3202,(R Z6612 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z908,(R (R Z4522 u96 96) u103 103),Z7713,Z908⟩,⟨(R u93 Z1532 93),(R Z5371 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),Z5802,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3455,(R Z6818 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R Z7107 u88 88),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),Z5075,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1947 u34 34),Z5516,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2769,Z6088,Z2769,Z2769⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4162,(R Z7320 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1333,Z5172,Z1333,Z1333⟩,⟨(R u98 Z2180 98),(R Z5627 u103 103),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2982,(R Z6449 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4362,(R Z7571 u88 88),(R (R u12 Z588 12) u16 16)⟩,⟨(R u60 Z1428 60),Z5276,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2307 45),(R (R Z5727 u96 96) u103 103),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3266 64),Z6694,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z960,(R Z4559 u103 103),Z7789,Z960⟩,⟨(R u29 Z1569 29),Z5411,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2494 49),(R Z5827 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3505,Z6852,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z6924 u104 104),(R u65 Z24 65)⟩,⟨Z997,(R Z4627 u103 103),Z997,Z997⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),(R Z5446 u103 103),(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u49 Z2590 49),Z5859,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,Z7177,(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),(R Z5107 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2003,Z5547,Z2003,Z2003⟩,⟨Z2817,Z6190,Z2817,Z2817⟩⟩,⟨⟨Z502,(R Z4210 u96 96),(R Z7370 u104 104),Z502⟩,⟨Z1369,Z5207,Z1369,Z1369⟩,⟨Z2229,(R Z5658 u96 96),Z2229,Z2229⟩,⟨Z3045,(R Z6502 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z741,Z4434,(R (R Z7635 u88 88) u104 104),Z741⟩,⟨(R u29 Z1483 29),Z5305,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),Z5759,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,Z6757,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z6987,(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4679,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u97 97),Z5467,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R u116 (R Z2675 u114 114) 116) u124 124),(R Z5984 u88 88),(R (R u116 (R Z2675 u114 114) 116) u124 124),(R (R u116 (R Z2675 u114 114) 116) u124 124)⟩⟩,⟨⟨(R u72 Z286 72),Z3874,(R Z7233 u88 88),(R u72 Z286 72)⟩,⟨(R Z1222 u8 8),Z5133,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2083,Z5576,Z2083,Z2083⟩,⟨(R u64 Z2849 64),Z6278,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z524,Z4250,(R Z7501 u88 88),Z524⟩,⟨Z1395,Z5230,Z1395,Z1395⟩,⟨(R u12 Z2249 12),(R Z5685 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 (R Z3076 u52 52) 60),Z6582,(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨Z830,Z4490,(R Z7671 u88 88),Z830⟩,⟨Z1500,Z5339,Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z5782,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3382,Z6799,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,Z7084,(R u1 Z102 1)⟩,⟨Z1118,Z5058,Z1118,Z1118⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5489,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2746,Z6038,Z2746,Z2746⟩⟩,⟨⟨(R u72 Z328 72),Z4131,Z7274,(R u72 Z328 72)⟩,⟨Z1307,Z5155,Z1307,Z1307⟩,⟨Z2159,(R Z5604 u96 96),Z2159,Z2159⟩,⟨Z2942,Z6408,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z567 12),(R Z4326 u96 96),Z7535,(R u12 Z567 12)⟩,⟨(R u12 Z1416 12),(R Z5258 u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2279,(R Z5713 u96 96),Z2279,Z2279⟩,⟨(R Z3208 u128 128),(R Z6622 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z926,(R Z4530 u96 96),Z7725,Z926⟩,⟨(R u93 Z1536 93),Z5377,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),Z5807,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,(R Z6825 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3735,Z7119,(R u12 Z150 12)⟩,⟨Z1149,Z5087,Z1149,Z1149⟩,⟨(R u98 Z1956 98),Z5526,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2780,Z6114,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),Z4170,(R Z7334 u88 88),(R u65 Z441 65)⟩,⟨Z1342,Z5177,Z1342,Z1342⟩,⟨Z2197,Z5632,Z2197,Z2197⟩,⟨(R (R Z2996 u114 114) u124 124),(R Z6458 u88 88),(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4379 u96 96),Z7579,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5283,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2315 109),(R Z5732 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6719 u88 88),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z969,Z4575,(R Z7799 u104 104),Z969⟩,⟨(R u93 Z1593 93),Z5418,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R Z5833 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,(R Z6861 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,Z6948,(R u65 Z29 65)⟩,⟨Z1006,Z4650,Z1006,Z1006⟩,⟨Z1782,(R Z5454 u96 96),Z1782,Z1782⟩,⟨(R u116 (R u113 Z2604 113) 116),Z5868,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z256,Z3825,(R Z7203 u88 88),Z256⟩,⟨(R Z1199 u88 88),Z5114,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,Z5557,Z2035,Z2035⟩,⟨Z2828,(R Z6202 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z506 u76 76),Z4219,Z7378,(R Z506 u76 76)⟩,⟨Z1380,Z5212,Z1380,Z1380⟩,⟨Z2236,(R Z5664 u103 103),Z2236,Z2236⟩,⟨(R Z3049 u124 124),Z6514,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4447,(R Z7640 u88 88),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),Z5312,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R Z5764 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3337,Z6766,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3652,Z7007,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u93 Z1083 93),Z4691,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨(R (R u116 (R Z2680 u114 114) 116) u124 124),Z5996,(R (R u116 (R Z2680 u114 114) 116) u124 124),(R (R u116 (R Z2680 u114 114) 116) u124 124)⟩⟩,⟨⟨Z290,Z3879,Z7241,Z290⟩,⟨Z1254,(R Z5139 u96 96),Z1254,Z1254⟩,⟨Z2107,Z5583,Z2107,Z2107⟩,⟨Z2856,Z6358,Z2856,Z2856⟩⟩,⟨⟨Z551,(R Z4270 u96 96),(R Z7508 u88 88),Z551⟩,⟨Z1404,(R Z5239 u103 103),Z1404,Z1404⟩,⟨(R u60 Z2254 60),Z5694,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6590,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4506,Z7700,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1504 29),Z5350,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),(R Z5792 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3432,Z6807,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3704,Z7090,(R u65 Z116 65)⟩,⟨Z1127,Z5064,Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z5497,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z6054 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z334 72),Z4139,Z7288,(R u72 Z334 72)⟩,⟨Z1316,Z5161,Z1316,Z1316⟩,⟨Z2165,Z5610,Z2165,Z2165⟩,⟨(R u60 Z2957 60),Z6422,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4338 u103 103),(R Z7542 u104 104),(R u12 Z574 12)⟩,⟨(R u60 Z1420 60),(R Z5262 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5718 u96 96),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3237,Z6640,Z3237,Z3237⟩⟩,⟨⟨(R Z933 u114 114),(R Z4535 u96 96),(R Z7772 u104 104),(R Z933 u114 114)⟩,⟨(R u29 Z1555 29),(R Z5391 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2452 64),Z5813,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3467,Z6832,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3741,Z7125,(R u72 Z174 72)⟩,⟨Z1158,(R Z5091 u96 96),Z1158,Z1158⟩,⟨(R u98 Z1968 98),(R Z5532 u96 96),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2785 u114 114),(R Z6138 u104 104),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z459,Z4182,(R Z7340 u88 88),Z459⟩,⟨Z1347,Z5182,Z1347,Z1347⟩,⟨Z2210,Z5639,Z2210,Z2210⟩,⟨(R u60 Z3005 60),(R Z6467 u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4394,Z7585,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5288 u103 103),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2319 109),(R Z5737 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6734,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z980,Z4594,(R Z7810 u104 104),Z980⟩,⟨(R Z1627 u16 16),Z5426,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),Z5839,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3540,Z6867,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,Z6887,(R u1 Z7 1)⟩,⟨Z988,Z4603,Z988,Z988⟩,⟨(R u98 Z1751 98),Z5436,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2529 49),Z5848,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3761,(R Z7148 u104 104),Z194⟩,⟨Z1172,Z5096,Z1172,Z1172⟩,⟨Z1984,(R Z5537 u96 96),Z1984,Z1984⟩,⟨Z2797,Z6178,Z2797,Z2797⟩⟩,⟨⟨(R u12 Z472 12),Z4194,Z7348,(R u12 Z472 12)⟩,⟨Z1355,Z5189,Z1355,Z1355⟩,⟨Z2215,Z5649,Z2215,Z2215⟩,⟨Z3025,(R Z6480 u88 88),Z3025,Z3025⟩⟩,⟨⟨(R Z693 u16 16),Z4403,(R Z7607 u104 104),(R Z693 u16 16)⟩,⟨(R u29 Z1469 29),Z5296,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),(R Z5743 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6743,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z6971 u88 88),(R u1 Z37 1)⟩,⟨(R u116 Z1025 116),Z4659,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1789,(R Z5459 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z5958,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3857,Z7210,(R Z270 u8 8)⟩,⟨Z1206,Z5122,Z1206,Z1206⟩,⟨Z2044,(R Z5564 u103 103),Z2044,Z2044⟩,⟨(R Z2837 u103 103),Z6242,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z511 u76 76),Z4231,(R Z7489 u88 88),(R Z511 u76 76)⟩,⟨Z1388,Z5220,Z1388,Z1388⟩,⟨Z2241,Z5674,Z2241,Z2241⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6526,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z767,Z4466,(R Z7657 u88 88),Z767⟩,⟨(R u93 Z1492 93),Z5321,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z5772,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3353,Z6772,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,Z7039,(R u1 Z89 1)⟩,⟨Z1105,Z4703,Z1105,Z1105⟩,⟨(R u98 Z1846 98),Z5480,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2713 113),Z6014,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z314,Z3884,Z7258,Z314⟩,⟨(R u93 Z1281 93),(R Z5144 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5594,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,Z6374,Z2893,Z2893⟩⟩,⟨⟨Z558,Z4298,Z7515,Z558⟩,⟨Z1409,(R Z5247 u96 96),Z1409,Z1409⟩,⟨(R u60 Z2259 60),Z5703,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3158,(R Z6604 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z904,(R Z4515 u96 96),(R Z7708 u104 104),Z904⟩,⟨(R u29 Z1509 29),(R Z5366 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z5798,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,Z6814,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7096,(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),Z5069,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,Z5508,Z1940,Z1940⟩,⟨Z2763,Z6074,Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4151,(R Z7312 u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1328,(R Z5168 u103 103),Z1328,Z1328⟩,⟨(R u98 Z2176 98),Z5620,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2965,Z6436,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z585 12),Z4350,Z7559,(R u12 Z585 12)⟩,⟨(R u12 Z1425 12),(R Z5269 u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2302 45),(R Z5724 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3261 u128 128),Z6682,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z954,(R Z4550 u96 96),Z7779,Z954⟩,⟨(R u29 Z1566 29),Z5407,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),(R Z5823 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,(R Z6848 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z6914,(R u65 Z20 65)⟩,⟨Z992,Z4619,Z992,Z992⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5443 u96 96),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2587 49),Z5855,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,Z7165,(R u65 Z226 65)⟩,⟨Z1192,Z5101,Z1192,Z1192⟩,⟨Z1998,(R Z5543 u103 103),Z1998,Z1998⟩,⟨Z2807,(R Z6187 u88 88),Z2807,Z2807⟩⟩,⟨⟨Z491,Z4202,Z7363,Z491⟩,⟨Z1359,(R Z5197 u96 96),Z1359,Z1359⟩,⟨Z2223,(R (R Z5655 u96 96) u103 103),Z2223,Z2223⟩,⟨Z3042,Z6498,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z708 80),(R Z4426 u96 96),Z7614,(R u80 Z708 80)⟩,⟨(R u29 Z1476 29),Z5301,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,(R Z5749 u96 96),Z2329,Z2329⟩,⟨Z3319,Z6753,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z6979 u88 88),(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),Z4671,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5464,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u116 Z2661 116),Z5978,(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨(R u72 Z277 72),Z3866,(R Z7227 u88 88),(R u72 Z277 72)⟩,⟨Z1214,Z5129,Z1214,Z1214⟩,⟨(R Z2054 u8 8),Z5572,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2843,Z6258,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z519 12),Z4239,Z7494,(R u12 Z519 12)⟩,⟨Z1392,Z5226,Z1392,Z1392⟩,⟨(R u12 Z2246 12),(R Z5680 u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6572 u104 104),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4483 u103 103),(R (R Z7663 u88 88) u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1496 93),(R Z5332 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z5777,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3373,Z6795,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3683,Z7057,(R u1 Z99 1)⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨(R u116 Z1854 116),(R Z5484 u103 103),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2731,Z6024,Z2731,Z2731⟩⟩,⟨⟨(R Z322 u8 8),Z4123,(R Z7267 u104 104),(R Z322 u8 8)⟩,⟨(R u93 Z1293 93),Z5151,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2140,(R Z5601 u96 96),Z2140,Z2140⟩,⟨(R u113 Z2928 113),(R Z6402 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4318,(R Z7531 u104 104),(R Z562 u76 76)⟩,⟨Z1413,Z5253,Z1413,Z1413⟩,⟨Z2269,(R Z5710 u96 96),Z2269,Z2269⟩,⟨(R Z3205 u128 128),(R Z6614 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z920,(R (R Z4523 u96 96) u103 103),Z7714,Z920⟩,⟨(R u93 Z1533 93),(R Z5372 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z5803,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R (R Z6821 u88 88) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3722,(R (R Z7110 u88 88) u104 104),Z139⟩,⟨Z1146,Z5081,Z1146,Z1146⟩,⟨Z1948,(R Z5521 u96 96),Z1948,Z1948⟩,⟨Z2774,Z6090,Z2774,Z2774⟩⟩,⟨⟨Z406,Z4163,Z7323,Z406⟩,⟨Z1335,Z5173,Z1335,Z1335⟩,⟨(R u98 Z2182 98),(R Z5628 u103 103),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2991,(R Z6450 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4366,(R Z7574 u88 88),(R (R u12 Z590 12) u16 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5278,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2312 45),(R (R Z5728 u96 96) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3267 64),Z6696,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z962,Z4563,Z7792,Z962⟩,⟨(R u93 Z1590 93),Z5413,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),(R Z5828 u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,Z6854,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,Z6925,(R u65 Z25 65)⟩,⟨Z1000,(R Z4631 u103 103),Z1000,Z1000⟩,⟨Z1765,Z5448,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z5862,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,Z3813,(R Z7180 u104 104),Z244⟩,⟨(R Z1196 u88 88),Z5110,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2031,Z5549,Z2031,Z2031⟩,⟨Z2818,Z6191,Z2818,Z2818⟩⟩,⟨⟨Z503,(R Z4211 u96 96),(R Z7372 u104 104),Z503⟩,⟨Z1370,Z5208,Z1370,Z1370⟩,⟨Z2232,(R Z5659 u96 96),Z2232,Z2232⟩,⟨(R Z3046 u124 124),(R Z6503 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4439 u103 103),(R Z7636 u88 88),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),Z5306,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z5760,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3327,Z6759,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3645,Z7002,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1076 93),Z4686,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5469,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R u116 (R Z2676 u114 114) 116) u124 124),Z5986,(R (R u116 (R Z2676 u114 114) 116) u124 124),(R (R u116 (R Z2676 u114 114) 116) u124 124)⟩⟩,⟨⟨(R u72 Z287 72),Z3875,(R Z7235 u88 88),(R u72 Z287 72)⟩,⟨(R Z1224 u8 8),Z5134,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u45 Z2084 45),Z5577,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2850,Z6286,Z2850,Z2850⟩⟩,⟨⟨Z528,Z4251,(R Z7503 u88 88),Z528⟩,⟨Z1396,Z5231,Z1396,Z1396⟩,⟨(R u60 Z2250 60),Z5688,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6584,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4491,(R Z7680 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),(R Z5341 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z5784,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3384,Z6801,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,Z7086,(R u1 Z103 1)⟩,⟨Z1119,Z5060,Z1119,Z1119⟩,⟨(R u116 Z1864 116),Z5493,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2748,Z6046,Z2748,Z2748⟩⟩,⟨⟨(R u72 Z329 72),Z4134,Z7275,(R u72 Z329 72)⟩,⟨Z1309,Z5156,Z1309,Z1309⟩,⟨(R Z2160 u34 34),(R Z5606 u96 96),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2946,Z6414,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z568 12),(R Z4327 u96 96),Z7537,(R u12 Z568 12)⟩,⟨(R u60 Z1417 60),(R Z5259 u96 96),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5715 u96 96),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3209,(R Z6624 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z930,(R Z4531 u96 96),Z7727,Z930⟩,⟨(R Z1552 u96 96),Z5380,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2421 109),Z5809,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,(R Z6826 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3737,(R Z7120 u104 104),(R u12 Z161 12)⟩,⟨Z1151,Z5088,Z1151,Z1151⟩,⟨(R u98 Z1957 98),Z5527,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2781 u114 114),Z6118,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R u65 Z446 65),Z4171,(R (R Z7335 u88 88) u104 104),(R u65 Z446 65)⟩,⟨Z1344,Z5178,Z1344,Z1344⟩,⟨Z2198,Z5633,Z2198,Z2198⟩,⟨(R (R Z2998 u114 114) u124 124),(R Z6460 u88 88),(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4382,(R Z7580 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5284,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2316 109),(R Z5733 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z6720,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z970,Z4583,(R Z7800 u104 104),Z970⟩,⟨(R u93 Z1594 93),Z5422,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),(R Z5834 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3533,Z6864,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,Z6950,(R u65 Z31 65)⟩,⟨(R Z1013 u52 52),Z4651,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1783,(R Z5455 u96 96),Z1783,Z1783⟩,⟨(R u116 (R u113 Z2605 113) 116),Z5871,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z264,Z3829,Z7204,Z264⟩,⟨Z1200,(R Z5116 u96 96),Z1200,Z1200⟩,⟨Z2036,Z5558,Z2036,Z2036⟩,⟨Z2831,Z6207,Z2831,Z2831⟩⟩,⟨⟨(R Z507 u76 76),(R Z4223 u103 103),Z7380,(R Z507 u76 76)⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨Z2237,Z5667,Z2237,Z2237⟩,⟨(R Z3050 u124 124),Z6518,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z750,Z4450,(R Z7641 u88 88),Z750⟩,⟨(R u93 Z1488 93),Z5313,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R Z5766 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3339,(R Z6767 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R Z7009 u104 104),(R u65 Z69 65)⟩,⟨Z1091,Z4693,Z1091,Z1091⟩,⟨Z1827,Z5475,Z1827,Z1827⟩,⟨Z2681,(R Z5998 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z291,Z3880,Z7243,Z291⟩,⟨(R u29 Z1255 29),(R (R Z5140 u96 96) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5586,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2860 64),Z6366,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z554,(R Z4271 u96 96),(R Z7509 u88 88),Z554⟩,⟨Z1405,Z5240,Z1405,Z1405⟩,⟨(R u12 Z2255 12),Z5696,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6592,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4507,Z7701,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5352 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R Z5794 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3433,Z6809,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,Z7091,(R u65 Z117 65)⟩,⟨Z1128,(R Z5065 u103 103),Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z5498,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,(R Z6056 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z340,Z4142,Z7307,Z340⟩,⟨Z1321,Z5163,Z1321,Z1321⟩,⟨(R u98 Z2171 98),Z5613,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u60 Z2958 60),Z6424,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z575 12),Z4342,(R Z7543 u104 104),(R u12 Z575 12)⟩,⟨(R u12 Z1421 12),(R Z5263 u96 96),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2297 45),(R Z5719 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3255,Z6645,Z3255,Z3255⟩⟩,⟨⟨(R Z934 u114 114),(R Z4538 u96 96),(R Z7773 u104 104),(R Z934 u114 114)⟩,⟨(R u29 Z1556 29),(R Z5395 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),Z5816,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3488,Z6834,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3756,(R Z7137 u104 104),(R u72 Z179 72)⟩,⟨Z1160,Z5092,Z1160,Z1160⟩,⟨(R u98 Z1969 98),(R Z5533 u96 96),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2786 u114 114),Z6142,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u12 Z460 12),Z4183,(R Z7341 u88 88),(R u12 Z460 12)⟩,⟨Z1348,Z5183,Z1348,Z1348⟩,⟨Z2211,Z5641,Z2211,Z2211⟩,⟨(R u60 Z3006 60),(R Z6468 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4395,(R Z7597 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R Z5290 u103 103),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2320 109),(R Z5738 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6735,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z981,Z4595,Z7825,Z981⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5432 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z5842,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3542,Z6874,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37344 ok37344)
