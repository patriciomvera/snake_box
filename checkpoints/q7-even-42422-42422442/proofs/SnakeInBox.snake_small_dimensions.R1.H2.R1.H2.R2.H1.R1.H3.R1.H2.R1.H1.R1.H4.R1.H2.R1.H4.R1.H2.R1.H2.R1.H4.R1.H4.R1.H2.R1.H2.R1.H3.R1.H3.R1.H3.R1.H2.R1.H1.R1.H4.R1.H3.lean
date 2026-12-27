import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s34988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 8707754993589701623822) (lf 57349)) (node (lf 15436464262) (lf 1135024762163740739) (lf 15436464262) (lf 15436464262)) (node (lf 118210990497927) (lf 954849988058923038) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693605) (lf 9298113886230101524552) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205138888510980100) (lf 3359067) (lf 1098975077108449316) (lf 9740205138888510980100)) (node (lf 106114751783085) (lf 963869282075574288) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510062301381) (lf 9297942734051098345516) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 1107970729880502284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898505) (lf 123151745310736) (lf 9002902921859335503928) (lf 44531361898505)) (node (lf 12819292311) (lf 1008892084880736284) (lf 12819292311) (lf 12819292311)) (node (lf 134704470319301) (lf 9297978763947629002798) (lf 134704470319301) (lf 134704470319301)) (node (lf 65427854778423) (lf 1062957274601717828) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 101165137297544) (lf 1135014320561684532) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685058205) (lf 9150548916650155622428) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 864791189248278582) (lf 1810525) (lf 1810525)) (node (lf 1024065) (lf 6789140486433576091660) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1597579) (lf 3473719) (lf 9076536755975767752724) (lf 1597579)) (node (lf 11745452171) (lf 1008892084880637968) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 918828887084204072) (lf 5436416069) (lf 5436416069)) (node (lf 7449944167) (lf 9298122895628379537484) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3375473) (lf 8707755005684329529380) (lf 13624270987)) (node (lf 31339638579237) (lf 954868679756480528) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535523106831) (lf 9150404810258172526636) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407344877742) (lf 738675560972320788) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004465171) (lf 954870333855924252) (lf 8560226106682844512324) (lf 29139004465171)) (node (lf 11511308769138242404392) (lf 8264925057125391384604) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7986667591) (lf 963865983540903982) (lf 7986667591) (lf 7986667591)) (node (lf 16577650871) (lf 6051171642093026263048) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 963875879145463872) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292335) (lf 7084324430306089467934) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 1008906378532208694) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 9002839847275296391180) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 8781388851895389683734) (lf 11074084997)) (node (lf 130304007577765) (lf 105557411561488) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 1116992771199516712) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892551) (lf 9298167936022699835476) (lf 1892551) (lf 1892551))) (node (node (lf 95118293049477) (lf 3219847) (lf 1044936280431722552) (lf 95118293049477)) (node (lf 134702322573461) (lf 1135019264605519888) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465169) (lf 9298059827641410191404) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 828752501791981604) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 954849988058832926) (lf 9076861061328427384936) (lf 99516339626117)) (node (lf 516147) (lf 8264961085922410414108) (lf 516147) (lf 516147)) (node (lf 6510272597) (lf 9297978767246163886132) (lf 6510272597) (lf 6510272597)) (node (lf 8121032761) (lf 1062946278210371592) (lf 8121032761) (lf 8121032761))) (node (node (lf 15100797085) (lf 1117002671837872200) (lf 15100797085) (lf 15100797085)) (node (lf 614467) (lf 7379508364282998194206) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 918839882334961728) (lf 1826975) (lf 1826975)) (node (lf 3375377) (lf 6789077437138304417806) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 7305793441184017317910) (lf 9597689991)) (node (lf 1360147563759878158) (lf 1008900880973791248) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1679437) (lf 1117004865827602472) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 1044920334828765192) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750411) (lf 107213926793232) (lf 1107994371796418630) (lf 25840603750411)) (node (lf 34638441930775) (lf 711654505716105244) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 9150548925446248644652) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028069) (lf 114361021718608) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429708439) (lf 1008900880973791267) (lf 14429708439) (lf 14429708439)) (node (lf 855787295240175770) (lf 9150485866255372320796) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761931) (lf 9150503893848021368884) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 7674737322161552801800) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274378863047984037892) (lf 117653516173379) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 7896071241543333707806) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 9150548936441364922432) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 9076536752677232869390) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3408175) (lf 8707800029585975410702) (lf 155655)) (node (lf 57728185999397) (lf 1135043453861691459) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 1134993975838097438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 9298167929425630068808) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740205152083120300036) (lf 3539291) (lf 7674674287159932289060) (lf 9740205152083120300036)) (node (lf 12886352046) (lf 864791188308672528) (lf 12886352046) (lf 12886352046)) (node (lf 121510062301325) (lf 7527082324569524437036) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930598604) (lf 738675560569667598) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1225023080250851340) (lf 138546787147792) (lf 8781695115361749106744) (lf 1225023080250851340)) (node (lf 1515577) (lf 6641602571436743295004) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 7822284274044454305838) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798705064517816729654) (lf 1071965573368102982) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 1286299) (lf 963877534855512118) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 9298275991627431346204) (lf 16980091037) (lf 16980091037)) (node (lf 6510321693) (lf 9298023804341949300790) (lf 6510321693) (lf 6510321693)) (node (lf 794689) (lf 8781388846397831544844) (lf 794689) (lf 794689)))) (node (node (node (lf 872488965) (lf 3309881) (lf 936845489449074708) (lf 872488965)) (node (lf 24741897609229) (lf 864777994168942608) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 1135001672419213352) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 963886874261880910) (lf 7449927751) (lf 7449927751))) (node (node (lf 42334217674763) (lf 3391859) (lf 8560226089090658467876) (lf 42334217674763)) (node (lf 64325255864357) (lf 1135012667535654928) (lf 64325255864357) (lf 64325255864357)) (node (lf 100948774286038799349235726) (lf 864785691690139692) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 891797948303196180) (lf 7449944145) (lf 7449944145))) (node (node (lf 10182981046450943836164) (lf 1116999920441557020) (lf 9076861041537218084932) (lf 10182981046450943836164)) (node (lf 136901614297269) (lf 7084360458003596869660) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038389123694614) (lf 8265096203806836424750) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147497) (lf 792714907404632072) (lf 8121147497) (lf 8121147497))) (node (node (lf 52228882882575) (lf 1116999922857476160) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564847) (lf 7895981169550786134046) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 9150548930943806783542) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 8560226075896518934540) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 882802294054748182) (lf 13221601413)) (node (lf 103915460010125) (lf 117653515862032) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 963875879145439272) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7047028777) (lf 9298276023513268551766) (lf 7047028777) (lf 7047028777))) (node (node (lf 774704907278172292) (lf 3441021) (lf 1107986675215024184) (lf 774704907278172292)) (node (lf 134702591025317) (lf 136347495546896) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 8265060173910305767468) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 891802894427799588) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 7527136358968959959068) (lf 417835) (lf 417835)) (node (lf 8120967255) (lf 7822284277342989189172) (lf 8120967255) (lf 8120967255)) (node (lf 136905641238713) (lf 7305739390291907379208) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1581213) (lf 112155421147203) (lf 1581213) (lf 1581213)) (node (lf 1663171) (lf 9150395795362336374814) (lf 1663171) (lf 1663171)) (node (lf 6510321745) (lf 9150503900445091135552) (lf 6510321745) (lf 6510321745)) (node (lf 3490065) (lf 8559964868217642598414) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134610055) (lf 3539279) (lf 8707754997987748134934) (lf 10134610055)) (node (lf 97318524510351) (lf 864786790262095888) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 136347495546920) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 698136016963354636) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 81605370723237347941498886) (lf 107215269134352) (lf 1098992670099800144) (lf 81605370723237347941498886)) (node (lf 11437512784544570728498) (lf 7526983236581629083676) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16309215443) (lf 9298276000423524368428) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 130853696135278) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118209782210711) (lf 1116999921515298860) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 7896125283639350624284) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608356753915930) (lf 1008905279020580916) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104060407996) (lf 9002902895471056437256) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 125906229502117) (lf 136352529055822) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 7527172388865490616350) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 9298276011418640646208) (lf 1990887) (lf 1990887)) (node (lf 3440927) (lf 936845489046421518) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 792723704303091732) (lf 1106053)) (node (lf 1333122667058069512) (lf 783712100156669968) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 4899528773) (lf 9298113863140357341214) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 1117004865827618892) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 3424615) (lf 9002839860469435924516) (lf 1138699)) (node (lf 3557187603) (lf 954863182198259728) (lf 3557187603) (lf 3557187603)) (node (lf 130305886822541) (lf 9150395803058917769260) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 882790748645785614) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 878301993364799516) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 35737953558569) (lf 7822194192156302082076) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098995421161226388) (lf 9298023799943902789678) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 1071984265065775208) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 900825483422728227) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 900806791724859422) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 8265042165009354391606) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 936845488912203788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 8560172037099036901396) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 954849988058529808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7047028745) (lf 864790088797028392) (lf 7047028745) (lf 7047028745)) (node (lf 16577798375) (lf 1008923970718318670) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3162487) (lf 9076734923155465437220) (lf 42334217707533)) (node (lf 93091568025198314593337380) (lf 963880277192015888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 9150449846254446313516) (lf 1712209) (lf 1712209)) (node (lf 893009) (lf 738675561106538518) (lf 893009) (lf 893009))) (node (node (lf 14295408787) (lf 783713201077731358) (lf 8707908146763358076998) (lf 14295408787)) (node (lf 12953526453) (lf 7822230220953321111580) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068487) (lf 9150548926545760272430) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147449) (lf 7305649318299359805448) (lf 8121147449) (lf 8121147449))) (node (node (lf 10551960982613777399822) (lf 918844288233209928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 7084333437505344225310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 9298276005921082507318) (lf 6510338079) (lf 6510338079)) (node (lf 3260681) (lf 9076861010750892507148) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 1062946279149895702) (lf 7231862348606289805445)) (node (lf 8707709976289488486564) (lf 810742494416699408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 109956397858856) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 698136016694919176) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 1062957276011003972) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 1117009263874179088) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223377) (lf 1008900880974069804) (lf 6510223377) (lf 6510223377)) (node (lf 112434676557187077582258228) (lf 1071946881670430756) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10256777044238822162438) (lf 1135014319085289502) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 8265006121918684200988) (lf 1548459) (lf 1548459)) (node (lf 8120868937) (lf 9298023803242437673012) (lf 8120868937) (lf 8120868937)) (node (lf 1121531563521933496) (lf 8781478916191355863048) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 123158188507292) (lf 1008918479804039244) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926090784102505085681668) (lf 7822239229252087496734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101305041) (lf 1008911876090347584) (lf 15101305041) (lf 15101305041)) (node (lf 3293461) (lf 792723703900438542) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 9076861016248450646038) (lf 13355901063)) (node (lf 16040468655) (lf 1116988373152940048) (lf 16040468655) (lf 16040468655)) (node (lf 100344827885064449117683724) (lf 1008923970718318632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 96767426265100) (lf 8389501005) (lf 8389501005))) (node (node (lf 783713206178758790) (lf 112155286855696) (lf 1108015262517346412) (lf 783713206178758790)) (node (lf 12416639155) (lf 9150296715071022415900) (lf 12416639155) (lf 12416639155)) (node (lf 5704933445) (lf 7896017207143898185774) (lf 5704933445) (lf 5704933445)) (node (lf 139104664330421) (lf 891813891691561016) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416376981) (lf 954870335063883822) (lf 12416376981) (lf 12416376981)) (node (lf 8389107765) (lf 963856087936253980) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 9298113875234985246772) (lf 1810587) (lf 1810587)) (node (lf 16510730462) (lf 9003074032256896827400) (lf 16510730462) (lf 16510730462))) (node (node (lf 125355869642884) (lf 963886874261880899) (lf 125355869642884) (lf 125355869642884)) (node (lf 47834058006599) (lf 9150485867354883948574) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 9150503904843137646664) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 7674674275065304383502) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 7674584206371291693076) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 900805692213133328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 9150593953745941037086) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 9150539935839179931724) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3342697) (lf 8707745998485074772004) (lf 9597722763)) (node (lf 12282388627) (lf 1135007169977434128) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 819749695416352812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 1062934733740933134) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 918820090991370268) (lf 8707755023276515573828) (lf 14161207443)) (node (lf 66524816023605) (lf 9297933718055750565916) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986667603) (lf 8265060175009817395246) (lf 7986667603) (lf 7986667603)) (node (lf 16577880279) (lf 1108015261108060268) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663780156267462668) (lf 918841539252813888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 963857187447570462) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 8265060179407863906358) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 1098975075497836556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 7231862349700968775702) (lf 4630683653)) (node (lf 97318390292621) (lf 1134993975837704208) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 1116991671687872552) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1135030259721961550) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136196747268) (lf 3309943) (lf 9076861023945032040484) (lf 81000834017453136196747268)) (node (lf 101716973740181) (lf 112155421147152) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465225) (lf 7822320301741961707564) (lf 5436465225) (lf 5436465225)) (node (lf 111830139851395719213236274) (lf 936831194120192022) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14295474325) (lf 900827138461597726) (lf 9003083073541012045894) (lf 14295474325)) (node (lf 1116998273120780468) (lf 9297969746852769595420) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108007568553951382) (lf 9298276001523035996206) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131065) (lf 882802293115224072) (lf 8121131065) (lf 8121131065))) (node (node (lf 14966579343) (lf 954873085252239432) (lf 14966579343) (lf 14966579343)) (node (lf 12953526449) (lf 8264925058224903012382) (lf 12953526449) (lf 12953526449)) (node (lf 15101321431) (lf 7896107289032050409536) (lf 15101321431) (lf 15101321431)) (node (lf 3244301) (lf 7305577264003856629774) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 7231952421693516349462) (lf 4764803079)) (node (lf 8707709976289488437388) (lf 918828887084204048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772262603) (lf 1117002666804314152) (lf 15772262603) (lf 15772262603)) (node (lf 136355080093896) (lf 96767426232328) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 17043571204103) (lf 107212852920336) (lf 1044943977013116998) (lf 17043571204103)) (node (lf 9002839869819446395028) (lf 1135024762163740688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027423944) (lf 8265096202707324796972) (lf 14027423944) (lf 14027423944)) (node (lf 136905641320661) (lf 101166882185272) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 123158389325864) (lf 12282159251) (lf 12282159251)) (node (lf 1564827) (lf 900805692616146972) (lf 1564827) (lf 1564827)) (node (lf 1549304248285167688) (lf 9298059832039456702516) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2072701) (lf 8560172030501967134728) (lf 2072701) (lf 2072701))) (node (node (lf 29140078370853) (lf 1135019269370642508) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747322053) (lf 7379562407478526738462) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 8265096213702441074752) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 7674584203072756809742) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133315338247) (lf 3227993) (lf 936845490522816548) (lf 40133315338247)) (node (lf 131403384971407) (lf 900818886352863248) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 1135030259721961512) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824868412175078228012) (lf 936825696562053132) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 95668115988614) (lf 116553870237712) (lf 8707746009480191049784) (lf 95668115988614)) (node (lf 135802102669463) (lf 900805692213231644) (lf 135802102669463) (lf 135802102669463)) (node (lf 5704818709) (lf 7379517380278345973806) (lf 5704818709) (lf 5704818709)) (node (lf 9298262528114529304756) (lf 1071957876786708536) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220745) (lf 954870335466537012) (lf 1220745) (lf 1220745)) (node (lf 12953559221) (lf 8265096193911231774748) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 9298167918430513791028) (lf 1728715) (lf 1728715)) (node (lf 135255903944894) (lf 7674512144379207122956) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 15503646895) (lf 1135023662652096579) (lf 15503646895) (lf 15503646895)) (node (lf 98530627489893313900199942) (lf 7896125284738862252062) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852597349) (lf 1117002666804363336) (lf 7852597349) (lf 7852597349)) (node (lf 3375401) (lf 7305793436785970806798) (lf 3375401) (lf 3375401)))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 8781541969884674048014) (lf 90117)) (node (lf 15436529798) (lf 1135024766928781398) (lf 15436529798) (lf 15436529798)) (node (lf 1035945575462789314) (lf 963857187447881758) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564549) (lf 9150548940839411433544) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 1107982276363206692) (lf 79791760605864921497911300)) (node (lf 105564995961004) (lf 1008905279020367888) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323589) (lf 6715425585324827770924) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 698139315632504846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361882121) (lf 123158389325840) (lf 9076689898154307928120) (lf 44531361882121)) (node (lf 16577454263) (lf 1116978477548240924) (lf 16577454263) (lf 16577454263)) (node (lf 117112149942421) (lf 7379562416274619760686) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798705064518622167126) (lf 1071964473856475204) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 1269787) (lf 864791188510081078) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 9298122869240100470812) (lf 16980091061) (lf 16980091061)) (node (lf 6510321749) (lf 7896071254737473241142) (lf 6510321749) (lf 6510321749)) (node (lf 991329) (lf 7305649320498383061004) (lf 991329) (lf 991329)))) (node (node (node (lf 1597587) (lf 3506487) (lf 828759098391986196) (lf 1597587)) (node (lf 15772016811) (lf 1116978477548142608) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 94563234840616) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 9150593979034708475980) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 8781541981979301953572) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 963875879145439248) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028331806735) (lf 9297978762848117375020) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976937) (lf 96767426330644) (lf 7449976937) (lf 7449976937))) (node (node (lf 46731190509587) (lf 963877533110681628) (lf 8707800059272789360708) (lf 46731190509587)) (node (lf 11511308769138242388008) (lf 9150368772665060474908) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 5839052823) (lf 1008901980485697582) (lf 5839052823) (lf 5839052823)) (node (lf 9150697582724241866934) (lf 792711608869699592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117414155484147122316) (lf 963877535526600768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292319) (lf 7379472335485979164702) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 1116992771199713334) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 7674728317161321299980) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 9002749780780306956310) (lf 13221568645)) (node (lf 103915728511117) (lf 109955994943504) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 900825483422728232) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 9298276022413756923988) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 3375485) (lf 1062950678941237304) (lf 112710479093893)) (node (lf 103916265447589) (lf 116553870327824) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 918828887218683948) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 882795697320525860) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136348821) (lf 954870333990141982) (lf 9076897090125446414440) (lf 117110136348821)) (node (lf 516139) (lf 9150404801462079504412) (lf 516139) (lf 516139)) (node (lf 5839167561) (lf 7379562419573154644020) (lf 5839167561) (lf 5839167561)) (node (lf 136905775554793) (lf 1098975075229401096) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1581215) (lf 1135017065582231619) (lf 1581215) (lf 1581215)) (node (lf 680003) (lf 7822230222052832739358) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 7822338327135587500096) (lf 1843297) (lf 1843297)) (node (lf 3408145) (lf 7231799294908138962958) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 8560172038198548529174) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 1116987273641295888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388921925) (lf 116553870327848) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 1062934733338279944) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789794827) (lf 95662008287248) (lf 1044949474571255888) (lf 43432789794827)) (node (lf 65425170178103) (lf 6346391615862070296604) (lf 65425170178103) (lf 65425170178103)) (node (lf 14430150867) (lf 9298122878036193493036) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028053) (lf 114361021456464) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 1008900880973979692) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 9298059818845317169180) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 9298077846437966217268) (lf 1007709) (lf 1007709)) (node (lf 139104597410012) (lf 8560181037701221892104) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 88255274414891845003001860) (lf 117660831105102) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 8265006123018195828766) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 9298122889031309770816) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 828759097989333006) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 286727) (lf 3457327) (lf 9076861011850404134926) (lf 286727)) (node (lf 57727112224777) (lf 1135043458626453624) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 7896161313535881281566) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 9298276015816687157320) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3318163) (lf 8560118002699601379364) (lf 13490004103)) (node (lf 12886352044) (lf 900819985864507408) (lf 12886352044) (lf 12886352044)) (node (lf 130306155323533) (lf 810742496161595436) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598572) (lf 738668412469018638) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1225023080250851336) (lf 138551552344080) (lf 9003056044246666379320) (lf 1225023080250851336)) (node (lf 35737953558581) (lf 6715389547731715719196) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653364932) (lf 7896071250339426730030) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130803) (lf 1044949473161969744) (lf 16712130803) (lf 16712130803))) (node (node (lf 1302683) (lf 1008913531129298998) (lf 1302683) (lf 1302683)) (node (lf 9298023808193998979228) (lf 774706000279437342) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241820749) (lf 7527172402059630149686) (lf 6241820749) (lf 6241820749)) (node (lf 1729450434685042752) (lf 828759097855115276) (lf 1729450434685042752) (lf 1729450434685042752)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1044931880506163220) (lf 1409359877)) (node (lf 59926403915789) (lf 900806791724777488) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 95662746484776) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 1008922871206674510) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944059559941) (lf 3195253) (lf 8707800041680603316260) (lf 15944059559941)) (node (lf 64325255864341) (lf 918844280247222288) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364581849158054887438) (lf 7822284272944942678060) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 909393) (lf 1044920335634071572) (lf 909393) (lf 909393))) (node (node (lf 10182981059645083369476) (lf 1134992876326379548) (lf 9003083072441500418116) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 7379508363183486566428) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 9150539919346505515054) (lf 135804116164807) (lf 135804116164807)) (node (lf 991351) (lf 792716006916276232) (lf 991351) (lf 991351))) (node (node (lf 10551816850382935736334) (lf 1135012667535679552) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564831) (lf 8264916051025648255006) (lf 1564831) (lf 1564831)) (node (lf 1826911) (lf 9298122883533751631926) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 8707800028486463782924) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 891809493309505558) (lf 11074183301)) (node (lf 130303739076749) (lf 123151745089552) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 1008911876090232872) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751456828358694338600) (lf 9298276029010826690656) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918820095354028164) (lf 3473789) (lf 891820490170613828) (lf 918820095354028164)) (node (lf 134702591025301) (lf 138546787237904) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 9150503889449974857772) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 936838892849070116) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836371475) (lf 1116979577060089886) (lf 47830836371475) (lf 47830836371475)) (node (lf 94905178124558540946620442) (lf 864776895597117468) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8120885321) (lf 7896071253637961613364) (lf 8120885321) (lf 8120885321)) (node (lf 136905708437736) (lf 7674674271766769500168) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1843357) (lf 112163272900684) (lf 1843357) (lf 1843357)) (node (lf 1728707) (lf 9297969747952281223198) (lf 1728707) (lf 1728707)) (node (lf 794717) (lf 9298077853035035983936) (lf 794717) (lf 794717)) (node (lf 3522833) (lf 8781325797102559870990) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1171591) (lf 3539285) (lf 8781541974282720559126) (lf 1171591)) (node (lf 131403519221931) (lf 954858784151683088) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 138546787237928) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 698139315498287116) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044522893318) (lf 109955994902544) (lf 1107999869354557520) (lf 81605370723245044522893318)) (node (lf 93696104730989123407855638) (lf 7822131141761518780444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 7084360467899201519662) (lf 14430134419) (lf 14430134419)) (node (lf 136905641074869) (lf 134152231018612) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7896026205551422750854) (lf 1135001672419213347) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 8265060165114212745244) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 1116991671688085556) (lf 1827037) (lf 1827037)) (node (lf 1139544861982818492) (lf 8560226073697495678984) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 125905692565637) (lf 138546787237955) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 900806792127774750) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 918844280381472840) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 1044931880103510030) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 6789140490831622602772) (lf 1138821)) (node (lf 1400875) (lf 810733698323546128) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 8265105202209998159902) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1135019264605536332) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 3178857) (lf 7305793448880598712356) (lf 1006739467)) (node (lf 12282405043) (lf 963870381587218448) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 9297969755648862617644) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 891797947900542990) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10134659219) (lf 864776894858919964) (lf 9076897063737167347768) (lf 10134659219)) (node (lf 66524816023607) (lf 7895981168451274506268) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 7822320302841473335342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 1108013062084804712) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478020865789331144716) (lf 900825483422752832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 918821190502776862) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 9150485880549023481910) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 1044931879969292300) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 8560181044298291658772) (lf 2483134469)) (node (lf 11068532865973856059404) (lf 963857187447488528) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614661) (lf 900818886352863272) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1117010363385823310) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 3211639) (lf 9076843009546522525732) (lf 42334217805837)) (node (lf 93091568025198314593337364) (lf 1008916274136809488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412365) (lf 9298023798844391161900) (lf 53331750412365) (lf 53331750412365)) (node (lf 860241) (lf 96767426347030) (lf 860241) (lf 860241))) (node (node (lf 117110136283283) (lf 810734798842003486) (lf 9076843028238220197958) (lf 117110136283283)) (node (lf 136902151184565) (lf 7896017197248293535772) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116066455) (lf 9298122879135705120814) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 7674584199774221926408) (lf 8121131113) (lf 8121131113))) (node (node (lf 86441664369572064459407374) (lf 109956397858883) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575601) (lf 7379481342685233922078) (lf 12953575601) (lf 12953575601)) (node (lf 6376054863) (lf 7527172407557188288576) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 5534689832924518449166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1071953478404653078) (lf 1105927)) (node (lf 8707655931444491223180) (lf 819749693805658128) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 954873077803057192) (lf 5302231115) (lf 5302231115)) (node (lf 136355080093924) (lf 698139315229851656) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 918828892453707908) (lf 3211649) (lf 1098986073030033476) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 1135023662652096528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 1116987273641574444) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434528969722038816768052) (lf 1098968479434702884) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10256777044239291965446) (lf 107213926793256) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548443) (lf 9150449837458353291292) (lf 1548443) (lf 1548443)) (node (lf 8120967241) (lf 7527172400960118521908) (lf 8120967241) (lf 8120967241)) (node (lf 136905708339384) (lf 9002839845076273135624) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 303139) (lf 1117004865827602499) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 7896026205547059920926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709958095056) (lf 1116998268757852224) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162391) (lf 6789140487533087719438) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1630343) (lf 3490135) (lf 828759099465728036) (lf 1630343)) (node (lf 131403519221903) (lf 1135002771930857488) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 1117010363385823272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389500973) (lf 828747552983023628) (lf 8389500973) (lf 8389500973))) (node (node (lf 86871016292486) (lf 112163272884240) (lf 7305793459875714990136) (lf 86871016292486)) (node (lf 12819308727) (lf 9297870667660967264284) (lf 12819308727) (lf 12819308727)) (node (lf 5704933397) (lf 8264952088618760306734) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040563618513108) (lf 936849885817864248) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1237129) (lf 963877534318641198) (lf 1237129) (lf 1237129)) (node (lf 4094009373) (lf 1008892084881047580) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 8265105214304626065460) (lf 1827027) (lf 1827027)) (node (lf 16510730430) (lf 9076861008551869251592) (lf 16510730430) (lf 16510730430))) (node (node (lf 125356406513796) (lf 963886881576763476) (lf 125356406513796) (lf 125356406513796)) (node (lf 56630687948871) (lf 9298059819944828796958) (lf 56630687948871) (lf 56630687948871)) (node (lf 1089999768121016514) (lf 9298077857433082495048) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3260709) (lf 8560117990604973473806) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 8560027921910960783380) (lf 1204359)) (node (lf 11745468587) (lf 85767141687312) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 9298167906335885885470) (lf 7047028807) (lf 7047028807)) (node (lf 15369543845) (lf 9298113888429124780108) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3244397) (lf 9002893903664964468772) (lf 11476770955)) (node (lf 16308953267) (lf 900825483422728208) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 7822239236948668891180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503516619794991923246) (lf 1071941932995690510) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161436819) (lf 918841536836894748) (lf 8781541999571487998020) (lf 14161436819)) (node (lf 66524279119913) (lf 7084333436405832597532) (lf 66524279119913) (lf 66524279119913)) (node (lf 5839151127) (lf 9150503890549486485550) (lf 5839151127) (lf 5839151127)) (node (lf 16577880247) (lf 1108016360619688046) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312397) (lf 105558351306816) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 1008893184392364062) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 9150503894947532996662) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 7231952416195958210572) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 7305649325995941199894) (lf 4630814725)) (node (lf 130303739125901) (lf 94560953106448) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 1135006070465789992) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958119) (lf 1135043453861691470) (lf 1958119) (lf 1958119))) (node (node (lf 95118293049483) (lf 3342711) (lf 882806693846089784) (lf 95118293049483)) (node (lf 134702591025331) (lf 963882476215304208) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535523123217) (lf 7896107278036934131756) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896691) (lf 1044920335768289302) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925125) (lf 918821190502998046) (lf 9003056057440805912656) (lf 12147925125)) (node (lf 516157) (lf 7084369465202851627036) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 7379517383576880857140) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 991337) (lf 891809492369981448) (lf 991337) (lf 991337))) (node (node (lf 8191210140077751713934) (lf 963880277192015907) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305118384) (lf 9150368773764572102686) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843423) (lf 8265042170506912530496) (lf 1843423) (lf 1843423)) (node (lf 3162383) (lf 7674512145478718750734) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 7305739397988488773654) (lf 1543626759)) (node (lf 1433647) (lf 94563234840592) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1135017065582231592) (lf 13758980235) (lf 13758980235)) (node (lf 136355080077512) (lf 828747552714588168) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 25840603766799) (lf 86865915133968) (lf 1062958375522631750) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 1117015860944044048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15034097868) (lf 9150539918246993887276) (lf 15034097868) (lf 15034097868)) (node (lf 136905641320629) (lf 101166881923128) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429642899) (lf 864785690951942188) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 7822320292945868685340) (lf 1466539) (lf 1466539)) (node (lf 1549304248956272712) (lf 7822338320538517733428) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8389566573) (lf 8707745983091911983112) (lf 8389566573) (lf 8389566573))) (node (node (lf 24741763391493) (lf 116553870327875) (lf 24741763391493) (lf 24741763391493)) (node (lf 125907840344261) (lf 7527136360068471586846) (lf 125907840344261) (lf 125907840344261)) (node (lf 843811) (lf 9150539929242110165056) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 8560027918612425900046) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293829) (lf 3277145) (lf 1044931881579905060) (lf 22541129293829)) (node (lf 12819226767) (lf 918833285130780688) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082829) (lf 1135043453861691432) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639757) (lf 1044920335097200652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206178758790) (lf 116561319460880) (lf 9002893914660080746552) (lf 783713206178758790)) (node (lf 12282388631) (lf 918820090991149084) (lf 12282388631) (lf 12282388631)) (node (lf 7852433429) (lf 7896026214343152943150) (lf 7852433429) (lf 7852433429)) (node (lf 2023543) (lf 891820488761327684) (lf 2023543) (lf 2023543))) (node (node (lf 1515669) (lf 963877534721294388) (lf 1515669) (lf 1515669)) (node (lf 12953559213) (lf 9150539909450900865052) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 9298276004821570879540) (lf 1728667) (lf 1728667)) (node (lf 1024121) (lf 8707529812508821061644) (lf 1024121) (lf 1024121))) (node (node (lf 15503646855) (lf 1135023667417153620) (lf 15503646855) (lf 15503646855)) (node (lf 98531217785703672605851654) (lf 8265060166213724373022) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 1135017065582280776) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 8560172033800502018062) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 9076689875064563744782) (lf 155653)) (node (lf 126456052433030) (lf 1117015865977405536) (lf 126456052433030) (lf 126456052433030)) (node (lf 963880284776317062) (lf 1008893184392675358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564517) (lf 9298122893429356281928) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 3473755) (lf 7231952429390097743908) (lf 9740205152082650513412)) (node (lf 11879694508) (lf 1116991671687872528) (lf 11879694508) (lf 11879694508)) (node (lf 114912724033677) (lf 7084360466799689891884) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 698140415144149006) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1224988445433233416) (lf 136347495456784) (lf 8560226100085774745656) (lf 1224988445433233416)) (node (lf 16577388695) (lf 1134992876326158364) (lf 16577388695) (lf 16577388695)) (node (lf 134705007206597) (lf 7527136368864564609070) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798705064518622036022) (lf 1044943975603830854) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 237595) (lf 100060793167926) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 9150593952646429409308) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 8265006136212335362102) (lf 6510321741) (lf 6510321741)) (node (lf 991297) (lf 7674584201973245181964) (lf 991297) (lf 991297)))) (node (node (node (lf 873778601320824964) (lf 3211577) (lf 882802293920530452) (lf 873778601320824964)) (node (lf 1053937981860438154) (lf 1134992876326060048) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535120437257) (lf 1008900880973791272) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274567) (lf 9298167931624653324364) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3482023) (lf 9002902910864219226148) (lf 1155085)) (node (lf 29140480991253) (lf 1008911876090232848) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197523471) (lf 7379562415175108132908) (lf 61028197523471) (lf 61028197523471)) (node (lf 909421) (lf 96766956363796) (lf 909421) (lf 909421))) (node (node (lf 29139004465157) (lf 1008913529384468508) (lf 9002947964452679057476) (lf 29139004465157)) (node (lf 106115288719541) (lf 9297942725255005323292) (lf 106115288719541) (lf 106115288719541)) (node (lf 7986667543) (lf 1116988373153202222) (lf 7986667543) (lf 7986667543)) (node (lf 2039929) (lf 6789041405042750504968) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 1008913531800387648) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 7527046288075924013086) (lf 1564855) (lf 1564855)) (node (lf 16980353229) (lf 8265096208204882935862) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 8560172032700990390284) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 9076536757075279380502) (lf 10000375941)) (node (lf 130304812916909) (lf 112155286634512) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035209) (lf 918839882200645672) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032777) (lf 9150593984532266614870) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835717) (lf 3391869) (lf 1071957878195994680) (lf 112711552835717)) (node (lf 103916265447573) (lf 117653516173328) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535388905489) (lf 7822338316140471222316) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 891802890870751259) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 963857187447791646) (lf 9076870070726705397868) (lf 117110136283269)) (node (lf 516123) (lf 9297978754052024352796) (lf 516123) (lf 516123)) (node (lf 8120885333) (lf 7527136372163099492404) (lf 8120885333) (lf 8120885333)) (node (lf 136905775554745) (lf 1107982274484158472) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1843359) (lf 1135017070347386952) (lf 1843359) (lf 1843359)) (node (lf 1614019) (lf 7896017198347805163550) (lf 1614019) (lf 1614019)) (node (lf 6510338129) (lf 7896125303430559924288) (lf 6510338129) (lf 6510338129)) (node (lf 3440913) (lf 7305586271203111387150) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122439) (lf 3440975) (lf 9076680872263355498518) (lf 1122439)) (node (lf 1360147564766552078) (lf 1135001672419213328) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 42336231399437) (lf 117653516173352) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1071941932593037320) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863667727) (lf 100060054863888) (lf 1062963873080770640) (lf 43433863667727)) (node (lf 65424767508503) (lf 7084261378811794538524) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 9150593961442522431532) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028021) (lf 127555161251944) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14429642887) (lf 1008913530458210348) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 918820091125661724) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 954862082686828596) (lf 778315) (lf 778315)) (node (lf 139104597409980) (lf 8707754990291166740488) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 88255274414894044026257412) (lf 123158389325902) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 9150449838557864919070) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 9150593972437638709312) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 882802293517877262) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548871) (lf 3506479) (lf 6051207677487115059220) (lf 548871)) (node (lf 57728185999369) (lf 711654505045000208) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 8265096195010743402526) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 963882476215320652) (lf 15638241477) (lf 15638241477))) (node (node (lf 13490004101) (lf 3514795) (lf 8707691955289546227748) (lf 13490004101)) (node (lf 1466419) (lf 918834384642424848) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 7896017206044386557996) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 96767426281486) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1225023080250834952) (lf 711654507528044572) (lf 9076843020541638803512) (lf 1225023080250834952)) (node (lf 31339772813353) (lf 7084324429206577840156) (lf 31339772813353) (lf 31339772813353)) (node (lf 990909030104334484) (lf 8265006131814288850990) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538391) (lf 1062963871671484496) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269907) (lf 1116992771199623222) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 783713199668396062) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 900819986267308086) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 882802293383659532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 7674674278363839266836) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 918821190502694928) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047094345) (lf 1008901980485435432) (lf 7047094345) (lf 7047094345)) (node (lf 13208400242012188368966) (lf 1117009263874179150) (lf 13208400242012188368966) (lf 13208400242012188368966))) (node (node (lf 24740957921293) (lf 3277173) (lf 8781587017975575740452) (lf 24740957921293)) (node (lf 64324987297813) (lf 109956397858832) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465358) (lf 7896071249239915102252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 893033) (lf 1062934734143586324) (lf 893033) (lf 893033))) (node (node (lf 10537312403) (lf 1135014318951071772) (lf 8560226107782356140102) (lf 10537312403)) (node (lf 136902151184567) (lf 7527082315773431414812) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 9298113871936450363438) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147497) (lf 792723703497785352) (lf 8121147497) (lf 8121147497))) (node (node (lf 10551960965571011592206) (lf 1135014321366990912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 9150359766565317345310) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 9150593966940080570422) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 9002947933666353479692) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 936845489583292438) (lf 13221666949)) (node (lf 130304812884109) (lf 136347495235600) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249747592) (lf 1116998268757737512) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835915977) (lf 129752774959212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891447050372) (lf 3506557) (lf 936856486444400708) (lf 918828891447050372)) (node (lf 134702859460773) (lf 963886874261880848) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223433) (lf 954857684640317484) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 1044925283906158628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 1116999920575774750) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 7822284264148849655836) (lf 1564861) (lf 1564861)) (node (lf 6510256201) (lf 8265006135112823734324) (lf 6510256201) (lf 6510256201)) (node (lf 1121531563521933496) (lf 8560117987306438590472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15101075613) (lf 954875276826345539) (lf 15101075613) (lf 15101075613)) (node (lf 1613893) (lf 7084369466302363254814) (lf 1613893) (lf 1613893)) (node (lf 794705) (lf 954868679756595264) (lf 794705) (lf 794705)) (node (lf 3195157) (lf 9002686725987477143566) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3359063) (lf 8707800033984021921814) (lf 13355835527)) (node (lf 12819243183) (lf 963865983540641808) (lf 12819243183) (lf 12819243183)) (node (lf 100344827939109294114947140) (lf 1008922871206674472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501035) (lf 698140415009931276) (lf 8389501035) (lf 8389501035))) (node (node (lf 96217938911371) (lf 109955995164688) (lf 1071984266475061352) (lf 96217938911371)) (node (lf 11437512781245968695318) (lf 7895918118056491204636) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8929188018558074372242) (lf 7379508373079091216430) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 135251742646390) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237141) (lf 864786790463569966) (lf 1237141) (lf 1237141)) (node (lf 4094074925) (lf 9150503880653881835548) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 1135006070466002996) (lf 1810643) (lf 1810643)) (node (lf 16577847519) (lf 8707800026287440527368) (lf 16577847519) (lf 16577847519))) (node (node (lf 98967590576260) (lf 138551552344142) (lf 98967590576260) (lf 98967590576260)) (node (lf 8412670172895966150788) (lf 7822320294045380313118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 7822338331533634011208) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 1107982274886811662) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 7231862348601457147924) (lf 1204357)) (node (lf 3154485291) (lf 819740897712504848) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 9150548917749667250206) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 7896161338824648720460) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033271307) (lf 3211625) (lf 7674728330355460833316) (lf 5033271307)) (node (lf 12148170899) (lf 1008906378532012048) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 7084369473998944649260) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 936833944174329870) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 878307490923020316) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 66524279136297) (lf 8264916049926136627228) (lf 66524279136297) (lf 66524279136297)) (node (lf 1098999269653250196) (lf 7896107279136445759534) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130743) (lf 1071986464089030764) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020038606868) (lf 900827140743299136) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 86866653413406) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 9298059833138968330294) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 1062946278478807052) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 9076861015148939018260) (lf 4630618117)) (node (lf 11068532865973856010252) (lf 1008893184392282128) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147973) (lf 963869282075574312) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908967) (lf 1135024762163740750) (lf 1908967) (lf 1908967))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 8781713118765142343716) (lf 81000833945388945089052676)) (node (lf 93091568025196665124454420) (lf 1117002666804314128) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436465229) (lf 7527172396562072010796) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479568) (lf 828747553654112278) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 10537312389) (lf 819741998096760862) (lf 9003074066341757288518) (lf 10537312389)) (node (lf 16711622837) (lf 8264952078723155656732) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 9150593962542034059310) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991349) (lf 8707601867903835865096) (lf 991349) (lf 991349))) (node (node (lf 10671546511) (lf 109964249645128) (lf 10671546511) (lf 10671546511)) (node (lf 106115557171377) (lf 7822203200455068467230) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376054815) (lf 900825483825446976) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 6051198666989325418510) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1098975076168925206) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 864785690750451728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7181295691) (lf 963880277192015912) (lf 7181295691) (lf 7181295691)) (node (lf 128108541542600) (lf 698140414741495816) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 3244417) (lf 1107993272284790852) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1008923970718318608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 1135001672419491884) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676557187076642734132) (lf 1107975678689460260) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 84023517546408279781031942) (lf 13086867496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564851) (lf 9298023790048298139676) (lf 1564851) (lf 1564851)) (node (lf 12691900407449786155080) (lf 900818886755680308) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905574121656) (lf 7305793433487435923464) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 352291) (lf 1135019264605519907) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 8264961087021922041886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1135012667535769664) (lf 843877) (lf 843877)) (node (lf 3277079) (lf 7231862345302922264590) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3178841) (lf 882802294994272292) (lf 1122313)) (node (lf 11745452175) (lf 819754091852234768) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114897932) (lf 1135024762163740712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 882790748511567884) (lf 7315497005) (lf 7315497005))) (node (node (lf 95667109314694) (lf 5235040272) (lf 7674728341350577111096) (lf 95667109314694)) (node (lf 12416639127) (lf 774704900767809564) (lf 12416639127) (lf 12416639127)) (node (lf 46734814781461) (lf 9150395804158429397038) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 1044936279022436408) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1515671) (lf 1116988373153112110) (lf 1515671) (lf 1515671)) (node (lf 8389107757) (lf 1116978477548552220) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 9298122882434240004148) (lf 1827019) (lf 1827019)) (node (lf 16510599358) (lf 9003083039456151584776) (lf 16510599358) (lf 16510599358))) (node (node (lf 1026919682631049348) (lf 1008922877850550356) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 47834057990151) (lf 918821190637289502) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876069) (lf 963880277192065096) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 9002839848374808018958) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 8707601874500905631764) (lf 1597575)) (node (lf 11611234443) (lf 954848888546885648) (lf 11611234443) (lf 11611234443)) (node (lf 4899528713) (lf 9298275992726942973982) (lf 4899528713) (lf 4899528713)) (node (lf 9003074085041038983332) (lf 8265105227498765598796) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3260783) (lf 7674737337554715590692) (lf 13624254603)) (node (lf 1089971177462849682) (lf 918839882200645648) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8707854109071898083468) (lf 7896026213243641315372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 1107970730014720014) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 85767142006812) (lf 9002902928456405270596) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 7379481341585722294300) (lf 66524816023593) (lf 66524816023593)) (node (lf 6376054855) (lf 9298077843139431333934) (lf 6376054855) (lf 6376054855)) (node (lf 16577781975) (lf 792710509358055432) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684861581) (lf 954868679756505152) (lf 12684861581) (lf 12684861581)) (node (lf 12953575599) (lf 1116979577059868702) (lf 12953575599) (lf 12953575599)) (node (lf 15101304989) (lf 9298077847537477845046) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 7674674273965792755724) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 7674584207470803320854) (lf 9463472261)) (node (lf 103915728511141) (lf 98959536488464) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595147913) (lf 900819985864507432) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 9298122900026426048596) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 3449251) (lf 891813893100847160) (lf 112710479093899)) (node (lf 99517816152213) (lf 1008918473160097808) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223439) (lf 8265042159511796252716) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 1062934734277804054) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408773) (lf 918841536971112478) (lf 9003074071839315427408) (lf 14295408773)) (node (lf 499763) (lf 7379517370382741323804) (lf 499763) (lf 499763)) (node (lf 1108007568553853078) (lf 7896026217641687826484) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 936845488643768328) (lf 8121032761) (lf 8121032761))) (node (node (lf 1302685) (lf 963880284506996808) (lf 1302685) (lf 1302685)) (node (lf 565315) (lf 9297942726354516951070) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 9150485886046581620800) (lf 1827031) (lf 1827031)) (node (lf 3211535) (lf 6051207674188580175886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 9002839852772854530070) (lf 4764852231)) (node (lf 1360121175480811534) (lf 954857684640038928) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 15772246155) (lf 112155421147176) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 882790748243132424) (lf 1925227) (lf 1925227))) (node (node (lf 43432789811215) (lf 13086556176) (lf 1071965574777389126) (lf 43432789811215)) (node (lf 1499191) (lf 1135030259721961488) (lf 1499191) (lf 1499191)) (node (lf 15034097864) (lf 9298113870836938735660) (lf 15034097864) (lf 15034097864)) (node (lf 139104664576213) (lf 107763951951940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546503) (lf 918841537910636588) (lf 10671546503) (lf 10671546503)) (node (lf 1466523) (lf 7896107269240841109532) (lf 1466523) (lf 1466523)) (node (lf 1549304248956256328) (lf 7896125296833490157620) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 114852565098911132447113276) (lf 8781532959386884407304) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528894341157) (lf 116561319460942) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 864777995108745246) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 9298113881832055013440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 8781388847497343172622) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3293529) (lf 1062946280089419812) (lf 40134926016521)) (node (lf 16040452239) (lf 98961281417232) (lf 16040452239) (lf 16040452239)) (node (lf 112713566560397) (lf 8264925065921484406828) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 1062934733606715404) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 117653516083216) (lf 8560181064089500958776) (lf 9346855575561)) (node (lf 16577388723) (lf 85767141785628) (lf 16577388723) (lf 16577388723)) (node (lf 64327135043605) (lf 8264961095818015064110) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 891820486613844036) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416360585) (lf 1008913530995081268) (lf 12416360585) (lf 12416360585)) (node (lf 16980123837) (lf 9298113862040845713436) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 7379562420672666271798) (lf 1663131) (lf 1663131)) (node (lf 8389599329) (lf 6051207673089068548108) (lf 8389599329) (lf 8389599329))) (node (node (lf 12215238790) (lf 1008923977362178134) (lf 12215238790) (lf 12215238790)) (node (lf 98531217821732469624815622) (lf 9150503881753393463326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 7896161336625625464904) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 7674737325460087685134) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 8560226076996030562318) (lf 90119)) (node (lf 31338833158153) (lf 1135030264486920288) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 1116979577060179998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 9150593976835685220424) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152083120300038) (lf 3490139) (lf 7305739405685070168100) (lf 9740205152083120300038)) (node (lf 105564995961004) (lf 1135006070465789968) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960662733) (lf 7379508371979579588652) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127393965) (lf 738668406630473742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10035389073414974177288) (lf 136352529055760) (lf 9002947957855609290808) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 6420241642551826022428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 864786791201767470) (lf 121510330671253) (lf 121510330671253)) (node (lf 113038991888536552793096246) (lf 1062958374113345606) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 253979) (lf 954863182198366262) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 9298167905236374257692) (lf 16980091053) (lf 16980091053)) (node (lf 8389402717) (lf 9150449851752004452406) (lf 8389402717) (lf 8389402717)) (node (lf 8120967233) (lf 8707601870102859120652) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1089541) (lf 3277113) (lf 891809493175287828) (lf 1089541)) (node (lf 1417261) (lf 774706000279355408) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 1116987273641295912) (lf 7047028805) (lf 7047028805)) (node (lf 7986864231) (lf 9298276018015710412876) (lf 7986864231) (lf 7986864231))) (node (node (lf 15944059559947) (lf 3359091) (lf 9076689887159191650340) (lf 15944059559947)) (node (lf 31339638464533) (lf 1116998268757737488) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 7527136367765052981292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 909417) (lf 828747553519894548) (lf 909417) (lf 909417))) (node (node (lf 46732801187861) (lf 1116978477548462108) (lf 9003074065242245660740) (lf 46732801187861)) (node (lf 12416639157) (lf 6715425576528734748700) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 1135002771931119662) (lf 65426780905495) (lf 65426780905495)) (node (lf 8121147509) (lf 8559928836122088685576) (lf 8121147509) (lf 8121147509))) (node (node (lf 34636696838159) (lf 1116998268757762112) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 7822194193255813709854) (lf 12819226783) (lf 12819226783)) (node (lf 14832738461) (lf 9298113876334496874550) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 8707745985290935238668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 828759098526203926) (lf 11074117765)) (node (lf 130304007577741) (lf 116553870016528) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747652) (lf 105558351282216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032745) (lf 9298167937122211463254) (lf 8121032745) (lf 8121032745))) (node (node (lf 112711552966797) (lf 3416479) (lf 1098979475960266808) (lf 112711552966797)) (node (lf 101716973625493) (lf 123151745400848) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 7896125292435443646508) (lf 6510223437) (lf 6510223437)) (node (lf 1108019665060905138) (lf 891802896575283236) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7822230220957683957892) (lf 963877533244899358) (lf 9076897092324469669996) (lf 7822230220957683957892)) (node (lf 1007679) (lf 7379562406379015110684) (lf 1007679) (lf 1007679)) (node (lf 6510272585) (lf 864790089736650804) (lf 6510272585) (lf 6510272585)) (node (lf 136905775456441) (lf 7231952413996934955016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15101075615) (lf 112155421147171) (lf 15101075615) (lf 15101075615)) (node (lf 1630403) (lf 8264952079822667284510) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 8265060184905422045248) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 7674521152677973508110) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 8560181045397803286550) (lf 13355786375)) (node (lf 11879702699) (lf 819750793317302288) (lf 11879702699) (lf 11879702699)) (node (lf 59928820162629) (lf 123151745400872) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 1107970729612066824) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370651179753903570950) (lf 105557613084688) (lf 1071971072335528016) (lf 81605370651179753903570950)) (node (lf 11437260579666835947542) (lf 7379409283991684235292) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14295916691) (lf 9298167914032467279916) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205973) (lf 129754184507500) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 1116987273641484332) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 7822338307344378200092) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 963869282075787316) (lf 680011) (lf 680011)) (node (lf 139104597278908) (lf 8781541966586139164680) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 99517413499013) (lf 136347495546947) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 9298023791147809767454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 9298167925027583557696) (lf 1925351) (lf 1925351)) (node (lf 3408159) (lf 891809492772634638) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 792716007721582612) (lf 77978150488493595035746308)) (node (lf 1333122668064743460) (lf 85764591550480) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 44535120453701) (lf 9150539910550412492830) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1008918473160114252) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 3162467) (lf 8781478931584518651940) (lf 109960357789828)) (node (lf 3691421747) (lf 100060793061392) (lf 3691421747) (lf 3691421747)) (node (lf 121509793800333) (lf 8264952087519248678956) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 828747553117241358) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1204243) (lf 878288799225069596) (lf 9003074058645175894072) (lf 1204243)) (node (lf 66524279136309) (lf 7379472334386467536924) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653364884) (lf 9150449847353957941294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775538359) (lf 1062977065811017832) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269899) (lf 1135014320695902262) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 864777994169024542) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 7896107283534492270646) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 891809492638416908) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 7305793440084505690132) (lf 4630585349)) (node (lf 11068532865973856059428) (lf 86866653331472) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416009) (lf 1116988373152940072) (lf 5436416009) (lf 5436416009)) (node (lf 16040927463) (lf 1135023662652096590) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3309941) (lf 9002947946860493013028) (lf 42333143965709)) (node (lf 93089501971846011145191444) (lf 954873077803057168) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929432590) (lf 8265006130714777223212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315726417) (lf 1071941933398343700) (lf 7315726417) (lf 7315726417))) (node (node (lf 12147925139) (lf 107212987236382) (lf 8707800060372300988486) (lf 12147925139)) (node (lf 16711622839) (lf 810733700068573212) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 8265105211006091182126) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295481) (lf 7231862342004387381256) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960982613777399830) (lf 918844280247222307) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575929) (lf 9297933719155262193694) (lf 4362575929) (lf 4362575929)) (node (lf 6510338127) (lf 9298167919530025418806) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 8707908114877520871436) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 1044931880640380950) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 138546786926608) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 1135012667535654952) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899593) (lf 698134917183275016) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828892453707914) (lf 3539325) (lf 1044942877501489220) (lf 918828892453707914)) (node (lf 134702859460757) (lf 1008922871206674448) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436416017) (lf 963864884029276204) (lf 5436416017) (lf 5436416017)) (node (lf 112434676557187077582389332) (lf 1062939682415673380) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10256777031044682629126) (lf 1134993975838007326) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548467) (lf 7896071240443822080028) (lf 1548467) (lf 1548467)) (node (lf 8120967253) (lf 9150449850652492824628) (lf 8120967253) (lf 8120967253)) (node (lf 136905708437688) (lf 8707691939896383438856) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1843393) (lf 963882483530252364) (lf 1843393) (lf 1843393)) (node (lf 46734412161093) (lf 7379517371482252951582) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321425) (lf 963875879145553984) (lf 15101321425) (lf 15101321425)) (node (lf 3277077) (lf 9076473702282449567758) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3408215) (lf 9076843001849941131286) (lf 1237127)) (node (lf 11879702671) (lf 1008901980485435408) (lf 11879702671) (lf 11879702671)) (node (lf 100344237589254090412032012) (lf 1135023662652096552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693613) (lf 738675560435449868) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938911367) (lf 109964249595920) (lf 1099005864239333480) (lf 96217938911367)) (node (lf 11437512784544503578646) (lf 8264852999531353325596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 7822230230848925761582) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 882806692436803640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659209) (lf 95662746656814) (lf 10134659209) (lf 10134659209)) (node (lf 4094074909) (lf 9298077833243826683932) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 8265096207105371308084) (lf 1810635) (lf 1810635)) (node (lf 16577847487) (lf 8707908112678497615880) (lf 16577847487) (lf 16577847487))) (node (node (lf 125356406571173) (lf 963886874261880867) (lf 125356406571173) (lf 125356406571173)) (node (lf 1630279) (lf 8265042151815214858270) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 7896125307828606435400) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 7305739393590442262542) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 7305649324896429572116) (lf 1597573)) (node (lf 3154468875) (lf 864776894657298448) (lf 3154468875) (lf 3154468875)) (node (lf 5436416071) (lf 9298122870339612098590) (lf 5436416071) (lf 5436416071)) (node (lf 16443547845) (lf 8265096220299510841420) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033287691) (lf 3309929) (lf 8560172045895129923620) (lf 5033287691)) (node (lf 16308936883) (lf 1116992771199516688) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 7379517379178834346028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 1044920335231418382) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 900827138327379996) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 35737953542185) (lf 9150359765465805717532) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 9298059828740921819182) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 1099008061853302892) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10478164998020038606860) (lf 918839882200670272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 954849988058611742) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 7896125297933001785398) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 1071953477733564428) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 792723704437309462) (lf 2483200005)) (node (lf 97318390292645) (lf 1116979577059786768) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 1008905279020367912) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 1117015860944044110) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 3277175) (lf 9003074047650059616292) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 1135017065582231568) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523155985) (lf 900814488709169196) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986913395) (lf 882790749182656534) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147990677) (lf 864777994370547742) (lf 9076861042636729712710) (lf 12147990677)) (node (lf 16711688377) (lf 9150395794262824747036) (lf 16711688377) (lf 16711688377)) (node (lf 999917328870719638) (lf 9298167915131978907694) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131113) (lf 828759097586679816) (lf 8121131113) (lf 8121131113))) (node (node (lf 12819095695) (lf 954873077803057187) (lf 12819095695) (lf 12819095695)) (node (lf 12953559217) (lf 7895990176750040891422) (lf 12953559217) (lf 12953559217)) (node (lf 6375989279) (lf 7822320312737077985344) (lf 6375989279) (lf 6375989279)) (node (lf 3195149) (lf 792714907807285262) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1107982275423682582) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 900814488306286608) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291179273090748661770) (lf 1008916274136809512) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 738675560167014408) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 17043571204107) (lf 85766403489808) (lf 936857585956028486) (lf 17043571204107)) (node (lf 9002857885867424759956) (lf 1117010363385823248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329734856) (lf 7896161321232462676012) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028083) (lf 101166881374235) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546515) (lf 117653515862051) (lf 10671546515) (lf 10671546515)) (node (lf 1564843) (lf 7527172387765978988572) (lf 1564843) (lf 1564843)) (node (lf 1549291054145634376) (lf 8265042163909842763828) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1024123) (lf 7674728314962298044424) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 1135019264605519939) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 9150404802561591132190) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 7896161332227578953792) (lf 942181) (lf 942181)) (node (lf 3326231) (lf 7305649321597894688782) (lf 3326231) (lf 3326231)))) (node (node (node (lf 22541129293831) (lf 3211609) (lf 891809494249029668) (lf 22541129293831)) (node (lf 16040452267) (lf 864790088797028368) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 1117015860944044072) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 891797947766325260) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95668115988618) (lf 13086867472) (lf 8560172056890246201400) (lf 95668115988618)) (node (lf 16577405111) (lf 864776894657396764) (lf 16577405111) (lf 16577405111)) (node (lf 7852433477) (lf 9297969756748374245422) (lf 7852433477) (lf 7852433477)) (node (lf 9150688575524852891828) (lf 1062950677531951160) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416376969) (lf 98961281540148) (lf 12416376969) (lf 12416376969)) (node (lf 8389107741) (lf 1134992876326469660) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 9150593965840568942644) (lf 1826971) (lf 1826971)) (node (lf 15973728446) (lf 6051171644292049518604) (lf 15973728446) (lf 15973728446))) (node (node (lf 12282355847) (lf 1117009263874179139) (lf 12282355847) (lf 12282355847)) (node (lf 98531217821735768226848834) (lf 7822338308443889827870) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315726437) (lf 1008916274136858696) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 9076626824669780443150) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 9002749779680795328532) (lf 1204363)) (node (lf 15772000427) (lf 963856087935844368) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 900814488306286632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 9150548943038434689100) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3285391) (lf 8560181053094384680996) (lf 11476787339)) (node (lf 1482805) (lf 105558351282192) (lf 1482805) (lf 1482805)) (node (lf 61028331806791) (lf 8264961094718503436332) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 698140415546802196) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 107212853329948) (lf 9076689904751377694788) (lf 1220629)) (node (lf 11511308765289750364200) (lf 7895990175650529263644) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6376054807) (lf 954858784151945262) (lf 6376054807) (lf 6376054807)) (node (lf 16577781943) (lf 8559919828922833928200) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 954870336271843392) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581247) (lf 6715389548831227346974) (lf 1581247) (lf 1581247)) (node (lf 14832804045) (lf 963870381587415094) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 8560117989505461846028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 8560027923010472411158) (lf 10000343173)) (node (lf 97318390243469) (lf 100059182333968) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 1008906378532012072) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023655) (lf 9150593983432754987092) (lf 2023655) (lf 2023655))) (node (node (lf 112711552835723) (lf 3187075) (lf 936849889374634040) (lf 112711552835723)) (node (lf 134702322573477) (lf 1117004865827602448) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412305) (lf 9150485875051465343020) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 96768030367780) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295670933) (lf 86866653634590) (lf 9076861048134287851600) (lf 14295670933)) (node (lf 499755) (lf 7896026204447548293148) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 8264961099116549947444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991289) (lf 1044931879700856840) (lf 991289) (lf 991289))) (node (node (lf 12953313437) (lf 1117002666804314179) (lf 12953313437) (lf 12953313437)) (node (lf 581699) (lf 7084360459103108497438) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 9298059838636526469184) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 792716007318929422) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3539277) (lf 9076626829067826954262) (lf 4764917767)) (node (lf 1360147564766552106) (lf 963864884028997648) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 1053954476615417994) (lf 1008918473160097832) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960523) (lf 891797947497889800) (lf 7449960523) (lf 7449960523))) (node (node (lf 43433863553039) (lf 94562496643088) (lf 1098987172541661254) (lf 43433863553039)) (node (lf 31339772796951) (lf 1135043453861691408) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 8265105209906579554348) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 108863463579718) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282224791) (lf 954870334929666092) (lf 12282224791) (lf 12282224791)) (node (lf 1400987) (lf 8265042150715703230492) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 8265060178308352278580) (lf 778333) (lf 778333)) (node (lf 139104664527069) (lf 9002893888271801679880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274414894044227608610) (lf 117653516173347) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111478853765) (lf 7822284265248361283614) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 8265105220901695832128) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 9002749776382260445198) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740061023700435124228) (lf 3342681) (lf 1071953479344177188) (lf 9740061023700435124228)) (node (lf 8781505959783715651726) (lf 954862082686615568) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 9150368781461153497132) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 1071941932861472780) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898509) (lf 117660831105040) (lf 8707755016679445807160) (lf 44531361898509)) (node (lf 135801968418967) (lf 963856087935942684) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726246480931749908) (lf 9150404811357684154414) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 65428660084791) (lf 1044942876092203076) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1515657) (lf 1116991671687995444) (lf 1515657) (lf 1515657)) (node (lf 12685058221) (lf 8265105201110486532124) (lf 12685058221) (lf 12685058221)) (node (lf 999920077649821850) (lf 7527136373262611120182) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 1024097) (lf 792723703766220812) (lf 1024097) (lf 1024097))) (node (node (lf 15436529838) (lf 1117010363385823299) (lf 15436529838) (lf 15436529838)) (node (lf 127008023060679) (lf 9298077834343338311710) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 8265096218100487585864) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 8560181040999756775438) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p34988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115431686cf05c6196c37f45dd8ab6177443e86070f360ad441483228cb701e4232906d09ee13e42b3856500ee015c02c800d000217fc1e9884110861e443ca882510ee226c191855b0cf214a4115865a8dff1b3c171807908ca18b483684f90ace15942b0838f068a0cec02b80590dfe06543ec87ab10da14a42ad878b10f222d446a46ff88ca0e3c1a1833b020601dc03c805700b20154006800700021bfc3d587ff0f16234c3c887b7108202e41e98607045d1bfe2b28b988d9f0d042b2856708ca115431686ff0c0617fc2b0838d068e0cec081805700b20154380875d0d9e230a380c4650c5a01e4380906ca323166c1c18768a0db0034000855d23160f42408c8c110811bfe03c805700b2003400083d310821e4443b86ff0ab51c06316838f20da1e44469878a8dff204438086ff0bb945b63208202a0db13e427b84650aca0e341a0810300ee01e402b805900aa003400087b710820f4c2ff91990d9f1eac40d886105da12bc37d86ce8cb70ad432d886c91530e5c1c7886f0b7a17048d248a18f4a219a400c8c7100122461a3833b00f2015c02c886110ca1eac3d188c310e21d7429484f7231d204617691910a511ea63d188708d9f1a543b9462d8b86115423285670aca15842288397071e0e341a283430676040c03b8079014a015c02c8055001a001c0008783233a1eac3ec87ff10221dfc3d486cf05c6224431684f707a2463c42088430a521e443ca8871104a1ee43d183230172219415484af0d4a08ba448c3cd00f2015c02c8055032a047c27c918f0a5221c43d18865095e1a543bb856b0ae6170424d850d17ed18b61e688a1079a0e341a3834100ae016402a80530eea1ddc34a8637095e218c43287a10f4622a443888910d7214a48b684db20da1ab42ff862d0bb941b6897906d078e14cc205516d893646542d38b890e262e0a367c34100f2015c006800122da13dc30183d1231e21143cc88ad0d9e176437f919b05da4646439888d104545b61e68341067601dc03c805700b20154006800b001200048d08397071e0d1419d819510de22862b585c10936469a437c38d06821dd43bb86fb0d2a0bb4257881f117a21923d4c561233a1eac3bf87ff0fb201e42b2856708ca11543c1834506860d0419d8057001a001c000866b0f5213dc30183d1231e210c42287950f321ee445686cf0daa176437f919b10e61e9c41182ed05560aa40ca822f01711ea68ce87ab0efe228440887d900f2040c2b2856708ca1e0c1e68397071e0e341a3834506820cec02b805900aa0034004800123220b8c437811f09f20f448c788450a521e6443887cf0f4604a443287a9095e1a543bb856b0ae617042868c1117ee1a1c5d3486f8612170c22a84650ace15942b0810300ee01e402b805900aa01d40068007000206548b685410a520f4443788711082210c3d087a30f221e544548865104a1ee435c84af064602e434b82b503ba17728b6c46522da467c8d3cae903922f6a8cfd19f234b2f840e48aeca33f16f43ba87770e261c6438e8661183a253434085f2a2db19ac2328451079a003400380010b821ddc34a86610d6a190c2fd83d310861e543dc80b9044e45b426d868d089e18443aa8df0a2db17043bb86610eea18dc0c5916d233e37a48d1c7131bc5467e34085a522e615fc36085f2a2db062c8b6868b0c221d540df8b88a2db1a042d2837d22e615fc8b68766a323040c23287d90ffe204433588a106820cec03b807900b20154006800b001200048c883d11086211442387950f321e6c3dc87cf0fea467c8ccc8110ffe1f642328561068a0d0c1a0833b000e00040ca82b30172466411751918cd611942b0834506860d0419d800d000e000427c8541032a0acc8cc822f01721ee43ca884307a617ec35a86952321468627c83d1108a211c3cc879b0f9e1fd48cfc12b02520ac43d4860703c14676081856500ee015c02c80551733218443684af0d2a2e628cdc07900ae016427b8603231e177437f85289733159c2b28397071a1dcc3bb86fb0b7a17042948b98a333003400580010c0e0f4c0f19197908e222c3fa51958b4a126a8c9c37b22fd46461c68343067619ac3bf822f0eee16f42e08c1717521a1c5fc518f801a00041e8918d8ab2462e42088c110ed46261a2834106760ad40ca888f902a22f43ee45dd801a002c00083d30bba223c41f5187801a00042fd83d30c96461642088c11129460e0c5818f01e51ea605691510212157c2b087cb0f5212a28c0c6610d15196e46888108cb319642ef865a919b1f844664145828a0f8c28a48a38f4a228a3d4c7a910d145fe10d8254a2fb116c2bf517b871e45728bcc7a50f8e04228bbc8370fb7231c3ed47c98f4e1f228bac8371027231c409517387920f2c2bf517191de00928b7c47b0afd45b635e85f2a2d719cc1195169852645928b3c36b06d22d8a8b2c21b06fe0d828b1c1850b2a06528a9c55f22a545861bf915f851209528aec28f05d5456e30b83ea81ef03dc00c80f8901f1ea4407480b914a202a403c8d1100d044e0898024a2b3138c28748c5918e23128abc06101e5455641a87e591a21f923f6c88d0fd9454e2b084ac911f22fc44747e18f4e1f828a8c185015a065c8a7c109229b1f6c46387c2a29717bc2f685e10a0213b400a83eca293452466580af14c5452605680b3157d) (ReplayFast.packedGroup 6 0x196e1378fc6817302e482642e3838a1e920dfc86d089502e60da816111223f9a003c46105c60f340df810300f2029402b805900aa014c0038227015a196c2e181cb0b3202e424a857908b603cc7e3816d02ea3eec2868ff109f22d34189906c8173134c2e78ae716b2061c05c465b85ba01e4145846100ae196c3d2c70109b91e561e384068e030f34367c07500a6254a003c3cd037e0b74081807700f2029403a8053000e072c367895315f11b3e2cc83cd00ee01e402b805900aa014c439818509a6173c6288b91017316dc0d587eb0f4a02e21a2d04b078e218205cc86707520d12003c46105c60f3416e810300f2029402b807500a60034003800103a206240c885a701721b3c3dc879510860f4c2fd860710e20e140d1816d0e02234c24e82412079234e4a984dc8e03015c02c80530cb6412c38087cf878e1f3a438c1d10322118402b828b0cb61374380c05710e21c0421c816d209d21ce24a845b01e645b47fe470190e210e427c902a85c70b8c0e18077020606fc38080af10e5226e3bd8ce490e7015402c8057039e21cc1ce82dd00a6234c1bd889b0775254e10186350c82112a46ac5b10b6e3342469c8d306fa073c612877f1851234e029805900ae0b7402a81cf10e6226c464c39d0775226e0ba916d209521ce0c2839d05020edc44d8c25035630844a985b10fd61e94433877f0f0630a461385a50ece1da434088730dae19ec25785f30d2a1c443b948a9895221e645087ea90e30f3403a8053089621be31a82028f4745b486b42e380ee040c0df81c305c51c060e181bf020601dc05682e28cb700340048001209a05b481484f90252196c1e842e38392073c02a805900ae0e745708b01030e16c40d587e90fd62bf43d187a510e2219c25484af0ace1a543b987770df616f42948afe837f040c03b805700b2015402981bf05c60e5c1c7838d05ba1c045c748658efe2f9a3d5c26f1f851c0638085c10f43081431d863f0ef11c0646487ab0f420f143808861a0961f3e32084068e0306d40b084051fcd115631f820285c70e5c1ca81c3171a22a40e18397014a1154057839711361c043e7837b043645fc5c98613078a0e3433f84831dc2435c82683610c8205d42f990bf0d860b8c87547cf872e2e2a380d0cb20920f1c0ba87008f431eac3e781b50f411f3e826843320951eae7f281b520911e867f484331fcd1c06865904921761904171840b0a6643521a2c4af05db1a543bb41bf872e0e3c03b82ed037e07145c741bf85da06fc03b838f188d06fe3e782ed037e0e5c1c78103014a016402a834517c607445d0870103120e145ef85a30272068a1a2c2ed037e0f341ca838f068e0d1419d810300b201544328d0d0b5e1c040de84a91a122c6c4308863015e16243d587a11a0a1f64441859f11a5219617681bf071e0e34081805700b2015403a805310ca232443789a511aa3efc7f3816110f123562e0827d0eed21be2e0838d068a0cec2d78589095221843ba877710de1eac31b83090fb2065408f8181036a05844368fe691a706542b4811f09be1432464c5c104e21dda432c2ed00ee0e3c0de8af68f9f0bb40df8397072a0e3c0818079014a02b4058805500b21f3c1e68347068a2f8c5ed8ae50b5e1c042d3818909522f7c43181390f42068c28688830712137c5f385870ad11f3e3e781bd16351f3e464805700b20154029800d001200040de8b51122a1c045a683d1108a1e643e7812910ca3efc0b68fb690cb06d40768865201d23262e0818b071a016402a8053001a002400081bd16a2245438083d1108a1e643e7812904de06ec0b0816d10f23ee2432c131027a0092176c1cf05da01dc0e1839717290bb602a805900ae01dc08181bf05d91b3e0068007000202e436783d08e030d1c1a285af0b0612a443187a1110613c42b442ed91520e5c1ca8701015e070c5c6839711362e6c1e68397071a0d1c1a2833b0b5e1624254886110c621943d587a10f461f64441881f032a15a408f84f909be0bb41dd837b174a2e9c1a0c59f0a190bb61cb834106120cdc176872b173922a60568700914f18f4436c3c708151c060e1839708ab072457041bf879a0e3c03c80a508a2119422a81bf039e37043c58db4837f11541c781bf1ba20e5c0e18c04837f119422a8397071e01dc05281bf10da11441e68dc119521dfc3808dd491370a045c54891878e21e6320840a90e70a04611486d83862e520dfc0ad08aa0e5c1c781bf17ba06f45a541bf815a11541cb8077172a06fc57e48238c8208123d3c841118220923c5c59909a6125239ec37b07751c0634391948dff1cf435a46cf908622d43dc46b98c42461a34bc1890b52068a33cc8d110c1196e422862d913e1f3a2eec6bb0de5115622a873f08aa18b423285670aca158403c85dd068a0d0419d805700b20034000872b05da206c41187ab0f4e1f6443981950a5213e41e8918b0aad177622a85670aca0d04081805700b2015439582ed10461e9c43985291151115636782e300f21194316906d09ee13e422a85670aca15841c7810300ee003400580070002196c2ee85ff0ce60f4c4208843108e1e443ca879b104a1ee43fa8323017207848c445dd80f241b427b84f9068e0d0419d807700ae016402a875d1122230c46484af0f561e8c34b886d114e205429486b90bb9196e19d8341071e)) (q (ReplayFast.packedGroup 6 0x46961df83faa2271cdc3a09112a3431fcc456c89f1159467e1498360a33b18ec2f9519b86a615fa8ccc0830fe31fc48cac8c10f5d463e1df83fb2313020c8c3c84b117e1eb23dcc01b0f7143762508aaca1ab01341f5506d8c5e194a835c3bd07a50fde1df83f6a0d322fc42550558ae215f424a505383a60782211c3bd0bf6108c1e946bd8d7a15fa828c2a70bfa00dc0f1502b8bf6109c32550058de21d9a801c4530b0a11ba2dfc1610b7e06ea069c5c107561dda067c0cf0026034a800c4c902113f362de87210ee93f2e17b87729f93061c1cc80e503613f1638587749f871bb436e85f29f770e7c2dd87750c6e0df42cd87690cc230ca7dcc5bb1f6511d610d828104fd11c6238856108e93ece1cf87769d371ea43f44c598ef62e1261ec5a50ed130ce3b387690d7618442f94b8f808218645acc2c903e5254e3d78791801e1e443c748278cca117a3d3c0710f4d1f4638587750ae61b1a3d3c3c70a6618f420547a587521de23d1c60d07c91e6e30786548e5317f40f0400d85ea080a003c00700ae003402c8053209601547e2826f188e419c394906b0c761a8433086ad20d11ca60038057001a0164029904b00aa3f141378695040207f431f85048cb70cbc3a94505874a1dca006c0070206015c02a8053001a413432d86b881f31e6c3e8400d81f2001c006805300aa015c28286b98c820802282c26f04e23f2a07cc00d0c82001c02b805500a63efc829827d040100363208053040203e4003805700aa014c137800d0e4a45b403c8fc90e823f0417b87291f9d01e621c8658801b03e4137800700ee01e402b805516b2141417b817b065e3f3c7d98c590c4e10e42198fc91f8613e4006450581f209bc003864100ee01e402b805500ea014c42187951f9210cc31081811f86003435c84f71f7a3f341a2c04b0c320b440f940f98c820f1c003805700b2014c1a28843081610cc82785172092001c02b807700f21cec3109187001a1ae43d1846b09ee40dc807905120aa012c168861103e5001e081805900aa014c41380071ffa435c0da80f88a031404282857e8173170c0e84007904e016402a805301723f9c00390030d9f09c4005c63b0401001e003882700b2015405c800b05ea0c147f787312009002e00388270172016402a805302ea3fbc39884552009001e413805900aa02e47f38053000e311c7ff820103fa177c17a830105f63fbc02c80551d2601dc03c816d1f721e944a9800b1ff20d847eb8b8f046e07c2003c059104e015405c8e931fce001c13686cf05ea0bec7f78701076e016402a8e9300ee01e40b68fb912a63ffc1459169047a3f5c3d382a718663fe24a9c07700f2016402a87a500163fe47eb8b8f0c36254a367c82700b2015405c8fe7000e01dc03c805900aa014c0b681750d9e3fe461e8c41040610fc31f8752988f18d410040b98172311a628c4ef07d5311e02981b510ce03cc13e827b003e05ac1828772986710fc61940b980a606d407c80b9104e01640ba873f217902e602981b5017203e613780f889af027c13a80f08173145c413800700ee01e402c816d02ea059c81387a32196219c13d827d00b23b7c0da805301e602e40098c47087e135c2e784dc988f016486e90bd204e3b7c02990d9001641dc30d8c41040607c40f9863f22ca0afc3a84b998e0e175c3254b938c16194a3dcc01f01e5003600680010f712e2e14d836092a708f40f8482590e620923ccc79910f61562413c05316b219041e3816708151e9e303800d000213e415383d50f4e0c7a3d5d14916da02c458b4481913e209a003c2dd0206015c02c805500a6001c24087ab1f8a2e4c82547ab85ba015c02a80530f56413432d88228f570b7402b805500a6190441189530f564122240c2dd0206016402a8053171612047fe90d7172709bc0fe4b91878a013c01244d7878a10fc30684d707d62be6271857e859b0afc166836089030b7402981fd1716001c02c805509023fe47f3805500b209c457c9002971f01dc03c805900aa013c0268fd700163ee257cc2dd00ee01e402c805500a605b40ba8fb91fde080c2ef85e70c6a3ffc351900109061a341208fd700170a9c005448184de09f4240400b8016000431087410bfa2be2240c0591716001c86590dd036a0b7402980f30172004c00f816b10de016476f90d9171e12042e786a321b6120c26d4481890215fa5c7c3c509c61a8c86d861309060fb2240c5d10902136a26bc5d10902135a246c613091a0fb25c5c2dd16b3014c8b647cd91821f32457c79b115d2bfe74d857e95f3192c0f18ae190e622524a9c4330f29234e30d804f07d1001e00382dd00a607f23d1c4f9001200043d1487391821fc2438c5170ab1219e0da80f690c3170c2ad484388721fde31987948d7318842fd800b00021ae432580b1113207843cfc79f0fed1b3e03b807900b20154029827104de400c7dc8fef09f21b3c4378ffe8147063c05147a589f21b3a380c26d04ce0d82367c00d000217ec31087410f49001e16e80070206016402a86cf0e02210c1378ffc9087014c3e747b98bf61e96325918507a91e8e2ac918f10ee230405787cd02511b3e02c80530f45001e00384d9079a0b7436742e3913e21ea05cc0a101e5001e1e682dd0206015c02c805500ea014c00382e30172196c0da816112a63ff4202c3c70809) (q (ReplayFast.packedGroup 6 0x1a6e01e808e8cbb05cc81e43fb8886472a136c03909f204441ea8151107e03ae45f87d280ef42a41fd86b70c6603ac2fa80770cba1d2485786032486425203bd2632112197439286b701d63b2c414807720f248ec623916d04da21c434d903c90e30b7485885d70baa052429283070e0e0a4c14c88b1117622fc41988750fae15640a884ef0222406402292129053197435b921b01d6175c2ea889d207a20a4438808490531c943198ecb0f66222c4149079188e080c13682dd05f6480c19083ad05152276392921b00ae02143da8833117648ac85882e50a4a1c1a438c05524a51ade931865d213a01649089078858b0f14024924e85730b1415c83608cbb492c075d2410e4a03ac03d865d0e9242bc03b8871213a1d1c85890790c6600349058203207a42b416e85250c4e1ada438c74721621d248578725241a1484384c84b117e21d42ac84fb2441197676590790c6a496c62382031f0a09b432e869b85f61c24380465d81d641e490590ad2482496c7c292571fb201dc03d9211213a48ec85886270c6a080c623826d078e0b7412d8725207a0c1c292829b0d6e42bc30585f30cba1c1445b88bb113e20cc44e87d70d3603740a946b78d6e1c1c45988b1118222fc420887510e1484631a820305ba311c133826d0e4a4934429888b1172484485885210e09484676582fd06061c26901925c81d7490439290790e1203ac84487470e9242c485786b72422427490d80850f5e1ed44608833108221fc4385211a41a148431592348e13015492c40eba4b63e1492080eb213a486c042921121621ecc44588290f6a20cc45d863320f21c947658203188e0b741d08321075a1c2481e82fb24060a2a384c7250e1148463da883310fe1ebc460884124361c943a190af10e321c48fa923090c33f6407e8f8481d7490483c926721620164392863524b6080c62392571f0a0b7412d924d24223f64429884b109e222c45f88b510521eb443a87bf00b20c8404283ad000600ac0759019034a066c290886103a1499e31880590406311c16e8305249a40f442588510a4622fc44f87ad0faa479a929d2531fb1499642084f9118221dc2ae5263a4b63e12930c6530cb21834224525f8222054292ec3b70515486e31983c72435496e07e907924b33f6492bc26f188d49562f58024a4a706d48d45251908223043d78084a49f12441f4448f891e11f42bf521b805e486a295c52b0afd49369059211215a18a48d2524b8bea492631a8652a48f1c2c2f9524580b248328f9c6bf06c10c0e17e830306c10fee85491f307f64902921c4350ca948d6429888b11721c0a90bc057246908e6315823887f7485c85887250c1241e431a820304020b7413786551fb201541fd909d078e10d484a802f01021ed441988bb0e0a145c20552178c1218c41fd909d04060c1490b903d0caa210402b8435118242543d7802f010149068f9923f8c6a48a291ec3b9051122be3188652908f22bc423523b8c6648e61e382030e2e102a91bc633086a472a91ac02f23ea465404043fb80b20efc83c82012416096c908826f215a3f6431483fb1096213c45f88b50f5a1efc040800301d147ce8f990aaa467142416586f6a463183484a522f82e2406211cc059077e148c91783fc813701140cd809b04720322917c84b10a222fc44f87ad0faa02040028150a45b007c06851f3a0f2482c35290ac90e318cc4388435212a0ef401791f290e30f1c204887121ab13bc86a522b8f5e23044208633242e080a044c2dd0405021e330868c8003021c0008088a4531824329522785ee080a912c6610d41488e31786a0a3ef47dc344522182f6406286ac4f709f6425486a9018a43f1f6c3f3521d84460d8290dd095086a101a8cad195108148660cf81468e131494382c7090bb21c1290bc633078e1c5c3a18409215e10d484a9215805e47d2909c19b028d4846905826f215a12947ec520f8c6a0032639c32f18e548361df862b0a420ff2905c271188d48260268180a40f05ec84452058d5a42aa901c24304720d82900c811109947fe2ba8492a3fb091c06684610922425401783d28bef004400c85f7215617ec1239095092203328fdc5f70c9547e625290aca3ef17b437951f5877a180c8f9c4f707a914f634e85f28a7714ec2b9853ca3e301cc3e751ef89c614e28f6c6bb0c2e17ca8f5c179203147a627c83d4a3c3477c8f08150a2b70f148ad51e780ae05440028084a3cb00b40148f84a3c70efc1fe814f23c3473c42851df8c56149c1fe51dda38201648edc897010a476644587b2a3af18f40338408a3ab182c3a48656a0a3074c82851d3916a1efa8e8c6bb0e8a1c8a201c3c70805473e44f87d485b701b420342d985b60d3c16c516d80e645b28e6c1390b46143a8e5c60d0ca147262b591c7874a1dd28e2c7150a092e3602381ec8d27037406f8b8c8d1f1a4c2f0868ea3870d343bb4803914a200a8e0c6250c9546fe10a82628a07140c2bf51bd8132032289dc6bb0de944168de913b237a441289dc7392275383e26084d10996383a5b5c0b116d507860e98033045607828dec7410e6e441a8ddc09901e146e604c80cca36f0d848dac6c3053946ce35d86f688eb0e7423a51b1a1d21cdc871481f917a207a8d7c099019546b60c78189019546ae27286c6a353026407951a7843a00928c7c059231d) (ReplayFast.packedGroup 6 0xbdc293c63f03fd035e81e80d70817406403b8f3302d2083490340e384060804178870081af01dc799909d083e05a4106908920f2190c06b806b1fb2038c85882f70c7e07fc22682710a46484a071c0771e6601ac7ec8011083e0efc8ef8527109a038c46080fd108217dc7c240d79e6604440158077213a107c31283bf02d208348449079116e42c48ef8527109a212c42891e3118222fc44f878f0f5a1f54040815105ba080c0fe863b04de42b47ec84a513be035a0b4cf3300ee10c40b443eb80e61e520b4c3eb02d2102c28b91eb1e6517e61de85fb23d10fae0b4840b0a2e3ccc03b8643213a11341df862500b20ff4429884b111622fc44b87ad23c2472c85790190bf2470481585f5212a0f1402683ea8bf3472c80c80770e4a1cb485888b9212a141e017808482d3102c28b90791e6601dc84487410a0e17e4029805700aa40f47ec86410a6609bc858820505ba05a45cc88330f6a000400391bb1f0917e62fc816d2112141c039840b00ee42243a085071e6640f435b90b10c7a0f1c83c87b30fa6188485682710e4208123e9c07723b6345484a47b38a0e3ccc81e840b0a2e224c44b88bf11161f4c3d991e711330b748b64703834a07422fcd0890a0e3ccc03b87410816145c80c91cb0f6a20cc44c88bb030214cc85886230c96175c38145079e6601dc3a0840b0a2e190c84e844d077e189402c83fd23b6214c4259095111622fc44b87ad0c9647ec04285f521560b148f2440b8a0e31cc0b88c731e6617e485890192422427403883c700ee102c31c8c50a42301649069187239517e66398507245e141c63992111e6617e484e863d00e200322fcc02b00ee47742fc91d1215d31ce639903ca2ef45dc1d84c738a0e01dc3218c73213a11342918c54a1ab0efc86a51d18c7e0bdc8e851db805e476c815521b83860a22397c6bd0afe046427646b78a4a1cba283c5310d6d140e28385029a2b01dc32591fb0bf242ac85791ed0cc2314635390ac8d6f3ccc84480770c86427422686b7207a314422a90b098a3016403b86250e8248342908853109626f444588bf112e1eb443a864b205602142ac85f5212a009c628445580de0c1422a46b7a13a01dc321844d20f2148c35b8d1504de09c47ec9213a15a12946fa472f8e5e0b949098b998c462e6290bc4fd07ab0ef41ea46b784b601dc31283bf1e6601641fe884b117e1eb442688c1108200040428027000a47948f185f7034a036c35b52058c6e48928fec0fd010517de83c8f3300ee00642fb91fd24092e6644c88bb173147ae03b843122da363c16e91eb207a484e41987b50fae479a908c73b00ed47ae45d889900ee0b7417b90b10c461cb45cc51e18bf21cdc8e04c7380ee45b417b90b10e5a149463951cb8056021286ac52307f942a617b916c9d97015c81e8d8f85ea45b245cc6bb0c2e48ca45bc63f244d21ee11d83608a6301cc448452b8a6214aa438c3c700e214cc20443eb8a120faa203cfd907d603f40248f8480ef42a44388633078e01dc2068073080d21c6438887b00ca3cca455c62f0ca921f6414865490f7427420e807690e3427403b840d083a104479990951057010c04747bb917e1eea04dc8d110560d2a03bc07700e6026a2ecc3b90515026e03b90a9013605fc2ec486f82221c2627c80390255176685485d900ed1b4e13583608bb3026c03785d88cbb129443882388bb340f4799909d0bb21c943a38749216242bc29187092489038e015811101c6020204dc065013511f6304808681af035c00742398c5212948d240e38f5a22fc3e987b5106621543d788c10f1e0efc1fe814f07f2176c071800e813701bc04d41538bda1a8204dcf3321124274008801b00323b2c81e81530472060422485230c1a01ac2ec8fd90e4a03f483c8f850336026c06480cb0486091c1ec847d028e1974858924505ca214c44588b90e09197631a801d0e860c0c16a81ff0d8609c433485f28caf149c17291e08473427481e8f332112014c00880190c6a060429182392162176439290790cae212c42888bf113e1eb443a87d50102156c00291e50b86053c0a8819b034a0b7406481d1050207fa32bc3bf07fa18a485682710e2a07fa2ecc63524c1054e7999089213a17640c0909d207a148c0298011003218d40358fd901fa41e47c2809b0336032c0648243048e195c32e90b10a76491417288511b1e227c0fb87d51a2a036c0a9465da15618d47658743060630f485781ff0eb609c423a8d9518b60c446df4657a156195c39f860b187a42bc3ad8e0a8bb340f4029801d0c6a197432b87250bb242bc3a190b104730b9411c45d98a460efc86a855910ee21ec43a88c1113e22fc45588510f621f4c1fe8001010217542ec80050da60c340a8465d8c1a182c84a9217215d01de85480771e66145432e4707877a1c1a32ec0771e6642a40bf81732112427432e903d10de148c02f8443212a22dc8f5486f85ba21ba32ec65d00be023c021803f212a406443e87250a4618d410182dd116521f6047803f2032010c84a805f077e148c43e48b78e7e22ca43ec6350406195c16e85f504d914561e38633087a101a288c5110ada1452383c4f90072156443b887d1182222c42088b907aa175c38348b3822213e40a8855911631f5c419887e913b0f141f5487181d2474c42748298bc21a8235bd1bb1fb1)))) (q (q (ReplayFast.packedGroup 6 0x410e3598002a07b2144171855a9efb18e44364ecb8a363a2e41687d89d0f49943eb4def907e0f4268ac73f20e5052e0a5879098e71664249413382660472628c60307a92ac629290829377010c4dbc60d07d126be306860b2072410c01c91f491a3148482248bf90a2473c92f4095812a1efe01e84f380ca023a1fdc5730ba5053e14c811c812b02540b98003029e0fec7bb8fd51f7a11a47018fd70a4637bc0bc8fb509f222fc6fe43fb800602540a7817309e620ac0bc87bf00b6000c1fd90931f06405c1de8035012611a408884f907a220fc3c689af136e22fe2cf850d0af212523dfcf7d207603fc86e44f3800602540a781731c0613cc0bf817907f6424c84f8f8320a2405c84380351a2a13e43a0884505c612f42ae45c580ca1b3a279cf7d207e40ec81c86250942017401a87bf1a290fee25085231be90b862918525214d053e4688067117e3b2a04ac17315623ef47bb83fb000602547ed860d10563f5c2918df51156314204acfbd1d0e3a2c0218e031fae0efc02f85230c4a26ec1fe884d10a2473c1718c730b8a17240bc817f1f6a3f4c088803124be1d040a7879105c2156404a81b109e61fbc2b44c738ab6155c39b84ef18e52ac61fd817300062ac4250903d1be92ac6558860d10560fec0018f8301fe2ab44558fde9563380c1fd8173000605fc84481c51562128483c4ab1a076427c7c1908701fe1d045158ab1156a05342928a8b0e2a429a844ce0307f605cc001907909423e0c07f84bd156541e66fa9051207b40f42918f7ca0a33e0c81ec0ff15593f7e25184a121453f36284915a9c07019c20248c19c0605346c943fb800623041fd882b082e3f5a415c067117d0fee4158067118218340b988ab000640f407f817902fe3f7c7e686310e860fea81ec4171f053f367e684172146429c2518525158940662e081baa00716ec2e94fdf9fbe0b6420b8f83202e428c85280ff09460aac53e4fdf882e421a7e6c417207523060018fcd00ce230222dc45b01453f66763857e801f473c0074fcd800610144604fcb90220f427e4c46920d53eee30486549f0b03fc7bf4f338f1a20fa765c42d0842425a68ac469084531ce44e86171fbd3146250849f1fb9234621084172125231e316800e918310b420b909e917f18cc204472fa2e61cba29ec6370a7917de31b85f6917b107c8ee48b5874a3f2a452c37322a10f4e1de83d291130dd48b54853878a214a442c41b23c1220e1e291ec91030efc8ef472983a61ca242ecfbb1f7120f62599002828b167c0a24195830a06520d5c187035506c60c381b08ebb1d5c3ae41df83a6077a0f2c1d303c9078e0e981e2832f06140cb4199830a06620c9c18503250f461de83d087af0ef41eb4833861645ea0d9c187036506be0c381ae835b061c0d643fd877e0ff21fcc3bf07f11f5e21387d68fdf20f43f747e3907a1f8a3e5c83d0f951e76419879c8f6b20cc3da485b914a21723e3c8a50f8d205645e88148ff722f43fd47fd918e1ff23cbc8c70f2d215e463885a905b2344416481b91a2206a10cc8b504311ede46087b688af22fc22b478d917e1e322b4c8890ad120be4428568905b22042b447fd910615a222bc85708ad0d2e417834a8f2f20b41a542198ffa0862007c797001d1e4e3c9800e8f1b1e34007479d8f3a003a5ccc5ed0d15277e31c84028473017411c48d3878e475a300c41d24890b6e1e382da83c318040f048bb8b76470a2dfc18b0b7d209e1e48826917316dc7e448b184124142246c3c509191e8e1e287a2801b01bc006489f8c6a1e6a26bc06b09ad04760c6811c88bf0f2422f41a38312068a1f3c3c507cd0fb61e283ec88130f1c20444ed879613b20ddc18b03750fa61e283e887cb0f141f248718c7a21c2446c06f241d222e0359256910f0e947e6482380e6208a430c3c511a5214e24283e880ef138c29a4003800605cc03b484b82ae0092205c42708152106160836080ef000c81e807700b63f6402f909d0c8241e412cc06504de0802129c25306a209623c7d1f5231615722fcc56906961e3c4434089884e17e203bd079011219040018067040209c485686a700ed20c603387948faf00e42fc47d580ce1f4e31c87948f9f019c3e747bfa4024692162c61305891ece1d091688f1f2234418470580ca22da044c00302f202221e9c03501620f4a044c08902fe000a203c5bd0f49022684e80772112106c80c8625077e000c0328705207a0444291840707fa42c4428863f113e1f54044925e8e0b05cc00146b78c6e195e33085f28bef0f1434e91ec881700e481591850bf1101e1df865682d31e44426400380ee3ccc0b4820d2112000c02c8ecb2139035e45881508007102c0b48f3300ee0834844800300e622dc858872d1b1e40f4292916d05ba497c3eb883311761c12001c407203201dc84e8625077e3ccc20f80d70a2e0ff442788b50f7e212c45f87ad109a23044208169041a422483c86b700de01ac2fb853b1fb2020417b800304b609c48fc80e88d6f01dc7998169041a422445b81710a75101e03b909d0c4a0efc799841f01ae145c1fe884b117e21d43d6884d118221040b4820d211241e4321802b089a17e40409095078a17dc45b90b10a761cb417a800d0ab207f42ef84ef04de101a2fbcf33002201ac2fb886081af01dc7998169041a42240ba80d685ef) (ReplayFast.packedGroup 6 0x43c485c806b04de07f410082f105e6177c459c1f303e20b0c11b83609127222c878484f805203f42ec45d58f9e4692112d145001e3dcc78c82252172082c103802d228243c4888888b111a18d480590710baa089c12180e300e644dc0488239109a2144408887305c61764080913f07720a240fb884f0ca60ce42fa829f03c9213e04887250e92451c29191f50ab244a42778485087e0f9a048c00f1ee6103420c84150121176602a884e8bab003c7b98225217243c410385d9222108962ea8225222117560078f73041a43c48a08249847e1752112cf1921e2092411f81f1171a177c2f082b701c61c0400c81ff044a0bcc1b0484f84721f3e8c3808084930b0c12447998c3207ca383c03b0826078c57091c08d5f15ac29c465f827e45622eac60f03e1172601d8607092e0a9c424879f03c5125e27c83d486472094191400f801e43c2124c24903d9024689f91290c1a214a02ec523082e0ff2018c61b03e5003e048900b02f240d4032800f081a00c432f808f2252010401e90b91f62074c04984270822450489b916d080a01e40b3832f20e2444402d82a7092d00c689f800f00ca10b42109141012e44a2007c5c5228a0194048900b001e44dc02e8239094a213c8e985d51f62024c018913f01fe03a412d81fd05ba1722018c0650cbe44a40bc90350baa3ec40188091201617148a2800f226e08e4426881109f202241ea91410bea18d4354c4450ca9197e0218441011d1756048900b0b8a4514007913704722134408806502f240d401e808f0baa111422091410fae44a22eac0650b8a451489f865f012e175232fc6a90b931724048900b0b8a45140079137047221448e78179206a044432f46a980ca00f4047800f05ba080c31a84468cbf01742918150801f17148a28065001e3ec401e808f087a10ec8a086a9227d003e8b682dd00ca05e481a80912016024c018865f087610140478517008601040b39129217241c41de81d300b6044400781508cbf17148a2913f0f9e10f42eac6a92281145603385148a3f115c291851b8f3221420b4c111012600c41df816908ad125e01c83bd0222231c437425980ce1fda048c4970122018478c851b2172010412c826f0bbe07f40f881f3052608f411b8361074603da28dc2090cbd102e31687f2812301840bc90350122450404b91290072102c02090b90c0e05fc88882a703c61fcc316886f0b91102e030808f081a147a04bc0430886023a048c49702e617540bc90350e82102c89480610086023c21b9137077e103428d8fb1006241c429d811108ae017c291884d10a2255c3c891cf04de024404b451f8a3e197e44591408bab187c12c451f8a3e1acc89f451f8a3e44dc030843b011d147e312851f20d2115c2e4c17320e1147e2fd883f11261f5c8e090350e8205f4888451b80c2026428d86a72289146e13980f4893b11a4522449782fe4442233c4970ade1272231c5230c560b94094426d95ae2b6c2a08ad0840b09f431d8204801709f400541558a46234204bc1fd01e20b740d28154812b019404b809511223f5a04ac097012a10341368fdd0c5205cc7de805f0a46115c42891cf00ca05e40bf8fb51fa6497c16e82e5040618fc7f0426d877e0194206863b04060b740bc81731f6a3ef402f852324be473c42884570baa18941368fdb08863f5222bc05f21a90b8636b85f282531cc438340978d5e019431a820305ba0254221840d000605e40bf817305c203fc04b84a100ba04a4905903722f64042094c40d0006128402e84670006134425090ad0a362134428881105c626bc2ad409780ca18d410182dd0402110c21e840d2126405c843903b20ee0ef401c84f90e7e016c367826711663f7c851851f0252197c04b846308ae37ba170c6af00ca05cc17080030942172490590dc88cf40e480a8467117d172600182e1094205cc562851b8a461aac82044678a4640e2170c17302fe05e404a86af00ca110c21e8003210e3e247ef920b20ed04a67c181111d923b1476382dd11660b8428d830306c60674094846108ce033c12690a0825300e427c83d1213a21142e4862d0ad204a43f181969f13405c84984f90e7e42bc5648ac30e861442357c17f0d5d3e1623086888697200c1a546af9f12408402e800309420fbc04a840d088e010c8b58f8520f6404c31291a510a20b8c357907d0c2612441f684ef02e642d42ac517b8a4622fe45f83f8a2d740847c48003094205cc86ecac5216b148c81b50b38d5241fa81fc29305a53e26032817920420fbc3678003012a103422381731f12437280dc63f04013e2602e84a1215a21448e78f89211640fc80d852324be0b7417282030c7e42ca7c4c4a101fe132c35786a9216a41047c484910a46383286ec6cf09422b14291903f0d524102810d0dd204241da8b4c27706c1454611185f29fbf22447ef50dd80ca4374448909ea1bb0194367800320421aa485150b18dd61ba41f650afa0760b8456250ad80ba08e41fc8523208142ae28483eca14f179c344502180ca224280fc2e12075404e3a0872d20e61c14841500d8c5e48a24d7c725000626bc268855709ee13e4809901f0e62182c4579020935f148c468900d0c6226bc32950a589f2156284ec55d23160f4284ac60b0c6242263a18652a0f30e941b0505185c6214281ed20d0a4240f2822c59b0ec5)) (q (ReplayFast.packedGroup 6 0x45ee33086110d11442616e8315226e4422894c59b070e16ec1d287690eea1ddc33e9128a2d71b8c8b5516f8c2622728b5c387228f166c3b3514588a611b28a0c13f0a1d06ce1cb85b5029a1bf40d982eb227f207c3f451378c7607fa894c63718650476273811ca22316dc07281b2a1e3093c30a81f2a1bb04dc16b50d589c614da85cc453095940d60358024847708ec1b0829d0bc640d2410c2651016208285ac879095942be31e8402a15b0d6c12850a389c6142a843c35704a141e62b28472a0e340ec2375041824e066281dc85b0fbd40e622f857ea06b17b43445021914212a280bc60f03dd404e0388404a00302c406d81b12002402e3e387ea9fc313e42ae82e30072211424b4fdf89f200e48c683d49fbb183c02081f0905710f441548258c0a0aa441241a1808a051c0c481a10afd044e03481129faf045414e420580d608127eac7f523b23b2676480849f9b20241314fc9875617043ba4fbd8b761dd2628c06d0fa51e6e317879a8e6700ac8e59195011113f627e8c50859b1ccc45e409f8026027c16681f280f3003c03c800b80d6002a0a9c5e902a53ed60158429092d3ec630c81ee9f13186c02781f09ee7011c0f84ec58c1a490a459c61b1d891976025865c8bb70d841fcc6bf05390fae0229218864308043d9820285e701241f3400f801e43c2141c61b009e0fb2112c29d0bc607ca007c22500f209c431d882900f209c431d8201002207fc0078f731e320a0c8a0820d0416444485c82f305e222ca141c00f1ee601e478c906d0506444410390b903e207cc11e823702970a4c83c40e7a34a0fe407385db02950a0e1968288844b01e4138863b20160a0c8a0920b00e607fc89b82251f121ec424083eb20da1c94190832f22210c8616e8321075a0a221f5c82900f108960078f73081a10541128654850701e431d900b001e3dcc1418f89081a107c1f591369f13003c7b980551f063ec47c490b9005a02127c4c00f1ee608fc02381f10c36141c894428380f209c431d8f19050642e410081ff00221a841d285e10cce07c40f9823d233d0a0e03c82710c7617f414191111f1244dc4118073110e21b27c4d1d9112e003c7b9841f0e8247021dac5ed0bc21bda141c7af10e6003c7b9802d0e52089c03c82710c763c640ff82f305e21a841418667076a0d827c1c02900aa47f2764c00700013b16027889c9bdf11dc2bf4489891245ba03cd14500f21a9c8a04ae18c0e41ac8298461044e46e24d7c60d087e214a4abc04d1f99214e024885291a31384449c47310b620ba32ec60f058e07ca03cc07921e11816154860481c701c43fb407f8c0e41aa03cc00f1ee601e47d8807f227e040c071842f0cba290a302c60503c501fe0078f73112601fc89488c78c1a18d424e43d38f02316a03fc00f1ee601e47d8802911a2038c928807e81231ed4042407f812242e4303865d001e3dcc03c8fb10052234407191f500fe451c3d7860b10e61954829863307a6255c89b465d812242e432e88c7227d1976206800f1ee601e47d8802911a2038c8a2810301061ebc40889af0cba44a24d7c6071f91231e20688c6812318d43078655012244fc57088c7801e3dcc03c8fb1087244dc4ab80fd118d255e8a28629001e3dcc03c8fb10052038c8c784a5118d02464ab9129001e3dcc03c8fb101c612c4048495795c2183c03c8fb101c645140078f730c6a127489f81031486197621a9137081718a4205449d887e1952205c0290206127c8c7424988b219a2121c293060d02462338103093901fe0078f730052021403f840d082a03f489b8243201501e60078f7300f2009c0168249217101e620591110cba23440719145001e3dcc31a888b2016024404287ad0f6241a42408239226e10e403c916d113e195439282dd2172182c18f82a9228d024631a840d0122196444f8655226e1c9485c85f50c1645b48a382dd0552078c412c825063d23460078f7300aa231e445900a912726bc2148224881705ec81a83b90516224c11f90b9044e003c7b9802b01c6231c0888749228e181427d82ad20a6102c09548c7801e3dcc02b865d01c6451403c8659226e10343148085117f461c22b4091801e3dcc0488415009244a232ed13f0d564512161c1b500d246a2121c06d0fed0896306912881c745140078f731e32089400882c3228237bc32e8fb1008e42e410390f1222218d407183b504860a2a32ed0f10586450401380110cb9224e0ba90708cbb003c7b9888b188e402c12d8055012603f432e913701021eb43dd88c68587009c0088013001e3dcc10590f12172013c0258047225240d47d8842b058644dc0078f73109e402c13780f4858717ec0078f730856082c85c90f1041a444478c88bf0c82402c071805501fa08f4161808103de1ebc30c8811242e451a112d145001e3dcc78c82251f62224c46890b91bde4504106841f222243c44ab91369bdf234485c8ae18c1e26be206800f1ee6107489b86330ca923460078f73081a082c8a088d1226e01cc3fb48d1801e10747b94893801e3dcc0148f19112644dc45f900b00aa03f404087ad0f7623448a0820d0416444487890b912af01cc32080e3047a0b0c0f648d1801e3dcc07e809300aa01cc623825b118f03a42518843227d22fe03690f104de1ae2449c00f1ee63c64427900b11264504106820b2222) (q (ReplayFast.packedGroup 6 0x296e2508a5a81f7063c0c5806b01f54a760309182a53715dc1ac8776a5333b8424f8edea52f3b9420f8edea52b01cc35c52938aee15ec948c0730c82363c93a4f119da2082c7884a5b9436296c0598ab8a51f45245114e958afa15dc2b8857b1d2a2bfc24f8e92a51b0624945c18b03a14a26330863b06b20d743048e81201a46743878306a50f1c4c29a4e6b805605ec73552858e8e22ba601c3ff1ce201ac74680fd00ca39625dbcbb701be300a941d285084e4a0a942cefb08363bfa941c4111e093f16309804308823f12940c3c70aee15c42bd817902e605fc2868ea70a6e3ad47778ef109f249fe29189f2a4fb03747345275916e49d293bc32f02ce1c5c18352238cc2488a52bc18d031e0f140218024948b2aac50c80b314ad28ee5078a45016628ea938c8110f22048c1e852698dae1b1a740c60906ba15ec330900d0be61d243a386c69cef1b5c3b34e759cea39dc7408e6b00b213e428d52678f0629c2931c35306ba405c931804b05ad48861a9835d0c6a194c80b926304061b94025832905ad47d601680291cdd46260259220a14b01648c48600a05723fc2a088fa9d9310a420e8efa8caf106c72f40878c26120c043462380b20ff2168c2d1028d187e330919c87ff014473883ff1dca429476c874124d23964014820d08623b243d791d9102221cc44b861f078a0f1c76e8edf0c4a40aa30fc74124ce3b742fd91f52056188c775861f0c423bb430886bb0cae3ba2933c18d031e499c012526987fe3b948528ed900a249a49388741031a063c01283c5078e3b7476f85fb02f205cc7518eb30a463f7a938c043008200fc76e8ebf1d4608242e45269884e49dc93e50a5a4d20ffc7728051214a49f40ba8eb3031a063c0bf8025078a0f1c76f844b0a4626f2934d0a502ea06342bb818f24a20092852c3ff1dca39c42bb857b116e3bb493f8eb30a724294206841b080a3b7a852c5250e5a49c4852817f1cb14296934818d031e082c75f8b9100963b747518fb523164292938d26924e2188a93fc18d0aee15ec0c582f585ea05ac6c78534a4fb1034213842d24f73b7477092798c263f1293bc0431db949c60138895112e20448ec92711d92396293ac53910d949ce33087768c47188c396864aa4e3010c01f8edd0fae3a8a937c7cf110149a62fd85fd1dba013c75f5267809e013475f88b11d45495602c80571dbe363c7594fc589060fa21ffce710afa06342b8818f07fe00941e28edd1f8a3b8424a84691dc215dc2b885d30b9a27427e2ce71031e06341ff8025123601443048fc4a3ab1d1c3294fd580b2081c0424fc58caa194c1e38edf088a396402c83c51dba104401a818f031611ac04080fd01e63a3265ac3c71dbe0f1476e85770ae215ec3a487471dd6142c776853509ee14844f94c1f8dc61d9a48dc18d031e49521ffc051002e0ffa235c4290f5e1eb44089069242a180477587431dd90ffe304857706b218d4329918307fe19847e285f287ff0d7c1ac827f040101461af835304aa246c7738e7100a23b740218e5907fe103420e843119690ffe0218e59009a3a8c0278ebf0456009c0c485770af611ac105820707fe3b9476c88b7111a18d477685391d66080c2928b1319ae049c1938c8c88d73f540f043ff808639640278ebf009a15c42bd83df0a1e307c10582071dca3b6431a91d480a339c4773891b004e15f40c485710af60f342ff846b093601441158ebf0082012c72c8ea30a1a10a47da84f910922d9c6f687b5015a020402c80571dbe3acc44883ff02ce080a65ad2691dc901462b8857d079a126c7388ee708d6246c1a9835f04aa01440258ea3079a15c42bd926680a315c42be83cd093639c4773846b12360d4c1af8255196a01440bd8e591d7e11ac76c8207184149a63fb8ede996b3afc01f8ea3196a0a9c0bf8ed8996b0d4c1ae9268961f295c58780af196949b68c18e98a4d710340005269991205fc16952678a1a13e46625265a4ca013c0218e56a4cb39740208ec2a4c3015c92f491b86a60d7c12a857d031a15c40c78ee71ce2246c93092650935498675f822b031a063c930846b1dba49961e28024923739c4773835306be09542be818d031215c40c78b91004a126c76e846b12ba246c05688f2a4c706340c781f10bca0092930c18d031e2574012525d8e261dd2802c5a10706401228dc5210a36483292dc0b3032d49461e583c70a6d12ce25985850166065c81d9250a4b3184c308850a9073207c41c52578cca15fa910c2d12441494e110827ea4a31614239524f8dbe1bbc2f9524d8bd2177c37b524b889e1124319886ca48b162491a524380fa0432920c61712ae227491dc0c3034508d62bc85750a7108c611a833f046148d61b980ad032d48ce26e8466a46342ec2148f36a45f168c371922b87121d9a8c6c5a92319489e09b82d8a44318640fa42b586920ad290cc3a9242f1c4c909c5bd0ee94846270882ca3cf1c848f3520f82721432903c5bb24030ea43bb51fd8b361da28fdc80704b947e630c81f0a3db1b3415951eb86fa1da28f4c06b03f9479e0b38306a3cb205415851e38b7a3eca8f0c61503e1477e3618fd6a3bb026c3ff822ea3b7470c13151d780de07f28e9c61503dd473e38a8774a3871fb440651bb86920ac28dcc215046546361c4876888e7114c23951878dca1d9a8c2c611010d) (ReplayFast.packedGroup 6 0xcc07d8e6305a20384780843b1e0e18942fd840d031a0d4c1ae818f1d5a00e424b883f20d2115c75e8063004a17940f9817705ad0b46019800f1e1a03ec731843b1e0e038478085fb081a2e3c77b8741068a3ab47ef85210a463c64166c4551d7903ee07d8f07078e109207dc0e100ea190c01983ef089503860078f0d01c2003c786803308663c1c2208e6300b210fc7878625081a06342bb85710af6063c07d8ecf1722013c30d82cd1d5a0b44106806b00de3bdc74c8ebd0a6e2d6429181691e2e143c27d89ee85a3003c78680330882398c07d8ecf031e06345c8802908663c1c02c843f1e1e189420680850f5a41a422b806f1d790b3607d8ecf009e003c78680330882398c01484331e0e016421f8f0f081a06340c482cd010a476444b88851e2e142416842cd8c36013c0078f0d00661104731843f1e1e08340f982c71ded03ee0078f0d00661104731802901f63ab4026800f1e1a00cc2208e63005210fc787820b0bfa10cc783849d059a3c5a24ec0fb1d5a003c78680330882398c21f8f0f041617f42198f07031a0624284814705963bdc3a088bc81f7003c78680330882398c21f8f0f041617f42198f0700b2189420691cb117a1eb439b87410e5a41a478b8ef71e32188c28b91d081c303ec73e407f8c663b12019c07f006601cc0328f07083a398a03fc03300d63a6424e8e6301c201fc780800f1e1a03ec73e80fd14851276032803281c300cc0708603093a3c3a301c07f1e0200cc00885710af6082c1068ecf1dee186c0f98b592542227224ec07f1e02003c786857706b2183424e80ff8c5e18c43bc407f806601fc070c0651cc501fe03f83cd006615dc2b8857b00e601bc7838ebd01c23bdc0bd85371d5a143429184f91bf90386070820d040e3c3c44f8ece81c301fc019806f1d7a01cc78385770af6148c29b8c5480ff01fc2148e6280ff00cc03384111e0d00ce0708f0f00663c04213807f1cfa038478780331e0203fc8c18e99012617ec01a83bd0ae215f424d835f06a606243018e6301fa291450c88eb04ae012c0f38ead14f2049c09083d500aa3cca301c0ff00663c042b8857d00fe126c73e835f06a606242bd803f00821434756825709f22d6c6f680b3197103fe8c180331e020384787818d031e3a6407f84131e0e0f1c01240ff80fe39f40c6818f22e203f40478e62806706340c783c5004a01fc73e818f031a2e4476780e11e1e0624021804d1cc63ab410580ff07c6460c74c843100aa03f4049803303a63e0c4768a19155e1ebc091879081ff010c731835f00fe0d4c0c7818d1722095c73e80e11e1e06248c18e9901fa10c4522409194a202cc53d407f81c23c3c03f8f070fa61a9c78a407f81c23c3c0078f0d01f63c042fd8189031e3b9c07f860308c202440648227047e3b3c01d807f10921e7c829820b0d36398a048c0ff001e3c3407d8f010bf6009c01e804720d6398c767884900b2082c048460381fe003c78680fb1e0206240c780cb007a011c0228e631d9e3ab402c820b0e6503ee02480fa81ff003c786841f0826398c780803d01f712148d640e1801e3c3407f88431e0e063c0c580fb01c23c04306849d0c5e3c5425280f31d3103860078f0d0afa15c41e680e081f7003c78680ff01f6398c4218f070aee0d642b8857b135e3c0420a91831d32129478a862f0cb21954305860f0eea3c5c767850b0e8e13dc77b820718a503fe773800f1e1a03ec73188431e0e06340c784d909ba03fc4d78f01082a26d401280c5039e0a2a07fc57d0ae2231c24d40fb8afa15c434d809701c3126c26c400f801e03fc0328a56801f03fc1e2800f1cfa01242128ee70c063a647318055020203ec767802d1e0e128420c80e11dee1754073c6290c563c5478c827105ed03867318f070832180c74c84a11dce040407d8ecf005a062c103918f0c523c541388b95185603840734425831a063c039802481ff12c42b8857d0926003c73e8189031e03fc207c03d019503fe78080ff1e0e103c3018e99094212c4731810108922ab207fc4b10ae215f42498f010c063a6407d8ecf001e39f407f91ad044e00f47318101084a01543dd820b040e3c3c3de8ef68f77181c01d919920a5180e0359182894709cc07b40ff8afa06242b8818f019e0324024849281f7003c73e80470312063c773823f019100061068000801f02940078e99031e062c035805101d309bc07840b584de03ea007c00f1cc603fc258857d0ae2029424c806514ae014478085c508d23c542518ab8801f03fc258857d0ae2029424c835f06a6062400783ff04aa01cc52d8f06801f00a402a80ff012612c42be8571014a12640078ef70f763c5425180e910221edc57e8c23041a3c3c62e8f01077a11a421289c720d602d405b860324e2089c78b91891d593176430840d086a17647834c23896215f42b880a5093206340c78c5d08d23c044308b91081a01cc2058f0695fb02941af83530312095c767820718ba2bf40598c228f7700a407f8093085e039e13880550d9e4a540378f071d7a0efc25080810f5e1eb483487bb01cd1ef644686350aee15ec0399274801f03fc01485770af6003c78a92911e0e10642ec400f80aa0354217863b04e2003494a82f71d7a3c1c937800e81d321343de8055094603a412d92951e0e106411c52a1858e143a94fc40d0101))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc367877880b703a403180e11cae39840e9806300b602d4728405b80c605dc72a805b0d9e1a9c732405b80b6004403980891cbe195c727862502d205ec72940e181d205dc0be80f901c2004403581a1047203f40448e7a847303a40bb817d01f203840398f05083a01ac0d08ecd005a17640c18f1081c303a40bb817d01f23b3401680570aee15ec45b8f130a72038411c87ad0102103420e84051e0908e6834860111223c12070c0e902ee05f407c818901c2068407e81011cf63c2c123848b019d05de0c685770af6062c037845505e903e610580e901f210c40bb801100921b3c7378f1104724a4c7634239909e0384744417780ae082c03180e901f205dc750802b078a10c42be818d0aee15c42bd818f084a00947ec806b0c4a068422b88550f6a020407e80891cdd05de30983c5086215f40c685770ae215ec0c7804d084a00947ec806f0c4a3ac4291845710a20b8c0bb916f07da120c226417789de14242ac87371da503e61058ec301f205ec75040f98862082c2be85770ae215ec3eb84f9107e211483482e301f23b5445b82f700e601ac1388fd9034208e478840f9886218043968ec70ab2363c2928eb081d3018c14880f901d205da07cce5b01f23982148c03300221b3c94d41a99d2e083474741a784821854910868e811306240c7808883433a5c1058e88830718ec138922482fb3aec1058eb082ef3bd41058ec081d3083407440f98412083472b40e99cc2081c76640e78c6a3eea070c18f031603a2044c247019101e630a824b03e1018e0b9817900c601e40bf818d0aee15ec0c7808901c21114221843d0a6e0194012817701f215ec2b8850d02fe3a7c75b84f91d660d4c1ae80e682ef15ec2b8850d02fe0d4c1ae8ea91df613e476f80e7807e039c16982a712f103e62bd85710a1a063c0c68065004a062c29189f311fe251c07c85c51116278c06e8e9481f33a8c27c8edc81cf00fc445809481c301e427940a9894a359a044c4f31d4e3ad40c685770ae215ec0c78443087a143477785371de213e429189f30116009203cc6090c6a023432a406382fe018c01e80410086009c03c80a91d6a3a9c008803d07fe171477c862100863bbc0138089084e20fc83480eb08ae3bc435c916d112209bc16e85171d1e016c92f40a98022010403a82091d623a8493285fb0e82109c7ef85170a462244763407986a60d741698ebb1d563bd47668e7b02220a9c77f86071d5606242b8857b0a1a1c2427c80f914fe2cc43fa80ad03c9018e0bf818d06a615c41ae857b031e018c7558ef51dca00fc1698ecd054e019452b80251dfe143427c897880c7018c0c6818f00ca295c01283ff078e0144223808e80c706340c7803f00c608240328a5725020092031c57d031a15dc2b8857b031e3ac4750806514ae00942868ec3078e494427c927f1fb1014624591ac807f010401940398c6e1a82019c24123c1003e0078f0d006610340708f0100723b3c01d860700a2398c222843b1e1e3c1c312803f04123bdc0bb8ebd08ae2134408849702fa3ab201fc033001e3c340288e6308763c1c2228f0f0c4a038478080391d9e181c206803f107e2044834889508ae470475e874102ee3bda01fc033001e3c340288e6308763c1c2228f0f01c23c0401c8ecf0c0e00ec206818d03120f5424b84ef1d5a00fc0a3817d053e3bdc3a0870680a3014478380e11e0200e47678607007600cc20680631d7a148c03c8fd51dee3b9c0738623109a20447da817b1d5901e6019807500a203842258f071e0200e47678607007610341a985710f5e1eb44089069242a0f543008f1709de3c6430586bb0e860b32031c03300ea0144070844b00c600e47678207111a3bda031c0511e0e01640708f0100723b3c303803b006610340b68ead092e46548e5405181c23c0401c8ecf007600cc206800f1e1a10e4787820b00a2021402880631d5a00e4767800f1e1a00cc21c8f0f0416038478086070076074c1de840d1c9a15f40c68183031215dc2bd818b0f5e204443983d520d6078c39484ef0b1613c414f836d028e06840088e7d045202c423280b301521e4414891831d32283403c816d1d7901e60d381a90bf1018e01c8ecf001e3c3401984391e1e082c0708f01081a1ccc028c05300aa49b201cc0e11e0200cc206800f1e1a00e40088027008e010402580511cc63ab40318f0708723c3c3eb807910921ed404080550d7209bc74c4079807201047318011008e01e473e40638072010473180590022011c73e802700661034031808100f303f49364063807200cc02083ef01c2112c3078f0100963ab427c8e6300b2009c20687af0f5a204483484fd0c023c5c78c8079115d00e603183450066103401c8f0f001e3c3421c8f07088a398c02c80631d5a038478084f900f215ec2b8850d0c1e0d4c0f982c91dee03ec78c86bb059b1da437940fb8e62146a03cc7250e86146c03c4063801e3c3401980391e1e111473184391e0e0384780860f081a0d4c1ae8f17242a20fc83486011e3218c403181f323aa0b5a031c033001e3c3421c8f07088a398c20680e11e023c5c90a883f20d2180478c884505c613dc32e8ef70e72156429182cc807303847808033001e3c340c685770ae215ec0c780fb1cc610ec78382d11e2e142c27b8039011605bc0128ebd24a249fa01cc00f1e1a) (ReplayFast.packedGroup 6 0xec2235c3e50b4e4902232c58f246906de2c981b688af057c0be827d01a510960d8900b0215108e2b58573083f1bac8a044198dca1d92205c27f013240d21f5c37f215a0b521aec595032d0ca60e58b4685eb0e7c54d83ab075236d45ec8d0311721fac40580db071a1a6413242d189960422166c7130e9d0b1e2c980af058b04243e087c30fca215c83c81b085230134281916e8473168c90741f58d0e30f20e9c139034506de0578196834f1b6c2f941a18b6e1dd43b8838d0d2a42d40d8419f8e22491a0bec3ab203105de023824b03e904a6308861e822b06dc1d480f681f716dc45481ac81cf00b42fe88bc81a301140cf922d07d502de08a83f8816b10ec34d40a9809a42aa041c44304b1020630891f680d300443ca405391de24e406e89b480a31c4c857400180023964034800f0102103404183ff235a014424880528107022c040c08100ca0ffa040c0690102019448d4081801e01a416280810106023a02dc60700b5020e034800f00a2019c94180528103003c03491ad031e062406486850ca901a6008803d07fd016e01d806880a73afc76e803b01cd01460c4818f0151009e03591a88003016c000802b001e020476f80b700a23b8405a802701a23ba407d83ff0106014a07dc00f016a009c02d80811dbe02dc1628edd01cf00ac0078189031e032c0648461044e092c75f860700d103460078027016a0144770805b01023b7c05b8059005606240c786292532102c8c791a51ce2040442682c501923a3440888731dba092c5708ebe810718c400e86090cc217cc3858650804f00a40138e7080d341ac8cb905280a7014c080806b1d19014e776862b00b2020c8c787ad094241a4746806900a502d60288ee1001e016c0408edf016e0004304807500560d4c2bb857108920f1405a8c031ce200a420590a51dd23bb4330862f0be6220c7758c330ba61cd434483d90e321c2c13640b5801e016c05a4051801e016c0408edf016e0004304802b01a23b74028802f1dbe01646018083214a11ac4578eec81c314dc39140d1887e49e205bc40d082a106493d4081878e109402dc01107fe012476e842900220ffc0228ea3008e3afc0248edd000200ac007805b0b923b62000c08108620204000800f081a0b142148efe8103020477240b5892246b2040c00101020044024804500563b7475180b51d1a015439940b5831646a2049c6bb0be5020600080b5016e003c0c4818f019202048cb8092816f46b400040b58002009c00740a984960322049c4610916124477084231db90206015800f044e092c3948ebe804f06240c78027005e00b476e8ebf0922092c068400187fe01ac00040539d662204776400181263b7c1ff8053180600ac772841f00de000401480830f5a41a41ff806f1d66189422b40018c4a107c0158e691cda22fc04080011ce5024e03983fe811310cc93c408181063e0c73540338c721a82015c00f0066022407080e700f20ffc039808901c2039c03c83ff00d6185400881f1044e02a40f982c9058e014c60183530ae24a5c76f8e8d016a3a8c7388093094a00ac77480810cc21ebc3db87671f0a02da073cee504163afa070c0631cb102d604480a9252e3b7c77292550416189475f91a500f221546018e710f6a00a404040a99dca083476c40898c12022403c83ff003a02a431880b50cc2491c80640b59dd2022403c83ff00e63b7c070806b1d1a129405a40e1881a227a05ac62900c6022403c8e591ce200a41ff805318061752054c0a9011201e403783fe815318d4044807907fe004430481f301520cd432940a98c12022403c83ff002207cc00e835f06b20d742bd8307245201ac0ff827f0cc217cc36d86c680f3011c03c408980c6396475f82071db2016e1ac85770eee18d48068cb51d0100ce007805b015215f42b880e7025205f40198089078e01cc21a8439084a1ef477c82071da2011c24a81a6806705f409486090c6a194c05486fb250a1d0c0bb8033048200449314089825205f4784806301ce02242be80b50ae215dc2bd8aff081a02a407091f501f505f631a86cf04e20074037928903fd03ee02a8e7f1e3603f43e7920c81c3182431a865301ce103405a857d0aee15c42bd80330482012c070801103de482c101832915fe3c2478d8eaf1e063be402a84f901f504a60d086090c6a194c39280e7081a02d4054817d00660904025804701c2004401381ef0406069c194846120aa498c21c87431cea074c7478e9d1d263a4474186270a4204a20e9c05501fa213c0408ea91df61ebc27c8fca82fb182431a865301ce02d405481d3250a05f4039923882fb1034031857d0aee15c42bd808902f9074e34a857706b21de2044c189048e02240678049091611220d0c63505ba07fc138929a82fb05f41038e891fb2213c737417d9d1e3bc44278e7282ef3b4478d8207250a3be2054c60901524a140b4c3590aee1dd2054c0630aee0d640548e5500de115490587788153018c72d86090c6a194c05a8e5106a615dc1ae857b029205a416e830d05ca45b410181ff1cce397c29b801104e21d0c29180331cca0b540544169829218d403180b51ca215dc2bd816922da07fc72f853704e2148c73284a51b3d05a60a486090c6a194c1ac835d01f31c5418340e982920602070c04f0065016e007805b01d200cc008857706b2)) (q (ReplayFast.packedGroup 6 0x163c0568cd89097170472a817d22e6212a189c31306fe3b9c77781f51d9a3bc626d8e0f217d3b3694583a922ca0a5c0e88ecd01a53bbe3c08ee89ddb1e145c24eeb815e453a774c7851c953b9e3d081d09dcb13040844ee186ae095a76fc8350fca22ba76ecc1b115e38e276cc369036d3b562c781969da70e4c4574ed182ca100429d4791975623543c84ecf8ada15e424d411d827e0a5408e4c5d98ba2dfa766cfc90d3e09cc2df87229d8f4a343d94ec5843e0d82761c37f03d21ba416a4cb9818e32e275dcaef01b62c8275ac17905b13ace0f486e905b13a868bc87ea9cb31f244024e4f8f7a22e47184bef97de30141f88c1298bb1c1c66f48bd97561c1c57748559d42327a08ec157023920fe8aa81ae8f9f2e6c3de8c7088af2bbc3de8b7e880f138c8e641a78f02269448d87cf034e32bc3398407074a20fc68684570d3a1dec6f287151cb61d4c327919c88af1e043e7891b080e069c6578673107e343422b83a5134a3ab438a87a50ae615dc62e483f8526180c6ef8215043a1f9c40487bd17c6034c0af869502fa03541304627873206c2203c9a51b0a189c1d484070d3e1a743bd8de51cb620fc37485f2880f361431383a90ee6361431381a7195e19cc37d80d317c60e5c75684071bbe16d40a681af0fce1fa410e881f1d69189e0d38caf0ce6343410a8395043a202431388551f922f8a42ac39501b60972313c1a7195e19cc6868215043a2024313869504c61d4606f8dd08c4f19cc6868215043a1f9c75680d30e262f8c42a8dde843b0dd43ed88010e0e08cc3138b51014a371c1c081371971069e10e8be3034e1d4472787b28ea30a4c3018ddf0b6a343406d839903621fac40582650d3237420d3c21d17c636141cb8eb307523aec34a869f0d3a39646e885b701ba13040d887eb114212bc1f789a5084a1dec03a8de5034e193c72d85f2834f1d4445e81a69cb31a744d28e591d593aee75983a9043a3aec3b94ebd831a0a548b24ebb97c6374406e8d85072e16dc0d887e9103e1bec1d492010aee16f48b28ddf051a05341774eb39b0a08745f18d0d1d66374275bc25d1d6b0d241774eb381b60e5c34c88b91d631fac4058264843b0dfc758829308ae087272cce59033d3ac63d080d30d3e26940c583ab22ca0a5c34e85f31cb23ab2737c0ef1cdd3abe0f3813b05b11e861d585c10f42034a756c77b1bc905060a0923a9d1b0a4c0c48381026e0864169861918a607c43d280471d193aae0eb82d28f7b036c1cc87bc9cff057c73f8200843b0e940c5815f06c205f410e806b01e93aa640187de9d4f1f947474ea381aa05f2750c70716810c4e750831318ed3a8618e83111b593a7e59081b71a3119de33b80b11f293a76861875b218d3a6603782009d2b03d40be4e8f97aa36842db8bd5184606c2746c56b03453a1e42d888086270c4c61f4e818702086409b81a305a6030c8fc479197561e446684e7f80d605f273ec6991809394e2ef88288f43081472987a09ceb084c1b0435f86b60d441af8c2a9ce7130408548bd889622f42264e7186b60d4416a4e6f81da0092736c44d0906112a62ec29303f239b47338c5d0c9e1d42736c6e90db6317662e8c2a9cd7334406e8baa9ccf0a5c3634e6592ca17ca731c6731991396e14b86db0fa12de62c68b78880f1c4c2034e598dd220fa72bc295004939562e08e5382ba06ea727c18903a137f62e08dfc9c9b459414b85f29bfb05b40dd491b92361f3a6f6c8b90732476a6c7c8c50eb933f642b87c29973169c0d14cb5827e1ada442c71f110931761c081d098ab2e5413f4c5387521c7c38d8c2ba2a20d82611cda101ba2f52601c393071e2f525c8c39117211e461c98790916f01ac45b4b9580d6080a5c8c38f19f92e3e0ba817c96b70a5c1b04b5996f206dc70b4aff9a6a036c60c4afd8bc6177c3914ae1985a319c45c8b9a94b70d8410f85f2856f0dfc15b4a439486348c06e8bb894af317c0db8b009487036c06f8c048d271a4c63349ef985a317c6338c7108a6037c25b85b30959271e8aa83b0937701241f6491b8f02246a4bcc48b09b5246e3bd83351bc923ae227844700ce21b2463c06503f922fe7e4920501a522f61ed84da915f03742db81b0912f3f2401c80d2856f094415b8360912317041d587788287050c0d1488d8f4a222e34f85f2910b1c6c2f94881896e11ca313c6770c4d215606d87bc909f02c4084484d843e092241fc7550e9e193c0cf47cf8f5e35e23dec5b503611ede2d387b68f771a7412447b7870a031c0bd81a28f5f1e046a6479181ba06c239bc14d0e6716d40d744938af2124a396c13f0a211c1e2ca92348d730f6c30e46b787b2144232ec1f90be5195e1ad82568ca3094c12b821b0511189e05882328c4704dc1c081a2813f063c04f46218732400227ec5a509f912ce1b984b288c71044231461f884e3a1a235c61708d5180e1d291e68c03138c90742198702437202ec05f00b907560ea82188bf30dcc2784419870610621aec37706b902d603380b48bb310a490a42c18e5a444a0bbc61502ed02de16080b68153185c05445d586fa47f22e4c5a9245515f622189ba8ab301cc202451b83120e243b586810cf615fc27485f28a130e7c7d986b70ee913f6241847723361da227dd1bb045913c62c9925a894b164c8bb925a893b16ec8e3449786ce) (q (ReplayFast.packedGroup 6 0x27e04f80f09caf290c77b42f786fe0b6416b81e71cad07f668682f703fa47a46c2806f066a379478a8ddf0dfa1e845f180db029a3f3a182d23d0609394603e81a71b750c16107837f05124a5480082932016486c18283070c7e080400e806b00ca1c5472890ad20d5394638a8f25216a3942792c71505260dfc7628361110a08dc7388617216a3c8403e844b1e4942d63bd8afe9e4b1dec7034f219e423c941048f26a15b07a430582d49ca306a47284305a00201bc18286cf0a0942ae31f806b0401402e149837f185a42943498b9b0732221c0b087eb1016099412e86950426402c7d950a59f92034c22a800b02f941b63bd86991c6d41ae329906d0c621dca82ac77b183140d62228658a03713b42bf50198a4212ba082c35d229a04127efc6fb0e9d3ed62908fee9ea71dec63b4ee98ef634d2755c75b1ea539163bd8dac9043080431f8173060d1fe627692568fdb13046e8420f9f0a379c1988fdf18363e146f3837f041e0e6c1dd82811a6e036c1cc829318f2221c72387bd0fd6202c132825d0d4a084c0158360841f3e146f3837f041e0cf61cf83ba841f3f7c63c8f851bce0dfc140839f183636bc1cb8d3701b620841a4828d067a0974722880d0fb21fe43f681ab2032072416f8e4b170e191c7748eab041d208606d83971042392c80c87eb10163ed4132501981b61ef40d88e470b564972410c397062a06cc72385bd0eea1ddc37d869510420ba2805c57706c1400689b85270ee53f7e7c281c31bcd3f66032901a9fab01941014fcba27e0bba325c40d0c953ed634c8e389f0b0eb40004829875220a27c1c7151f913cce0a4817c9e3703041274f1981a61a5413141438b46050a78ac527104607f4037853a9e2303742db84249e17034c6fe869501aa098a77dc8af1c6d180e09b83830c053b765d5846518193a367049243097638e24fac6eb027e0b624e8c4651c81195e1bf865705a5223603a81808c0716a491381a304961daa000c0010c0622341c186e5066a10643b3856b0b4a48044e8847d0ea9274637283830ece16942b5920109b60ea43ba87130d3a16042b684190b92401419a8eaf0d063b740cf8f0b13ea27f44e889e5030a0da426084e1015e06dc22985b31cf23a2a446c60300020cd43c083a9111a0a4c7468715060e057c0e8488d8f0236bc1c7888d070204dc78a8ce71e2238e426081bd1df6306a78ac88d026e0e043c08daf071e180c65c81bd1c4a306c71c88af01ba114c25b85b70fd61f1c4508109095a029434a81a30ad64802446c7811b5e0e3c3018001170e0da478a888d106e0ec41888c78911b339c0568a07066a1f6c4008ecd036e119491a8e251c82160437584230a22143c16c861b09ca075c118822d0cd6084c3dd819f11193c5e34f87a49e2b1e043018a070002074477ac3a91d7a0cd478a86e91d663abc77a4f158752062c726c0d310531a7c34e8e4c8c07000419a878110520a4c30186e507063c4e38a91c90ecd180e69b83a50c061c541c88e47060e057c60d80db0f7a1fac4058b9184ca1a548e24829800220a45c88f0f8dca17225c8c829026e0e045c880010f0234dc7878ce706ce085478881bd1836036c72287c10ffe042435891b89e23029405881a30b4e3892787c13707020cd465c8eb31e1e1a242f381fe9e1f1e0409b83811972389469b81bd1836036c2658daf17220cd478886eb1c823c3c0528109058a1f04352880704c93c3e1c081a322c215ac7874f11940e0864757835b052a45841448c7901760c44012806b1fc53c3e7598a0706ae087c0cf91370ef122fe3358232905320a40008419117e0742786c2d905ae18541aa92730d193c2e492819f0ee21d34733862f0be53b7612580cb05aa00841aa819f0ee920a60008781170e20a467380ad03a234dc1b48edc90531e0469b8b8706d220a40528b8703a23b760698fc90d2a1c4c7238e3901be13042d981090f821f0c33c87db095a15840cb482997221e045c38369140e3c3477487d90fca3b740698fc91e1618dc4144f0d8f02281c19a8eb303a23c2e0698fc9033e3c0e10f866122c13ba608f813f032a163c7204e8d852606241c083a106c21ecc1938a0704ee3a32000cf0305260004193813707020b4c3c08ee90b52068c03c918c9cfb39f45dc4f039dde000409b81bd070216a478181a29e131dcc2de87229e07300c0528f030f0a38dc783c4c11df53c0e3c28c189c3b132c70e4efb915e037475042c58996162c1624ef781ee3f8a753c1091d4e1f02776c73b1fe5391606d91fa80031e040008e451dd20a4c1c181d10742062c0af836104ea05f2722c0011dde0a4c1c181d1074a062c0698fc906c2199c01c4e3fa43e06da189cd3518321ef472241618f9e30b2000c7811dce0c4c77481611dda0a2c802838306120da477d87690ece19ac36f86ef00023bdc60183b10f0a20dc6728e3f0fb6119277dc5a51df53c068b98c3282c31e0477383131dd207441d483830316034c7e485c122ca1a7c34e82bb052e1d94391868302c249447264eff8df60ba277dc0cf09b6383c3c291491f210c4e3c08ee706263ba477683a9200a0e0c0e880d31f921a7c77d85bf1bfa1c8c14b86df05ad3bee06a878519ca38fc71b858f1df313044524ef781a63f242e091730a793bd67378dfc91231a7c31f88909d9b047c09f81950326) (ReplayFast.packedGroup 6 0x1b24339875ca31f1ba436d865ca31338e48bcc0dd09823a848b051558bce1a2a8a6d155229945de085917186f223228b0c397115d4556022804705b145468a4827ea29b46f4064801924a6452631d8202a28333940568b84a2270e0c8c34f739dde3ab46f34af98b3e2be20fec1fd162a02bc6644e4d8b520624726918c96d7169461e867b1d4d07f60568b6a8283169c1c081408217042c198800103f9343630a82d48adf22347b982d2821715bc1c08189021616a48c68d0d1c9b034c3308ea69a1b393400080931a1a32bc5f1821501b63bcc6e846238b52188a085ce4d0002042a86ec3a5239d2236169861905ad042e2b781bd1c9a34342b78be30732036c0498caf1bce19cc10a829f026e069c10e8dbb0f861f9c26781ab02160524446500b8d2a3eca7c2c2151de5213e25b884e9e4b0b541b081d7042608ba77bc69919a13abe2c886710eb92d662af875c8ea31a548ed456fa0163abc2b78ef707061d4480287650ece19ac2d28b591f093abe792856f81263bdc1c1856e858b036c1624e759cea3aba5acc373015a08545ac90b59d5208ca77bcef72017393480550ad8c2a4602843c09311353abe1b982d505ae075c08f8eaf032515be1cf856e8ea339343a8900b80022d423a8ce4d1dee3e140008d0d0de237642c787511f9f1fb44524f85812600046574f258002343277bce4d1ded3c6e00891bc93a31c1c4e84ef781260a7c0008de71a1a32bc2ca81a71b761d4445284bb1ba13bd65b98ef38d3237b276ac66b18790bb61cc87e5100e06c413185ab05d92d661b9846516b13af65218ee51a452de63ae86eb16f1254e4a980849d5f3aa411643058fc60c12726c093050a0de419e487b815a041234bcf231fc6081c7e8469399ce02b45c34687975602b457746038ad614322b7c285077513d605684c58fbe200c118440b8f8e0432190c5c122e50bde25b80df02110ade8a6810c84970da476a4093898a0004049409f81aa0422049c24b098a312c049809f06fe0cd40bd82b705ee1a1c12386971b8e132c6f2864716a202bc26d923f1f510bde04f837f05ee06242d4876b05760ea48b242f7898a027c1bf81d103160e9c8b282bb0ec90ade15b81d103120ea443d42b7866a379410d818b074e37448b282b709820aec34384db0e6a43a2125c4c5012607f619381fc847f0e5c21240938126131404f8321047e0a4c12581d1031645947e7423f813e131404980010642312c1bf8d85081608fc2d481bd104204dc3018be31b8e068c37286f10dde061c1cb84cb018237946ec83ed062a162c6e884db0b6e22bc229902d1de643d43f384f50ff908fe2628001013e3af410d89a506fe07443498eaf1cde37f472a82d905ee090411f80a30ade1daa349c09f031613144d286ef1c99102e262828901250c861aa824b03a20e9c144424b86fe16a409b81a3047e0b4a049c4c50126027c19084c50002027c049824b134a3af410d837f0dde3bd40c485a9026e1a4c0d1882908153bd6262821b013e0dfc0e8928b22ca0afc128867d0ebe3a9a190c60306420742753cfc901a6170431b8f008127092c26280010125092e1aa84c5013e0dfc75383a303a216a409b81a305a6092c8c64ea786ae0dfc04f87c503ea40145708355098a00046258d851d4e3bd43728de50c8e0c5492490c09deb0dfc0fa8dc7200a37642e482d516a2092c0578f9909ee3e32753d18d1ca30eac0e84d99a10e0eea15bc37f056e09442b882c90ed521ee1bf85a90b92463416582bb10f6068a262c33109892b861f682830092093a262c37f098a1fee1ce828107751a4e1bf81e71e3513160e1809f06fe07240fa84c50d262c0462f80af099604243e086498fca2b82262c09f0f8a0dfc1cf83bb03ea1fec324906b098a2fec7288c18898b0e7c04f837f03ea0eec3e287fb0c9241ac77a81c90732036c6cc8887098a191c07b84db1c1e401a262cb851c4613141894d99813e0dfc0fa8d991682132c0578ea69deb34d468c8e518c8e132c07b8a4309b6401a3fdc39f05ba40023e2c37f0dde1a0c3b246498f8a0a4c4c586488f8b0dfc372841904820b52324c37f0dca1064341867d04820b5414b87550be618c43a744c5815e132c75042c789960b1a107c377036d027e04f83a9041d084606e8dd0841f027c1cf829f041e246c7c2809f073e312c1d581d11f0a027c1cf820f053e069c6dd8d0d1ca20eac5f180db06aa0dfc41081371b8e0b4c26281d702161f143fd864904211e4e1bb916283ab07543c94ec78b7a4802037c06f08aa080c31a87529123034c1398b8e90430dfc09b8cb8813f208404f8f8511223b1c6c2489190423e1477a8be31896083c14f839711213bd604f8f851042083c75689a51de9224644887eb0f8e39446e88e7381ba39ca448c8af1ba11ece2bd85770a6d0c860c588910f660c845ca900a918f1a1406548218662027c14088c6813f208404f820f053e246a410c331013d0c16467875c83f73d0c3ad8f40813f0c147c28ef7012734344d2837f1896208479282931f9e2f8c0e880db031204dc10c8ec505a607a404f806f03f6024c183409f840218d404f80f09f9f3f3c035900b80de05f27e7c293040218fc0af83069e4b343462581ff23d218d43a880f09def0c14463c37f077503c679180f11fc52086463806505262082078c20d1fd5)))) (q (q (ReplayFast.packedGroup 6 0x422c1b089af07f2046c1a041d58d920e741dd86d3061a0a3c12d800106e21b4403d8b1515de2dcc0ec8397115e0ac440a87e880f70dc4186828f060a16540c283710eae0a3c4b18961175633444648397115e45e4003807b0fce029c3ed88c50f2e458c3ae81210cda0752182c1d9060a1c1a369c0011af22cd46478687815a19cc0a246238002188a182d1e50fb907c600081f103a20c1436880010d0d1b461d38c5d0b82034c1fc811704e606ea343c3a70436062c08e861106c21afc05b83f90236045c37c801500361e648a88181049e023c10e91ae8c47149c0ff86350bd2177c3a986f4860b0c1480045d7989614263c08c78860b07c472842b3856634fc18b8d8485670c341888d4c83e31fec0f84297911e0aca0fcc01f00363a520f8c39f2001066e37385f2828b16541bb830506b9047612a8251008e1e62077c6d50bae1b42076cc19228207c2049ce2b1dba2bba037c69d1115000614b8001012601bc1c180ed037a188c077810b9b0a029410c8be281df0a4c193819a81db0a5c0008b51134a024c657810b03a201bc0fc81751ba213040be80d501da03bc452858f0b2637646e386f1023a051401241f981260a5c0008caf16a202b44d2810b03a20e9c0378383031607e414b80930002042c0378d850516312c6578b51015a07441c1818b0a12379418a8f8b16d6033a284c3a707061b943b3914d0b4a14220fcc29303f248749278e74852f0cc414b456f81e600947f1894901ba27920dcc1b922e639ba284c4db1c1e3e420cdc19b0add0a5e085839d00de0e0c1dd829705261b4c8f587670dde1c04335857700564a6c3ba89590d3a221214bc10b073a01bc1c183bb200a07240e180931e4a0a5c84385090ece3b342b585a51f663c340fe84db08fa04ec2468755089e37dc8828eff1b591426085839d00de421c04986e50dde41ac78d8687021601bc84386e50dde14240498ead0d3e493c732892513162794784c0ad22f13ab6085839d234938ae8bc8ead16e6163c7154509873a17bc2f3869d1e12142278dc6e5019e3c6c33d924f0d3e4692843c10b00de0e741c180930eca47ac61e86ef0ad607f47d987750a7a25244c5917913c93c96085839d00de0e0c1dd86d30ece01bc1c1810b073a0eec36991eb0dbe1bbc79287008d0f2f545cd8c190d0e0c543238f9e9e4b19ac2bb802b25361dd44ac853c8da70e742b585710da63eca78dc021002e032277fc1f118313be678d91a89d5b48d47564ecd82f200fc16c4ead96822bbc8bc8b728cef19dc08445138b3e126c2bc85129bef13042678df6843345e46e841f1a2f238da037c06f03e24662037c1f1043201bc722cf831ee531760c586d301a50866085806f07420a4c0f881d1064e086400081890702269490e918f1d5907c608581f100de31742bb82711f6531761bc8b7985261c0248dc60f0ea9233e13891c4847f0e3c1d84105819a068a037c06f01260a2c0f8406f820a042c0498379066207241ce81c300de3f3c84390551c8a08fc62c48bd8c1241aa11fc0ad22f242b20d3c60f0c160b62037c0931f9e485c03781a71682308c6d085951df1069e1ba8093047e1a1c57788bd173616543ec87df0fc619cc40d8803119e08c4119875d040e0d0c1a486c9034d08fe1ba8093072e23543f387e90fb62004462881f0e0e31743398b01029a00ac48d874f047e3c9248dc6c916f101be03a8093162a2eac64f8cd106ee45843f387db1d9a01bc0c0423f8df60a3417741a79dfe1d3a082c1050002379c0498caf053e069c6dd84cf047e06f45a880ad056e1c1a11fc0011b0a2f8c6e885b701ba08fa082c0930392070c48d8fcf012623245ac8c59015a041406e90ad8ef638da48dc1c302160e740e48093242e246c7e7cdaf0d263a068c48c1a923723245ac891b1682308c43d491b872e246a5acc687180a22f426082b6923723543f387eb0fb61f1c3838e7316e523568b087371c6123265d58c9f11aa232466841f196b207c414f80011236379a5acc33103e1232e2db88c981ba130411f469181ba38da345c5ed0bce1c8a33bc7c1114a19e48a9421d87b20d020f8c8c9233223240008fcf119208740858093195e0e041d081890526487409b888d05a63a040f886911b8e011c33b421d9192466410e919711923f3c0858093053e00040de8caf0ce61a2c91381a71b76133c5ac90ad11952d666dd8ec71bbe15646e884dd07e2435a345c093000232bc3398375052a0d6c146875702160a7c15f81a71b76133c345869d05be232e26e90e48d1736145f18397030e3b1c13f8ddf01aa01ac0a681ab02d640dc3f387eb0f2e1f1c114810885bf1844345421d82163f3c1c09197031248743ab88c9012600040de8219026e32bc6c28be30d9222341698375030e0e5c339868b03ae430c1b08213043a08bc8ee87e710060b7c4658b59035d469690087730b7a18fc39151998002379a8cbc3a902153a062d38e8091933f3c1c088c9021545de89f82e6804f009c13f41f185a622340f8406180c246a27e7d1770002379c7569177021607447e783a70526057c07c4fcfa2ee00040498caf16a202b408581d1074e465c7e791a523320d448ce51a582160e9c1ad919d9caa45428ccc18b1ce93f3e0498001195e379c2ca80d51f9d465e8bb8093000232bc6f38b510e0e1f8c467859506ea) (ReplayFast.packedGroup 6 0xbbe132807b07360bbc14083b70daa1cf40ec86d1124a115c62c473d800225f422b83b28dab259444d84578e2a47143ba826b0aee0d8414d806f0e9e182c3a942ef84ca01ec1cd800107760d3c1bd845705de1b547f18697113602b477c8f8a8dab39ac36a80ad02023e2c85f80cf091619cc861445780f6000422b8aef018a1c5434b8b730e6f0c1c06e817301e1115e03d80010e6e1cf403a820701e21a5c36884568d2f09f48e240f181e21a5a39ec00110f6115c38a91c5060e09f40b98f228e6f39ac36a82070da11b5673587070fbe1f1c056800116b2043406e8d690d621b52380c1d90da319cc36842ef966a0eec1bd82ef1629115e647831b19c903c680b80f084cb070c13243b38ef635da132c07b073600041328d791a6e306c06d88871c8e1ef43f5880b0766115c725864701ee3fcc39a906b0c163fd222bd1c50d2a144a1d9c31b0626392a132c07b04ca3164590888708ae1fac4058ebb0627471434a826084cb01ec1cd83b30e02099482a888701b6393c3f5906d0625099613288870e2a471434a80f714863fdc2898e4f18261cf460245138fd60c4e405826084cb221c2ca837107360c6c1328c1906262bfc1cc851284cb221c38a91c50eea1a542b98a430f5e1a541b88265041e458c3438bfb023e1cdc60642658fb2201c130c265068609823d7c3991d62393a380c7011dd2221c697871501ee290c6918ff70e7b13047f884dd0ea610e47da4701910e34bc5dc83b306e20c6c69a8715238a1dd434a85731486348c3808e9f22c61a1c08f8d290e6f1d3c3a9821d0dce22aa380c4c10b6a1f643f28679035a148c25745138fce1fac3ed88c51016458c155875d0d4a09921d9c00119e62f1c3bd8d770002221c6b987bd0fd6202c1cc80db17210bae1038fda82c71c548e283070c76058c10041d587361cf2062cb3506362e1203dc07b0bae01ec5808c7903aa0dec61287070fb21f9461f86d3076501ee0ea8363069a0004380807b03a20acc1c585131af236bc6f3828f071e0ec441a881b018a3f2406986fb04e63ccc17540c5970e379c6d7838f076220dc3ed81b71c4a00046bc86871c82167c41d87c71c72130485f80c509ba3e2c20683d9015642ec3c2909c8a2701ec40b807b10960754380807b00020acc3d785130e6d20e626e80028a2700041c5824506a60d3c1a6920303a20d8c7b98fc901a61bec139869d1bfa05f40a4888b041e1a1c289838f106720e44194513934a371c6ec819f07c21b9c289488b8df60a3c3ec87dd1036205441989a5033e222c6ec86e70eaa1834288488b824e47b242ac6e70db201ba3d7c1d500f607443d7870090971e045a847af80020acc7b9838b1f92034c3858781134a374403784c1217e136c26e86850c9e430c35690c08e6f00043d7407b83aa00041bd83b70e6e07541db837b000201ec59a8b41162a0c34177c1d920e63ec48e98e9c80f707541bd8363109601ec64f885503b202b43ec87df0fca200c116834303863a3a03dc1c303aa0d34380837b1096096c17786c900f5212e0008c8f0e0e1f643f280011a7e070c5e391611ad120e641c83b090331b9c3aa48178f02361239bcd791b5e0c3427a470183aa0d3480046d3a2c2319a343c36f0b1e049c0ca40c58316029406280bf0212035442544f59af2339c34981d91f162e348394489872e1cda0f8c0dd1ad107560f88c7903aa175c580839d07760a0461280ad0e0e1f643ef87e5100622246338343115e0ece0e18b9a83ab07c463c81d5060b1e0462541d583860c140f88c2d187e31e40ea833d07663d4c5cd8395000230dc147921718e21f3c0a687e9103e3f7c175430583e230b463c8b010b2a000461b8371187e07541878c7703860cf41d992170f9e1f9c3ed88c514ae458c1ae811f0556049c052875d18da19ac35b85130e9e1d541f087110ca907c60ea800103e213d40e882b3060a2e1c6d78de706d20e3c1d8883710761f6c3e381b71c4a1224673869313a2064c08f86b71d19122600081570436379c50383a70316000415983611c7217040698fc91dde1a74361819f09820a7434290bf023612248bf4305800213d415981d103e2075434381571d3a474c18287ae8d0f000427a81d103e207543438157874e31740698fc904e61b0c0be815705391a1e10d83a7031600041598e9d1ee60d840698fc90d3a1c2c14e8023002a006c0cf91510d0a18548d7824e89eb07c41ce83bb050213d434981c31d0236ba27ac1f1073a0eec14081d5038613d412d868705df13d414786d315de31645b98397242e22bc1778b7e8da70a3c03d875b0da61b560ec86d08da7226c5d59217072e235466f82ef8fd21d3c0a6881f0df60bba368c0ad098a1c1a343c0010d0d13d60008d3f1682327c42a867303b213d2343cb35191e2f1c056866da2f235a20f8c1f11dcd00c60278030855f1f7440a82ae83e307c419e4623829a16d4175913f035d07c61d9900083ab1b240f881d5184a31e43438b0083ab07c436481d5193e36bc3438b4083ab00040f88fb10c461b240ea81d1056619b46bc8ce71bce0a3c0ec836d071e0ec48ba82b08cdb000415986c90da61b44182d07303b21e0465741d58d9200041ce86d3051e0c340ea8ce70d262e1c0ec836d05623e0476088171032033c40187e1046208b44e881930d621ab4109811f0006)) (q (ReplayFast.packedGroup 6 0x28160ea81d900022f540568b850636281460c8e370b0330cc26080dd0b0222925c2cec11f02033c2d28f0084cb1c54000820506fa07545ea839f0ad647ac3b3861120d6099459a8b85018a07645c7c64721150996102856b23d60df43b386110002070c132897d178e35a444284c101ba19ec45285931abd09961b980ad073e075438a82050ad647ac1be87670c2241ac335800117aa076411888050fc206dc132889b8c8e0c6c84542658e2a2814711867b1109045e08b91b4840b09940e880d3113601ec1028b8e913709947224701851e0ece1cb862284cb07540008265066e1c041d98d788e030754132832b03863f3c0ea8265066e226c19b81d50e023162636c36f0b1e410262fc185030e2bba62ec5a10a1530b61c28cb8983f0e7460dc28111110ade05782b7036d301606d842497f721e41834bd59f62474c3b24bb984ca07525c8c62f0ea51c1e1cd8706970f0a3c4624b5986fa125a5a8c24703452c8638684e90a692c061e790f48f2f08541b6879694af0dc43ae45099cb208ca109c2131c4a19d467342138ce2398a0eac1d518962c845cd839316020da41098c67115e1f9c3ed8a57103a1422590c1d5189620240ea8c4b16020da40008c371f923e0c37d8c3f071e0a3c18583b1106a206c1744a079c7e22ba4f2c3871ced27461b28c031c72306c40b88af138f0c2c4e349af940e212c4b1c38706c120ce185883283eb167c24d81f50931258630b86f6902f205c6d748c9849e198430a8688918b0dbc14b8686911f19f4341888490f7062c44787688c93007c00d80f483eb0f6426e41d5842600041bd864904360a040ea81f5160230dc6338c5f06de164c05781b70fbe216c440866b10f522fe60c8dad072e3bea324c21306f600040ea81f503862c0461b8c5f06de164c05781970c921f62447c67d1d4d07560ea8c770ef631e20eac1d504260dec19ec3370679075644781c318f23d4c19681d4911f0ee403d488b8e4247ba444c337077521ee08e876485630a3c158484b8be2008c14e47cf8d7e1f3a40ec38703e9203638b87528e0f0cb41dd44978b42307a183c453096e12b214bc127052d0c1614c83068427084c61242a18cea3a1c3ef4213860a084c0e8422d8fca1c1a109cb01015a0c146258001186e08b41d3828b101a30fc1c7830b092e20dc41d82a10f8e084c63384c1021203548ce480d860a312c7c188098f0a31da349c83506161a4a3f6c677033d19b6000866d178d1f265ea8f071b4108665f182191b0919de2d2867685470a8c6a6421184222f8a3d7c0d304e61e760af817c860b0c1458046d38fca1b4a182c1c3060a2e6c05683730f3a0d0c63380dd0982229408485810f8647ac40088be8f3b070c5cd80ad1e0e319a368c5931101097633591ea845b097463e822d0da22eaa0fec001191e2c541b781fd199206dc265914e8da33bdc06d85130da11b561be876684bb08b412e81d08cef1a04370876285c3169461e87670cf61a04170425d845a1b540568373060a0df4116800104ba2f1c67980db042a0e7c176879d0ffe46e212ec25d045a02b41b9830506fa19dc1a187af046620143e48ebc8cef2ee40568f071a4509761168a43015a09741cc8e7d180a130433b425d94860854150825d0fce1a5473e8fb30b5606c2116c22d18491cf63c28ce486970d3c18342a58dc61d8a12ec21505423f32116c1c300020a1c1168b3516422d4410a8391054a125c12e8835171e201c06a8f18854b0c641858b851f062d0212ecb51072208540008b3506da3b5c76d8497106a201c04d828f1682057c751825c845b00041168c3685471e146bb422d985a070c1168b8f01aa0a8c1c88c4a85470c2410a80ad06e60a843e1883702120ec43f642a1815a1f6c39e8563246908b60e182870459098e00880f4845b0854056837301a61a541168391072a36140af817d01aa0984404880d10021f2411986b102be3a8c084422d9f921bec0698695042a02b41b98185045a48d40c985630e7a202440e883704c603540be814902be0a8c1d8915d1b0908b610a83ab0fb21f7c40388031e1608b415082a7054a3b6c04d42a3854e0a8c1a5822c8543408c752836d054113c68dc8ea909e11f3e2d086f68f5f19ac33a8c3d1a311e763358675187a357a39ec373030a1f6c400879703261cde152822c8e0f20d424b46d595de2c8475d82151de91b4645c8cd084bb08541c8825c8d2f09cc1434693871e125a150c7d90fbe026c4018349054208b2092c121024a1e72182c001160231e46128c370b2a0dbc91a87db106e1a4c184830517361a5c625839307611a5e612830517361a4c63c8b010b2a48d43ec87e506561b4c61f430598f2070c18246938d2607540e8469380f631e45808595184a057c0be80d5114a130463341d584ca01ec63c81d517362c0461287070fbe200c3ec87e5015a22241a188af18cd07560ea877b1f0631da0eac001186e0dc4580839b03aa0a0461688870f9e1f9c3ed8a5722c61a1c08f8c6d1ea61c548e287750ea618bc3a785730dce087432a42658386099227ac21b22fe094402384578c1e07ca177c6d923550996132800105de35e45c38c1b06de115c1408ce70d26076471c80dd098204243e087c30fca200445783430459115e0008d7904ca01ec1cd83bb069e0dec27a831b1c961c5434b87371c71) (q (ReplayFast.packedGroup 6 0x2ac481b41578d3e1a7420a828b00d61db42ed82130b4e055a082c279242e08ec20a8129200201ac3b992010df61c44385856b0d7e04140abc23b082a01ac0bd81a3014a055a13cd217047610541458129045a0acc800806b03120bc434e869f0606118c0f880f104f21d3a181c415047601ac37d876d0bb6274408b88170f022f8c3808d4c85e3485c3b990c50df61c4438586a50d4e1afc62a90c3218218241af422d98962e6c61b8c25187e319c601830b045a4582094c12900d6062418187e1116a0bc48b447e18476105409484a3051601ac5218f730546212c8c68bd5040a22f4311430384761054251828b06061a444044303882a0a2c11d84a30fc201ac0c4827d06061412404c415058e3f8a3f0c4150476395c163c2c70545128e4048c4a8253105403591c5025208ec20a828b065e1c5423181f1238a221c251827d01e107c610881f11cd60c5c3f044639f62405c3a640f1882a0a2c7f687591fc61d4c078844302f205cc4158fe51f6e3efc2318fe689470cbc38a8415051608ec07b8a430eb21d4c078864d01160802094cc4b12b21e0463c85c9231a1b5c094426981ee128c13487b9236e1dca463c6090c221d322edc189118d09e63dc82790bb51a4610887850d2123ae4bc8fe8918f16a478048b78c124602448c1390915212e6728c191c6e3e1469a47ff8d3e1c8a0f8c1f1178d1a463488c188c03168c30044d780d607247b9430389ae0c0a3d7c73f1dd91e66657878119cd1d6626e8df71fd11b0e2918fe6820b06241c485a90b921b841708c2b236a02dc00f801502091afe4a48965134a262c4fe897d072605341b6883281c303841b0453d829a1e045f1448b870a16a45a8918c882b072403542ff856630fc61b830b1895098e1c48e4c84271a3c10984db1c1e439211dc1bd00d507f6333825683ab19248da41179bbe1e0472340e185fe045a035c06b214a0742049c79903e618543b2407b8026098a035c06b03aa0004049839f06f60eec03d875903860cdc19581752002086c11280e10eea1dcc2b585770d3e1a743b391eb06c226bc0fe422584361d64128824f0cd61a0c33e802700561a7c1b089af0be61b0c35f87750ad61d9a03dc06b073e024c1bd83bb000201ec0e1832b02ea08ec800821b01c21dd42bb8361008e454400d80110449011e023917f0c2a07cc1fcc013002203ca023c047235207cc00d85e30539038610d837b073e22dc23a91510eda18dc8b6801b002246d40f983610bc615ec070423b80d60e7c049837b0776070c0bf8175065601ec000853d0eea1dcc2bb85bd2002086c34f8251049e0d84806916d0406006c1fc823b091612444758df721ae41348d88f3d219a10544608bee8a7b01ac1cf809306f60eec0e1832b03aa0004800821b04a2093c335802700560d84361884b236a14f400f8015118d1c7e762803880f701ac1cf809306f62222035c06b00f62244144407b877201ae492809300d608f4120871f051201ec0e8471f80020e7c5dc91eb0eca15ac2d0861923661dd2035c7af00d60742163c31706363792035c39f177201ac3ba87730ad61ffa035c39f01260a0480080930f5e0a045dc8925103a0ba438f806a81fb0e6406d82c680d70754000820100320044032806b019603f41758aff06362f1c06d8cf285d73c8410682ea81fb281457f86471f3e03f47a64a059fa63fcc1058f208f5f024c0e1828900f71ebc03d4925924a0a24502889191220742502c925140a3f240e84a05924a0a24049871500f607424e8c0011af227446f34157902e0864336878113a101ee000807b070e055a492c3b901260e7c5dc8805900a22fe140900091371a0c3708764900b1c548e291c90fff060c8f547e183b241ca076ce6f0071024e04981d101da3f2406986370756080c5ca8e5481db024c07681d08e7b3ec48e98762840b076439e8cae836702b41c98f0681db3f2438f80d302be39fc13e817c818b062c5b5409383860e7c102837d000207545ea80c501260eec1848175066e0ba48b680ed0c461f846478bab193e39ac323828f03663fac66f88b70a751f860ea81d90fc1188e39d907a81db03b46d642e9873e0df4835860b0c121d92049c3b903aa031400081c3040a0df40498b15191e2eac64f8cd1072e0c3414791610fce1fa43ed881f0d0e336424b80ed0e560ba2049c285018a070c1cf820506fa1f8431187730eea09ac2b5857723d61d9c04983610c221afc492806e8c4707540e180c5050a1f840ec8001040a0df45ea839f0df6188c3bb869d04e61ffc5778b4116e60c3462c47ff873e1bec0e181d5018a1f8431187770c6e0764000820506fa2f540568093170a169418680cf18463dda3f0c001166a34fc056866c8c4716f42b580c503aa070c0498aef16fe2d042c0c397061a0a3c311409383aa076410291eb06fa1d9c308866b018a00045ea81c3073e02b411887ff100a1f943f086870126125c835889b117d024e0498da4818b0e7c102837d018a099619583ba818b0ee406241fd8c221afc7e186f6818b0a1406282710a0903160e1820506fa1c7c06289651cd607f42d28c3d0cf630ca062c71f050a00040e1839f040a0df413287770d3a09cc0628b3512fa2f1c2c08d68818b0e7c13287770d3a1c7c38a8001040a0df40ea8bd5038607645028aef16e6031462cc0dd1fa5) (ReplayFast.packedGroup 6 0x1c546ca497d902e2adc37d81cf0392070c7048b6317e61c543898d951c0a0e5c0a684890fce1fac3f487db1016207c9228cc10502345c06d8eb692cb3cbc2088f30924b1d6c7af909b040e43ea475c429083a43cc10390928ab31d6c7af84110ab23da2462c5b921a9142e2cb83fb0a151a6e89e84f722450b560bc85108403006434d411d86f20b541dd406b840e41f2023c7430e8e193c30786090c1a22444c58725118a23044758eb5008e073c0e488b502f225f43bf806b159e28844b28a83024e0472023c7430e8e183c32786090c1a22444c58725118a230475a863111d61dfc100839d0502073c4be892509ba011c5418acf158e26bc36684b9224926be21084f72279262e304860f0e8e262c45a82810e2a149a4c5c673039e1dfc4b2497d8a22072409e92330032023a4b2c41514c125662cf850a92931d6c35282711ee9249620a8ab291d723ac33881cf0efe105455e48eb8c621d1c307860911221d0c327860d0e4a231446088d580ca1c54101420180ca0802462c8c5213242dc3bf84290f1f00bc3c748c5840e00b487c910f08521dfc3c748c18e4a3dc47ad8f350efe00ec3c7841100a23d9245ec71722d91e3e27b878e9123073c44848b586f6366244dc37b073e3ee41dd82810d412246448877f082a292a191c32303c522463a186090c9e073c40b8c5b18f2151c3898c7490974684077481b8b3247fc2e9481786fa1d92404c59722b11fb63c9921f035d1f860bb8fc90cf61fb2251c5890b062874251878314462d643c48a168f930ea43b947bb8c66100a3dbc67b04911c0e2e187028f33039477942eb86de06520f7c2eb140907b60f681ef0022177c10140e78416039a3c8c38711351d6611187ba8a3716a428d44fb86da13ea369c25b221104ce1ef813300491afe5b4854116cd1a461b981968cdb151c2a68e3c8bb7176c4de85411371189e19a89f48bb7151c2a689f288c7183423145d78c2e0fb22b7c0db0c4d006600c8011019114f669685411a6513d66ee85411bc513c660b85411821139e02483e88477124411d44d788aa14d20f4c6e903d21872262c3830ed50b561aa834d05a9033600f8015019912962d4876a8947161c2c48a2482870e040a1413389ce04ca245c5891149118e024889c868b182c30782d48607183444e42ff85fe15242a78c0a85ff303c2a08c1485e30dcc25242e78706493c3b542c7815e2b8a159cdb90aa6378214ac5470a922302099c29502650a961bf8a5a854713a438c8538853336242448de284f31f6c2fc42698c260f9211dc613137508b6020808e844b02c40568ae8842308446f0854f1bad08660578b0c842729242a48a4c842315242a08dda840b1a1c90f848883e3006c0088146820b0e64082419b8db2066a0bbc5a10549058e0598675098a17e20b0c0b30cea13c2070c18b01c206ea0abc5c9230a4632094c6110d1904760ec9010822f16847e1876682171b2c462410590360b9a078c001082a08ec0358047069a0e941d4828905fe395c07b8a43067203c42d485c9231a1d247f58a4301ee0a240bd86b311d6068a078c23b008e0ea420a83a505120bfc72b80f7148605d47df8f150215011e0788415020a04741598161008e0ce40ab404784761054082811d02c201ac0788385242e011c3db817b02ea383c26d904d021616a48c681a300f20894800410b902e045c29e89d0808f058411d8415020a0474159806b01e20e140c48e5704360d8402382250b5217248c68177068a068a023c21b00d60e1420a823b0252274402387810216093a0b0c23b082a041408e82b300d603c41c28189051209a410d836102c204a490b8f728253105411d806b02521edc70784db02ea205c08b89d10f022f8c108814d1f8d05862e480b7091504a620a823b00d60e1440b811713a21e045f18dd1042205342608fc11fe205b465c84da823b041403580f1070a105411d8129023a0b1c0ab87b702f6383c26d8f730d223fa42d480f70346086c13e802682af10547b9881d1de1047619791c50e2a04a411d8415020a01ac0c480f1070a055c10d81f706c20a6414d811d118e01bc0108017134a25f418b856e823b086c27a811d0e99055e8e2871500d603c41c2823b01ee290c0b187590ea60d6c326874f244a0472094c41500d603c41c281890512086c1b0829b0252135c2e4918d0d06224437b4129882a233c144410581e2105411d806b18962e6c61b83650726041461f830b07621b4c41a4105989625640c48385110e04140b087810fd631e4450918d103a223c282869513dd041662589590436128c1b08781238a0a6c63c889b00dd03c60358105071210542eb80f102520ce490b8156833b07646a6415780d60e2420a828b0bae04a4109819d02ea05fc0ab8f8903de474c80b81ed2466177c225801110d9055e20a828b04761e6440b89d1022e1e045f18d4d029a076481b4129882a0acc145823b0f3227443c086731a9a430c0ec91d320e503c60358415020a0e247b9832f00d6105408283891ee6221c035823b082a0a2c08283890bae1c548e2846303e2002c0784105882a0a2c11d8129045a0acc08283391ee60a8c5ea820520e5041611d841502524004035921704f204140ab87750ad60a2c11682b302f605d40d180a5171a086460187c90cda0d941d888350fca1e4446a81d91826)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa4425860483f718c43a187470bea193c307860d008e03440358609023a1c940ce81e31e8e3cbc7af82a91e7207ec077c7f3115a03bc2a18713186a106463a41fb89aa077a0f1c41d08520144352911b219609c4144419d833a1074214911921f24264893802d113220920cecf4f1ee23cd47ad84f7055200ec07791a103c50476392819d023a3d6c2088f650e2a45b208ec429082a42648938781005a0474191419d833a1074214875b223a1c4c201419d8eb63d7c3898411215e3da2035c0d10c1a1824307864f0e8e1d0c035819d075e224421488c10ab21c5c0fd89491e290ebe31888d4855b171489542538b8a44e20cec7430e8e193c30786090c1a01ac06884150852067420884210c62069c41890fe834f1d6c88384cd2201067675588c080d7067406880470c1a182432787470c6201ac0d38253108601f4554425380d6067406880470c1e094c6f38715038a2f9c554807d1b12232c6ea41a7833a01ac0d342538a9a151c6ee8de30c4e1c5c6a8830d1b11069e02380d10c1a1d0c0d382d51bb9069e2a191a2816b0aa47a1406b833a034430686090e8e01ac0d380b503ca0c4438a8ca283cb48c485d81e50822133485e40b5834e0674068860d0c12183c3a3874307d6094c15683af246242ec05a841121790ebe30481a70e86183c3a383eb079d0ab61d781e5a1861ac485f41a7833a0344023860d0c121d1c3a1828b03ca069c3c482ad0816133c2618add10362b02205d0f508523d2a156c31706220ab4285840b0e2a1c4c419440b9ae224946d342ad9af224946d741a783ca0674068860d0c1e1d1c3a1840b02f2069c2888d71062e144456984cf0006441c156902c88171d1c304860d01a206740f2878904b2206c3df81cb02f20f3c2058d6315822dbc26781272059102e2618b00879f06741d7c31706221c546a041e58e861d1c327860f0c12183402380d1033a0a2c0f283af033a183c3a387430f1209641e7840a8f7f183c3a387431d69102e03a80d10e8e1bec38a8713038a072c0bc81a708161efc419c5431b551efe1b2838f10660ec441b87db0d0e2e0c0a68af2881735b45e58a87119635021e7c31706221c5475a8d40875f12c402883cf062e0c441d787151a820b64738837f244e047c12b8b45014a163c0ca8a990fbe01f420541e58e8e193c30786090c1a011c068819d03ca01443df48438bc226bc389897c8f7f0f3c18b82890f7e01f4138884308223d6c3528f5c90873d943528f668f7f2a1c3138ad2879f23ac33641e58e861d1c306804701a206743c4828903ca096416a8ad30e2a1c4c1d485bb1b4e38f4717877706220fc41398fef01ba0714608425981e22b720f2c64f04b1076e01d81e480d70344023860d0c12183c11383cf10860a2c068860d0c12183c32785f50e8e1d0c39281db21a2430c03584111e82436c45e882a83b7076c0ec86750456262c3df86b121d2211c866498ba462081c79c8f43108f0f5c42380ee8f7f262c3df8f8c931710441eb8845115a03bc86f80b51f31210e145907d20ea1ac42088429000641dc79684cd80ce210a1e7c227008e18343078743079e13341459074899b13dc26a9080879f1d0c3a3860d008e1334103860f079e0b6426a81791e7213dc7a144cd899a1356113828a899b431c27b90ba879f1d0c3a3860f0c1a262c0ce80d10e26150c6ba419d81a2011c30686090c1e193c3a38743231a10640bb87910cee1d8c2cd819d099a13543c483cf13170c5c4e843cf9abe0f3c33a828b21a1135626a87891add135618b81d9211a19d43c48e16899b13343c48cd8899b13343c48cc8899b133418b8789191d13361e784c309aa43d20cec19d19561534657419d833a35246e18b4d065307640b1419d833a19d46a28dc703b2133426a8002833b06741e7854d1b8d067684c854d0339034602386090c1e193c3a18329131636fc621918d083205dc3c887650cee2d1c6a18db7194a36cc09381d9016619d480e80d11f0d262e19486090c9e1d0c4c58c5b0ec6166c3c48c5693171d0c3a3864f0c1e1824306832913720c5c4dd878913de26f40ec898b0f221d8c2cd8cbc93df1d0c327860906521e244dd898b02ee1d8c2cd8dfe93771d0c3a3864f0c1e1824306832913721e2418b89bb02ee1e443b1859b1bfe32f44e8c1d9137926ee704828f062e1bec3898e05076627424dcc7890e2a26e44f784191376316a4f7cd59208a355a4ddc3110e2610647048e050c4e38044dd814d13a307145f949bda12213dc84249bb88aa416427b905c9373365420c8d3a8653011c307864f0e8e1d0c19487811a86310c37d877f1b761c543898d7d1b720c3414781c507662f62194c2d9023e1e0438a8d7d0efe36ec3898db913720ca45ec8397029a16d43f649b98efe07146dd492585263b0a448c9252132081c7ad411d823a0aa43ad9098882b43ec08ec75b21f1011e20a87430e8e193c30786091122011c08e881713721c4c56c49b98a8e073c56e4415839e10524d7cf4f0d4a3d424bec6a1215e09c479c84111e7519b67a384111e9110563a187470c9e183c3048891008e04742678713082a224403e87430c9e183c304860d008e205c2a385cb0cda144431381c9023e35d45c182eb0fbe1f1c08680a5015e48cc71048b5823e144208ec81712fa22d408e8cc11ab20764839830d1317) (ReplayFast.packedGroup 6 0x1f1c4f188ff128e007406e807501d206b2190c37d0eaa205c3b386430cd615ac80586b4858b0df42f785e522261b9420c85a51e2619ac4e7868d131202bc1408397058a25ca0dcd2450f7a257c14089708043008426181b90a82280a010c1b9082a130c50185ad0de624b42c487250b860f141e589fb00c62604283890b0042167c1a08321023e254417587d90fca19e4244898f238a1a544f680dd095e06b41f9851e804306e44ec80210fbe1f1c0dc89d9082a27141e383c5121602bc0868075090100861b780208de707240e3c789038d03e619780f88d370e1c3b4432183160c82344c3ab242d17ee33c869509590d2e1d2832d0e2a0d2c38345f186660eea2d5c399180913363c189068903136c2244473842a03946f6442b896a11ca207c39f242d0f261c481a2860f169488940f985260e9407c42bd851e0c3c37e83b2838f003c4d281b9135a17d44cf8541099906e63bf800f01eb03c448140f38df61602065c3070cf21f62031c6eb0e59014e2d585b10b5a1202010c1b71215003e010800f00a6166c2f585e507920d642bb83530ece42243ba40219096003a00ec8ff1ce6251a007c4150bde179400e8021104a0f2434482bd001d00862f785e50b76174c2cc86890b2e007403180530bd6005c2f883c50042242c47b88d911f6032c47982bd096a3eac34d878101661bcc3a488e91136238200ec41500a603d403185bb0bde179400b80210ba6166434480cb003a26d44e289b1122e130433880af1f55007600b80630042105402980f50b76174c2cc80cb0bde17943448597078e0f14224801d13da24b44ec89fb098202bc7d184f902f23de200ec0170042032c00e840f098206e4338842b1f5603cc3c080af038e24520dcc1cf037110ae260867120123eac3c080dd015e24540e3890e881f005c01080cb123e272c33880af09963eaa07ac0630b7617bc2f585e5003a0f241ac91830eee1a8407a89b513da134c34489cb0ce2003a07ac5eb0bca19540c585ef0bca007400b802109a61a24065800f07fe03d44a889d901ba39a4057892c81eb20cc33882810371018e0c4859d0855016e140919280a70f1c1e28053088e016c03188d903120f22031c3c5078e014c223844b0b9e016c1e480750316062494e890f123e05fc06e87af108d016e1e283c700a6111c2e8844b09a610542f785e5003a00840c8840f01ea0f240c58353253a0ffc3b4868d007e018c113895511ba24bc93e818b078a02bc4218e9100b63a2207ac3c5078e014c22383c9078a0f1c029844709a6112c0108191081e03d42f785e50d12003c0e7867103731e044cc40f58bde179434489d9121602bc1e4800f0d5a39ea029c41500a6073c4ca4053882a224407a83c90316014a07ac415112203d41e383c507923a447498e970c4a17ec39d81890792062c49c839301ea170c48b8369136a245c0c58939078e3a4c1e28e9111de22bc7f087e71d061f6c0b681951d0a163c28f40f58ba2008c00e8017004203d48c181b901e5224620a8781138a212e2cd9002908f24a4487891f21ba232c48848439396037449e48338ce219cc4ae482589a623ba3dfc5b90a6d08ae86d907704563e3a3adc59b0e2f16e42e946b1839224a220ac415081a007400b808e8cdb10742188429222d18162de857e8c07104420d8f588beb1b8c1e283cb18b915662d28766882b103420a44cd9346130e2de84c2882b105426e83c5082a1334208841d1cba0f22285c4271ec5133620a83c7099a397c1e444cd882a0f141e38ec907930f241e584cc8a0f134448544cd8ba2173c2bf4415882a0f1c1e284cd1eaa105c7ab44cd884210447b0441588521052261c3c707964a1a240c3c707964a1c4a34459815e41c2215c5bb22e510561e383c5085e107488a440b8bbe179c34643eb89c6180c86a43cf8086456a1d7c60d11550c8e0008a4a863f1bac3aa42bd921619c447942ad8ef636fa155c42b0a0d094e45984d3050508b6032822c83f7217c3f185f883cb19d43398ac083c70af47eb41e18e8644ea082c39306ca0a3c1d881051069069e0728f84833b18c432a40ef8706166c8c340d186fe459476286a080d7116424c404783c60674077811d01a2011c30686090e8e1d0c358828b0f2201ac0d38411082901ae08e806b01a218343a1871318ea150c0f041e383f60674077811d00d60344023860d0c1e1d0c35281e5055a094c14581e3055605e480a42538e861834023806b023a03bc0ce81fb01a21a940f282ad05520a2c0f1c19d0e86183402380d100d6047407781fb0d4a0794156875b03c50796352841104a613dc3ad828b0f22078616a8c6e833b03bc08e806b008e1834304860f0bea1d1c3a186310e4a067487c9099224e0aa4145822703be1fcc240831f05ba3f520cec11d00d6034402386090c1e1d1c3a18725082207ec87f90a1226a0aa419187810f7e30c2077c0d10c1a18240fd80ef21a2104486d40ef83f6047403580d10c1a1824307864f0bea1d1c3a1872503ca0ebc83a90d30eb60aa4077907503c2077c7c6822703390ebe208907721be1d6c19141fb8c620474327883083c71e443df8c3a833b08048c692271875047603580d1008e1834304860f0c9e17d43a387430c621c9408e819d03c607ec20883af079e0c8c028866c879f01444b243af80a23da2191c03b09ee)) (q (ReplayFast.packedGroup 6 0x12ac431885708da162c3c28941092e237a2cec59b0ba51646454859d11e211bc10781c51276164422c48f18b32400a2cec20f0b76174c2ce81c51219237e4a581c1124d22a610781c511b5164625b893e88df073c1078279838a24da107c187041e09e42c888a90962134c2668997133616dc4d880dd12da06c41d48347111e11bc1c489129153212c1074591899a239a13cc20f077e0f0442584b109a6164445488f111ea16dc4d888e30752481c447869507120e1c25388d711be09e443148a981ba036c4e4896f08b20ea448e882d8712223a2c8c3930362272447a856908b30ef41e08ed90b2611620d8c3bf078216dc45481b088df0ef41e183c10b2602bc4168859099611ba2b4c1cb123906be0c383c3078215a43f781ae841f24ac3c085910b1a1d5c0c383c30782073c4dc88e70b76246441687d9041e23fc4cb49198b6e266a2c8c591039e26722c8c597137a400c2698591123212d426088f09233272426588f48b23164448c89968b231d5c0c383bd07860f042c8882d10b219c4236492b93d616ec49549c18e4214ea495c1cb039e242449589ab07260da450389d711ff166447f4919839227042ca8591123127063ab818707860f042b4882f0fc622844e089c911ea083c48e49c1877e0f0425386951f7126f62db81cf133526ee810882e9373072c0e78912936b0e9444749b18b6e03941df83c1096212a443487ef117119761bc919e837719740dd49af80022b72485c0af121615ba4d6c67b082926a63bd8b54934b166c13487690ec60d341c1861723663ef2134c48304d1268e2c988a4927b0e7c1be85a51279267e292852120b5266601886eb1165115e0258456932b416c290905e931f18c435480472069262e8f9876693130cd416949818b7221b24bec3830ded24961b2892492f70c5c17849738efe03c24b8c179079125a62d181d089af45b426b496586fa0b823b5c5a50ed5149e89b85270ee1257e18082fb06c120660238818891f06242de84e3091e18024aec5a112a912961c484a492ab182c3048762924304441728150911716f444548f7897e2482301c41d0c05222e0b3888a8e2f165c38b47fb8b4223da23fc37b0ff5076e30381da83c3182c0f0435f86ae0d7a089c47f022501063078040909b19fc42647d588761f524a8c3951d6d0a5628b8294901b0cbc406487b870e21ea4a6c5bd0f4a1edc45e49498b7a22f43ba49478f062c0a4a1c5bd06fa0e7c49ec8c11f6524e606e8c62925f04e4616492d8c4e3e24031492987520d82492c393138e1222475c6c911d5248e057890e9243037c24546218b62188248fc36f036d245e06d8915899624467758ed8921f22b4485c0db1d410f262d483c8920f037477249038b2e174a47fc4d30ba523ee0bb86e3090614420aac155203d23de371915891e70c2c38045058be21412477c71d101123ae1858b8691d312d485c465f8de2197a0f2c1e514b219c453248e18c063d5246ec4150f5e18bc22340cb819606da46cd00f0a46409a3dbc2230f6d2356388869f0f9106ae0a481aa8bbb182c2ee48c189861dd245ec71d0e321052456c5b10add226e05690b5248920262de8770825316a48c685c9108604a2044c59b0b72174c0bb86e31012428c86a804d011122461c18766911f16ec2cd877509861dda442c08d0116009242ec7670ad621560cf8774908f09141be828a801f0264022800e90870e1c4f287910ed220ce33e8414898718dc3b48661098520a638a849c904b18bc7dd47e180da10123d7c6610c7210523a4c6bd0a021be232dc7150cb51cb606e8453096e03ea391c5b900ed052e0a5872288bf012411d83ed0c2e1daa089c663013a117a007c00f02251bf600787e08267003c09942a5801e0a92173c00f05cd03b600780ec822f003c08b419b801e066a379c00f111d0b8600782e080df003c03746b1801e215232ec00f1cdd17d600788288be7003c615435f801e0d7a2f8c00f110917be0078c52833f003c0cf45eb801e197228dc00f0a351796007924e8bb7003c894451f801e469a283c00f1f851336007885c8987003c6194415801e17ca012c00f00490fce2de87130ee1010602081f28797010c1f343c78c6a3f521e2c059083a40f208ec6590c62047432a43a383b208c2190cc7718d2309c63081ad16050b16372922684870e8c0af83270485071e2dd877082c30e943bb40f58b823eca00bc39f002d03a61cf877280a72fec457402383b23dfa010c37302c1005e1be83ba801f008c029800f01ea005c010405381d2003c07a84b1002e014c26d800f01ea005c3bf8783141627a41be80c5103a25344b480dd09161ac20dccea1036106b633a84b28047003c07a8017004503a600780f5002e1332029c7890f0626a2011c00f01ea10543c189c0804317ac2f283c7078a194c223401d86f217c200bc4c3004217d400e80170bb5007601085f5098640aa00bc017038e0cdc1cf802106fa0eec0e186f30bea00743ef87eb0a8224840dc8942803b005c01081c7038617d400e85411285007601085f5038e0cdc26888a306421f1c00b839f06fa170c1e383c5003a39cc03a844b0892190c3a184db0ee630f434a866b0d6900762a089dc802f071c19b839f00420df41dd81c300a617d437984c30046005c4f98923128e23fc162814712f61a1c3ec87df0fca) (q (ReplayFast.packedGroup 6 0x5427642b5866a3aca13cc33322e1034631b92250072034420c82930d1508be41a87e511722b12093c37d06de2d648f58767159a19ac52486c9024e1a1c0ec87df0fba200c40a82b5045d07ee31e846a8253130c3d78534817b16f405e40f58b7a138c2d087630ed21bb405ec34d06a6252492b8776809b0d1c1cf846d009a12040fd812904f202f44a588db0bd217b411d8949120102f60e18346809b07ec1a3812904f201341cf80f501d2252428286fb0f06252c4ff80bd131901362408347025209e40268fb301d215ac2de868b23d61bcc33d878313a6279c0d6896684770df408b41fb84f21e0c13c85cd0bc2177c1a38129009a16241de83c1077e0df408b89f70476205c33586830d02259c0fd89d28477013413c85890d92179411d897e877f09e42e685c70bc2177c1a38129009a16240c283c3077e0f04504845f0eae1174417811f1142129c34a8fb301d215cc2b585bd12021434441850e890309e43c1812904f21dfc504446d8f0609e222fc9eb025209e43be89e6868f04a44458278841f168428387628253117c094840f242e12041c683a9097625b42c8899a8253117c13c877f041e11b40268589030a173425f8b5911e223d41a38128897f013413c8589030a253c4f583471211083e236804d0322083c0e8446d809a09e42c483bd0782070c4d584bb11da16840bb86fd10f619ac4cb895b03f707ec23644bb897609e2240c40f0d1224da235c86d0f4e01b40be40bd84f216b41e183bf01790a6e14d926888bf1e2413c445d809a06141e183c10ad1101e2d087670ec60d3c340867b0be214148d5806e847708ec43587e30d0d10062748e6687bf0a3c187810a847701341de83c3024e13fa026c04d04f106c6292911e835f01bc3e4404d8b96013446f804d123a17340e1890d030e0d1c46b41338dd632d205ec14d09123a6c294404d8efe04cc1ef80bd0099030e1f9918d0c72030a05ec0bd1202098c2e4918d11e2184436b87af238a04a42e681af130e0e5c0d888f8835f061c2c18541068e23f2094c9e10a82276a061c38907e60b843308128817b46342d489430b92184444580330cc20fca019c8bd129220241d48032809b01343c48912809b02f40618389009a11ac11d83c8818706bc1de83bf018506be05e820f09b9030e2e69114817b030c2de820f017a117c0d78b210b9246341f986e10cc2136c46e41af877e0ef406180bd08be3bf445485a91286083c20081bd080e16c41c981af029214ec390871d1faa1202061c5bd09d6056c29b40bd81861c4c05e853a818716f422e80bd0a6e14ec2bc80c2817b059405e848f82da0f22061c1890b7a16a42bf84e90e3a146c061848f090a4254225448f879204dc37b86810c2e3b3a22ec08b017a25c2061d095089902f605e80c30049101e49389408803269c2a7899c87bf27e42a7854107be2822099c77f026648bc0e489ab121206f425f894e87bf1e2447141338efe072409c813307be06f420089a7129624141c983c9014a3c1c4f344018392152447243df940215245044133880218041ef813302ca056c01284e3027207242d181890b7a15fc04e83c914121e1c4d544018c02101c30b813908ba154c2008a0888bb180420386170272270c200c3c9091e139a099c601080e185c0c485bd0a0247bc86a8719117a100422e813311ce1bd2493c54f1295244e0e488ec920324044ff854f13e124062a4854113ed23d647e854111f123c64a28541128123b64d0854113390136026895722de129211dc23b0949236e037897513ce12f446d48e78b46250c445448f891e04e41e448e58f0e2682471ca01081e26aa46fc789122516fe1d585be9153160c2c289cc897f0e4c4f584bf11e109e6107827891171e243c189a6897712f44cd445f871216a422f83c9009a02a41f68613094912a6021916e84f303c4480420f839e12a447381c5126e083c4dc858f030a12ec46f420f8952073c13c84a9039e26742cb888b1342083c4c988e70a96269c4149003130612c445444bb8952083c4c984bb1335236e1cc85909117236c0e784a91116244c0e088e7126e266c0d88397110e260a445c1cf0952236c0c281c511ce24dc445899d0b1e237e4cd834787860efc1e081b101ba16dc1a389ba9117222c4c188a99152266a46dc1cf0952083c4c984b9133522a61cb81b08ad31e4c2ca8e8a89531e140e2820f095226fc4a58905099e237c4f344a9841e0efc1e084a911b623b41c988f5097216dc47185bb21ba0ea490088e5242e1a5445488fc8953072c2548569124e24ac41a492786d224fc1c9820f124e0ec43c088f10b7643740778985061625da495c1cb095224ac41489849257072c254893f0fca12244f0880707e6485c34a83a912de036c13044a9841e249c1df83c10b76437446f890d126a0da449588350cf212a42d9894507e6485c34a83a90956037c498492b871e0ec43c0830b129e03bc49944a9877e0f0425484a701be1a549008930924f133c26089b29233100c20285df00220fa2471c8f50b22238a478c94f036227aa46fc393036303740d848a9894e21e4244459181ca06c22c5c4d9109511be1ac8353111d11661d4888e841f07142c884d3096211bc10788db127624fc22c8781129d1166107846f08b224341de83bf07820e248c6888f0cd60ea449880df0d32) (ReplayFast.packedGroup 6 0xd3433d885483e70efc0f980ad06323c1c5e2830b17a50c666b3830b1b3d07ce646830b1939042641a883710761f943ed87c703e602b423281090b0638a20f9c1f31751078e1df8b1303c62ccc59f87e50d250a860e280d084671cdc5a781c101a2014c09385bb103a32b40568dcf098207145f08f070b6e0374483838d114a1f043bb85610bf507060e0846b0f1e014c06885bb0e6e0704093846b09960a8422c920106c60e0c1c3869510d608cc18c8ed9122a1f7c45181c50cde1b3433a86fe84670ec41a18785170208cc670486b906e1f6c76c87978f0a2e023c7c7851c3d11ae06885bb00a6049c0e0873708d60ea43ba92010d3a067c37090450c26011c2cd88330b96033c39285c320061d5426c817f081a0a2c7cc8f1d0f1e3e32119ced91d5208ca235c0ef035e20a423587971c1a35746cb830b038a0ec476f8bf88f2f071425d8915163e2dc41a38aec8e6f072c0684537870e125a150c12703820a843c28b811a62245c60a42a18382014c068859b0f0a2e04698802110f633820e0c0d100a6049c6e2873703822f846e780dd0b761164900836307121a5429b8b4e83831cdc0938dc501a2014c0e08b4f0b2602bc2cd845910f60d8c6568dcf054206da39bcd0b0e6e37142408be08e6f342c6e280d100a6166c131887b169e0084656466f9c3e33845c08e33182a03744d1463d8f22067a25fc54f19ad0f0642684148463067c3e441dd90020d941c882150e6e1e5a060c0c100490346068863c835f0da41b28b32835b19bc0ee823081a31e240938053035e03442688b4f1b9e1e0c2c48de1078232b445281ad01ba37144358be08783014c1e081d081a31e245a78d0b01a232b447b8dce81a3342c5a784bf103a062c1d580d31f92371434a80d11b9e352c2d780df06de032a435c0d31f9219dc3c343c18f22034c3c38fc8809b001c02641af8f1206ba066c83307520e240c48f0f078217248c686d70dc2102c03785f3238a02dc14e80cd07910f061c485c90cee0b8436b83c090671e4442189e5078301bc38887c8835f014c0de8389024e2f842d887830b9246346f086d70dc206bc65683c11a1601bc6e791c50f92360c38882e11b8a20be05891788783069c6e741af903a19f46e2819f1b9e0f040d78d0a8f1b130471847878e1601ba119c0b10cea08ca3bec699237d1b06360811909d9171e3418832897f342c5a78be104c220746e243bd8b5e037c19fc69911d108be40c819e80a708bc25f8053039e378a029c127097e0ef45c1805319c602b42e38c1707260cfa2e3c1c5045d0ef60e5822f897e391c09385c700a61df41de822e8efb07242e3422f8386305a029c22f039e12fc6f1877d075208bc25f812703962e0c1b48785240e3ef4724869d1c6a1c540e2819f1b560efc60b804700a622bc4658e210fca139c41a8e05215e0ec433683090bee1d523bec4bf1a66049c1178de3038a305c06d81cb17061e1472488291b56245471084e71c0a15e471a85b70d3222e446587eb1142107425744c986de065a130c4c9124508be25f8e470b8e0dec130839d050222241174261897e391c0938d330efa305c06d88ad0fd6202c71a869904c1171e25f85c68efb12fc0e185c79c8e1e246f144bf8b8e073c25f47218bc62e6237ec74f0eaa263c08e46cd9752037466744bf8b8e1b343c084be8d9b049c0e581c50f0220a46e78d83169e0ddc5f08397140e232c6e284e70d9a36e2379c0a903011b3603e8c4886332ccc18c8b808c7b03c4093446b872211aa22ec45d199d1806140833122e117b62d78dce8bc309844a886950df603a225dc4bb176d173690f9244847b08dc11e83608b97172c05880af1625172e66380ad16d1171e4b981268b23134470e40538b76480471a869501ba16dc029433f9e0e38d2176c7c10f860bb43ed833f036d160e06e8c0a83e722bc66741e395da22bc5b8404b8752086c61680c7070a06240f182570bc62d6c02581f283c706241c280c7185a0d840f18256877f0e4c1df4579899e13046fa433386662272026c04d12a5049602681248ad301343c64553815e11b229bc5b70195146e2db80dd019513fe2c686cd14ad139e2cc84d3200512fe3bd8de08977036c06e8d2089030d1c6e7446d81b604243e087c30fca215c83c856e88d70e3c67d4279850209e222fcec501c2192414e445d98ca07646b343bf871e2f4a1decb8319c6162426888a501ba38d2117c7831c91049e1178ad7024e1dec3c28ad9099a2a8a1a3c5b7078108be11781cb024d08be1a38aa3077e1174536822f077a2a0222ec1270f020ea456c83c3870e223a117c3471546049c4148a930616287c1b4838f038a28cc11783b0877f297c50f812710522a4c1a38aa3071e16ec1de8a8106160efc53687810752481c34e8ad90eea067c33b82f115750efe1a38aa3024e20a4549830b051e0da40c2838f042a0bc41d88abb106a20dc04d87db0eae158c34382eb15b22b3408f88fb10950ef61a38aa3024e03bc3c08ad8868f073c093cad5077a2b541df839f068e2b6409383870786306c53643c395aa0d1c56c8127158a16bc40e8abb0782070c51943c18d32039445c887911d1049e56a8a5f077a2b5409383bf8f062b5a093c34715b20efc50f8ad5158a06b455d85a52226049c54043bf95aa07241dec78915450d1e3bf8ad48667)))) (q (q (ReplayFast.packedGroup 6 0xa6e86e8715238a0cbc2b9856b0d3e1a7414d84150dc2231c3b146c78ada19f42e3875f0c7a1b1a46dc031089d235e2d9921091530e0c44747fda43e15ba287c5970a1d146628c87fc91370e441d8c3110761222e2c98675016617e481d842a911344842148f6a8aa719b447042ed8b26154a168c0db015e0bb4168455f8abe06e2436c189070a0c5a435c713038d21763c48b4890ab1e246e248218f122082383c7831c3d18ee38391c504ce199c31d4465957e3864665846516d920f63bf8b548dff1dfc6f140f9a38a1bfc07c46af8d5e2d2a41dcac9057a2a3a31dc63b0d411ee619d81b686b71dfc659435186fe1b9420c87910cfa2172013c69f004d088611087b885af0d6c1a882d680b71e2402d48218efe372a404c689018d20162d0925901e909762d0825d09651f3e2749268891f037424747b98742467a3d6ca0d0166289a2b4c5690f5916a62d4918d08161a4a3d9c78316451e5e3c18bba8f1f1e0c6b0478d8f062dd23b7c78317591d263c18b6c8e6f17e405990b48e3f1dfc3c18ce88e1f2bcc6048baf11ee28e2163c0b1058d1bfe31d8e988cbb19c433a8ca2897b134425e439b87361972162c3350589031e0638f7282b70d940ad41b3801a06ca14dc70f053517763a185dc8da7185c3a4410586160412366c37311351abe2fc8ca88d270e0c2f287668cdf02941e6883c8c8f0d1c6e9460f9a0203e467b45e38f06343a29fc3830dde1d9223ac7831ba501ee32386d280b71e0c6e4400d80f614fc0e1860100b60032120ca7101ca2b2211bcac915862a3c50d83df14f9016e11b806d07f246a402d423788fe05d41bd828103e618041ce821b0a761ee411b400d88fe0e74140821b06f611d431d800d0c0207cc8a8916d0a76006c11bd1b50f660d820f5d18d0b52183a0f3c7830bc5024e1bd8241046e024c8f5876506c207ac0f387ce857f068469280dd1775024e1208237057e024a307c98b0b8d17d63bf8e0a857f0afc3b245d78f06175a2f4c0392425178e3bf8d388baf1dfc721454d8f061dfc63d453fa52a3c5429cc16713810dae06d836a8a6b1d54223844d0086175a15fc2bf06c1147e071853480b70a0410d837b21e2016a252c5df214d0dc62f185e90ca9081e103800286d7037469342ef81be3002127c2550c2a093a128c3df14ed068606f80db180d056e1b8836f16a9045621884271ead01ee03d811502531e243c18aa6822b01ec04f881d0f122a743449219022728a45348347153d03b622980e50341027e3c4877f155101ee03d881d013e031e3c4854c813f170c344807b018e074203dc07b09c61e2404f854d0b7a0e1c061c5a101ea1d9c33e86830dba141c09488ee813f01ec27185c30b7a1a2490c8713242e0fcc29a8355069a0d5c1ac863905de027c20a896924ad027e373874b0c12183c144825080f7170c3c480c30a9a027c3e280ed00f60742076c54d0f8a16f4268818904c6463433e866f117a15e43c18dd31b921a4c5f2409f8f12030c443854d09a203b43c18dd31bb6361c6a7836b16a631b43ec87df0fca1f1c8b08be5013e16fa076c539070e16f40c485a9231a12942bf8683006622f4089853f02da068a061c7890b861a2490b81d1022a0bd406180ec822b485c1a683f30e2648642de8ed1022a05d40ad87530176193428f407b8316034c2fa807a8d27114c0d0454d8f061dfc6f440ed8efe15346ee407b81a616fc076807b235e3c0a32fc5a10cbd15e6349857917b91a4e06e80df176119be2de867d0d0617d445e87a4892715b42494649871e0e4453345fb917a2022076c5bf1f92034c324807b01d90b9e2d282e68b5f01bc4a645918b0e16245aa457981b6341a0f8c1f1030114e61c3856d09d21d9c2bc876886d737240578b5281830dac1b48a24817f030405f8024897b12f42638ab8862f086c4944135870a009405d81350345099618b826514790c5e18b831114e9147e3ba922506ae457a247c5af11d1030e24780c2846b036c06e8d1e822b06f438985bd070a160c29c823509d602ec0d18135004a147c051811501ee09f43bc448f82ca056c05d848e894b19f41da84a48523343c2a78d08825b00e43bb40c7837a221c2de83850312169c0638c2d104204d4096816d05220ea4900869d00961dd434288bc8523221c2de80f7018216441ab85fb0ede3b4411a82908bf7202447787190932457a2c8c7750eee477c38f45838ada1aba24cc6850cfe1052060c0c100490a4626e849505221262165c74b05961d4a0ddc3a70375116e27485388183147c22d401f803e13ac81c40bb817603022bcc6830ded11ae3c18a22877f1dfc3c18ade86c71e0c51b43198efe1e0c60e40c38e26030c29d4265861628fa0f9c39b04c906ce1b18319024e014c40e823301a211ac23f832b03660efa0e0c36f140d06ce0d981f30f06070470f8561815e45e2235c23306c60c640938053103a0efc2e1859103661e0c2d88e1f121634c21dfc78317010d8e0e180d08633014c068837d073e201444442a189b63e42119c1c901a107ce3c18da883c71e0c6704183830614120e0c7831c6506ce3c18c14819b16a4066410989a21e32068c2a10e6e08cc09381c101a2014c40e81090f2e1e147198c15036633820d7c0ad1e0d042640e85bb01de19dc2738829035e15e41df81e303e60ec4084849702ee) (ReplayFast.packedGroup 6 0x210a3e7cdcf0a823732386cec70d3a252237ac3970726361a2a7c90d0a9d1a461c9897a864b0de419241eb870a07aa2b8c4cb12150b4628b82d0853b0d4c2b841418e1a1f3a08dc29f0281013608d829c805300a402641eb831207aa00fc18d003d0b361ec82eb0992047c05282cd0d6e184409e42cd8d6e087427286f4858b0b343ed86910589245e3bf8d7092272df42a08b8289f70c6c0ec84fa86db05ec1e442b186da0764158490d8a82152470c454f9c3e153c70a42b1861a0ac2484c8d117cd24163bf8ddc91af02cc52948d19baa069c68847ab8b12161457446af8f564a3a1a0c6af1b8106ee35880d2827b3b3c1a0413182da04f409881ba90ab1a7c34e88d70a0e0d3c28891ab07c201ba420d04d0a46435a16fc2df0bce080a3ffc0d3112e19840bb476b968a2d6459d430f8cea10aa14bc0b3051e0c3c14b45ed8b5a17b2334c35f0cd11bfe35d87fe8db73c3c0e8447da22615ac18384190dca1d5423e8fb28b9b17343de46939956150465644bf858e12fc34946c78efe2df2349cce1058f15042a48cda84db15241364225858e08945d24221a2da1bfc101412f83ee088409743a78ed6309a16bc39d01d21dd434f869d0ad61a4a110c18f044105763638f83066a0e9c0be815d02da0b5c14591508d8f1b6c363476b9606491452642cf859e21022fac7830be91d463c1877f1b611c1e1b990b50d211bfe31f853a8cdb0ea4037826b16b5180e85e8f3b041a43622a9c6710855142e2a9866d0c06142a363c6e900de034a32fc783173906863c181a08adf1e2443244658f0632c2119c7890f062f920a0c1b3091e057c0a082d108ca08cc0e485b1098e15bc589890b024d15be31081268467057c247814105a2119402981c904662da46638707083219ac3668126846708cc1bc8307187a19ac2b781270d9a078a2b7cb13034e2dc2232c3790466049c0298aed03662ea401086cd1daa2fe2168c14108ca123c2b781c9073e103c00687830cbe0b440108a628cbf11ac3108b168adf11940a0848f02be0724207800d0ede1e0c0108af088cb1b1c0a0848f0dfe0034207856f0392197c23287d90fca22b43c18abe88cb1e0c232474d8efe234237fc5bd127a15be207800d073216c41df871f23c615bc06d82150ea11b1e0a0848f02be103c00686c7145a2e940e48ae911ee2fd2363c5bd127a0c6231dc0e501b62b2a2c3c099004912060728a9e859b161c2c48af28283123c0af863b0f12050437f8be1060e120442a41418efe1e240a086c7059a20841a38dd4859b0cd416646c7866a2194166c6e5059905063c4830702822192323cbaf015a28e2162c77f15e5050600685c30c8e0e0c372876b03a20b140a091e08c8f23043bf81a7196518ee247815f0b86031c3c4878317ca178e2f1864700b5178e40e8cb1034e374a2bbc11f043914f60d38a9e891f123c2bb8cf10a7a1e24675877f19ee2d642a08cee8aef14f42478789081e33aa29ec48f0f0633d2247c77f0e9a178c31d81b3066a1b1c207815f0aee2ef453984890fd622842a3853d1a2e04fc21186eb0d6e3ecc68e8695091e349a3cbca7316b229aa31dc5e30e9a0e7c307c285003915de1bc8d010c1e437431d857712bd1d363bf87968d8f1b94889835108321e442b583550cfa1b1c0cf874d0c5e1dc23cbc15f0b8607442f18f0f0f1234422f1c15f0bc61e5c0f381c9200a1e0c5918a711a56150469881b3110e16f463f8cff127a0dcc1cb8d1b140e34922f1c7890bc524062bc8a6882bf057c3c48901038633aa480c1c30bc61dfc6888383092e1a2468488fb8a82034247ac77f1a211f462e0818b0fa11b163c1877f1af5057e0af878911ea1b140af81c31f921e242e188f91f061c2c4b98d51070e23ea362c15f0f121b1447ac1c314ed1b160af8789037a070c47a429d8d8a0a7247ec0af015a322247dc5c10756117e0c58897043e117a47cc7831a9d23d66428b2911ee351a121c77f1671057e3d0815f048642ac0be48f18f062d4a476c4d1091523463c18b88918f1dfc6c448c18efe3752159c2b30a92151c6de48898a8215245bd47f988a623423e8c5a503ba19dc0698fc9033e054c3fc47739666150459847378b1216145b646cd842a1b3237cc3ab06a11b8e4639180865f0e648884305874a1c5419781590609065e1478489029a45da0b5c3a31d52065a00ac015002205aa08ac6e3022a2222371c421085a10bc7ac46dd9ed6106c7b0460582a6394c37c45eb8c6e10522b8c5710aee230494d434586e61cda192c32505260d14924456389c61812282c14d1f961222262c72b2105101e26284070cf61a0436e85ea898b1d64203820f0dda100634f850483bb19dc24b86e302ee0d3c1a687d10cf6067c20a87730c5e1d2a0c9c7db0d22064c2b181dc85cf0b9c33d86810b5e22f436f840085cf1694262875905ce1bbc34f894c91cf470c8df48d78d3a1a7c08b47b7875219dc46b82e1069e239403787b70829239636b87d091af179c34f82308be319ec34085f08d97114c46b429786de31b4365829691c712d48a247af8a76160c3d78768867f039419f412f825e04ec01248e1a38a1c5419786b10e9d237e14683b28c7b106437283350cfa18f43a74833875220cc2b592010eea1a7431e48dda1ba1c548e2832f0ad62e44421480589c620123afc06f2401)) (q (ReplayFast.packedGroup 6 0x19ac107816b0ed61604582420f99461604614416b86de162447680ad01ba05ac63541e7881e2384278840f0243244c2a08cdd055e38ba014c1310b8625cc013840f00a6079c1078029163224ac592402986d613442d68589114a32044b58ca319aa22b41cc81970f3245e42a387e7084a085c3ed802902420baa107c70f177907ae34e86b1045e1d3a0f3d1c50cb618bc1428e99069504c60e4802702620dec2078127067a0a040f38b5903d6150451841eb804e04c420781270efe0dec19e828103ce2d6446e866883cf1dfc0138a3914e6293c0cb8a99238a2b2c31d86950a2622e2098c1c9004e103c093829f0b8604c40f3837d16b21edc25e84db17aa000c2a08a5d03b2291a0f3c13109461dfc013840f024e28e45128a651596222c560854115a6238454c84890fce1f6c2a382eb156e047c10e86b70ae61ac47d941318efe009c098813986fa0a1419e41319472299453980f3834e2b2a013c5c301e6031c094802704c6078c2c4813101a206cc2df80d50f1213443c188a5196104c607985c3018e009c13181e31f92034c31b85c10a2e04e434e87890f06374c10885a1041e141c43d866b196212cc02d82b302621ada09cc51701e604a42e180c7004e098c0f180d30d2a1e243c18d0f0422168443d8cb111da061c06a879d1b0d009e2e180f3018e079c2e4918d0c22084c1d480270e1a0342013c2130752170c07980c703ce463414f87830f1204e405282150436091c01381ea842b1e246e981290b86031c8c6866b046632c411b8f0700b6085437a41398b86031c1e485410272247211bc585016208da10ac5c3018e0ea42e4918d0c220e240c484070be21bdc3e482771715084e2e180f3018e08cc3c187890bc6343a0f3c0f30171078e3c488f0830f0e5492282150fb2201c12f40f38386072407981b30b5a079c40e839f053a0df42e182e90426078c23f828102fe0c5c25e84db061205d4146818706c621e43d581850a922ff4603891f08a63b8c765904c830f170c26d84bd053e061c3c1825d188231a463083970382251a12ed0e31e7a4134105829511b6000a0c3c1870b86136c25e85ad0f06128c41d8abf152e114c1d98489029a1f9c75c8518842703cc0f1832b08fd078e07981e7103a078c1b188790f062eec5fe891f0fb219e41de8c0683c7079c2e1839f01e60ba40d985ad103a0a740f184d10f06084c40e84db01ee097415842138f06084c4a342b19fd2024c1dc823b0005097606e80db1a4908ee80382091fe1084e617857118c1078e07981e7103a1e0c55f8a71068e2b22079c0f303c607240f3821301e608ec3c18b1716861e341cb91611e0e1f9c35788130b4a1b5436482b1128d08ee07981e301e6084c0f3878303921e340c18b170e921cdc3578675046f220467e890683c7072443c41098f1a249c3d940f38426079c1be80f30ede491405687df10061e0c603888b17fa30f433583a3173903ce08485890322084c0f3837d053e170c0f1878309a203cc06784db0d5e13243ef87c705d22f541908fa90006082c08640f38f0624f42de80f31c660abc67040f386fa30f433d8783032215041038cd31942336c8b0823b0fce1a7c3ed80e901e60e9a103d24511da1f6406e87e50912368a0f1c5890322084c0f3837d053e170c0c180cf097a136c3c186af09921f7c3e3832b1f3a2f5419082070219060e1be8c3d0d0219ec0c141098426079c1be829f076a042411b876f04ba30f42a4866b0d9a2eea084c5890b86042425d88a503c50ed61cf894323c616842f483b50cc2205a11bc1910f0611ac49a8541127a15cc11b446b98fe3494157c0dd11d908de2c488ad0b9a1f9c66d85470fb632fc2bb82ea8427084c0e4846a84270d8c0f38191053e084c0938887128616842d282370f06298c4458abe8307060c0f9421389f60dbc2c4821310761e0c54b8a63149a222c147830d040a07642c08abf055e2b4437d811f10aa03a2109c5170b1215042a4821314c62b442c18407157d13ee933878314c60b360d38ac883cf13ec18c81b303ce11fc19581c90ea21d34166848883cf0efc18c81b303ce22b440a82cd8fce1f6c1df829f0b12247c34385470a92175c2fa82cd0efe389a27dc4fb102b07243a644fb8e3e0c6427d854c8fbb1e0c45a44fb877e134492287dd102a1f7c40180ad0b12229406e88b50e6a13ea45ac77f1c751e5e1b7829f03ae00c445a82ae8cd3049c3348a11142a065c50746698cd21e5c1028a668cd319a40cb8205148d097612e8549180d097628b854905fe2eb412e8bfc926f36a48b08e32926b13442a486af121d141614783970a091f3e28b87ce91ef150468447cf8f9e150434988f7169919a62a08a90890329a42408a28847f0d9411f423191aa19a4118490d8f062f222c1c36f016619d40b543f38d0219ec45e4141a42e0d540a0834d0e260fcc3d785830dc21d9a3afc78912190abe15782ea8847230c27f40638752018c3138e5b0846186c3af493391163252498c88b174124ae0d38b7692531e0c59b4927834e2c5a43cc78315e114fe3bf8bca867f0c9c14983830a7e1bbc686432f867e21e41974197861a065a1adc78906b5231e3c488c6907b1e2441e41978732065a0fdc1fb1f91248e3bf8dbe923b1e0c6ed415982b2053a253c567094d24363bf8d5092171c5432d91c90c9a) (q (ReplayFast.packedGroup 6 0x1e0c4448207097d042609080f3026a0724802802702360b442478109103a2224130854e82130484013848f01b604d408d80f3039240143c1810911da0b1a090c13501e640140988121036504c607981350662005c27d8131024e04e613891e2826304d40799005024103e619f82930bdd03ce09a839f01e6070c18c840f0efe04c413c80f8826324b427840f381e604d40988279073e03e607c9000826303cc00680530b6206941cf813506f2009c1df83310c020eec24788ad01b615343f587e91016207c0988751064a0a4c07b84d10b5601d40d4823d03dd03ce09a8139081e014c0e480f3027a018c3bf85411c5e337415786c6827b04e41cf860f026903ce09c8135081e03cc03180530efe150456940f3804e123c3bf80f314c904e61df871f03921d34268848b01ba1f7209ac139027a2d6409a8027081e070c5e18541178904f609a80270386243209cc135004e070c29f4135839204f4013815b027204d42688833091e06cc40e800d16b2243c3b98541015e356a09cc1350272056c0e48b59027a009c207829b0f6e13440be816b1a7a359c2e5917882fb2c246418c890ac2322a0b5c16b165e2c9c4178b2c82d7150424580dd1ac904e609a813902b7170c013816b026a056c40e84db06fa11fc140813d03661344174817f03e605d43c1825d1871056e0e4815b027a009c49492450fbe216c05684d10b1204d42e182e902fa060c3c780cf09b63ea439d830f1ad5060e0ad813d004e24a492287d90fca04d449e81830b7a1e0c49b417d8a92122c06e8d6a82d704f409a85b1004e123c0b5881d0f1e07242b8892882d704f4013848f115a1f9c3ed815b248a0724494415b804e1e0c648413d826a0df40138783150a0724509833d027a123c14087b714fa29444458a7a827b009c09e8a51103a29f41a38a7a827b009c0d38a7c826b009c362813d06f6307c01386c5026a123c06d840f00a622b43f5880b0fd2207c0988313004e056a09ec13d026a009c362840f00a6072412185cd248a123c3ec87e50912150448b88e102b71dfc6a0413d804e1dfc6494135804e1dfc5434131829a1782090c5170b8609b205dc219194d02e6185823e81471f643f288ad05fd00a631d8a72804f009c01480a3017602e4086c8330f6e48640688fc901a61c2c03780470dc207ec08681b50d2e170c26d84bd108102e60138029014602ec06680b881c31e2454f8a55142e222c54e40bb8f12028c0148027053e038405d410d82fa05d43aa40e181961a240688f8304c60eac0698fc90b82062c44b87ff0cce04341c3896303aa0382086c7cf11ed035606988970cca3f2438892250ffe1a242e0818b0b4a1f443b1872f03f1032e2e184d10af203dc0e880cb05123fa2065d18d0712136c26e897905c20db4388864d0ea502ee0518029004e29a454f80bb14521a243ff80d10a822a8205dc347034e2a7440e8a54814700a401385c301aa00340d980a31f92034c7c187110e1606f441e8589017601bc0fd80470f121dfc27a8d8903760a3c0f5830902fe1e5c0658547089a248a065c4db09ba126435c40bb8052035405181bd107a056c006809f0f1213443bf84f5004e00a447a85890146034c34a8fc90e2203540d985ad013e170c44b92251182199406f80cb104207d40528120814703540068029004e0a7c2b7810d0f121dfc460813110da028c02682990fce215c1c2800d017613d2098c029021a1e24460877f013e009c46a856f01aa06cc006883d02b616442a0890511c2231c14c83970fce281c3ed8547104213241758923014a047c1ec86b7027a19fc0cd40bb925e04c411c866f1041028e1c2818904360ea48e290dd060a2e2c0fb856b0aea01bc05d8135049e09cc051410d805215bc06a800d013e1e24268877f11ea243c052810d070a13d4098c5a303a5043601480b881ab00a4013810d026206f43bf809f0f12170c40480d306b620f447680d502d613d2098c0290f12009c0868f830efe362404f835b01a61a54098416b82fa05d40f5413191ea061c0de883c821b00a404f80270ade16c43c484d10efe043446381312432034414c88c10fd6037445085050df61f2434a9018826315bc1ad877f0f122342086c7890efe0d6c443890911c213d2014c1c3039200a205bc2ef176900a6013839f00520dec19e8281016e400419691c521ba1c542b5890b23d620943a940b78052009c1bd833d050204c42078337016e0e7c45f40b7804e0a7c2e184d112e604345928af3121e029405b8912821b471438a829f0b1205ac5de8c0901be04320b5c5890e2a471414f836b021b0484052810d016f1c5486e91c50cb61d3c911862f016e07f40cd4121a29e1322086c6050e9d02de2b585730062115c28640298b86009c014837d073e0a745ac8131081e0a7c19b810d11aa0a6c3db80cf097a136c5ea8003016e08942e581210a821afc0588b10816f3e7415382a91ef23eb437086d7016e17ca090c29f0242150434385cb08ba1f7c3e38906824304846668cc50ac2326a090c8ed03b224e2086c027027200a6013840f00a604c42e1833709a225cc01481e702422bcc3238baf18120b1444584f10a8e1f0c5ff81eb17e604340748fb307b201d440c870b0ae615d44ac82310e860b7c0398e6c8243103c0908337075a07ac0748fb30df6206438585750462) (ReplayFast.packedGroup 6 0xee400681d9211a084c390802b073a103c09380c5211622dc30480d30f9247142f981b50df6237c0fd40c58d1e1acc3538003211e121c23c86e304d61db42bf8715009a0d82059c3b9001a0a040d18187013606a40ec80b302fa0ba45c740b38f6e03340fa83290311026e0c381d700560ee400680b305b2026c37286ef0de206f41bc80c50cda3b1c093409b877200341bc80b305a60a3416c86c9207e07ec0eb8281034605ac3ab8375038607240da818903fe0e5c2ca81450eba230c3f2809b091208a4093908d0c22460476340b3823e04dc05980df82d606241ce81c3036a1e4c06f87d90fca0792059c1ed027e04ec09b837907720a043b281bd0312068c3b38559091a07d406780b31f4213dc7cd41ed83ae061c015839d04ce0b3a0f2d217119e049c24481fa83af0a040d1866b03ca19cc0b5837d187904be097903e801b0ee40518281001a3ec48e9827103da205c0b5877b238a05f2006c001001a07240c4400d843200040b58281034600340eb839d0ef605f472d88d502c607d43ac84150c32246a10cc00103ae0de400682810346042661e918d03ea058c0c4400d8cd60034015828100024784008861506f219b476381270432042410ed005018a06f210cc72104260d7c1cd8202842f132c15b421586861422109c5df22a908461cc80db11ce1ef20f2c1e50baa07d433a81a2841f1e040b540df8002037c0fec77b02f9045e2218043113903d63a081fc817b109c3eb918b03dd01de271859b0b7211bc07a88050afe198c05e88bd022e071c31c8076801b00341914207801a0f120ffc00d18bd07f6006861e83f7003454a41f9801a29ba0fbc00d154907d60068abc83df00342ab41e7801a156a0f1c00d0aa90756006855c83a700346c841bd801a2b3a0ddc00d181906d60068a34836700346dd41a9801a2a0a0d1c00d14c106860068b14833700345af4189801a28820c3c00d1495060e0068ac682fb003456d416b801a2b720afc00d1c0d05760068ab2818f481c063415b8f0231320abc7810f0a2e220a5c21b119245fa0a1c5b7065d04f638e8f1682731e04709413590521934327812103fd04ce0998af501622bea099c0ad015e3082090c121025104c62cd884282530ea47de41218f0e481a08dc00d154a2a541858a82821b100c85786330ea503e60bf875481e703cc160910b0e62450a079c6c90e4e0b0439c910c81e312141794093801a024c078878115b9027e0e5809e81c31dec3c28c4e813f07240498781001a038412c80cd013d038600680f1001a2a94065c00d0195037e00689ae8003003400040cb8f0a2b6a062c00d0002151456d409f837a027a042c40d0109027e0628781013d03160e5800d01e200340e48aa4813f027c0e5800d04b1027e04f81cb016f00340788a6e813f072c006809f01e228d204fc09f01470034078409f801a2b1c1a381a7157a20745304093801a03c4552402787563e0c1c388331f921c2c0134063816e28c200bca39002e2ef2014c36b0051016e2bc8480804f170422f401781be036c604400d8f12024c00b8027001a016c03182631e1e2efa031c00d0126005c0de886480b7024c00b85c3018e098c119400d802e00340518063013e401402d921910661a4a02dc06300b6003400b802702be032a051c05b001a024c00b80270b86089c03184d1013e0c1c06780a310ba2b94058815f01a6057413982a08147018c006809f083219ac02d8017004e170c366848f021a074204fc063001a024c00b8027177e04340af4063801a024c00b80270b861d7c432815f1012018a02dc00d0126005c2e1809f01f228a42518a17060e401420c86f90d12061454e8aa10cd6295406780d10bda131c26d8a9f016639e43fc400d8126005c01385c3018e028c11981e3070640140af80d3018a1a7434f805b0bca1d9433580e109660032070c01708e9024e04984d101e6069400b85c3013e1b6c07c40938f12048407981a5002e170c36d80e1024203cc00b80930252005c013848f023615044828143014a243a090c789002e009c3af80e101e6069406580cd0125038609080f3002e027c07c8f0f0c7a0382090c7890242005c0798307013e009c09983810b4e04dc0d180a5026104ce090801701e60c1c41e813506b606cc00b85410a8e24140998922826b048400b80f3060e027c01380ad0263243c2478129a432018e03188fb1209048607981a5002e009c3af87b701f21e2406540f9802e009c3c48a7681e7005c09484d10f12005c07985c3018e009c0519005012603e4006c121001a084207cc5c3002e031c01380a30b921b7c8c6818900b60e0c09482270c4216a40ab840b091e088c763814b0f9103ce3c485c3002e031c01380a3070630f4335881d200a04a409080f903c604dc1e480a5121e03cc2474121802e119207cc6cd052203ce173821081471e2447c40938e06005e0798135073e0a740e18331002e042407c836301461f1423f881d012641ac268865f004e123c2e180f709b6000c0d0823a814704d407981c3021203e480280a302720bfa051c13501e6070c08481c901f221e41b1876f248a401401382d10146123a084c39f06620d4423e40f981e604d40e4839f053a0de4090810905ae180407c813102721e0c6708da917023c247194139866204e400b41318a2e04d407981c9200a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c54d40cd855a032e02580270366162c02580270366062404980cb02ba046c6a180cd1b6e0f7c2a2807b110e36e2066c04b004e06cc074804b004e06cc2dd82f50eee1a5440e8ca51536062404980ad1b6a11cc8bc80cd1a05046e02580271b6a06cc40e8ca511520ea41d58d03034e2f62074c1c517b1031605786d081671dec0ae4027839e009a025c78502ba012c07480268097012c01381cb0f021e1468b80cb02b9012e01381cb01660e4c02580930f02057c05680c51e0e37ea062c11b0189057e3c080c5156e046e3db878502b903163c083a90166012c013811b018a2adc416809311162ab208dc781004e012c11383a901660e4c5558df3105a046c7838dea81ab0bc41a18344819b101c03d40b3804e07141d4802700962fac3c2878102ba2fcc3db882d17d2222c049404b82be012c1d480d480970ea401380cd0786064c3c080b3018a37ec41481211da601ec34287e5009620d48b3810518b503361c98193196e1e143c08f0702ba33043db80cd0235066e0bd85108327057c01385bb07521dd437d80d503361e143c0815d198203bc90c8829190e064c65d419b8f02009c1d483c3156d064e479807a81ab009c5d183c301a906260e5802682bf0714013415d8312057404981931be22fc40cd815e82bb064c5f8815f039a05746de419b956a05746de8fb9099a1a5470583770a3637e20c9cbf1156a37e40c98dbd0726057c0e580930336382c40e81af197d066e0c987811b79064e0e7815e831307140af415d82ba2ad20c3c1cf1535060e2b683fa82fb284c0588b2c812323f4048416b844a1eb4516414f829e221208dc213161d03161c981a50f02027c049836902d6028c062811a82d71e140aec3931be205740498369140e37e20aec1cb02bd046e6f98bf3156e281c6fd40e98396032c8b3882900f6071407487811bf503a61d680d511721f9441a810503b103563c08bf28197024c062c0ef109620a403d81c5018a03546768bb3099a340c05c8925106e03443ed80770d0e344a062c1c5099a16ec06282f517b22a6c3bb83c3242e1a54652821101a103160e280ef018a29e45e080db122a354c40e8d55034e321a062c1c5099a20a403d830b047e20dc3ed8687018a28ac557892501120342062c82900f60c2c11f88370fb61a1c41a87e5072a07142668193018a249406d80e901a103165f6916b1745024e0cd809316c6166c0628b6101de2cac0658ae7039e2d1c50c83931052400c03d80d5061608fc4928b1d106a2d7406d87e501d306ac0a040d58f6e1362065c1c5033503160cd81cf0f0a2d1a049c19b0f02073c5a3407b80f635f40e781d280f701ec3c08d9480f7024c64b87851b2601ec67c87b7019a362c59e888b1b1901ee0498c9700f62f3c0d38d8c812701ec5e781d30f0a364c545881d02621e446c584cb0b7604843888cf901da363203dc1c503a5009e051815c803b0724051800d801a00740fe400d801a009c0c4816b0b7a24f40fa81d1003a009c00680c501260e7c2de87750e321c748f1869502d60a740fd817d0f8a171c835806f054a061c40b81f9057601ea049c189003a009c00680c502fa07ec0d483df037a024c2d08942818b221c006c127003a00340d4821d003a08a2006c127003a05f400680938ef605aa006c01d02fa024c0da82bd03f6009c1be818303e600340d38347034620740fa40938386009e0fb80cb003b00740e180c5003a024c37c8026818b00747c1801d038603140fd81a3003a06240fb811b071e1e040b582f103ea1edc06a40c58312068c00e81c303ee1e04062816a803b00740fa81b501d20d1c0c140e9803a07d40da818903f203a419b847f03a3060c44581a281d307dc07481fb0536083a074c1f701d21f9c244921901a103a63ed85f90f02068c419816a803b07442078127073e0cdc0da81890462096c3db847f001a05ac0d1801d0ce606a411981bd11c207ac0fd80e90df61412119c687119a13fa118c183036a07e434c88b901ca144a036c06d1ef908be1a6827e832706141b280ad032508a60fe816a844742f42919046843f027c0e84219a16641ea109c227042629140568b56817702c405d80ad1691084e52280b1815e02c404d40bd89f202f20ffc681135907b6021920882b71e0471340e181c2056c63d41e583ca10bc21684171ec5079636e8431083a44b20ecc3d31885075e92b80328343267c88141458a42148c837413b869a3b8209bcd0907322f7a097c7850f023072096c77b1b9104263bd8be4820b0e3c1d84089811205b43fd40df8b760d5c10d821f025a3ef2069c403215e18e40e340b78b362242059c7810f0a382a04dc09b15c607140d0409b81362c340598785162d02ce0598b1901362c340d080ef161220a45858925162648640a08b0702920412059c09b0f022c3204dc1cf0341003605180b701660df404d82810346061c1dc800d03920624069812f0352076418d8163021205f40fa89650cee19ec20040d3839206240d1818703f60c3418a81a902fa031618381f51116060a059c0b70136061c0eb802b0772003405981a906f203145bc81fa818b0e7414081a302d602cc0d48375062a05f431381c9038606f406f81b50b1a047c0f282d90fce1b246c740b386360c340be88cf03f5026e1db8187013606a414081a3016605ac3bd817d03ae) (ReplayFast.packedGroup 6 0x1760418035086e41dc221806d00be096201ac083006a017421e862280bb00d483b805d0c56420c3828d1480bb020c0b7907720ea01b40018173206e017442882e302f9078e036816f0006020c10784a1093e3f4483f827d10cd05b627c816c82fb098427c81ee806b41d40368083006a3dfc0be907703c608641128850843301b40b78003010601741079037094208061618fd083c7020c0b7907502fa111c83b80030c56420c03283c7188e05e40b9820107420bf48088fd1012a49dc27c84a107d638b20bec083087a41ec0bc817f202203d48394035a0ea020c036803502de000c234817d09f209820bec17d03c5084e0ea817da3160872036c16f0a2e0254001808304be41dc21e806d043105be04184450876110483d907720ea05fc83980f5202205f4041844520f605fc8398741088241d421d90770c4a03d4808816f206e079c02f8212844b0b8c0f3417d8a4605bc81b4083810641dc0be81d3107105f6041907703ae41ec0e490750afa02dc2cf81d3000611dc7e28ebf047a08940be423d8b722be2112c2250479020e418808300061f5483f863320f607f483a8fc50d4641f2041c1ab037a41d4041907a844b145c11241e18c46012c0f9825d048e40dc2919077087a10e4796824f02f641cc39c90811096177409f81e084bb420c558873104ba40da130c1792021091e0b982471e59097e291823c849f091c0c19077086a41d431980752022060427c824f2102176442282e30e6a0752127c7471725091e0c19077048e21c20c1c18303b1091e0c187a720ed060e12381830a46115481b418380b209641238455049e41d421f804b07de073c0c180d084bb05d4839418383061efa0b6c16d2021096e0ba903684b341ec311862503ce084e8288212849f093c123c2472105093e1f78075079a112c12787250e864204128c4f70bb2462c0ea424f87de01d41e6844b0c624254329908109ee176442282e303aa07bc39c85170a4641cc57e82f9206d091e3958206847b05cc81b42018c52002c83f41cb802222720d0c9950a4606820ddc1cf001900a61278bdf047a06ec2dd8029174e0f0c2ed81418752149a014ca31172e093c5ef81bb03962bac123802900fa139c5fb867501a900a6113824f17be0d9c1458a310376072c57580ad0b762e5c12387811822080410b8f1d1e6e2fdc3c281750032139c6078141080a1edc60591a900c600a2100ca310376072c575807502fe085c7c58bf711fe0802127c1cf0375091e0dd8311063a2f444148c0e8487053441f889a84831aec2f54113801a044c2a281a28227003408981cb142d050e0a18a9e822700344438a890482166c27787250226090c35d83f3030e1bbc1284243801a044c40e8a551f9204a4514853d14d1044e0068a9d04863f240948112848700344438a890482166c27787250d76090c0c387690dde0e1c53b829714a9090e35d871d001a1d842e3845914aa00845344241801a166c2dd8763000217243b38a77142e0d341c3877514aa1514068888707e62a2414b8a9c847f1a0430c8762847b1e04608423b95ca02bc5ed42398f022892083c0af01ba12dc08387c10f861f943ed82378f7222ba119d09f0392425a118d0cf03924362114c1d7219508962918ab111a641da0f7c40d03dd079e20681e6843f10341ea421d881a0f420f1c40d03c5075620681d4842710341fe420f881a0fda013c429004d07f6213802680fb01f401341fb8972009a0fcc551004d07de267802683eb10bc01341f38a96009a0f2c543004d076620e802683af106c01341d3882e009a0e8c413004d07262088026838710c401341bd885a009a0a2c645004d046e0a2811a81a704d406941178a5e1b0205bc60d022d000605b8000827b16f409e41b586b20a720d9c8a9000103be077800083470344266805280530a1c3618fbe802f00a400b418994ee1e045434135834648644358189026a394c455418983461c4c3a587530366486443581890c0a05d40a041b38346485c1ac921910d616f438985970e46138c72981d68357108401341a38d12068a0d4c4af0aca12aa0d1c40f043d06260c48000832747bc271851e83131c4c0c482cb026a21ac317921910f9062690b834d06aa262490b834d06aa21ac3898189111a1d4c09a88aa83130b243a581350f35061e3b4897d0ec505f606891eb00a500760e7801c82bf04d4025415d8a46148482b4125a0961494870411ba0ce149489940a98896024c26980a8822b09ec180882281d319040398980812302440be40cd857e090451b40cb822a113c01340b390c222cc23b8af881470fc40134093889a0794013407b8a16009a025c0a300190006000800d813e0032013c027009601ec6dc80cb1b7e0bd490b80b280f7046c025802700f6062404980cb1b7e16541bb81b7015e1f7c42d85531b6901ee013804b019636fc0d98189012603341ae87d90fca049403d848901d10496013804b019636fc09281b2819b012c01380cb1b7e06cc0668125905202ca066c07b0096009c06680a50096009c6d98db50b6606cc2cc80cb1b7e16ec4c88189012605740e29003030e2f6425882f5014e02b42448397029a03743ba8777194a1f9c3f587ed0e221c2c34a87db1142047c24c84ad095e11441fa849b02be350c343812510fe07520afc3350cae266437e411b8096)) (q (ReplayFast.packedGroup 6 0x372a0bdc1c92259043e0eb81fd222903ce126818f22f90206133825d026a099c0798009010103ce08782c3026a00740798609057e05ec13c877b1b9505ee00e81350586043c0798609057e0a7c13c817a853f007409a82c3021e03cc30482bf05960a7c3bd8dd4859719ac1618237013e007408780f30c120d1c11e8b1a846f031442c885f0fca1f8c11b42bf9b92374c1a3823d1a1d03ce00e810f05920b0c09a82bf013e03cc8828075058d0b26164800d09823702164c4cb096a2a7a163cdc9154e2d4c0838dd281e7099c09a80090102043c16182bf003a032c049861307da0fbc0f681490a6603cc6e48aa70e5a374a087c2c3026a027c163829f0202055c1c98369140e1e0408742c7803a04d413c82c58f02073a161c135214a007413c812f825e04260848be68583099c12e40818536020215fc267057e0976126825c8547099c15142bf826a099c14d817f057e024c160832722d908be1178ae0858300744438338857f129491442bb84c2056a15bc2b703a606ac86542b7a1ae072486640998c16011c3a7404b8132012a112c2250095086610c804a8307060c025415182a2012a159d191009500be017804a8563231402540a98152012a157cc7300950ab6287804a8553451c02542a591fe012a0d1c1a300950a86481804a81a7034c02540898112012a14fc75b009501de03b804a81bf037c025429d905a012a14dc59d00950486090804a826304c402541298252012a14cc3c300950a5e273804a838f071c0254295936a012a149c45900950a464d2804a851f400c025428da08a012a142cfbd00950a06903804a84ff20a4025427d8e46012a13dc88f009509e6425804a84ef206c025425384a6012a13ac49d009509ce2ed804a84db22ec025426b899a012a133c5b9009509862dd804a84bf134c025425d8ba6012a12dc5d1009509662e7804a849f166c025424d8b32012a123c1c303fa3ce2118c0671ef901ee225807a837f06fc204807a839b07340254073846201cc865423d87521c32118c073004e3cea115c1c321b102863f880848133028404c878a84534134359904e844b13ac3df4219870e451c3b485c70d76116a107c1c3037a3cf20e2cf3f03ea438a0ddc1f503a606ac7aa400d801a06ec54e400d841e003453d80ef0431003600681bb0f0a2a72006c1bb153a2afc0e28a2d001a20a409a8a8d043b249409342198f022b02107c785157d081e10381bb14a907160e2800c840f1e1453142018162330c0568b6483df235c50a41df85b623bc3f0415d8bfa077a092c15d0249060e31786590caa011c0c141e780760f5a0f1cdb10f02361a0f0c597009507560ea8f5703b244520eac02703923d820e7cadf0f0a2aa20c1c1c70252394a0bece3b0f02374a0bdc77b155105be34083e1047e1bb44ae861c82db32448028cda82b7277c8578778822b04540eb81c31ec905462dc916d09ae1efa08acf6f03b244c2087c7851c75040e0818f6503923d6a081c02703b24462080c78502b503ae82781bd209903a686c86ad21b5035e35d8960810711dc281407f8ffa48d2039c1d903923ce2036c23103fa08a202fc455044101767fe85231f8d015e01381c31f4901466e980dd17c901260ec81c31ffd01167d181fd1f5100d60248485235d00be09486ff240d003e34a81a88017028c11540098e2e012a002c0051e7a076486b400583a607d479d4003806a3cb40018725000a070c0ec802720f641dc91b9074800b000c26280351e5a05bc002907b0006078401a8f2d086a41d400490810bb213dc42282e303dd0026002909520f5001600186430c45000e01a8f2d001240dc02b800320f6070c00282dd22da41dc2918258800b00d4796800b20e6000c83d820d0386002481b8057000a02143d882e303ce145c291853120ed001601a8f2d000641ec0e18009206e015c002802f20ea003c291805e801f035c0f34003801641cc01a8f2d001240dc02b800f21062ac410382e520ee01440f38435087221d443f9075000603ac3da802f1242054494f9011021e040c08080731efe3f44022858680a300d4796800f2106081c8f89076801f00d4796800f03b2009c83b907500a248da007c0351e5a003c21a907504a24254840400f806a05bc796400b806a3cb400581c320f6009c83a805d00fe41da005c05d20ee002481b800b21522ac2005c0351e5a05ec808805d20ee002481b81e710ea03ac44c9260801300d4796816f006a3cb40419075004e01b483d8439000601c401780091efe040c005817d253d002e01a8f2d00aa3f44036907b00e2311c22a800b010641d40138439000600247bf8103001a03a43d24009806a3cb40419075004e01b483d8439000600bc0f1816d03aa21dc40887cd0bb2087c84085ff20fa060c3198071006a3cb401780271d7e4a7c00480551fa204540078b95188e404417d82750e1200341b0829f013e073c3b0824d0715078e01a8f2d010641d401387b105c605b40ea4183820208020bec7b105c6079c28b924a810701b483d80351e5a020c01a8f2d00da41ec21a816f830641da041c1d901c641da036c0351e5a070c321806d089645b40b3853080db00d479681c30306017e83b84332085017601a81831e5900d60418035086e41dc221907b0c4a01b402e903700be41cc3a081e710ea41a40f1405f84b6) (q (ReplayFast.packedGroup 6 0x1640d0863f1fb20d7c20a82490d9e01e202cc065003a017c068806b041201e408d828b0d9e18fc1e0404380d6021403c804300d6097c22383db010a007402f80d102fe0a24145826f00b2025431f809d04120b5a04ec01d00be03440b9811a808701ac0428043096203ac00e82890b8a0a02021c10f008613ca042c09304be08ac00e828904e2024c12c920080d70a5c8f84059849a105424c806a80ab083c0e2404f889206ea00ac01d000f001c0278261026a0a840d1805503ca057c09a826105420054140828905c1005600a817f046214d200ac5310899001e04f8059003a001c3c08015214a2f6a00ac09f00b200740038781169209fc6bf8135034600340d285b5029a0e5c3f6811f09b2057c6e0808505ba01d404e8d45066a06043aa8753002a1e9c858807a813b09fc6bf8581032e1bec0948d04810b1e046224007826a068c13f8dcb16de36741b4838f214a2ffc49284891ac61f9c3f287db106a041426c833504fe36744ea800d02be0c7c7098e1b22f20b742c780ab014e001c0ca8085024615a202cc01d009d01566e187811c35013e080812c802705e40a3807b0026209c2954035851a0a6434640018002190c8b6880d0a61000e3d381f1114d0006000803500f2429402786430456024c12f807b04b605940b3801d02a2475c101914909c613a42ef85e7018e0fb40c3868d07f2086c1174001806a01e402c90a5003a013c04f86430456024c12f84b100f6060415882250a7607b416d825b028e0a0c000800301c2082402a4059803a013c04f803500f2190c115809304be12c403d8309214a096c0ba82b10a760a0c0018055003a027c39d86a7058d0156105873b02f5013e09a803580f2190c115809304be01ec01a804f0062015419a90b10ea9015602a80790c8601ec049803504a600c4802801d01c1015603c864300f600d4018809304a6186c00e80d100aa180c0ba80590249015603c864300f6024c01a82530062186c00e80d100aa083400e80d100f2148402c812502ea432202cc13f03ea115431f8181082a0cd4193868a80ab01e402a4035803a034403c8003006a082c79d80558a46148479584551e8900d6001809f00f2190c115807b0126027411380591e7600b439487f523b249ac042800700aa3e3c01a8fe680b317f400e80d100f2190c115852300b23cac050815d0e5200dc7948171015202d479b40a18c4a21cc44a873b0c950166016805901421ca204ec09f000601e4321822b0126097c06781331e3a3e3c39d80e680f303ac2588079013a019c008808d05961014036409d803a017c0688173013a03ac03c84b104521acc29190d880cf03cc03c808f00ce01b2079c07901d612c417240eb81d205fc03c817901d60b8c21d801d02e6017c068822302e605e4074817f00f203ac171843b003a017c06888d905d603d486c8523209d03ae074801d088210dc0b9805f10820342074c079003a017c06880eb1c0603a486c852302e6413a074c05f1c0601e40368fc503ae03a2075c01d00be034403c90e303ae435c469817321d614940754079803a0ba403c80f301f20ada079c517105605cc092898f108101e628b882b088a01e40b9884080f305cc22181ab088a145c4158179024a01e4327860915fa098409c849301e6053a03cc2eb1082049431886530e4a04e427c8461049a09dc1528575092a01e4001803704250bae8658523209103e6258844301f21962174c05f01a10ade2588515056d06ae0bc9025003a06ac21e817900be03440b988d885cb111c02f853085c7433487190bf01ea40a2170c2e10d561acc87642e1a1c61a9c87340d7851a0acc06b427b869e0d5413d42df9512053451442dd89823c4214fc631053e195216dc25f08821bca004c0cb0012024a16cc6950df6071a161c24f05861da216bc17303410b3e85282ce85a3429451441bda0ce07f48304045808a06f40d58fa4859f30745c48e3b1c4e281c56f42cb80be032a099c13314750b1e6268b9d18d22c0c6308a4d06d2146a161c34d050904e62588279027200741614139827200741644139801a130409c42c3896a0b2426582af8f022b2a07cc0f9046b093414741f589ca1aec15640f980860f2c4db83e90dce03e20e9c28703a9018e11a8062833f093c4aa4115813e286a081c11503b204548f8810303ea44ba08ac10323e23d940e98f6c820713648f88103022a0964157860d0eee071c32c83570492067a157d1f102060ebc08a41cb880a100c2ef81ca853f011c32c422b853e0764115429f9e76075c79f4267833e071a12ec5010ec5091e0e3812902a50886127876883a30a1c03640c983a203220eac247219e009c79f41b1836214842919064836306c4830400980d2002448c40698f460f941e583e70bbe01a404941bb8376075210cc1210cb107460e881c921ed07461f781d1053d032687e81fd21e502760218067086e023a02fc05f110e45b2045c0c9019e0274157405f80be022c0b98539044105ee12e817b146e2bc41618bfc82f7099c1c9817b001a0b14511871d05e20864103417b872605ec7888e1082f705ec5ba82c386d2085a0bdc3931e21043e0bd81bd021d05ee0bd81d30356445a0bdc17b2241017e0b988870a7613cc008805e857f0afc0e481fd20650afe81881d7205d0a7e0eb90f284bb0b1c5f2412d825a) (ReplayFast.packedGroup 6 0x96036865900a9002e126800b051d001600280710589002e00283e107c6002c0c5818f031a00940418065007d020e09980c9075a04d411e8111021d00fe130835901920eb42bd8133000a01c4093815b007e196413f80bb026d002e130824d08ee00141f080c9075a04cc03880830a0215fc07c84df024e002c09680c902660eb400280710cb2086413f80850e9e192437d90a50302048c0a485b50e661fa43d4852901460aba005c26108ee001407c81270a02121424183e101920eb409980711c0604b43c08fdd04322b2c5328287001501c6130824d036a09e4038848308ee0972038c24d00e201dc036407181e601dc02a87bb0432004202ac26100f6074c1d4815a800b04cc06483ad00aa001409a8659054601c404f8887012609e414881d30f0a04f42d782e715a2288c54b81ff01aa18744758a848127001409a812480e3017c002c13301920eb4126800500da02dc25483cf051a04aa036c2611c0600dc0bf806d0cb203fc14780990d5101b61d480a6800b098409980c9075a0014036815b0752072c0e9406d84c203241d68133000a0934049803f00f6120c23b806d051a04b2002c7bb023a001202ac13301920eb402a901302e601c404e8005848e00140948011850e01ca002c261049a1834181846304320ccc008828707fe37bc002409d84c20154809817300e20934049803f00f611dc2bf8119048e13b2038c261049a045c08e809c80ab017c13080c9075a04cc09a8055049a01c432c852f013b046c0494071826a196404e405584c209343d3807101c614b43ca87d3027a1de4143835900be01542bf847703a904ce0998297103a032409f8135024e1e040f28ad2828f098445984630666466c12b40a184c2093401b80e5007e02820a0c84d04cd04ce0998141052e1962099c26102820a5c0998193024e207406483ad04fe02147e4874f02461bac3c08189124a2a620a0c133052e04fc0428752827f03241d6881d058904ce40e80c9075a0b14099881d019209fc09a86eb026e049a09dc7430cb104ce14b829f026504de1d6878103122a6449290a5147104ce14b881d025b03241d6812b81ca0b12092c0c9075a0b12091c78114710326064888704c2049c064801d04fe2a9c15281f281930074064411b80f600fc6f740c985a22a2411a84b104be032409a8aa702222a840898042822301dc02140c9953e16dc1cb8127029a1ccc05187eb0fd222843d4801f01920a0409486950df607ec05184a70a51043e1038a37059a29c2086c029072604da082c391048502f605e87ae81930694064410198a2077a07dc251004d03e60f0856281eb181c0f340f383c205ba06ac24f047d02fe13d88e4817b093c26140bb83c2107a059c24f10f502c635882808137078492c4007803a001a04bc24f0d35023643487cb16962d4c3bd8b55011a025c58d8293070e213c04d409790d2203c3f788631002025c04d80b10cea1df419d91b8812f093c139887b16764584572408d969603748528ae4810f0a2c0358079023a08aa01ac085021900be05f8754804702cc03d4007805e001c0068c45049e027c14c81b3194e033c05d828b0e7a008c6a2402f84c20e940a0401f891205343f587e901f622843d4856703520b642944013813e007400f8279002636044998b3a803f027c00e866b0cba4294159867514a6325404d8c83173e32641c981c08027429404f809708c2039c00987850119004e127846102520ea4140869d00262554120803480270a0434e81290c6e0a4c1c18461013e025c07381b504c2093c06780870ec2220c283802f1f5e3e9c28b801f017a004c7bd408785021a741498383075204a4230809f012e039c26c81b504c2093c1468035010e2bf4033807b100a007c3d3801303020c243c28b4301aa3282073c4d902be04d407388d502421b843aa80c702fe03c6298807a81cf027c067801d050e3e547c9840b0d4e48947cb408d89622d0c67f8bd705da2a5a033c08d108e019a072c0850ea903260728900818f093c421828d0552021c13640bf82fe09fc8b68092810b02fc069808502fe024a042c17f01a602fc04284d88013136400440bf8e8e09840c18770816b09840b040b38a56229a055c15716a5010e3928042814f0a1c03c40a188ee01b204ec07b012609f413480f1007e0964059801d050a04a409d8287045501b635e86170afe1404199404b8f0a375201fc04b03ae00fa025ce6103b23c1201fc1c31cbd00de03d817f019205e401b82bf00da0074068803f0392148c831817300f500fe03d9117009608cc153803f0fe618b4437809c807f0a9c26a81da806f01ec03682bf03fa075c01b9093007e1ab488c403783ae007406881e500f622c415380370fe618b40958111013b05cc0de4097816207ba04ac0bb0f0a1aba035c28b0249018612f82c080871dec0e74031852e08d402180610c3600c47c4848509060dfc00e80df04aa0a24037828080c301ac021889f009708b403d4043808601840bf86350096196404c86548097018402183c7214a019404b863502f2007412f808d009602541458499017e124c0ac409580f20182025c04b22ad023e0ba812480c308d4021825f00b3060c08e81c6808701ac02180590126121403d405982e6007402f80d102fe010c01e806b214a0184032808f04be111c04a83db0922)))) (q (q (ReplayFast.packedGroup 6 0x10600580a303ca076428e80290162347a01cc039071a0074023829700a2005c07b803b049a0a3c258800b0a2e00d404281e5005201042da828700ce050404c804880a3002c28b8035010a04840948281013203942fb803680770a5c0428051013200ec0ce874e808301e47f381d91e4500ee02882970076016200bc0170f02016a01dc0530db200c4028829702761bac277800b0a2e00d4230801d02e601040aa81b101ea181c01d88490f3e414c113806a80a7011c028829702761bac126828f08ee05a404840518016145c14b8035049a0a3c07286e70dd60284126828f052e002c28b8035006e214c241847701ca011c0b98091003a0d4c04389990ca1011e33b881d0016145c14b8035049a0a3c00e81dd008e05cc050828b06e201cc1998054808f007440e800b0a2e0a5c01a8086801b2d2c0238ca88017002c00e813501a1002e00e800b001a027c055400d8016014c44381e3010201443c08e3b214a04bc044800d01c101460408061110e025435290a51ba6034c0f1812f00a202a604180890fd622840ec81a8812b374c04080610cb20934443805f214a0a3c081812f09061bd406d807b19621a1433f80328103221c0f18015010237a4338837700ca374a040c19106d20e3c3c082ce8017007406890a5001501b66e98dc9111632c2005c06d04f6025404b83870cfa1a0c00582a9052617ec01992230d42054c926805f010202f4004807b0152094c0ba82d2812b221c036809f012a01dc37a807d1c22334c6e98da316ea00841788d2506160a4c1c18d6a80ef301c5fe8bad11162bc2036c061049e207432c8887019603540368dd31b46027c02f8077051e2dd471682910496074c3ed82e7106e02e46b540d580c21964443881d049e2f945eb809f00be01dc1478af100520a4412581d30fb60b9c41b80b91791032e40e80cb00da2eb404f804715e1032e669809f008e2dd2036c8870dea0184069804301aa01b403a87eb1142003e32c80d3103a093c14780710522074c03d828107de003a04dc373008e036c10a809a81770dcc05d408d809e1fdc065406580ca40ec05f4005811a001206dc1af0009036616e800481ab3c4400240d383ee001204ac0950009018e0318004819308dc00240c784760012062c9110009030e10080048183041c002405180a2001203fc07f000902fe06280048177085c00240b784c20a82059c211000902c62d58004815f3b4c00240ad83720012053c9150009029628d8004813b0984293409b920e0012049ca070009024613086d2811f0bdc002408991960012041d161000901f6783800480db22bc0024067884a0012032c1b70009015613084fc809b03640024047815a0012021c0dd000900fe0578004807309843bb402b914a001200dc4c10009004e0028d0f0026036c1cc855e802700142368d0e802303f4002400d800a0a5c03e4005803a006c0088aa7008600440898aa1000a01dc06840058056004454f8a17000a02cc0098a54800b004450b8a290022044c550900514ee0014006888b057a29541398a88805700440898aa1200a29dc131829d14520e9415e8a888037006c04f802a8037098400d801d00220014006829b106604c405984b1153e29a438880ed145100ae00e8011005629a409a812704fe0014006803914520b7c0a1403984fe1e84015c261000a003400e8011155219c450b801b026a049c140812902422a7c0238039014a00ac0a5853106fe29dc01f8aa1054202c426c83dd05aa01ea01fc7570b2606143658422805704a40908047003a004454f801b04360a041d48aa906ee001400686710eae164c0c28135024e09fc520802b007e45ec122875506c2013455086cb10b2230c47184f71d5d0136309809b0a220ae4026403f82520484023801d00222a7c00d8135024e015455080b1007e039202ac005001a19c43ab8593030a007400886cb10b2230c47184ff079a07a453b403f82520484023875507ba066a01cc135024e00740088a9f0b660014006845305920ddc33887570b260614215889310be137c27087e315420664058811f0559006e00e801114aa027c50b801380220014006888b153d004601c801101de006c8528013005229fc13f8135043a2a42009c2610022027c01f80390112049c24b834d02ee19ac29b90a501de0a6c002800d04fe0a14073801304ca1bec380816a807f004401c853701de00140068a1314a2222c53e4039813e1e14852803f1591006e85284ef00220eb400281b500aa027c13c84d9007e04d40af8065069a0e1c1368285017e18dc00d81210dc20a34063806701e1006e13086370272093c1439225007203ac146866524ae452c0df801b2035019609a812704fe0044077800504f213641d6800d044219ac032801301ce05ac492809080cb0aa411086110526057c098867d0e22099c3a986390512023a01fc0110f0a00fc032838705250196002800d146e0d1c5384055a14a00443c28a2f159203bc13f813514fa2a3c0938205022900fe002800d1446222c1034011a14a027c11c8123000a00342c980c1075a1e04162827f026a2a6409384890fce1f943ed8835032a17e408f8a65124a062415a8121149e226c539400b84c20e1c27180c2800b0a5c09980c9075a09340058005026a034c042806d006e004404c8120800b03241d681330009) (ReplayFast.packedGroup 5 0x35c02b403380061962017c01f00260644017803308ce0064045803d011900ce06780c300061964022402f851e09340f08068803f004c00f828f09b2120c005867b0d02000c32c8025006608f40e8401f849a093c347401184d60a4c0088dc08027004c00e8015000e002c14c8097075219ac008c0111a0d00563c280008027207400e800b80021dec02540038e4a000600e809f0002000c0558013214a04bc0058015003e02940498695016a1bd200fc09f0002000c055836906ee37a2005c24d001612c4147400b8026000c00090a5025e010c00585b3052e028c00f81e304ea1c6c01880e08027000c000817c800700048528003180e006c0da827b005e207404b8387062e2ff43358012805f00048528003013e093c005851700ee0a5c147800f80e20a440124003805e0004127800b0a2e000c6e989251b4602d413983a504ea1a54669871b051e02cc692806f033e003c14b840705760a4401b400f800600040178dd3001624946d1827319a600d4708869118d1000e017803506de0004007881d012e000c33580af01921f9441a82730172366a007c043001e000400585b5006a027c09c86af00da0e4c056400f808600d4000801b001e32c40d380db0056343c37a858f080e376a007c00100860e4c05780d90fd601d4450800e806b00bc000809f214a002c5a98b7515e20e4c0578043124a036403e87eb168601d445082730d5e003e14b800e805f000404f90a5005e207401a8b7515e22cdc493838305262c8a01ac001005e20748528035180e2f245d6801b200a0e0c01482930b1e03340154035805e2074000800b0b6a00d46698d6b200a0e0c71682930b1e01fc6924035800200bc40e90a50016010c00d8035192205b41c1829301ee0a1c0f2825f1fd100d6000809b01b619ac1c982b31a9d00be852802f056619ac1c181390002027c852800b05260a540098e111b922ff45b68d1b1b3616cc1b48699020a0b1a009c001013e004c5ba8af1068e2c8a009c001019a031401f801317c900be04f8001179235ac6a78b371ac2010c05340038002207404b80031b91005e34a8280800719ac0324001813e00d400082710501000601a82810252048400b815f00021d540f586170dd2002c28b8079000601ea000c03502521d140ba801702be00bc005807900023cfc877904f01f6148c867843321b100d613f809c802f005c26c80b700d2002c28b8035009e014409c81e5214a05cc03180f700b9005e00e800b0a2e093414b828f006a12c4023803b0072429402880f7002e054c72981e5008200a408685b51fce019c1438049004e037c4128ff908ee051a01cd0a50071)) (q (ReplayFast.packedGroup 4 0xc00e8005002a001c5ed809f018e2ec45728bdd0212023c01087c31742215c04b866b017d001e001801d000e09e440e829709620a1c32c801101d20752003c01d000604bc002c0010f0a0014003829700110016002800b007e032435280a5067601f2004c003000a002c32c800f000e002403a80c0801f00740068001049a0a3c00581450ef6006c021888700be003c24181030d4a00440548d888023000c40e8034801f000c0058659008601ec0808f27004e3fea006c00103e6068a002c01d00021e1404f800d167602d434a8005169209d438d803115ed0016001800b008616dc00288e8801b000404f800f049e1e14005828f01061fac450800d1692207412f807103f22d32006c00b008616dc1a388e9002e2c6a005c00b013e00043c2877b001a2d2a007c0010006055c4d4400d839a09ac5bb400b803a00040c8800d00261cfc0058297018604e400a800719520d042c980bb0cea058c00887df00561c1c016838304da200c42d88a3009a0d246a3869508e20ca40d6810b0d6a087c8ca82aa801b004c0c8801f005e1364006801908f6121400184d9049a002c32c8025036a0b0c02f8022801b0004017801f0026064400787850019003e00184d9049a00cc007800a806b01c414840338002000c02f803300161cec16180711e3e) (q (ReplayFast.packedGroup 1 0x1400a8009000e0ea404f8ae5103a06cc14b8bbf00e20034014888707be2f32004c003003a001400383a9002a027c5728bdb17ba042414c8930800f) (ReplayFast.packedGroup 0 0x8528005003a000c0978001003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34988 : (runProg 6 (evenMask 217) (s34988,get4 s34988 0) p34988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h44 h56 h64 h72 h76 h80 h83 h84 h103 h108 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s34988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,Z7140,(R u1 Z3 1)⟩,⟨(R (R u83 (R Z985 u81 81) 83) u84 84),Z4687,(R (R u83 (R Z985 u81 81) 83) u84 84),(R (R u83 (R Z985 u81 81) 83) u84 84)⟩,⟨Z1800,(R Z5285 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2529 49),Z5772,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3733,(R Z7509 u24 24),(R Z163 u12 12)⟩,⟨Z1229,(R Z4832 u72 72),Z1229,Z1229⟩,⟨Z1961,Z5429,Z1961,Z1961⟩,⟨Z2777,Z6094,Z2777,Z2777⟩⟩,⟨⟨Z360,(R Z4031 u72 72),Z7702,Z360⟩,⟨(R u83 Z1403 83),(R Z5083 u84 84),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2170,Z5530,Z2170,Z2170⟩,⟨Z3019,Z6550,Z3019,Z3019⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4464,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1532 93),Z5180,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,(R Z5655 u103 103),Z2329,Z2329⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6948,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3577,Z7213,(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R Z4763 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1829 44),(R Z5318 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2576 49),Z5805,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,Z7534,(R u65 Z233 65)⟩,⟨Z1309,(R Z4852 u72 72),Z1309,Z1309⟩,⟨Z1984,Z5451,Z1984,Z1984⟩,⟨(R (R Z2836 u103 103) u120 120),Z6178,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z465,Z4164,Z7742,Z465⟩,⟨(R Z1438 u12 12),Z5110,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u44 Z2197 44),(R Z5560 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3044 127),Z6734,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z715,Z4531,Z715,Z715⟩,⟨(R u93 Z1590 93),Z5211,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),(R Z5682 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3331,Z6989,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7316,(R u65 Z64 65)⟩,⟨Z1134,(R (R Z4788 u72 72) u84 84),Z1134,Z1134⟩,⟨Z1857,(R Z5360 u84 84),Z1857,Z1857⟩,⟨(R u113 (R u83 Z2617 83) 113),Z5845,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨Z290,Z3868,(R Z7637 u24 24),Z290⟩,⟨Z1343,(R Z4874 u72 72),Z1343,Z1343⟩,⟨(R u56 Z2040 56),Z5471,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2933 113),Z6358,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,Z4227,Z7835,Z502⟩,⟨(R u29 Z1473 29),Z5133,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 Z2243 44),Z5596,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3072 44),(R Z6824 u24 24),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z807 80),Z4580,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5237,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z5717 u103 103),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3392,Z7057,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7353,(R u65 Z115 65)⟩,⟨(R (R Z1171 u19 19) u24 24),(R Z4808 u72 72),(R (R Z1171 u19 19) u24 24),(R (R Z1171 u19 19) u24 24)⟩,⟨Z1924,(R Z5387 u84 84),Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6006,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z314,(R Z3992 u72 72),(R Z7658 u24 24),Z314⟩,⟨Z1366,(R Z5057 u84 84),Z1366,Z1366⟩,⟨(R u45 Z2084 45),Z5496,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2983,(R Z6462 u24 24),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z545 76),Z4349,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5154,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2299 45),Z5622,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,Z6848,Z3202,Z3202⟩⟩,⟨⟨Z906,(R Z4627 u103 103),Z906,Z906⟩,⟨Z1755,Z5262,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z5740,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,Z7093,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3538,Z7147,(R u1 Z9 1)⟩,⟨Z1004,Z4723,Z1004,Z1004⟩,⟨Z1815,(R Z5290 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2549 113),Z5781,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3741,Z7514,(R Z167 u12 12)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4838 u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1965,Z5434,Z1965,Z1965⟩,⟨(R Z2781 u120 120),Z6114,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4043 u72 72),Z7719,(R (R Z377 u16 16) u24 24)⟩,⟨Z1413,Z5089,Z1413,Z1413⟩,⟨Z2182,Z5535,Z2182,Z2182⟩,⟨(R Z3024 u63 63),Z6586,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4492,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),Z5190,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2333 45),Z5661,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6955,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3586,(R Z7230 u24 24),(R u1 Z36 1)⟩,⟨Z1101,(R Z4773 u72 72),Z1101,Z1101⟩,⟨(R u44 Z1833 44),(R Z5325 u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2587 49),(R Z5817 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z257,Z3835,Z7540,Z257⟩,⟨Z1322,(R Z4857 u72 72),Z1322,Z1322⟩,⟨Z1999,(R Z5456 u103 103),Z1999,Z1999⟩,⟨(R u56 Z2846 56),Z6198,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z481 u12 12),Z4180,Z7761,(R Z481 u12 12)⟩,⟨Z1443,Z5116,Z1443,Z1443⟩,⟨Z2215,Z5567,Z2215,Z2215⟩,⟨(R u64 Z3057 64),(R Z6752 u24 24),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z742,Z4544,Z742,Z742⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5216,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2365 109),Z5695,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3339,Z7010,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7333 u24 24),(R u65 Z68 65)⟩,⟨Z1138,(R (R Z4793 u72 72) u84 84),Z1138,Z1138⟩,⟨(R Z1866 u108 108),(R Z5367 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2647 56),Z5860,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,(R Z7641 u24 24),(R Z294 u72 72)⟩,⟨Z1348,(R (R Z4880 u72 72) u103 103),Z1348,Z1348⟩,⟨Z2045,Z5476,Z2045,Z2045⟩,⟨Z2946,Z6367,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨(R u29 Z1477 29),Z5139,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2248 44),Z5601,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3093,Z6830,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4591 u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5244,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u44 Z2446 44),Z5722,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3397,Z7062,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3688,Z7365,(R u65 Z125 65)⟩,⟨Z1177,(R Z4815 u72 72),Z1177,Z1177⟩,⟨Z1937,(R (R Z5394 u84 84) u103 103),Z1937,Z1937⟩,⟨(R Z2731 u125 125),Z6030,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z323,(R Z4008 u72 72),(R Z7664 u24 24),Z323⟩,⟨(R Z1382 u19 19),Z5064,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨(R u109 Z2121 109),Z5506,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2987,(R Z6478 u24 24),Z2987,Z2987⟩⟩,⟨⟨Z557,Z4360,Z557,Z557⟩,⟨(R u29 Z1503 29),Z5159,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2312 45),(R Z5627 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3208 u125 125) u128 128),Z6853,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z927,(R Z4640 u103 103),Z927,Z927⟩,⟨Z1761,Z5268,Z1761,Z1761⟩,⟨(R u113 Z2512 113),Z5750,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3463,(R Z7110 u24 24),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R Z7203 u24 24),(R u65 Z19 65)⟩,⟨(R (R Z1012 u19 19) u24 24),(R Z4754 u72 72),(R (R Z1012 u19 19) u24 24),(R (R Z1012 u19 19) u24 24)⟩,⟨(R u44 Z1820 44),Z5296,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2553 113),(R Z5793 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,Z3787,Z7519,Z194⟩,⟨(R u29 Z1260 29),(R Z4842 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1969,Z5440,Z1969,Z1969⟩,⟨Z2785,Z6130,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),Z4144,Z7725,(R u1 Z408 1)⟩,⟨Z1418,Z5095,Z1418,Z1418⟩,⟨(R Z2186 u108 108),Z5540,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3030 127),Z6658,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z671,Z4513,Z671,Z671⟩,⟨(R u29 Z1555 29),(R Z5198 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z5667,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,(R Z6974 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,Z7251,(R u1 Z40 1)⟩,⟨(R Z1118 u24 24),(R Z4777 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1838 44),(R Z5341 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2603 113),(R Z5823 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3850,Z7544,Z263⟩,⟨Z1329,(R Z4862 u72 72),Z1329,Z1329⟩,⟨Z2030,Z5461,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6238,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4199,Z7782,(R u76 Z489 76)⟩,⟨(R u76 Z1451 76),Z5120,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2232,Z5574,Z2232,Z2232⟩,⟨(R u44 Z3062 44),Z6797,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R Z748 u16 16),Z4556,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5224,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2386 45),Z5705,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3355,Z7029,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z87,Z3647,(R Z7338 u24 24),Z87⟩,⟨Z1143,(R Z4800 u72 72),Z1143,Z1143⟩,⟨Z1871,(R (R Z5374 u84 84) u103 103),Z1871,Z1871⟩,⟨(R Z2675 u120 120),Z5958,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z298,Z3881,(R Z7647 u24 24),Z298⟩,⟨Z1353,(R Z4886 u72 72),Z1353,Z1353⟩,⟨(R u56 Z2050 56),(R Z5483 u103 103),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2969,Z6386,Z2969,Z2969⟩⟩,⟨⟨(R Z536 u12 12),Z4248,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),Z5143,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2256 44),Z5606,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3102 u108 108),Z6835,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4604,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1734,Z5251,Z1734,Z1734⟩,⟨(R u80 Z2476 80),(R Z5727 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3418,(R Z7083 u24 24),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z7390,(R u65 Z129 65)⟩,⟨(R u83 Z1181 83),(R Z4823 u72 72),(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z1947,(R Z5403 u84 84),Z1947,Z1947⟩,⟨(R u56 Z2748 56),(R Z6054 u24 24),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4015 u72 72),(R Z7680 u24 24),(R Z347 u72 72)⟩,⟨(R u83 Z1388 83),Z5070,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u44 Z2138 44),Z5515,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2991,Z6498,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z594 76),Z4396,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1507 29),(R Z5166 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z5636,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6875,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z4651,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1770,Z5274,Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z5758,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3489,Z7120,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,Z7207,(R u65 Z24 65)⟩,⟨Z1065,(R Z4758 u72 72),Z1065,Z1065⟩,⟨Z1825,Z5304,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z5799,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,Z7526,(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z4847 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R Z5446 u103 103),Z1974,Z1974⟩,⟨(R u56 Z2797 56),Z6150,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4155,Z7736,(R u65 Z447 65)⟩,⟨Z1426,Z5100,Z1426,Z1426⟩,⟨(R u44 Z2192 44),Z5554,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3037 127),Z6682,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z696,Z4520,Z696,Z696⟩,⟨(R u29 Z1567 29),(R Z5202 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z5675,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3324,(R Z6979 u24 24),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7310,(R u1 Z44 1)⟩,⟨Z1124,(R Z4782 u72 72),Z1124,Z1124⟩,⟨Z1850,(R Z5349 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2613 113),(R Z5830 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z272,Z3856,Z7559,Z272⟩,⟨Z1336,(R (R Z4868 u72 72) u103 103),Z1336,Z1336⟩,⟨(R u56 Z2036 56),Z5466,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2916,Z6263,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z498 76),Z4216,Z7791,(R u76 Z498 76)⟩,⟨(R Z1461 u84 84),Z5125,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R Z2238 u108 108),Z5584,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3068 44),(R Z6819 u24 24),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 Z759 80),Z4564,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1649 80),Z5230,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2409 109),Z5711,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3375,Z7044,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,Z7343,(R u1 Z92 1)⟩,⟨Z1147,(R Z4804 u72 72),Z1147,Z1147⟩,⟨(R u109 Z1905 109),(R Z5379 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z5982 u24 24),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z305,(R Z3980 u72 72),(R Z7654 u24 24),Z305⟩,⟨Z1357,(R Z4892 u72 72),Z1357,Z1357⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5489,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2975,(R Z6450 u24 24),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z541 76),(R Z4296 u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1491 93),(R Z5149 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5615,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3158,Z6842,Z3158,Z3158⟩⟩,⟨⟨Z894,Z4616,Z894,Z894⟩,⟨Z1749,Z5258,Z1749,Z1749⟩,⟨(R u49 Z2496 49),Z5733,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,Z7087,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z148,Z3727,(R Z7504 u24 24),Z148⟩,⟨Z1190,(R Z4828 u72 72),Z1190,Z1190⟩,⟨Z1953,(R Z5410 u84 84),Z1953,Z1953⟩,⟨Z2759,Z6071,Z2759,Z2759⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4023 u72 72),Z7692,(R (R Z351 u72 72) u103 103)⟩,⟨Z1396,(R Z5078 u84 84),Z1396,Z1396⟩,⟨(R u44 Z2151 44),Z5522,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2997,Z6518,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4444,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1527 93),Z5173,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z5645,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6909,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u83 Z980 83),Z4667,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1787,Z5279,Z1787,Z1787⟩,⟨(R u49 Z2524 49),(R Z5765 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3508,Z7128,Z3508,Z3508⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,Z7141,(R u1 Z4 1)⟩,⟨(R (R u83 (R Z986 u81 81) 83) u84 84),Z4688,(R (R u83 (R Z986 u81 81) 83) u84 84),(R (R u83 (R Z986 u81 81) 83) u84 84)⟩,⟨(R Z1812 u103 103),(R Z5286 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2530 49),Z5776,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z164,Z3735,(R Z7510 u24 24),Z164⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4833 u72 72),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1962,Z5431,Z1962,Z1962⟩,⟨Z2778,Z6102,Z2778,Z2778⟩⟩,⟨⟨Z366,(R Z4032 u72 72),Z7703,Z366⟩,⟨(R u83 Z1404 83),(R Z5085 u84 84),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2171,Z5532,Z2171,Z2171⟩,⟨(R Z3020 u63 63),Z6554,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z618,Z4471,Z618,Z618⟩,⟨(R u93 Z1533 93),Z5181,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2330 45),Z5657,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6950,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7227 u24 24),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),(R Z4765 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,(R (R Z5319 u84 84) u103 103),Z1830,Z1830⟩,⟨(R u49 Z2577 49),Z5808,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z244,Z3829,Z7535,Z244⟩,⟨Z1310,(R Z4853 u72 72),Z1310,Z1310⟩,⟨Z1987,Z5452,Z1987,Z1987⟩,⟨(R u56 Z2841 56),(R Z6186 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z466,Z4168,Z7743,Z466⟩,⟨(R Z1439 u12 12),Z5112,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u44 Z2198 44),(R Z5561 u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3049,(R Z6736 u24 24),Z3049,Z3049⟩⟩,⟨⟨Z722,Z4532,Z722,Z722⟩,⟨(R u93 Z1591 93),Z5212,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2362 109),(R Z5684 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,Z6993,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7317,(R u65 Z65 65)⟩,⟨Z1135,(R (R Z4789 u72 72) u84 84),Z1135,Z1135⟩,⟨Z1860,(R Z5363 u84 84),Z1860,Z1860⟩,⟨Z2628,Z5850,Z2628,Z2628⟩⟩,⟨⟨Z291,Z3873,(R Z7638 u24 24),Z291⟩,⟨Z1344,(R (R Z4876 u72 72) u103 103),Z1344,Z1344⟩,⟨(R u56 Z2042 56),(R Z5473 u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2934 113),Z6362,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z504,Z4228,Z7840,Z504⟩,⟨(R u29 Z1474 29),Z5135,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2244 44),Z5598,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3080,(R Z6826 u24 24),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4583,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5240,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,Z5718,Z2435,Z2435⟩,⟨Z3393,Z7058,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,Z7356,(R u65 Z116 65)⟩,⟨(R Z1172 u24 24),(R Z4810 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1925,(R (R Z5390 u84 84) u103 103),Z1925,Z1925⟩,⟨(R u113 Z2713 113),Z6010,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z315,(R Z3995 u72 72),(R Z7661 u24 24),Z315⟩,⟨Z1367,Z5058,Z1367,Z1367⟩,⟨(R u109 Z2110 109),Z5497,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2984,(R Z6463 u24 24),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z546 76),Z4351,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1500,Z5155,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z5623,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3205 u125 125) u128 128),Z6850,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z907,(R Z4628 u103 103),Z907,Z907⟩,⟨Z1756,Z5263,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z5741,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,(R Z7107 u24 24),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3540,Z7165,(R u1 Z10 1)⟩,⟨Z1005,Z4724,Z1005,Z1005⟩,⟨(R Z1817 u103 103),Z5292,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z5786,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3756,Z7516,(R u76 Z176 76)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4839 u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1966,(R Z5435 u103 103),Z1966,Z1966⟩,⟨(R Z2782 u120 120),Z6115,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4044 u72 72),Z7720,(R (R Z378 u16 16) u24 24)⟩,⟨Z1414,Z5090,Z1414,Z1414⟩,⟨(R Z2183 u108 108),Z5536,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3026 127),Z6606,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4496,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1552,(R Z5193 u84 84),Z1552,Z1552⟩,⟨(R u45 Z2334 45),Z5663,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R Z3287 u63 63) 64),(R Z6971 u24 24),(R u64 (R Z3287 u63 63) 64),(R u64 (R Z3287 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z7232 u24 24),(R u1 Z37 1)⟩,⟨Z1114,(R Z4774 u72 72),Z1114,Z1114⟩,⟨Z1834,(R (R Z5332 u84 84) u103 103),Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z5818 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z258,Z3843,Z7541,Z258⟩,⟨Z1323,(R Z4859 u72 72),Z1323,Z1323⟩,⟨Z2000,Z5457,Z2000,Z2000⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6210,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4183,Z7763,(R Z483 u12 12)⟩,⟨(R u76 Z1445 76),Z5117,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2229,Z5569,Z2229,Z2229⟩,⟨(R u64 (R u44 Z3058 44) 64),(R Z6767 u24 24),(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4547,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5217,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2382,Z5696,Z2382,Z2382⟩,⟨Z3341,Z7011,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R Z7334 u24 24),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z4794 u72 72) u84 84),Z1140,Z1140⟩,⟨(R Z1868 u108 108),(R Z5368 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2652,Z5866,Z2652,Z2652⟩⟩,⟨⟨(R Z295 u72 72),Z3877,(R Z7643 u24 24),(R Z295 u72 72)⟩,⟨Z1349,(R (R Z4881 u72 72) u103 103),Z1349,Z1349⟩,⟨(R u56 Z2046 56),Z5478,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2962,Z6370,Z2962,Z2962⟩⟩,⟨⟨Z525,Z4243,Z525,Z525⟩,⟨(R u29 Z1483 29),(R Z5140 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2250 44),Z5602,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6831,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4592 u103 103),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5245,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5723,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3399,Z7064,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3715,Z7366,(R u83 (R u65 Z126 65) 83)⟩,⟨Z1178,(R Z4819 u72 72),Z1178,Z1178⟩,⟨Z1943,(R (R Z5395 u84 84) u103 103),Z1943,Z1943⟩,⟨Z2734,Z6034,Z2734,Z2734⟩⟩,⟨⟨Z326,(R Z4009 u72 72),(R Z7665 u24 24),Z326⟩,⟨Z1383,Z5066,Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z5510,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2988,(R Z6482 u24 24),Z2988,Z2988⟩⟩,⟨⟨Z564,Z4361,Z564,Z564⟩,⟨(R u29 Z1504 29),Z5160,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),(R Z5629 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3209 u125 125),Z6857,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z928,(R Z4643 u103 103),Z928,Z928⟩,⟨Z1762,(R Z5269 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2513 113),(R Z5753 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3464,(R Z7112 u24 24),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,Z7204,(R u65 Z20 65)⟩,⟨Z1042,(R Z4755 u72 72),Z1042,Z1042⟩,⟨Z1821,Z5298,Z1821,Z1821⟩,⟨(R u113 Z2554 113),(R Z5794 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,Z7522,(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R Z4843 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z5441,Z1971,Z1971⟩,⟨(R Z2786 u120 120),Z6134,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4147,Z7730,(R u65 Z434 65)⟩,⟨Z1420,Z5096,Z1420,Z1420⟩,⟨Z2187,Z5544,Z2187,Z2187⟩,⟨(R u127 Z3031 127),Z6666,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4515,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5199 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),Z5669,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3321,(R Z6976 u24 24),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7259,(R u1 Z41 1)⟩,⟨(R Z1119 u24 24),(R Z4778 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1845,(R Z5342 u84 84),Z1845,Z1845⟩,⟨(R u113 Z2604 113),(R Z5825 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z3852,Z7555,Z267⟩,⟨Z1330,(R Z4863 u72 72),Z1330,Z1330⟩,⟨Z2032,Z5462,Z2032,Z2032⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6246 u24 24),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z495,Z4203,Z7785,Z495⟩,⟨Z1452,Z5121,Z1452,Z1452⟩,⟨Z2235,Z5575,Z2235,Z2235⟩,⟨(R u64 Z3063 64),Z6798,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z750,(R Z4559 u103 103),Z750,Z750⟩,⟨(R u80 Z1640 80),Z5225,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2393 45),Z5708,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3357,Z7037,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z7339 u24 24),Z88⟩,⟨Z1144,(R Z4801 u72 72),Z1144,Z1144⟩,⟨(R u45 Z1873 45),(R Z5375 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2676 u84 84) u120 120),Z5962,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z299 u72 72),Z3888,(R Z7649 u24 24),(R Z299 u72 72)⟩,⟨Z1354,(R Z4887 u72 72),Z1354,Z1354⟩,⟨Z2067,(R Z5485 u103 103),Z2067,Z2067⟩,⟨Z2970,Z6390,Z2970,Z2970⟩⟩,⟨⟨(R Z537 u12 12),(R Z4256 u84 84),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1487 93),Z5145,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2259 44),Z5608,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6836,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4611,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5252,Z1735,Z1735⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5729 u103 103),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3422,Z7084,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3722,(R Z7501 u24 24),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1184,(R Z4824 u72 72),Z1184,Z1184⟩,⟨Z1948,(R Z5405 u84 84),Z1948,Z1948⟩,⟨(R u56 Z2749 56),Z6058,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4016 u72 72),Z7688,(R (R Z348 u72 72) u103 103)⟩,⟨(R u83 Z1391 83),Z5071,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u44 Z2140 44),Z5516,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2993,Z6503,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4400,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1508 29),(R Z5167 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z5638,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6876,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z4652,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1782,Z5275,Z1782,Z1782⟩,⟨(R u113 (R Z2521 u81 81) 113),Z5759,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3493,Z7122,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7209,(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R (R Z4760 u72 72) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1826 44),Z5305,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2558 113),Z5800,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,Z7528,(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R Z4849 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z5447,Z1975,Z1975⟩,⟨(R Z2813 u63 63),Z6154,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4156,Z7737,(R u65 Z452 65)⟩,⟨Z1428,Z5104,Z1428,Z1428⟩,⟨(R u44 Z2193 44),Z5556,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3038 127),Z6694,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4523 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),(R Z5203 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z5677,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,Z6982,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z7311,(R u1 Z45 1)⟩,⟨Z1131,(R (R Z4784 u72 72) u84 84),Z1131,Z1131⟩,⟨Z1851,(R Z5350 u84 84),Z1851,Z1851⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z5835 u103 103),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨Z281,Z3857,(R Z7633 u24 24),Z281⟩,⟨Z1337,(R Z4870 u72 72),Z1337,Z1337⟩,⟨Z2037,Z5467,Z2037,Z2037⟩,⟨(R u113 Z2921 113),Z6270,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4219,Z7805,(R u76 Z499 76)⟩,⟨(R u29 Z1468 29),Z5127,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2239 u108 108),Z5588,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 (R u44 Z3069 44) 64),(R Z6820 u24 24),(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z776,Z4565,Z776,Z776⟩,⟨(R Z1654 u128 128),Z5232,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5712,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3382,Z7045,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,Z7344,(R u1 Z99 1)⟩,⟨Z1148,(R (R Z4805 u72 72) u103 103),Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R Z5380 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u84 84) u120 120),Z5986,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z308,(R Z3983 u72 72),(R Z7655 u24 24),Z308⟩,⟨Z1359,(R Z4895 u72 72),Z1359,Z1359⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5491,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2976,(R Z6451 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z542 76),Z4327,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1493 93),Z5150,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5618,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u64 Z3169 64),Z6843,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z895,(R Z4623 u103 103),Z895,Z895⟩,⟨Z1750,Z5259,Z1750,Z1750⟩,⟨(R u49 Z2498 49),Z5735,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3452,Z7089,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z153,Z3729,(R Z7506 u24 24),Z153⟩,⟨(R u83 Z1191 83),(R Z4829 u72 72),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1954,(R Z5415 u84 84),Z1954,Z1954⟩,⟨Z2768,Z6078,Z2768,Z2768⟩⟩,⟨⟨(R Z352 u103 103),(R Z4024 u72 72),Z7694,(R Z352 u103 103)⟩,⟨(R u83 Z1400 83),(R Z5079 u84 84),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u44 Z2152 44),Z5526,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2999,Z6534,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4448,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1528 93),Z5175,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z5650,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6912,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨(R u83 Z982 83),Z4668,(R u83 Z982 83),(R u83 Z982 83)⟩,⟨Z1788,Z5280,Z1788,Z1788⟩,⟨(R u49 Z2525 49),(R Z5766 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3510,Z7131,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,Z7143,(R u1 Z5 1)⟩,⟨(R u83 (R Z988 u81 81) 83),Z4700,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R Z1813 u103 103),(R Z5287 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2531 49),Z5777,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3738,Z7512,(R Z165 u12 12)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4835 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1963,Z5432,Z1963,Z1963⟩,⟨Z2779,Z6106,Z2779,Z2779⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4039 u72 72),Z7706,(R (R Z374 u16 16) u24 24)⟩,⟨(R u83 Z1406 83),(R Z5086 u84 84),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2179,Z5533,Z2179,Z2179⟩,⟨(R Z3022 u63 63),Z6578,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4483 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5184,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),Z5658,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z6951,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3582,(R Z7228 u24 24),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1091 u81 81),(R Z4766 u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1831,(R Z5322 u84 84),Z1831,Z1831⟩,⟨(R u49 Z2578 49),Z5809,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3830,Z7536,Z247⟩,⟨Z1315,(R Z4854 u72 72),Z1315,Z1315⟩,⟨Z1996,Z5454,Z1996,Z1996⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6187 u24 24),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z476,Z4172,Z7745,Z476⟩,⟨Z1440,Z5113,Z1440,Z1440⟩,⟨(R u44 Z2199 44),(R Z5563 u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3052,Z6737,Z3052,Z3052⟩⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5213,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2363 109),Z5688,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,Z6995,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7318,(R u65 Z66 65)⟩,⟨Z1136,(R (R Z4790 u72 72) u84 84),Z1136,Z1136⟩,⟨Z1863,(R Z5364 u84 84),Z1863,Z1863⟩,⟨(R u56 Z2645 56),Z5854,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z292,Z3874,(R Z7639 u24 24),Z292⟩,⟨Z1345,(R (R Z4877 u72 72) u103 103),Z1345,Z1345⟩,⟨Z2043,Z5474,Z2043,Z2043⟩,⟨(R u113 Z2939 113),Z6365,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,Z4231,Z7844,Z505⟩,⟨(R u29 Z1475 29),Z5136,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u44 Z2245 44),Z5599,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3082,(R Z6827 u24 24),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4584,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5241,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u44 Z2440 44),Z5719,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3394,Z7059,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3683,Z7360,(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R Z1173 u19 19) u24 24),(R Z4811 u72 72),(R (R Z1173 u19 19) u24 24),(R (R Z1173 u19 19) u24 24)⟩,⟨Z1931,(R (R Z5391 u84 84) u103 103),Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6014,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z320,(R Z4003 u72 72),(R Z7662 u24 24),Z320⟩,⟨Z1370,Z5062,Z1370,Z1370⟩,⟨(R u109 Z2115 109),Z5500,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2985,(R Z6470 u24 24),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z547 76),Z4352,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1501 29),(R Z5157 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),(R Z5625 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6851,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z908,(R Z4632 u103 103),Z908,Z908⟩,⟨Z1759,Z5265,Z1759,Z1759⟩,⟨(R u113 Z2509 113),Z5744,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R Z7108 u24 24),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3542,Z7174,(R u1 Z11 1)⟩,⟨Z1009,(R Z4751 u72 72),Z1009,Z1009⟩,⟨Z1818,Z5293,Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R Z5790 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3763,Z7517,(R u76 Z182 76)⟩,⟨Z1254,(R Z4840 u72 72),Z1254,Z1254⟩,⟨Z1967,Z5437,Z1967,Z1967⟩,⟨(R Z2783 u120 120),(R Z6122 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4123,Z7721,(R (R Z379 u16 16) u24 24)⟩,⟨Z1415,Z5091,Z1415,Z1415⟩,⟨(R Z2184 u108 108),Z5537,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3028,Z6610,Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4503,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z5194 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2335 45),(R Z5664 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,(R Z6972 u24 24),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7240,(R u1 Z38 1)⟩,⟨(R Z1116 u24 24),(R Z4775 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1835 44),(R Z5335 u84 84),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2600 u19 19),(R Z5820 u103 103),(R Z2600 u19 19),(R Z2600 u19 19)⟩⟩,⟨⟨Z261,Z3847,Z7542,Z261⟩,⟨Z1327,(R (R Z4860 u72 72) u103 103),Z1327,Z1327⟩,⟨Z2001,Z5458,Z2001,Z2001⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6214,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u76 Z486 76),Z4184,Z7770,(R u76 Z486 76)⟩,⟨Z1446,Z5118,Z1446,Z1446⟩,⟨Z2230,Z5570,Z2230,Z2230⟩,⟨(R u44 Z3060 44),(R Z6794 u24 24),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z746 u16 16),Z4548,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,Z5219,Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z5699,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,Z7013,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R Z7335 u24 24),(R u65 Z70 65)⟩,⟨Z1141,(R (R Z4796 u72 72) u84 84),Z1141,Z1141⟩,⟨(R Z1869 u108 108),(R Z5370 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2662,Z5935,Z2662,Z2662⟩⟩,⟨⟨(R Z296 u72 72),Z3878,(R Z7644 u24 24),(R Z296 u72 72)⟩,⟨Z1351,(R Z4883 u72 72),Z1351,Z1351⟩,⟨(R u56 Z2047 56),(R Z5481 u103 103),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2965,Z6378,Z2965,Z2965⟩⟩,⟨⟨Z531,Z4244,Z531,Z531⟩,⟨(R u93 Z1484 93),Z5141,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2253 44),Z5603,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3100 u128 128),Z6833,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 Z819 80),Z4595,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1712,Z5247,Z1712,Z1712⟩,⟨(R u64 (R u44 Z2452 44) 64),(R Z5725 u103 103),(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3413,Z7065,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,Z7372,(R u65 Z127 65)⟩,⟨(R u83 Z1179 83),(R Z4820 u72 72),(R u83 Z1179 83),(R u83 Z1179 83)⟩,⟨Z1945,(R Z5398 u84 84),Z1945,Z1945⟩,⟨(R u56 Z2736 56),Z6038,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z340,(R Z4011 u72 72),(R Z7674 u24 24),Z340⟩,⟨(R Z1384 u19 19),Z5067,(R Z1384 u19 19),(R Z1384 u19 19)⟩,⟨Z2133,Z5511,Z2133,Z2133⟩,⟨Z2989,(R Z6486 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4379,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1505 29),Z5162,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),(R Z5630 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u127 Z3254 127),Z6858,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z4644 u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1763,Z5270,Z1763,Z1763⟩,⟨(R u113 Z2515 113),Z5754,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3465,(R Z7116 u24 24),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7205,(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z4756 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5300,Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z5796,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3794,Z7523,(R u1 Z201 1)⟩,⟨(R u93 Z1286 93),(R Z4844 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z5443,Z1972,Z1972⟩,⟨Z2787,Z6138,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4148,Z7733,(R u65 Z440 65)⟩,⟨Z1422,Z5097,Z1422,Z1422⟩,⟨(R Z2188 u108 108),Z5545,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3032 127),Z6674,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4516,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5200 u84 84) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2339 45),Z5670,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3322,(R Z6977 u24 24),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7285,(R u1 Z42 1)⟩,⟨(R Z1121 u24 24),(R Z4779 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1847,(R Z5346 u84 84),Z1847,Z1847⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z5826 u103 103),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨Z269,Z3854,Z7557,Z269⟩,⟨Z1332,(R Z4865 u72 72),Z1332,Z1332⟩,⟨(R u56 Z2033 56),Z5464,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6250,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u76 Z496 76),Z4207,Z7788,(R u76 Z496 76)⟩,⟨(R u76 Z1455 76),Z5122,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2236 u108 108),Z5578,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6801,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4560 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1643,Z5228,Z1643,Z1643⟩,⟨(R u45 Z2395 45),(R Z5709 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,Z7039,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R Z7340 u24 24),(R u1 Z89 1)⟩,⟨Z1145,(R Z4802 u72 72),Z1145,Z1145⟩,⟨(R u45 Z1885 45),(R Z5376 u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2677 u84 84) u120 120),Z5966,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z300,Z3889,(R Z7650 u24 24),Z300⟩,⟨Z1355,(R Z4889 u72 72),Z1355,Z1355⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5486 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2972,Z6394,Z2972,Z2972⟩⟩,⟨⟨Z538,(R (R Z4284 u84 84) u103 103),Z538,Z538⟩,⟨(R u93 Z1489 93),Z5146,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2263 44),(R Z5609 u103 103),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6839,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4613,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,Z5253,Z1736,Z1736⟩,⟨(R u49 Z2490 49),(R Z5730 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3427,Z7085,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3725,(R Z7502 u24 24),Z141⟩,⟨(R u83 Z1186 83),(R Z4826 u72 72),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z1950,(R Z5406 u84 84),Z1950,Z1950⟩,⟨(R u56 Z2750 56),Z6062,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4019 u72 72) u103 103),Z7689,(R (R Z349 u72 72) u103 103)⟩,⟨(R u83 Z1394 83),(R Z5073 u84 84),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2145,Z5518,Z2145,Z2145⟩,⟨Z2994,Z6510,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4411,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1509 29),(R Z5169 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z5641,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6878,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z934 u81 81),Z4656,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1783,(R Z5277 u103 103),Z1783,Z1783⟩,⟨Z2522,(R Z5762 u103 103),Z2522,Z2522⟩,⟨Z3495,Z7125,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7210,(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R Z4761 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1827 44),Z5310,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2574,Z5802,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3822,Z7531,(R u65 Z227 65)⟩,⟨(R Z1304 u81 81),(R Z4850 u72 72),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1976,Z5448,Z1976,Z1976⟩,⟨(R u127 Z2828 127),Z6162,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z455,(R Z4159 u103 103),Z7738,Z455⟩,⟨Z1431,Z5105,Z1431,Z1431⟩,⟨(R u44 Z2194 44),Z5557,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u127 Z3042 127),(R Z6719 u24 24),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u80 Z711 80),Z4527,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1581 93),(R Z5205 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2359 109),Z5678,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3327,Z6984,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7312,(R u65 Z62 65)⟩,⟨Z1132,(R (R Z4786 u72 72) u84 84),Z1132,Z1132⟩,⟨Z1854,(R Z5353 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z5841,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,Z3861,(R Z7634 u24 24),Z282⟩,⟨Z1341,(R Z4871 u72 72),Z1341,Z1341⟩,⟨(R u56 Z2038 56),Z5468,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u113 Z2927 113),Z6274,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4220,Z7809,(R u76 Z500 76)⟩,⟨(R u29 Z1469 29),Z5128,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2240 u108 108),Z5592,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 Z3070 64),(R Z6821 u24 24),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4568,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5233,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5714,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3384,Z7054,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7350,(R u1 Z101 1)⟩,⟨(R (R Z1169 u19 19) u24 24),(R Z4806 u72 72),(R (R Z1169 u19 19) u24 24),(R (R Z1169 u19 19) u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z5382 u84 84) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2681,Z5990,Z2681,Z2681⟩⟩,⟨⟨Z309,(R (R Z3988 u72 72) u84 84),(R Z7656 u24 24),Z309⟩,⟨Z1360,(R Z4896 u72 72),Z1360,Z1360⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5492,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2978,(R Z6454 u24 24),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z543 76),Z4336,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1494 93),Z5151,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5619,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3183,Z6844,Z3183,Z3183⟩⟩,⟨⟨Z901,(R Z4624 u103 103),Z901,Z901⟩,⟨Z1752,(R Z5260 u103 103),Z1752,Z1752⟩,⟨(R u49 Z2505 49),Z5736,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,Z7091,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3730,(R Z7507 u24 24),Z160⟩,⟨(R u83 Z1193 83),(R (R Z4830 u72 72) u103 103),(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z1957,Z5426,Z1957,Z1957⟩,⟨Z2769,Z6082,Z2769,Z2769⟩⟩,⟨⟨Z354,(R Z4027 u72 72),Z7699,Z354⟩,⟨(R u83 Z1401 83),(R (R Z5080 u84 84) u103 103),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2156,Z5527,Z2156,Z2156⟩,⟨Z3009,Z6535,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z605 76),Z4452,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1530 93),Z5176,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z5653,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3276 64),Z6918,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R u83 (R Z983 u81 81) 83) u84 84),Z4676,(R (R u83 (R Z983 u81 81) 83) u84 84),(R (R u83 (R Z983 u81 81) 83) u84 84)⟩,⟨Z1789,Z5282,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z5768,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3521,Z7137,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,Z7146,(R u1 Z8 1)⟩,⟨Z1003,Z4704,Z1003,Z1003⟩,⟨(R Z1814 u103 103),(R Z5289 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z5780,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3739,Z7513,(R Z166 u12 12)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4836 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1964,Z5433,Z1964,Z1964⟩,⟨Z2780,Z6113,Z2780,Z2780⟩⟩,⟨⟨(R Z375 u16 16),(R Z4040 u72 72),Z7709,(R Z375 u16 16)⟩,⟨Z1409,Z5088,Z1409,Z1409⟩,⟨Z2180,(R Z5534 u103 103),Z2180,Z2180⟩,⟨Z3023,Z6582,Z3023,Z3023⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4487,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z5185,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2332 45),Z5660,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3283 64),Z6954,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z35,Z3585,(R Z7229 u24 24),Z35⟩,⟨Z1095,(R Z4769 u72 72),Z1095,Z1095⟩,⟨(R u44 Z1832 44),(R Z5324 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2586 49),Z5814,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z249,Z3833,Z7537,Z249⟩,⟨Z1321,(R Z4856 u72 72),Z1321,Z1321⟩,⟨Z1998,Z5455,Z1998,Z1998⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6190,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z478,Z4179,Z7760,Z478⟩,⟨(R u76 Z1442 76),Z5115,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2209,(R Z5564 u103 103),Z2209,Z2209⟩,⟨(R u44 Z3055 44),Z6742,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z741,Z4543,Z741,Z741⟩,⟨(R u93 Z1593 93),Z5215,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2364 109),Z5691,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3337,Z6996,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7332 u24 24),(R u65 Z67 65)⟩,⟨Z1137,(R (R Z4792 u72 72) u84 84),Z1137,Z1137⟩,⟨(R Z1865 u108 108),(R (R Z5365 u84 84) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2646 56),Z5855,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z293,Z3875,(R Z7640 u24 24),Z293⟩,⟨Z1347,(R (R Z4878 u72 72) u103 103),Z1347,Z1347⟩,⟨(R u56 Z2044 56),Z5475,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2942 u125 125),Z6366,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z510,Z4232,Z7846,Z510⟩,⟨(R u29 Z1476 29),Z5138,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2247 44),(R Z5600 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3087,Z6829,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z813 80),(R Z4589 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5242,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z5720,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3395,Z7060,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7364,(R u65 Z118 65)⟩,⟨(R u83 Z1175 83),(R Z4814 u72 72),(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨Z1936,(R (R Z5392 u84 84) u103 103),Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z6022,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z322,(R Z4007 u72 72),(R Z7663 u24 24),Z322⟩,⟨(R Z1381 u19 19),Z5063,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u109 Z2116 109),Z5501,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2986,(R Z6474 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z548 76),Z4359,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1502 29),Z5158,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),(R Z5626 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3207 u125 125) u128 128),Z6852,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z926,(R Z4639 u103 103),Z926,Z926⟩,⟨Z1760,Z5266,Z1760,Z1760⟩,⟨(R u113 Z2511 113),Z5745,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3462,(R Z7109 u24 24),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,(R Z7176 u24 24),(R u1 Z18 1)⟩,⟨(R (R Z1011 u19 19) u24 24),(R (R Z4752 u72 72) u84 84),(R (R Z1011 u19 19) u24 24),(R (R Z1011 u19 19) u24 24)⟩,⟨Z1819,Z5295,Z1819,Z1819⟩,⟨(R u113 Z2552 113),(R Z5791 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3765,Z7518,(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1255 29),(R (R Z4841 u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1968,Z5438,Z1968,Z1968⟩,⟨(R Z2784 u120 120),Z6126,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z406,Z4124,Z7724,Z406⟩,⟨Z1417,Z5092,Z1417,Z1417⟩,⟨(R Z2185 u108 108),Z5539,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3029,Z6654,Z3029,Z3029⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4508,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5197 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z5666,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,(R Z6973 u24 24),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,Z7248,(R u1 Z39 1)⟩,⟨(R Z1117 u24 24),(R (R Z4776 u72 72) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1836 44),(R Z5337 u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2602 113),(R Z5821 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3848,Z7543,Z262⟩,⟨Z1328,(R Z4861 u72 72),Z1328,Z1328⟩,⟨Z2002,Z5459,Z2002,Z2002⟩,⟨(R u56 Z2852 56),Z6218,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4192 u84 84),Z7771,(R u76 Z488 76)⟩,⟨(R u76 Z1449 76),(R Z5119 u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2231,Z5572,Z2231,Z2231⟩,⟨Z3061,Z6796,Z3061,Z3061⟩⟩,⟨⟨(R Z747 u16 16),Z4553,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u64 Z1619 64),Z5220,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u45 Z2384 45),Z5700,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3352,Z7022,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R Z7337 u24 24),(R u65 Z71 65)⟩,⟨Z1142,(R (R Z4797 u72 72) u84 84),Z1142,Z1142⟩,⟨(R Z1870 u108 108),(R Z5371 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2668,Z5954,Z2668,Z2668⟩⟩,⟨⟨(R Z297 u72 72),Z3879,(R Z7646 u24 24),(R Z297 u72 72)⟩,⟨Z1352,(R Z4884 u72 72),Z1352,Z1352⟩,⟨(R u56 Z2049 56),(R Z5482 u103 103),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2967,Z6382,Z2967,Z2967⟩⟩,⟨⟨(R Z534 u12 12),Z4247,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),Z5142,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2254 44),Z5605,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6834,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4600,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1723,Z5248,Z1723,Z1723⟩,⟨(R u80 Z2470 80),(R Z5726 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3417,Z7066,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3718,Z7386,(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1180 83),(R Z4821 u72 72),(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1946,(R Z5401 u84 84),Z1946,Z1946⟩,⟨(R u56 Z2747 56),Z6046,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z343,(R Z4012 u72 72),(R Z7675 u24 24),Z343⟩,⟨(R Z1386 u19 19),Z5068,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨Z2136,Z5514,Z2136,Z2136⟩,⟨Z2990,Z6494,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z593 76),(R Z4391 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1506 29),Z5163,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z5633,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3255 127),Z6869,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z4649,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1765,Z5272,Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z5755,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3467,Z7119,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,Z7206,(R u65 Z23 65)⟩,⟨(R u29 Z1056 29),(R Z4757 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1823 44),Z5301,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2556 113),Z5797,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3799,Z7525,(R u1 Z207 1)⟩,⟨(R u93 Z1287 93),(R Z4846 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,Z5444,Z1973,Z1973⟩,⟨(R u56 Z2793 56),Z6146,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4152,Z7735,(R u65 Z446 65)⟩,⟨Z1424,Z5099,Z1424,Z1424⟩,⟨Z2189,Z5549,Z2189,Z2189⟩,⟨Z3035,Z6678,Z3035,Z3035⟩⟩,⟨⟨(R Z695 u16 16),Z4519,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5201 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2356 109),Z5674,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R Z6978 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R Z7308 u24 24),(R u1 Z43 1)⟩,⟨Z1122,(R Z4781 u72 72),Z1122,Z1122⟩,⟨Z1848,(R Z5347 u84 84),Z1848,Z1848⟩,⟨(R u113 Z2612 113),(R Z5829 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,Z3855,Z7558,Z270⟩,⟨Z1335,(R Z4866 u72 72),Z1335,Z1335⟩,⟨Z2034,(R Z5465 u103 103),Z2034,Z2034⟩,⟨(R u49 Z2895 49),Z6254,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z497 76),Z4211,Z7789,(R u76 Z497 76)⟩,⟨(R u76 Z1458 76),Z5124,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R Z2237 u108 108),Z5579,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3066 44),(R Z6818 u24 24),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z758 80),Z4561,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1646 80),Z5229,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2397 45),Z5710,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3373,(R Z7041 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R Z7341 u24 24),(R u1 Z90 1)⟩,⟨Z1146,(R Z4803 u72 72),Z1146,Z1146⟩,⟨Z1894,(R Z5377 u84 84),Z1894,Z1894⟩,⟨(R Z2678 u84 84),Z5974,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z302,(R Z3979 u72 72),(R Z7652 u24 24),Z302⟩,⟨Z1356,(R Z4891 u72 72),Z1356,Z1356⟩,⟨(R (R Z2078 u72 72) u103 103),Z5488,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2973,(R Z6449 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z539 76),(R Z4289 u84 84),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1490 93),Z5148,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5612,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6840,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z883,Z4615,Z883,Z883⟩,⟨Z1737,Z5255,Z1737,Z1737⟩,⟨(R u49 Z2492 49),Z5732,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3430,Z7086,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z147,Z3726,(R Z7503 u24 24),Z147⟩,⟨(R u83 Z1187 83),(R Z4827 u72 72),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z1951,(R Z5409 u84 84),Z1951,Z1951⟩,⟨Z2754,Z6066,Z2754,Z2754⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4020 u72 72) u103 103),Z7691,(R (R Z350 u72 72) u103 103)⟩,⟨(R u83 Z1395 83),(R Z5077 u84 84),(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u44 Z2150 44),Z5519,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2996,Z6514,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z599 76),(R Z4439 u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1510 29),(R Z5170 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),Z5644,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6887,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u83 Z979 83),Z4663,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1786,Z5278,Z1786,Z1786⟩,⟨(R u49 Z2523 49),(R Z5763 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3496,Z7126,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7212,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R Z4762 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R Z5317 u84 84),Z1828,Z1828⟩,⟨Z2575,Z5804,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3823,Z7533,(R u65 Z232 65)⟩,⟨Z1307,(R (R Z4851 u72 72) u103 103),Z1307,Z1307⟩,⟨Z1983,Z5449,Z1983,Z1983⟩,⟨(R u127 Z2831 127),Z6170,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z459,(R Z4160 u103 103),Z7739,Z459⟩,⟨(R Z1437 u12 12),Z5109,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u44 Z2196 44),(R Z5559 u103 103),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u127 Z3043 127),Z6725,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z714,Z4528,Z714,Z714⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5210,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2360 109),(R Z5681 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3328,Z6986,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7314,(R u65 Z63 65)⟩,⟨Z1133,(R (R Z4787 u72 72) u84 84),Z1133,Z1133⟩,⟨Z1856,(R Z5358 u84 84),Z1856,Z1856⟩,⟨(R u113 (R u83 Z2616 83) 113),Z5844,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨Z283,Z3866,(R Z7635 u24 24),Z283⟩,⟨Z1342,(R Z4873 u72 72),Z1342,Z1342⟩,⟨Z2039,Z5470,Z2039,Z2039⟩,⟨(R u113 Z2928 113),(R Z6354 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4223 u103 103),Z7810,(R u76 Z501 76)⟩,⟨(R u29 Z1470 29),Z5132,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z5593,Z2241,Z2241⟩,⟨(R u64 (R u44 Z3071 44) 64),(R Z6823 u24 24),(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4579,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5236,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z5715,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,(R Z7056 u24 24),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,Z7351,(R u1 Z103 1)⟩,⟨(R (R Z1170 u19 19) u24 24),(R Z4807 u72 72),(R (R Z1170 u19 19) u24 24),(R (R Z1170 u19 19) u24 24)⟩,⟨(R Z1920 u103 103),(R Z5385 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2693 49),Z5994,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z310,(R Z3991 u72 72),(R Z7657 u24 24),Z310⟩,⟨Z1363,(R Z4901 u72 72),Z1363,Z1363⟩,⟨Z2083,Z5494,Z2083,Z2083⟩,⟨Z2979,(R Z6458 u24 24),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z544 76),Z4344,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1496 93),Z5152,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z5620,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3201,Z6845,Z3201,Z3201⟩⟩,⟨⟨Z905,(R Z4625 u103 103),Z905,Z905⟩,⟨Z1753,Z5261,Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z5738,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,Z7092,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3732,(R Z7508 u24 24),(R Z162 u12 12)⟩,⟨Z1198,(R Z4831 u72 72),Z1198,Z1198⟩,⟨Z1960,Z5428,Z1960,Z1960⟩,⟨Z2770,Z6086,Z2770,Z2770⟩⟩,⟨⟨Z357,(R Z4028 u72 72),Z7700,Z357⟩,⟨Z1402,(R Z5082 u84 84),Z1402,Z1402⟩,⟨Z2161,Z5529,Z2161,Z2161⟩,⟨Z3015,Z6546,Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4459,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1531 93),Z5178,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5654,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z6947 u24 24),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u84 84),Z4683,(R (R u83 (R Z984 u81 81) 83) u84 84),(R (R u83 (R Z984 u81 81) 83) u84 84)⟩,⟨Z1799,Z5283,Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z5769,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,Z7139,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34988 ok34988)
