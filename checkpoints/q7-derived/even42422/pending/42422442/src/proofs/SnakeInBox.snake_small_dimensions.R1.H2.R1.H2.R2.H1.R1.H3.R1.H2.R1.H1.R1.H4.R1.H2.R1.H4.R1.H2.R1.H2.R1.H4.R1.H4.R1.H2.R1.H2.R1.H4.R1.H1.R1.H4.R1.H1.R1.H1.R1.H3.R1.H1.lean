import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s26395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112160655638556) (lf 57349) (lf 57349)) (node (lf 61026049810471) (lf 1130484879457419272) (lf 61026049810471) (lf 61026049810471)) (node (lf 1958031) (lf 1153049057083326472) (lf 1958031) (lf 1958031)) (lf 16175194347)) (node (node (lf 5033271307) (lf 9371846796239801221150) (lf 5033271307) (lf 5033271307)) (node (lf 134702322458773) (lf 1130522263255973902) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 1153018272770555942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310323415)) (node (node (lf 1237015) (lf 2080894) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (lf 14967038111) (lf 3375377)) (node (node (lf 15033958558) (lf 100067638165556) (lf 15033958558) (lf 15033958558)) (node (lf 118210990497927) (lf 1130533263338471512) (lf 118210990497927) (lf 118210990497927)) (lf 15638257831) (lf 3408225))) (node (node (node (lf 4630618117) (lf 8855247889082935050268) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959233624260750) (lf 1130522262853320712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 8707836057283482812428) (lf 1728595) (lf 1728595)) (lf 62129856946281)) (node (node (lf 112711552835723) (lf 117659287601196) (lf 112711552835723) (lf 112711552835723)) (node (lf 101717107859607) (lf 1130512368053829652) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 9002983982254581809200) (lf 761931) (lf 761931)) (lf 2072701)) (node (node (lf 963870386419851410) (lf 7379517379178834346028) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 1062946279485440048) (lf 8523341855) (lf 8523341855)) (lf 1843417) (lf 3178789)) (node (node (lf 1324114369164140550) (lf 8855301946572114755638) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13490512069) (lf 1108015261108060268) (lf 13490512069) (lf 13490512069)) (lf 1080992019110461640) (lf 3309929))) (node (node (node (lf 1006706695) (lf 139648446742556) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607917) (lf 738675560435449868) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564237461) (lf 6789194534027151147028) (lf 14564237461) (lf 14564237461)) (lf 16175177905)) (node (node (lf 10671480971) (lf 100067638165556) (lf 10671480971) (lf 10671480971)) (node (lf 35737953558581) (lf 1130522263792844822) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 8560262135479863541828) (lf 2056403) (lf 2056403)) (lf 9445881521099734106334)) (node (node (lf 237595) (lf 9298239971626505338924) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 1071957876786708536) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258149) (lf 3375413)) (node (node (lf 11745452171) (lf 9371864829330008408128) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 8707529810309797806088) (lf 15638012041) (lf 15638012041)) (lf 68726792478765) (lf 3195253))) (node (node (node (lf 13355835527) (lf 9371720695450234617886) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412517) (lf 1071941932861472780) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151174) (lf 7969822184643240591382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1675403390463279156)) (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 1130512369127571492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2072797) (lf 9076897092324469669996) (lf 2072797) (lf 2072797)) (lf 1157564759124213952)) (node (node (lf 10551960982613777399830) (lf 105564793733166) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940561512800755716) (lf 1130538759554515012) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15369543845) (lf 3227973)) (node (node (lf 130303739125925) (lf 131955086458956) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980293) (lf 7231952413996934955016) (lf 13758980293) (lf 13758980293)) (lf 132507057627309) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (node (lf 105015240155303) (lf 1130493675550572552) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040648847) (lf 7969633027961332547596) (lf 16040648847) (lf 16040648847)) (lf 17114734831)) (node (node (lf 13624270987) (lf 9371909846634584522782) (lf 13624270987) (lf 13624270987)) (node (lf 1098977826827436180) (lf 1130533258372415502) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 7231952435987167510576) (lf 1777753) (lf 1777753)) (lf 1144050111280365782)) (node (node (lf 5838725143) (lf 7895990184446622285868) (lf 5838725143) (lf 5838725143)) (node (lf 8389107757) (lf 1130537658029604902) (lf 8389107757) (lf 8389107757)) (lf 1843297) (lf 3522833)) (node (node (lf 1315106070263537668) (lf 9298023803242437673012) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1035945575462789254) (lf 140754334449752) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577781959) (lf 3514795))) (node (node (node (lf 9463472261) (lf 100066027552796) (lf 9463472261) (lf 9463472261)) (node (lf 62125695688749) (lf 1130533257969762312) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728659) (lf 1153051256375050252) (lf 1728659) (lf 1728659)) (lf 1657386792662171696)) (node (node (lf 112711552966797) (lf 138550008840236) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968418983) (lf 1062934734143586324) (lf 135801968418983) (lf 135801968418983)) (node (lf 778267) (lf 1153052358302613552) (lf 778267) (lf 778267)) (lf 114852565098911132447113276)) (node (node (lf 3825393685) (lf 9371765739143089799212) (lf 3825393685) (lf 3825393685)) (node (lf 17114341567) (lf 1107982275759226928) (lf 17114341567) (lf 17114341567)) (lf 1594336947366314084) (lf 3309861)) (node (node (lf 127005338427527) (lf 112162400469046) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512009) (lf 1130537662861443182) (lf 13490512009) (lf 13490512009)) (lf 131957033582792) (lf 3244397))) (node (node (node (lf 1543626759) (lf 98966650126366) (lf 1543626759) (lf 1543626759)) (node (lf 131954281685166) (lf 792718755963994124) (lf 131954281685166) (lf 131954281685166)) (node (lf 16443285653) (lf 7969822183543728963604) (lf 16443285653) (lf 16443285653)) (lf 17248952497)) (node (node (lf 11745222791) (lf 1474612) (lf 11745222791) (lf 11745222791)) (node (lf 106115288719541) (lf 1130534358420930582) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956932425629850) (lf 1153051260133146692) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304359002353)) (node (node (lf 1269907) (lf 9372080991117006307372) (lf 1269907) (lf 1269907)) (node (lf 106115691389105) (lf 140754334187576) (lf 106115691389105) (lf 106115691389105)) (lf 7852564549) (lf 3359035)) (node (node (lf 1417261) (lf 9371909865326282195008) (lf 1417261) (lf 1417261)) (node (lf 1486246156249423882) (lf 7305586267904576503816) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 59930162339885) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 95668115193886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987297813) (lf 698139315632504846) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 1153029266813255702) (lf 119311441748167) (lf 119311441748167)) (lf 16980549861)) (node (node (lf 7748434236364146507923) (lf 138551887888456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056383) (lf 1062939682415673380) (lf 2056383) (lf 2056383)) (lf 16980353181) (lf 3162371)) (node (node (lf 14966579351) (lf 109962840309806) (lf 14966579351) (lf 14966579351)) (node (lf 13490495621) (lf 1130531063107223622) (lf 13490495621) (lf 13490495621)) (lf 7986815079) (lf 3211591)) (node (node (lf 130304007577741) (lf 138552827412566) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 7305793433487435923464) (lf 13758931085) (lf 13758931085)) (lf 139104127393965) (lf 86871887822876)))) (node (node (node (node (lf 80273610948740) (lf 7379472334386467536924) (lf 80273610948740) (lf 80273610948740)) (node (lf 131403384971431) (lf 1130500272620437512) (lf 131403384971431) (lf 131403384971431)) (node (lf 1974477) (lf 7231916387398939181068) (lf 1974477) (lf 1974477)) (lf 140203773485231)) (node (node (lf 3020005387) (lf 138549069316126) (lf 3020005387) (lf 3020005387)) (node (lf 65424767508519) (lf 1130538755930636302) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288969) (lf 8781478938181588418608) (lf 6510288969) (lf 6510288969)) (lf 1144050110474928310)) (node (node (lf 118208171532435) (lf 9371729710346070769708) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 882802294390292528) (lf 4362592303) (lf 4362592303)) (lf 193520556818524) (lf 3473693)) (node (node (lf 125906229436549) (lf 112162266251316) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 1130534363923857512) (lf 40136939708425) (lf 40136939708425)) (lf 1908841) (lf 3228003))) (node (node (node (lf 10000375941) (lf 9371846795140289593372) (lf 10000375941) (lf 10000375941)) (node (lf 4362477613) (lf 1130537656016338952) (lf 4362477613) (lf 4362477613)) (node (lf 14564352149) (lf 8560081961807954444302) (lf 14564352149) (lf 14564352149)) (lf 16175194345)) (node (node (lf 918828892453707914) (lf 105564793733166) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968320663) (lf 140754333892628) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1153030368606601272) (lf 1810635) (lf 1810635)) (lf 1153060609606910172)) (node (node (lf 5973155863) (lf 9371810775139363586092) (lf 5973155863) (lf 5973155863)) (node (lf 12819226783) (lf 882806692436803640) (lf 12819226783) (lf 12819226783)) (lf 1925351) (lf 3309863)) (node (node (lf 126455515504774) (lf 131953610063926) (lf 126455515504774) (lf 126455515504774)) (node (lf 14564270277) (lf 140754334695542) (lf 14564270277) (lf 14564270277)) (lf 15906726091) (lf 3244399))) (node (node (node (lf 4764917767) (lf 1294366) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 891797947766325260) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070428668052) (lf 9076861015148939018260) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16577896691)) (node (node (lf 3288457229) (lf 117659958689846) (lf 3288457229) (lf 3288457229)) (node (lf 12886417590) (lf 140747891458070) (lf 12886417590) (lf 12886417590)) (node (lf 6510321693) (lf 1153051260267364422) (lf 6510321693) (lf 6510321693)) (lf 141304358904001)) (node (node (lf 10478164998020038606868) (lf 7896026214343152943150) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559295) (lf 1130522266879852612) (lf 17248559295) (lf 17248559295)) (lf 16443580645) (lf 3408193)) (node (node (lf 59926403915789) (lf 9372081002112122585152) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 7305658325498614562824) (lf 1925323) (lf 1925323)) (lf 132507057873069) (lf 3219847))) (node (node (node (lf 598025) (lf 9297969747952281223198) (lf 598025) (lf 598025)) (node (lf 101716973740181) (lf 1130494775464869902) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 9076861016248450646038) (lf 135804250415255) (lf 135804250415255)) (lf 1135041812513980596)) (node (node (lf 99516339626131) (lf 1753174) (lf 99516339626131) (lf 99516339626131)) (node (lf 1400987) (lf 140754334023716) (lf 1400987) (lf 1400987)) (lf 8523604055) (lf 3293443)) (node (node (lf 12953313437) (lf 117659421818926) (lf 12953313437) (lf 12953313437)) (node (lf 15369543813) (lf 1130534361642156102) (lf 15369543813) (lf 15369543813)) (lf 7449927751) (lf 3391821)) (node (node (lf 1062946280693907596) (lf 139654083887216) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 1153029265873731592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368015970476) (lf 8855148809891132719132)))) (node (node (node (node (lf 2483101701) (lf 6715398554930970476572) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715651750) (lf 1130511267736879112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101173961) (lf 8707655913298387664908) (lf 15101173961) (lf 15101173961)) (lf 16040911023)) (node (node (lf 5167751181) (lf 100067101294636) (lf 5167751181) (lf 5167751181)) (node (lf 93696104730989123407855654) (lf 1130494775867523092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 1153029268558086192) (lf 15101272265) (lf 15101272265)) (lf 2072827)) (node (node (lf 118209782210711) (lf 98967589650476) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 972874286937866288) (lf 4228309023) (lf 4228309023)) (lf 1843423) (lf 3408159)) (node (node (lf 125356406513796) (lf 9372026952319524274228) (lf 125356406513796) (lf 125356406513796)) (node (lf 57730333745221) (lf 1071986464089030764) (lf 57730333745221) (lf 57730333745221)) (lf 13282160193960349040712) (lf 3178857))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678124) (lf 140754333794312) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832836805) (lf 9076861011850404134926) (lf 14832836805) (lf 14832836805)) (lf 141303419347177)) (node (node (lf 3154239499) (lf 123156980039726) (lf 3154239499) (lf 3154239499)) (node (lf 9076626847213796245654) (lf 1130504671606538262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 9076861034940148318264) (lf 1827019) (lf 1827019)) (lf 14093884496544902529086)) (node (node (lf 5973155849) (lf 112161729380396) (lf 5973155849) (lf 5973155849)) (node (lf 1581121) (lf 1130522266074546232) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 3522861)) (node (node (lf 3154485291) (lf 109964048269376) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 1152999579059339272) (lf 119310502109321) (lf 119310502109321)) (lf 9224444023324234301610) (lf 3375473))) (node (node (node (lf 11208302727) (lf 7084324430306089467934) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 1044920335097200652) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 7969786155846221561878) (lf 65426915254343) (lf 65426915254343)) (lf 16309182643)) (node (node (lf 149536802717704) (lf 123158187999296) (lf 149536802717704) (lf 149536802717704)) (node (lf 499755) (lf 1130504672546062372) (lf 499755) (lf 499755)) (node (lf 1843421) (lf 8781713156148537688168) (lf 1843421) (lf 1843421)) (lf 141304224555201)) (node (node (lf 990878240020267148) (lf 9371765740242601426990) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248559281) (lf 1130533261996294212) (lf 17248559281) (lf 17248559281)) (lf 15906676933) (lf 3522881)) (node (node (lf 97318390292645) (lf 131954818023496) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052438445024641036) (lf 7969786148149640167432) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 139104396091621) (lf 3473789))) (node (node (node (lf 109960357789828) (lf 9298023791147809767454) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573461) (lf 1130511268139532302) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068487) (lf 9076861023945032040484) (lf 135804653068487) (lf 135804653068487)) (lf 13798700558169410289718)) (node (node (lf 10537312389) (lf 1966192) (lf 10537312389) (lf 10537312389)) (node (lf 4362575925) (lf 1130511269750145062) (lf 4362575925) (lf 4362575925)) (lf 1843423) (lf 3482023)) (node (node (lf 12886196380) (lf 138550143057966) (lf 12886196380) (lf 12886196380)) (node (lf 1468229558448218118) (lf 140754334302278) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 6912794663) (lf 3490135)) (node (node (lf 26941189316623) (lf 1130480481410842632) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827015) (lf 8560262102494514708488) (lf 1827015) (lf 1827015)) (lf 69826572574767) (lf 94568469331996))))) (node (node (node (node (node (lf 1161938600137375748) (lf 117658213859356) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 61026049777679) (lf 698140414741495816) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 9003074032256896827400) (lf 13624729743) (lf 13624729743)) (lf 132507192090799)) (node (node (lf 9597722763) (lf 7896125284738862252062) (lf 9597722763) (lf 9597722763)) (node (lf 828761849185206420) (lf 1044920335231418382) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076770979996205891734) (lf 8781623047872106397734) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204310323383)) (node (node (lf 2080563219) (lf 139654889193596) (lf 2080563219) (lf 2080563219)) (node (lf 4094074909) (lf 1062940781927301158) (lf 4094074909) (lf 4094074909)) (lf 2089183) (lf 3408145)) (node (node (lf 15033958556) (lf 9297978767246163886132) (lf 15033958556) (lf 15033958556)) (node (lf 15503909063) (lf 1130534362850115672) (lf 15503909063) (lf 15503909063)) (lf 16577847527) (lf 3440993))) (node (node (node (lf 2483200005) (lf 98966515908636) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 1044920334828765192) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 8781623033578455236620) (lf 5839151123) (lf 5839151123)) (lf 62129856946225)) (node (node (lf 95118293049477) (lf 123156845821996) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 1130522263658627092) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 1153040263674527792) (lf 761883) (lf 761883)) (lf 14020088513050675347516)) (node (node (lf 963870385950048390) (lf 7527091331768779194412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575607) (lf 1130533260654116912) (lf 12953575607) (lf 12953575607)) (lf 17248821465) (lf 3195173)) (node (node (lf 10847144912193109417990) (lf 105565330604086) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128106595147973) (lf 1130538762238869612) (lf 128106595147973) (lf 128106595147973)) (lf 131957033582820) (lf 3342697))) (node (node (node (lf 1543577607) (lf 9372080982320913285148) (lf 1543577607) (lf 1543577607)) (node (lf 105564995961004) (lf 1130493675819008012) (lf 105564995961004) (lf 105564995961004)) (node (lf 16443449493) (lf 7969786154746709934100) (lf 16443449493) (lf 16443449493)) (lf 17248952553)) (node (node (lf 11745222795) (lf 109963242962996) (lf 11745222795) (lf 11745222795)) (node (lf 3825655861) (lf 1044920335768289302) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 1153040265016705092) (lf 1728667) (lf 1728667)) (lf 9445881521099733975230)) (node (node (lf 253979) (lf 9372026947921477763116) (lf 253979) (lf 253979)) (node (lf 1441187619047702576) (lf 1130534360702631992) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7852630117) (lf 3391797)) (node (node (lf 15772016811) (lf 8855401031261475225664) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 1153002877594271752) (lf 128107668906121) (lf 128107668906121)) (lf 68727060930637) (lf 3277173))) (node (node (node (lf 11208417415) (lf 6715398556030482104350) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 1130534357749841932) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 8560117995003019984918) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16980549875)) (node (node (lf 12013707411) (lf 123158724870216) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 1130522264732368932) (lf 1564851) (lf 1564851)) (node (lf 1810589) (lf 1153056760375722092) (lf 1810589) (lf 1810589)) (lf 9482770506746634698944)) (node (node (lf 10551960982613777399822) (lf 9298023799943902789678) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1459221259681832964) (lf 140754334285892) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 9003074085041038983332) (lf 3293509)) (node (node (lf 130303739125901) (lf 138552156323916) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 7969822176946659196936) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590605) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 139648446742556) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 747682759421771784) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978770662473870) (lf 1152999579327774732) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 140203907735727)) (node (node (lf 7453250302387237781643) (lf 131951999451166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098979476296204436) (lf 1071941932995690510) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348809) (lf 7305739412282139934768) (lf 53332287348809) (lf 53332287348809)) (lf 1144050111280365750)) (node (node (lf 5838921751) (lf 8855220876281263800364) (lf 5838921751) (lf 5838921751)) (node (lf 8389107741) (lf 140754334040102) (lf 8389107741) (lf 8389107741)) (lf 1585320401457348696) (lf 3424537)) (node (node (lf 10773348927599370608644) (lf 9371810779537410097204) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1646665) (lf 1062977065811017832) (lf 1646665) (lf 1646665)) (lf 16577781927) (lf 3539297))) (node (node (node (lf 10000343173) (lf 9297978754052024352796) (lf 10000343173) (lf 10000343173)) (node (lf 4362477615) (lf 1071941932593037320) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 1153012773601722382) (lf 14430134419) (lf 14430134419)) (lf 132507192107241)) (node (node (lf 774704907278172292) (lf 139649520484396) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135801968418967) (lf 1130533258775068692) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 1153055656837546032) (lf 680011) (lf 680011)) (lf 141304224719085)) (node (node (lf 5972877333) (lf 7896071249239915102252) (lf 5972877333) (lf 5972877333)) (node (lf 12819292335) (lf 1130538758212337712) (lf 12819292335) (lf 12819292335)) (lf 1892581) (lf 3326245)) (node (node (lf 127005875298439) (lf 9298077847537477845046) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906183) (lf 1130538762373087342) (lf 128107668906183) (lf 128107668906183)) (lf 131957033566408) (lf 3309933))) (node (node (node (lf 2617368583) (lf 109961766567966) (lf 2617368583) (lf 2617368583)) (node (lf 131954281685164) (lf 1130500272888872972) (lf 131954281685164) (lf 131954281685164)) (node (lf 1098999269854691524) (lf 1153022669609173012) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 9445818464107210014896)) (node (node (lf 11745353871) (lf 138550545711156) (lf 11745353871) (lf 11745353871)) (node (lf 105565532897460) (lf 1130537656955863062) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 8560262136579375169606) (lf 1810525) (lf 1810525)) (lf 141304359002337)) (node (node (lf 1269899) (lf 8855247898978539700270) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 891820488761327684) (lf 12953575609) (lf 12953575609)) (lf 7852564517) (lf 3391803)) (node (node (lf 26941055082509) (lf 131954281152576) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 7969669054559328321544) (lf 1679563) (lf 1679563)) (lf 68726792233005) (lf 3277175))) (node (node (node (lf 1122313) (lf 9297942726354516951070) (lf 1122313) (lf 1122313)) (node (lf 93089501971846011145191444) (lf 698140415144149006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 1153030366324899862) (lf 122610110881991) (lf 122610110881991)) (lf 139104664461493)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (node (lf 1466539) (lf 1130533259848810532) (lf 1466539) (lf 1466539)) (lf 6510338135) (lf 3187075)) (node (node (lf 12819095695) (lf 112161863598126) (lf 12819095695) (lf 12819095695)) (node (lf 125907571875973) (lf 1062958374113345606) (lf 125907571875973) (lf 125907571875973)) (lf 7047274567) (lf 3293511)) (node (node (lf 130303739076749) (lf 139652339056726) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738445) (lf 7969876220142187741192) (lf 14832738445) (lf 14832738445)) (lf 9298240007368016167116) (lf 6346391615862070296604)))) (node (node (node (node (lf 1089541) (lf 94568469331996) (lf 1089541) (lf 1089541)) (node (lf 131403384971407) (lf 828747552714588168) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843401) (lf 7305703363693911605260) (lf 1843401) (lf 1843401)) (lf 16040943791)) (node (node (lf 1946263557) (lf 139648580960286) (lf 1946263557) (lf 1946263557)) (node (lf 65424767508503) (lf 140754333843470) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272279) (lf 9002839867066505691184) (lf 15101272279) (lf 15101272279)) (lf 9372058511608756486326)) (node (node (lf 118209782145171) (lf 7084360466799689891884) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 1130511270421233712) (lf 4362592287) (lf 4362592287)) (lf 193520556818520) (lf 3490077)) (node (node (lf 98967590576260) (lf 9298077846437966217268) (lf 98967590576260) (lf 98967590576260)) (node (lf 57730333745223) (lf 1130537662458789992) (lf 57730333745223) (lf 57730333745223)) (lf 62129454227529) (lf 3260771))) (node (node (node (lf 11074117765) (lf 112160655638556) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 1107970729612066824) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443400389) (lf 1153018271159943182) (lf 16443400389) (lf 16443400389)) (lf 17248952559)) (node (node (lf 7527046286980775231620) (lf 109962840309806) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7010591510958326464662) (lf 1130494776001740822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 8560262128882793775160) (lf 2056413) (lf 2056413)) (lf 1139548161054703836)) (node (node (lf 3825377289) (lf 109962706092076) (lf 3825377289) (lf 3825377289)) (node (lf 17114325167) (lf 1130511270958104632) (lf 17114325167) (lf 17114325167)) (lf 1990887) (lf 3326247)) (node (node (lf 126456052375686) (lf 9298239977124063477814) (lf 126456052375686) (lf 126456052375686)) (node (lf 15638012101) (lf 7969624018563054534664) (lf 15638012101) (lf 15638012101)) (lf 15906726059) (lf 3285391))) (node (node (node (lf 4765048839) (lf 138549069316126) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 1130512367516958732) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269451923604) (lf 6494001593950499291158) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16443662515)) (node (node (lf 3288457225) (lf 131953610063926) (lf 3288457225) (lf 3288457225)) (node (lf 12886417588) (lf 140754333909014) (lf 12886417588) (lf 12886417588)) (node (lf 8389369933) (lf 1153049062452035672) (lf 8389369933) (lf 8389369933)) (lf 141304358772929)) (node (node (lf 10478164998020038606860) (lf 8855256906177794457646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953526449) (lf 1044942876092203076) (lf 12953526449) (lf 12953526449)) (lf 15638241477) (lf 3440961)) (node (node (lf 90671650296583557193433100) (lf 112163608428616) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663115) (lf 7969741112153366380552) (lf 1663115) (lf 1663115)) (lf 139104127639757) (lf 3375485))) (node (node (node (lf 9195012228) (lf 100066161770526) (lf 9195012228) (lf 9195012228)) (node (lf 134702591025331) (lf 792718756098211854) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 7969786163542802956324) (lf 135804116164807) (lf 135804116164807)) (lf 2023543)) (node (node (lf 10537312403) (lf 138552827412566) (lf 10537312403) (lf 10537312403)) (node (lf 2056363) (lf 792724804284579878) (lf 2056363) (lf 2056363)) (lf 6376054815) (lf 3326211)) (node (node (lf 15100797085) (lf 9371909855430677545006) (lf 15100797085) (lf 15100797085)) (node (lf 1026932878649892996) (lf 1130537660177088582) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449927719) (lf 3457357)) (node (node (lf 1062944631225090188) (lf 9372081028500401651824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663175) (lf 7969885227341442498568) (lf 1663175) (lf 1663175)) (lf 9298226494919463764140) (lf 86871887822876)))) (node (node (node (node (lf 4630585349) (lf 7895990175650529263644) (lf 4630585349) (lf 4630585349)) (node (lf 8781442908838841073806) (lf 891797947497889800) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174915785) (lf 1153018271025725452) (lf 16174915785) (lf 16174915785)) (lf 17114718383)) (node (node (lf 42334217805837) (lf 105564659515436) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 792718756500865044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 7969885249331675054128) (lf 123159866687688) (lf 123159866687688)) (lf 2089211)) (node (node (lf 118209782145159) (lf 9297969755648862617644) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341879) (lf 1130522265537675312) (lf 8523341879) (lf 8523341879)) (lf 17248821471) (lf 3440927)) (node (node (lf 1026919682631049348) (lf 138550545711156) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166948361) (lf 1130534364192292972) (lf 48933166948361) (lf 48933166948361)) (lf 1621353597059760200) (lf 3211625))) (node (node (node (lf 13221798021) (lf 9298239962830412316700) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 698136016963354636) (lf 106114751783085) (lf 106114751783085)) (node (lf 16443482329) (lf 6789077440436839301140) (lf 16443482329) (lf 16443482329)) (lf 16175177961)) (node (node (lf 3154239495) (lf 1425454) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 882790749182656534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 7969885260326791331908) (lf 2056415) (lf 2056415)) (lf 14093884496544902398014)) (node (node (lf 1261056277933637652) (lf 9298077842039919706156) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 35738222010417) (lf 1130531062167699512) (lf 35738222010417) (lf 35738222010417)) (lf 7315726437) (lf 3359023)) (node (node (lf 11745468587) (lf 9371846814931498893376) (lf 11745468587) (lf 11745468587)) (node (lf 128106595131529) (lf 5534689829625983565832) (lf 128106595131529) (lf 128106595131529)) (lf 1941613) (lf 3408241))) (node (node (node (lf 13355786375) (lf 8855211861385427648542) (lf 13355786375) (lf 13355786375)) (node (lf 16308920467) (lf 1130531059214909452) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 9076590800270807924758) (lf 48934106488855) (lf 48934106488855)) (lf 9224480056519836713138)) (node (node (lf 149536802701320) (lf 131954281152576) (lf 149536802701320) (lf 149536802701320)) (node (lf 516147) (lf 882795697320525860) (lf 516147) (lf 516147)) (node (lf 16980386013) (lf 9003074085033454960744) (lf 16980386013) (lf 16980386013)) (lf 141303419248833)) (node (node (lf 1302559) (lf 7379562416274619760686) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119024) (lf 1071964473856475204) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676901) (lf 3547567)) (node (node (lf 97318390292621) (lf 138551887888456) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 8560081958509419560968) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132507057823917) (lf 3506557))) (node (node (node (lf 13422895238) (lf 7896107270340352737310) (lf 13422895238) (lf 13422895238)) (node (lf 101716973625493) (lf 891797947900542990) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 6789194543922755797030) (lf 135804116066455) (lf 135804116066455)) (lf 140204310421719)) (node (node (lf 12147990677) (lf 138554572243056) (lf 12147990677) (lf 12147990677)) (node (lf 4362575917) (lf 891803996086911014) (lf 4362575917) (lf 4362575917)) (lf 17114603743) (lf 3514795)) (node (node (lf 15033680028) (lf 139649654702126) (lf 15033680028) (lf 15033680028)) (node (lf 12027736550504451858438) (lf 1044953871208480856) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040927463) (lf 3391835)) (node (node (lf 61026184060967) (lf 698136016694919176) (lf 61026184060967) (lf 61026184060967)) (node (lf 1958087) (lf 8707836055084459556872) (lf 1958087) (lf 1958087)) (lf 69826438324271) (lf 95667980976156))))) (node (node (node (node (node (lf 1106053) (lf 131951865233436) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 1130485978969063432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681615) (lf 9076861008551869251592) (lf 16040681615) (lf 16040681615)) (lf 16175194343)) (node (node (lf 11476770955) (lf 112160789856286) (lf 11476770955) (lf 11476770955)) (node (lf 1098979476296319140) (lf 1130531059349127182) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061472918) (lf 8707908129171172032550) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204310192311)) (node (node (lf 5838659603) (lf 7084333445201925619756) (lf 5838659603) (lf 5838659603)) (node (lf 8389107765) (lf 1130533259983028262) (lf 8389107765) (lf 8389107765)) (lf 1826975) (lf 3457297)) (node (node (lf 1351717) (lf 8855301945472603127860) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 1130537661385048152) (lf 14430036103) (lf 14430036103)) (lf 16040911047) (lf 3473761))) (node (node (node (lf 4630683653) (lf 9297969746852769595420) (lf 4630683653) (lf 4630683653)) (node (lf 35737416622125) (lf 1130531058946473992) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761491) (lf 1153040261258608652) (lf 1761491) (lf 1761491)) (lf 62129856913457)) (node (node (lf 112710479093893) (lf 131952938975276) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802102669463) (lf 1044920335634071572) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 9076861030542101807152) (lf 778315) (lf 778315)) (lf 14020088513050675216444)) (node (node (lf 963870386419851398) (lf 100067101294636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575599) (lf 1071953478740197424) (lf 12953575599) (lf 12953575599)) (lf 2105569) (lf 3227941)) (node (node (lf 100617059360903) (lf 9298023804341949300790) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270279) (lf 140753327317100) (lf 14564270279) (lf 14564270279)) (lf 1080992019110461640) (lf 3178861))) (node (node (node (lf 2617319431) (lf 94568603549726) (lf 2617319431) (lf 2617319431)) (node (lf 131953275027628) (lf 747682759690207244) (lf 131953275027628) (lf 131953275027628)) (node (lf 16443482309) (lf 9002803822876323872788) (lf 16443482309) (lf 16443482309)) (lf 141303419314353)) (node (node (lf 96217938911367) (lf 112162266251316) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543159) (lf 1130531059885998102) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 1153049061109858372) (lf 2056395) (lf 2056395)) (lf 9445881521099197104318)) (node (node (lf 1286299) (lf 138550008840236) (lf 1286299) (lf 1286299)) (node (lf 1441187619047669808) (lf 1130537659237564472) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315693637) (lf 3359031)) (node (node (lf 15771984011) (lf 117660629778496) (lf 15771984011) (lf 15771984011)) (node (lf 8560262138234951729288) (lf 6124994647185017716744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 68727060930605) (lf 3162487))) (node (node (node (lf 13355901063) (lf 7895990176750040891422) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 140747891376140) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 9076626829067826954262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104664576181)) (node (node (lf 12013723795) (lf 131954818023496) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 1044925283906158628) (lf 1564843) (lf 1564843)) (lf 16980353229) (lf 1157564758318907584)) (node (node (lf 10671546511) (lf 9371810776238875213870) (lf 10671546511) (lf 10671546511)) (node (lf 1459221259950268420) (lf 1130522267014070342) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 1892455) (lf 3342661)) (node (node (lf 97318390243469) (lf 139651667968076) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738501) (lf 8560117987306438590472) (lf 14832738501) (lf 14832738501)) (lf 139104127590573) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 6420241642551826022428) (lf 1204359) (lf 1204359)) (node (lf 131403519221927) (lf 1130494775062216712) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679561) (lf 7969741114352389636108) (lf 1679561) (lf 1679561)) (lf 16175194287)) (node (node (lf 1155085) (lf 9298239963929923944478) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1130534357884059662) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 7969822198936891752496) (lf 6510288983) (lf 6510288983)) (lf 1144050111280234678)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 828759098861748272) (lf 1564735) (lf 1564735)) (lf 1585320401457348696) (lf 3375389)) (node (node (lf 99517413499013) (lf 109963242962996) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 1130533264412213352) (lf 48933166964805) (lf 48933166964805)) (lf 15503777959) (lf 3162467))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446959) (lf 1130534357481406472) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564352197) (lf 6789194530728616263694) (lf 14564352197) (lf 14564352197)) (lf 141303419363565)) (node (node (lf 918820095354028164) (lf 98967723868206) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015642742935) (lf 1130534358286712852) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 7969885253729721565240) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1153060609606975724)) (node (node (lf 3825393673) (lf 8855301941074556616748) (lf 3825393673) (lf 3825393673)) (node (lf 12819292319) (lf 140749300785200) (lf 12819292319) (lf 12819292319)) (lf 1925349) (lf 3162407)) (node (node (lf 100067236438150) (lf 117659958689846) (lf 100067236438150) (lf 100067236438150)) (node (lf 119310502125705) (lf 140754334629998) (lf 119310502125705) (lf 119310502125705)) (lf 7449976939) (lf 3162479))) (node (node (node (lf 4764852231) (lf 112160789856286) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 882790748511567884) (lf 1466419) (lf 1466419)) (node (lf 990910679371776148) (lf 1153040261795479572) (lf 990910679371776148) (lf 990910679371776148)) (lf 1990771)) (node (node (lf 783713206178758790) (lf 139650057355316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105565532897460) (lf 1107970730551590934) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321741) (lf 1153049061244076102) (lf 6510321741) (lf 6510321741)) (lf 141304359002305)) (node (node (lf 10478020865789331144716) (lf 98967723868206) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 141300197744825) (lf 1130512371275055172) (lf 141300197744825) (lf 141300197744825)) (lf 6778560549) (lf 3350935)) (node (node (lf 59926672416805) (lf 138551351017536) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 1153003977105915912) (lf 15772262603) (lf 15772262603)) (lf 110016382146554406048989228) (lf 3449251))) (node (node (node (lf 73735) (lf 9371729702649489375262) (lf 73735) (lf 73735)) (node (lf 93091568025198314593337364) (lf 738675560569667598) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 1153040261929697302) (lf 135804250415303) (lf 135804250415303)) (lf 16980549813)) (node (node (lf 1946329107) (lf 1671244) (lf 1946329107) (lf 1946329107)) (node (lf 1466523) (lf 1071946881670430756) (lf 1466523) (lf 1466523)) (lf 8523620447) (lf 3195139)) (node (node (lf 14966579343) (lf 9298077843139431333934) (lf 14966579343) (lf 14966579343)) (node (lf 15369609413) (lf 1130533262130511942) (lf 15369609413) (lf 15369609413)) (lf 7047274535) (lf 3342663)) (node (node (lf 792728653582860428) (lf 131956428636256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15906480269) (lf 8560172030501967134728) (lf 15906480269) (lf 15906480269)) (lf 9298240007368016167084) (lf 6420178592157042720796)))) (node (node (node (node (lf 872488965) (lf 9297933718055750565916) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 1130504670667014152) (lf 131403384938639) (lf 131403384938639)) (node (lf 1974473) (lf 7969786150348663422988) (lf 1974473) (lf 1974473)) (lf 17114718439)) (node (node (lf 3020136461) (lf 95669054717996) (lf 3020136461) (lf 3020136461)) (node (lf 65424633159703) (lf 1130493676355878932) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 9076626843361478115376) (lf 14564384969) (lf 14564384969)) (lf 1024123)) (node (node (lf 100615985488007) (lf 7527082324569524437036) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523358271) (lf 891809493645049904) (lf 8523358271) (lf 8523358271)) (lf 193520556802136) (lf 3522845)) (node (node (lf 125356406571173) (lf 131953475846196) (lf 125356406571173) (lf 125356406571173)) (node (lf 48933166964745) (lf 1130538761970434152) (lf 48933166964745) (lf 48933166964745)) (lf 13282160193960349040712) (lf 3309923))) (node (node (node (lf 13221601413) (lf 9298077833243826683932) (lf 13221601413) (lf 13221601413)) (node (lf 7583703085) (lf 1130538755527983112) (lf 7583703085) (lf 7583703085)) (node (lf 14161584277) (lf 1153040261392826382) (lf 14161584277) (lf 14161584277)) (lf 141303419363505)) (node (node (lf 918828892453707908) (lf 112161863598126) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653869361651925158) (lf 792718756635082774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 9076770962947600744504) (lf 1810587) (lf 1810587)) (lf 2089087)) (node (node (lf 5972860937) (lf 9371846803936382615596) (lf 5972860937) (lf 5972860937)) (node (lf 17114325151) (lf 891813891691561016) (lf 17114325151) (lf 17114325151)) (lf 1990891) (lf 3391789)) (node (node (lf 1035927981531652230) (lf 138550679928886) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 1152998479547695112) (lf 13490495625) (lf 13490495625)) (lf 16040943787) (lf 3309935))) (node (node (node (lf 9597689991) (lf 139648580960286) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 972862741059141644) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269854576788) (lf 7305658333195195957270) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 16577880275)) (node (node (lf 3288440841) (lf 1490998) (lf 3288440841) (lf 3288440841)) (node (lf 516157) (lf 792723704772952100) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 9076861052532334362712) (lf 6241755165) (lf 6241755165)) (lf 141304224686305)) (node (node (lf 10537312397) (lf 100067235512366) (lf 10537312397) (lf 10537312397)) (node (lf 141300197695665) (lf 1130531062973005892) (lf 141300197695665) (lf 141300197695665)) (lf 15638241445) (lf 3473729)) (node (node (lf 90673421238059478307651620) (lf 117661166649416) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 6789194527430081380360) (lf 1679437) (lf 1679437)) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 109960357789828) (lf 8855301933377975222302) (lf 109960357789828) (lf 109960357789828)) (node (lf 99517816152213) (lf 1130500273023090702) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1153018272636338212) (lf 118211661586583) (lf 118211661586583)) (lf 69826975260759)) (node (node (lf 12147925139) (lf 1835104) (lf 12147925139) (lf 12147925139)) (node (lf 2056347) (lf 1130500274633703462) (lf 2056347) (lf 2056347)) (lf 8523603999) (lf 3350935)) (node (node (lf 15101075615) (lf 131953073193006) (lf 15101075615) (lf 15101075615)) (node (lf 1630279) (lf 1107994370387132486) (lf 1630279) (lf 1630279)) (lf 7986798663) (lf 3539277)) (node (node (lf 1062946280693858444) (lf 139654889193596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1958091) (lf 8560181037701221892104) (lf 1958091) (lf 1958091)) (lf 9298240007367613317292) (lf 9297870667660967264284)))) (node (node (node (node (lf 1409392645) (lf 95667980976156) (lf 1409392645) (lf 1409392645)) (node (lf 8781505959783715651726) (lf 1130512367248523272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16175079625) (lf 7969876222341210996748) (lf 16175079625) (lf 16175079625)) (lf 9372026984762366017710)) (node (node (lf 95118293049483) (lf 109962706092076) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957927) (lf 1130504671472320532) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 1153030368069730352) (lf 778333) (lf 778333)) (lf 2056435)) (node (node (lf 819742003734659206) (lf 9371756731943835041836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228243487) (lf 1044931880975925296) (lf 4228243487) (lf 4228243487)) (lf 1843421) (lf 3473695)) (node (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1099008061853302892) (lf 57729259970569) (lf 57729259970569)) (lf 1621357445551800392) (lf 3228009))) (node (node (node (lf 7231862348606289805445) (lf 9372026939125384740892) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030849709) (lf 698139315498287116) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836757) (lf 7969669061156398088212) (lf 14832836757) (lf 14832836757)) (lf 17248952557)) (node (node (lf 3154370575) (lf 138550143057966) (lf 3154370575) (lf 3154370575)) (node (lf 9076653868811560468630) (lf 1130511268676403222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 8560181070686570725444) (lf 1826971) (lf 1826971)) (lf 14093884496544365527102)) (node (node (lf 1261056277933637640) (lf 117659287601196) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 11806208975238779568176) (lf 1062950677531951160) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852597349) (lf 3506479)) (node (node (lf 11611234443) (lf 112163071557696) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 6789068426640514777096) (lf 15638143177) (lf 15638143177)) (lf 68727060930667) (lf 3457393))) (node (node (node (lf 10134610055) (lf 94568603549726) (lf 10134610055) (lf 10134610055)) (node (lf 1089971177462849682) (lf 1062934733606715404) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254295) (lf 1153018271696814102) (lf 65426915254295) (lf 65426915254295)) (lf 2007157)) (node (node (lf 1204243) (lf 1572928) (lf 1204243) (lf 1204243)) (node (lf 516139) (lf 1130511269615927332) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 9076861061328427384936) (lf 15101304989) (lf 15101304989)) (lf 1157564759124345056)) (node (node (lf 10551816850382935736334) (lf 7527136368864564609070) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 1130534361507938372) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3178821)) (node (node (lf 130304007577771) (lf 139651399532616) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285601153036) (lf 9002803816279254106120) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 13422895236) (lf 109961766567966) (lf 13422895236) (lf 13422895236)) (node (lf 134702591025317) (lf 1130512367651176462) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 7969786164642314584102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204310421687)) (node (node (lf 12147925125) (lf 139654083887216) (lf 12147925125) (lf 12147925125)) (node (lf 4362575901) (lf 1130512369261789222) (lf 4362575901) (lf 4362575901)) (lf 1827031) (lf 3547567)) (node (node (lf 123158188507292) (lf 7084369478396991160372) (lf 123158188507292) (lf 123158188507292)) (node (lf 1468229559387742214) (lf 1130531064315183192) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 16577798375) (lf 3318163)) (node (node (lf 61026184060943) (lf 1130481580922486792) (lf 61026184060943) (lf 61026184060943)) (node (lf 1630351) (lf 8781623031379431981064) (lf 1630351) (lf 1630351)) (lf 69826438291503) (lf 100066027552796))))) (node (node (node (node (node (lf 1138821) (lf 1277980) (lf 1138821) (lf 1138821)) (node (lf 97318524510351) (lf 738675560167014408) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966907023) (lf 1153051256106614792) (lf 14966907023) (lf 14966907023)) (lf 132507192058031)) (node (node (lf 11476787339) (lf 117658348077086) (lf 11476787339) (lf 11476787339)) (node (lf 1098979476296319124) (lf 1062934733740933134) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 9076861025044543668262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 135805189939383)) (node (node (lf 3691241495) (lf 7527055302971760164908) (lf 3691241495) (lf 3691241495)) (node (lf 4094009373) (lf 1130534359494672422) (lf 4094009373) (lf 4094009373)) (lf 17114587295) (lf 3490065)) (node (node (lf 1315106069726666756) (lf 105565196386356) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 15503777927) (lf 1130538760896692312) (lf 15503777927) (lf 15503777927)) (lf 16040911015) (lf 3490145))) (node (node (node (lf 4630814725) (lf 9371756723147742019612) (lf 4630814725) (lf 4630814725)) (node (lf 3288719405) (lf 1062934733338279944) (lf 3288719405) (lf 3288719405)) (node (lf 1990867) (lf 9076861010750892507148) (lf 1990867) (lf 1990867)) (lf 62129722695729)) (node (node (lf 112711552835717) (lf 1409068) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 1130531059751780372) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 1153051258790969392) (lf 1007711) (lf 1007711)) (lf 14020088513050138345532)) (node (node (lf 1543675913) (lf 9297978762848117375020) (lf 1543675913) (lf 1543675913)) (node (lf 12953575583) (lf 1130534360165761072) (lf 12953575583) (lf 12953575583)) (lf 843877) (lf 3260709)) (node (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 140754334613612) (lf 15638012103) (lf 15638012103)) (lf 128108541542600) (lf 3195245))) (node (node (node (lf 4764803079) (lf 95668115193886) (lf 4764803079) (lf 4764803079)) (node (lf 1080969475564880044) (lf 1130494775330652172) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832672917) (lf 1153018271562596372) (lf 14832672917) (lf 14832672917)) (lf 16175145137)) (node (node (lf 10671480967) (lf 123157382692916) (lf 10671480967) (lf 10671480967)) (node (lf 4362543157) (lf 1062934734277804054) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 9076861041537218084932) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 1302683) (lf 139649520484396) (lf 1302683) (lf 1302683)) (node (lf 1441187618913452080) (lf 1130538758749208632) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7315693605) (lf 3424567)) (node (node (lf 1053937981860438154) (lf 9298122889031309770816) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1663051) (lf 6789077433839769534472) (lf 1663051) (lf 1663051)) (lf 62129722466349) (lf 3228023))) (node (node (node (lf 13356032135) (lf 8855220868584682405918) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 140754333827084) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 1153022669743390742) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16443662517)) (node (node (lf 14161207443) (lf 1638472) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 1130531060825522212) (lf 1564827) (lf 1564827)) (lf 14832738461) (lf 1157563658807279808)) (node (node (lf 12819095703) (lf 7896107279136445759534) (lf 12819095703) (lf 12819095703)) (node (lf 13758963909) (lf 1044943975603830854) (lf 13758963909) (lf 13758963909)) (lf 7449944167) (lf 3162439)) (node (node (lf 130304007577765) (lf 131955757547606) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 1153022668803866632) (lf 15906480325) (lf 15906480325)) (lf 130307497500845) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 6641602571436743295004) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 792718755695558664) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843405) (lf 6789194529629104635916) (lf 1843405) (lf 1843405)) (lf 17114718443)) (node (node (lf 1946263563) (lf 9372026940224896368670) (lf 1946263563) (lf 1946263563)) (node (lf 31339772698647) (lf 1130537656418992142) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 8560118009296671146032) (lf 5973401673) (lf 5973401673)) (lf 1112522164304265398)) (node (node (lf 100615985488019) (lf 9297942734051098345516) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 1130504673351368752) (lf 4362592311) (lf 4362592311)) (lf 1585320401457348696) (lf 3391773)) (node (node (lf 125906229502117) (lf 8855355988668131672116) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 1071984265065775208) (lf 57729259987013) (lf 57729259987013)) (lf 9076870068535266164902) (lf 3195235))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (node (lf 7583703087) (lf 1098963530357309448) (lf 7583703087) (lf 7583703087)) (node (lf 16443449555) (lf 7969786151448175050766) (lf 16443449555) (lf 16443449555)) (lf 16175194349)) (node (node (lf 918828891447050372) (lf 100067235512366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505322663) (lf 1130537656821645332) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 9076689898154307928120) (lf 1810643) (lf 1810643)) (lf 1153060609606975708)) (node (node (lf 5972877321) (lf 105564659515436) (lf 5972877321) (lf 5972877321)) (node (lf 17114325175) (lf 140754334122032) (lf 17114325175) (lf 17114325175)) (lf 1990885) (lf 3211559)) (node (node (lf 126456052433063) (lf 9371909859828724056118) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595147913) (lf 140754334679156) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 3211631))) (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 1130511268005314572) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691476) (lf 8707908119275567382548) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 7986913395)) (node (node (lf 1006739465) (lf 109963377180726) (lf 1006739465) (lf 1006739465)) (node (lf 12416630964) (lf 1130538756467507222) (lf 12416630964) (lf 12416630964)) (node (lf 8389402717) (lf 9076861042636729712710) (lf 8389402717) (lf 8389402717)) (lf 141304358904033)) (node (node (lf 10478164980977407000588) (lf 7084369475098456277038) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575601) (lf 972885282054144068) (lf 12953575601) (lf 12953575601)) (lf 15906709733) (lf 3375425)) (node (node (lf 59926672416781) (lf 139650862661696) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 8707601867903835865096) (lf 13758980235) (lf 13758980235)) (lf 139104396091627) (lf 3187075))) (node (node (node (lf 73733) (lf 98966650126366) (lf 73733) (lf 73733)) (node (lf 101716973740197) (lf 747682759824424974) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1153049058022850582) (lf 119311441649815) (lf 119311441649815)) (lf 16443547829)) (node (node (lf 3557007381) (lf 138552156323916) (lf 3557007381) (lf 3557007381)) (node (lf 2056371) (lf 1130537657895387172) (lf 2056371) (lf 2056371)) (lf 6510338079) (lf 3219847)) (node (node (lf 8191210140077751713934) (lf 9371864819434403758126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758931077) (lf 1071965573368102982) (lf 13758931077) (lf 13758931077)) (lf 7986864231) (lf 3342667)) (node (node (lf 1062946280693907620) (lf 138554572243056) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886822541) (lf 8707745983091911983112) (lf 130305886822541) (lf 130305886822541)) (lf 8855504637150434525356) (lf 7895918118056491204636)))) (node (node (node (node (lf 1409359877) (lf 9371720694350722990108) (lf 1409359877) (lf 1409359877)) (node (lf 7010555477762724118670) (lf 882790748243132424) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1974497) (lf 8560081960708442816524) (lf 1974497) (lf 1974497)) (lf 140203773452463)) (node (node (lf 5167620109) (lf 98967589650476) (lf 5167620109) (lf 5167620109)) (node (lf 93694038668630720082395158) (lf 747682760227078164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509769) (lf 1153022671488221232) (lf 123709622509769) (lf 123709622509769)) (lf 1040507)) (node (node (lf 118208171532423) (lf 8855247897879028072492) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309039) (lf 1130512369932877872) (lf 4228309039) (lf 4228309039)) (lf 17248821471) (lf 3359007)) (node (node (lf 125355869642884) (lf 9298239976024551850036) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 140754334580840) (lf 57729259986953) (lf 57729259986953)) (lf 1621357445551800420) (lf 3342691))) (node (node (node (lf 11074183301) (lf 117658213859356) (lf 11074183301) (lf 11074183301)) (node (lf 7583834161) (lf 140747891343368) (lf 7583834161) (lf 7583834161)) (node (lf 16443400341) (lf 8707908115977032499214) (lf 16443400341) (lf 16443400341)) (lf 16175194289)) (node (node (lf 1171471) (lf 117659421818926) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 1130500273559961622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 1153040264211398712) (lf 1827027) (lf 1827027)) (lf 14093884496544902529118)) (node (node (lf 5973155861) (lf 8855355984270085161004) (lf 5973155861) (lf 5973155861)) (node (lf 9371810785588483047582) (lf 1130512370469748792) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 133056612319460) (lf 3457325)) (node (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 7969633025762309292040) (lf 128107668906181) (lf 128107668906181)) (lf 15772246187) (lf 3342703))) (node (node (node (lf 10134560903) (lf 6420241643651337650206) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 1130522263121756172) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 6789194535126662774806) (lf 1761367) (lf 1761367)) (lf 16577880243)) (node (node (lf 149536802717708) (lf 138550679928886) (lf 149536802717708) (lf 149536802717708)) (node (lf 499763) (lf 1130500274499485732) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 1153051261475323992) (lf 8389369885) (lf 8389369885)) (lf 141304224686273)) (node (node (lf 14832345229) (lf 9297978763947629002798) (lf 14832345229) (lf 14832345229)) (node (lf 17248559289) (lf 1062957274601717828) (lf 17248559289) (lf 17248559289)) (lf 16443613413) (lf 3506497)) (node (node (lf 90673421238059478307651596) (lf 123158724870216) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 7305703361494888349704) (lf 59928551661581) (lf 59928551661581)) (lf 130307900154029) (lf 3416479))) (node (node (node (lf 109960357789828) (lf 105563719991326) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573477) (lf 882790748645785614) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 8707908128071660404772) (lf 135804116164759) (lf 135804116164759)) (lf 69826975031351)) (node (node (lf 99516339626117) (lf 138553498501216) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372394033306) (lf 1130504672680280102) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 15101321431) (lf 3416479)) (node (node (lf 15101075613) (lf 9372026949020989390894) (lf 15101075613) (lf 15101075613)) (node (lf 1468220762355195910) (lf 1130538759688732742) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 7986798631) (lf 3359063)) (node (node (lf 1433647) (lf 698134917183275016) (lf 1433647) (lf 1433647)) (node (lf 1663119) (lf 1153030365385375752) (lf 1663119) (lf 1663119)) (lf 1957999) (lf 9371657643955939688476)))) (node (node (node (node (lf 2483134469) (lf 9371729701549977747484) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959783715618958) (lf 972862740790706184) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131956429390024) (lf 8560262104693537964044) (lf 131956429390024) (lf 131956429390024)) (lf 1974385)) (node (node (lf 112710479093899) (lf 112161729380396) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015777091751) (lf 882790749048438804) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 8560262124484747264048) (lf 761939) (lf 761939)) (lf 2056427)) (node (node (lf 963857191810515078) (lf 7084369473998944649260) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341871) (lf 1130531061630828592) (lf 8523341871) (lf 8523341871)) (lf 17248821465) (lf 3490079)) (node (node (lf 1324114368627269638) (lf 7379562420672666271798) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57730333745161) (lf 1130537662727225452) (lf 57730333745161) (lf 57730333745161)) (lf 1621357445551784008) (lf 3260777))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (node (lf 132504104607919) (lf 698140415009931276) (lf 132504104607919) (lf 132504104607919)) (node (lf 16443449541) (lf 1153003977911222292) (lf 16443449541) (lf 16443449541)) (lf 141303419347121)) (node (node (lf 96217938911371) (lf 139649654702126) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 1130512368188047382) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 1153030369411907652) (lf 1728715) (lf 1728715)) (lf 141304358953199)) (node (node (lf 1261056277933621256) (lf 131952938975276) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 11806208975238779568176) (lf 1130533261190987832) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047258181) (lf 3244337)) (node (node (lf 15772000427) (lf 9298077853035035983936) (lf 15772000427) (lf 15772000427)) (node (lf 14564270217) (lf 7969660047360073564168) (lf 14564270217) (lf 14564270217)) (lf 68726792478797) (lf 3482023))) (node (node (node (lf 11208351879) (lf 9297933719155262193694) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 1130533258238197772) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 7305739397988488773654) (lf 65426780905495) (lf 65426780905495)) (lf 1675407238955417700)) (node (node (lf 1543675923) (lf 112163608428616) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 891802896575283236) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 9076870070726705397868) (lf 1810637) (lf 1810637)) (lf 1157564759124345024)) (node (node (lf 10551960965571011592206) (lf 8855301942174068244526) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1459221259950293061) (lf 1130537660042870852) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 16443547813) (lf 3195205)) (node (node (lf 95119232770189) (lf 117661435084876) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601103884) (lf 1153018270757289992) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 1006739467) (lf 9298059819944828796958) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 972862741193359374) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 9076590809066900946982) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135805995245751)) (node (node (lf 810733704834072708) (lf 2064508) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389140541) (lf 1130522264866586662) (lf 8389140541) (lf 8389140541)) (lf 17114587351) (lf 3383707)) (node (node (lf 123158188507292) (lf 8855256909476329340980) (lf 123158188507292) (lf 123158188507292)) (node (lf 14430052551) (lf 1062968269717995608) (lf 14430052551) (lf 14430052551)) (lf 15638257863) (lf 3375457)) (node (node (lf 25841409253391) (lf 698139315229851656) (lf 25841409253391) (lf 25841409253391)) (node (lf 1826959) (lf 1153040260990173192) (lf 1826959) (lf 1826959)) (lf 13503521126143666995246) (lf 109961632350236))))))
set_option maxRecDepth 524288 in
private def p26395 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x395e1ab8d209cab153c2d7862b0bdd394e1478e1a88ab00ac03a445188a212bc22a4e51805601ca727c5510afa168a716c4bf097211f23afc75f0fa2014c7164e4d805201ca725c02900e9392614781a09c8f12fc23e4e3d806a38f2722c1f70bfd390e2d685cc9c8305540564e3f82aa05e26f1c57f0756378a6afc20b1abd381e703876a9c7b0fbc1b9447388e6132271dc4fd099138e62b885fe9c6f15c41bc4e3582aa00c40564e33810e071a718c04706f138be32982f6855f0aa415782f69c471f443c785288f8b1f3c3e243a38afe0e8c7114e2d8ed2368a0edc03102aa02140ed80aa9c57153c2d14da5808a15de2bb8da49c5316bc2f74e27854606ca712c457051a048a711c5530b4d388600d83629c3f070c17b4e1d8036121270dc579034138662c08d629c2f1dac703819e9c2b15d422c837a9c2708346af4e11884a121a707c28d05a13836291849a8f471e8c3994ddf8ada0a3c6ef8d971c01382e0ed82f69c13346c3b44df18fa237c2703c77d0e6138166e1875c9b6f160c35f8db71c0714d430e4e018a76166a6ffcdfb0b3537f61bc8dfb9b261e626fcc16705ed37de0fd819e890b15241b14483890612dc2424df5884a12026f9c7d1003637c63af83629bdf00c40aa8dae9bdb0a546ef47a38e9a1e8c2cb4deb8aea117c1bd42bb8062003c042827105ed0ae615c82e3057537a60148db89bcf15442d34de5805a016c03c4de388de0e226f0c009000a04726efc56d009e06826eec3c300f5376e0a1869709da0c8435d8cef02c1376627e837f08f934660338d189a430ccc6904dd78766154c2d0412582422624184891282430bfc17c82fb12350036092800d0241375601981928beb038407f45f18bea14b42f84dd38d2a134c04c8d7f0b96075c3ec87378f7e1cda39cc75b0e7137462b5859a840b06e41024dcf8ac2066a21ac4350991373604180aa9b9715743384dc986560aca6e3c52b0a5a18726e2c27901fd370e3e7876706f1370600f81d1030d36fe3288db69b7b03ec1434dbb810603326dcc083015d1a4634d86990dc11a3634685330d211f962c581b487bf0c941ef47cd85361f943a3c7cd0e8d36de2c186bf0d1536d60f781f5037a02b26d9c68b0d120ac423f4db1854a11fa6d7c083015936b60a58145015936ae213865a9b531da43e0c7d10f8109c613880fe9b4f06f40084da5852206826d1c57906f13686029837a8e4f1c9c3e1c7b30f85367e12882f69b3b161c29b473f8f921cfa6cdc5991b33067c6cbc7590f3136560dd8216955f2d141318aae99ef1a5467b46558a6e1a7432a84c88fab15ec2d146f78faa1bdc3c0850e9b271f3c3b34d918522233a6c7c05700e91a8e34a83050d4536360ee82f69b17098c2a080230311362629f83990b35361e0dd8087019902d633686ae8163141c19a86c4800f02c400380b49af335e42874d858d3613fc34286c29b07050c18c810702c135661888d589b0319a433185369aff0c242e586a69afb0bfc26784eb1af714446bcc3431aef1e1c3c48756894316bc6b843df837608ec10e43db87b612841ef4d7589a6170c67b4d7386521b12358c4e50d6135c634c86af0d6219442ab85368c9708fc32546ef805a01f62af827d033101ee03e800500f51bb600186ef0dd935be28886bd1adb33b43bf470b8f9a1c2a6b5c3330d8d35a62aa85a49acf18942b3859c9acb15040c34d63854206ca6b0c433088a13226afc581036134f61588d3c841f021c10780cc9abb096417b4d5b84a20ad26acc2ff0685355e3e78798868f0d1c41980991025355607081229aa70d6429281808d8f1a6c3634d51807600426a7c4250991353626f84c89a9735142cd4d498bfe1e643d6c7cf0f590fe61f983f908ea13226a3ca8d151613226a2c7230f35350e2b0803b06e51d8e3be87629a83059408e800f019934fe32382488e471f443914d3d8ca21a3a395c46f074a0e2237ac6f50e55022e0a5808a9a7334441b14d2b87fa34e238bcd2b0e2d34ee2fb821c8dff1c5c37f877f0a2134e61fd821c9a6f1a6c0da85870b161b1a69ac58b036534ce072811c9a63038408e4d2f8c3634b6065821c9a571f843bf4d2981f203cc0084d27819606ec10e4d2589be1132691cd150a21348634d85030c361b1268fc58d03691ea63e487a89a3b1a643584d1b8fa21d7a68cc58d03651dde3f087769a2f1c1c3c047358fae1cd268accf50f011de63c487789a271d8c3be87289a231d7c3e8879a8f731ee431445ab837608622d4c5a90a5616aa389c7130fb51f7e04685bb1a191ef62c1868a8f731f7c3f087b88df31be43de4d03860e340a687c2eb044134360dd81f09a171a642f486b299f31a5467c4d098df21c1406b470f8ea21c1e3eb870e867f33ec19f46fb8df61c1a3a1c7d70e85341e1378cfe9a0b03ac32e844e9a07135c2e286a69a03094467fc1bb05ed33f60a084d702a133ee67a875099f3135c352478d8e421d663e7872c8dfb1bf43ac46eb8dd61e34294473b840a1ee43f0873a99ef18a435387bb19eb1f5c3ea4cf38e9e33c63f0871699df1f9c38fc7890e3d33b63f087de99d70d0c3ef87e10e9d33a618882fd028208941a180950eae054c389c6fb0e25145638787d70e050d1e04a809712710d161a382d50689144e28a849d0a25339e162830f068933962dc82f10991) (q (ReplayFast.packedGroup 6 0xd5463c802d069232e46f88cc70ac2065c0f28c2700fe00746ab8c7101be3aea1a4c3af187218d46288e9b075a0d5463c802d0ada33540258ba317421bbc670853d1be2365c663828d0ac2065c0cc81d904de0bdc1a482d086ab15b402580230a82352c6c58d65197207241aa87990eb2067c0fb835304850d562cc861f06aa092a6a5c56d1a950ee665c835586aa338a1d6ce9b0c6a314403d83b9075a0f0c6638ccf19ba009429f8ea69e2707240f28d6518f118d631a807a9e230a3c6cb46358c6a0efc66a4635805618d46ab8c709e1f1c8c0c44635805618d4667805b1c1f0ea403a463580563a6464383af187201242bc8f0f06a601ec1c58d3d0eda1ccc70783af1872068c0fb82030492337c31a8ce29e1f04c465c4ea78ebe0d8a1d7c3af07770efc03d43af80aa3c3c6288ea719ba357c64383bb198e00943d9802d18f2153403d838b075e0d8c3af8cce877700bc1dd80769d4f3a9c66a8f0f18a237c466380551c493c3e02a8e509d4f15942b68ea7190d3c361f4841e9e1701547264f0998f215042cd4f079c9a309a782c02706c53c0e0168072869b1b9c36e834d0d8d3c062bc80531dff07ec7384eeb842a161c0da443d842a36ca218c43d086139de1ac817e9a7b014473b45b38b1634f20f1c1e30b663baa77ec32306b512b628784ad0f013bee12882828f3f162c0d8477b8cf21dec3cf4ef984b236aa77bc1c30a6d3bd61e583d31c813bce3cd85949de314c42f54eef8a0a05ba776c5b51dd702140e34ee99a221652773c3571dcb14240c04ee3891a279a770c57b0a9e3b7e31585a29dbb0cbc17b4edb86b2092a76cc10703453b5e284817a9dab0d5412547538ea60d12769c5590bd539260278e489da309fc2254ecf9b26368a6ffc56b06f214fc6ff4ecd8a7e166a765c0f501d13b2629e859a9d8f1414196816e9d8b07e40cf4ec38aa60dca760c02509093a5e1478e969d7f094c0744ebd80b201da72cc57d1cb1382612b80e88b3f38241bd459d80b23712293c59f0a4e167275dce490dda1cba322c6450b513ae6283816e879f0f3c0454eb79d4614fc0128d389d6b012c0fc8eb38ada067a751c53f0b313a862c283889d2f368c703ce071c353a262a785a09cff01346e94e719c2e368a731c53d0b3d394e2ac83729ba7368c2bc81f91c2d37161068db38b0e06c26cdc58d071136662bf83888577052c15d4d7f8b1636ca6bac6951ae935060188ea09a0715b46cd44798a7611e2672c56d1b311f862b68e888faf15c473f47cf8612374a3e5c05d1a811efe34f8ce48f670154039479780c63a5a3cac3931ce11e4e3118e628f23014c729427181c609c23c4c0e31b891e1e34a8d7e816b1a6405a4151828205420aec14302b9058e0a181628d531a5435441538282054a0a6c1410299053e0a0814e82c3050c0b0415f8286057a35cc6970d711aee34b86ba8d6f1a5c35b477d8d2a340a352c6950d491a9e34a86a68d7b1a5c35e475b87323a8a38ac75b0e291c263ad87088e9b1e243c346f38e9a1bca378c77d0de11dae3be876a8ee71efc3b947058f7e1c12256c7d709590b863eb82e08ee31f5c3b847458fc21d123bdc7b30f95000e3e780028a531e5c294476f8f2a14a23a5c7930a511ba63c88528895b1dec25643c98ede0f22170c74b05c1000e37480028de31bc400146f38de6000a71bc04d1c6d3ac602b8e4c9c37014c70d4dab8d3a36aa6e0c5471b81368e0298da28d631a643584d738d3635ca6b1c0631ac51cae032872a9ad316046b4420f80be083a074c14901d1196e34e865a8d831a6c36046c38d361b0a362c69b0d8905660a281588b731a7c2dc46af8d321aba356c6990d5905be0a3816e8d671a643594cf9861633e269ac0631a691f4628187d08f8f16243e34e1980c638626afc05f1abd36161978d8481631a6c0584d1f80ce347a685c4e51a153abe1f483729d5b109423e4eab84be17d2754c0571cbd37c61cc8df09b2f15b46cb81a09d17015c7454ea780b2082c0d84ea58c421652223c399088d3a8e01284469d43055407f800f01553a7e2d785ea9d3b00ac6abc05700e51cb62b5872d1aae374271ec5591c793a6e1c5807a9a030cac6804e9980b201ca74bc0e11d2d389601780728ecf016471347338e9a1cca396c72d0ece0684712837a9d2f0ac40914e95853a0bda749c02101320d826cccd6703f63662748c35703013a3e02a80749cfb160c73e4d9b83f618946cd4e8d805e0ee46c74e8b824600240394df1804a37c46c44e898aee365e6cb859a9a6b0ac469a4e879bfa1662742c58b035d111e29f8362886b111c21a4e838406067a6f8c79b0a7e37c2740c53f1c4139262b68e489cff38dc1018e169cfb1afc34447e580c60ac43f24e7b8ad60de273cc0c3002139de22d837a9ceb0a8468c4e738a7e159c31285989ce314f46e84e6f8ad637f2713c58b1c4d39b62d884c89cd7078c17b4e69803634e26f1cd111ba11f4630d8d6a88f3189c2cc447388f211ca3e4c0651bc510c621884c8880f101c26447c780ca11ec1c4478f8bfe14a43d787d10f1d1ec62d685ff0f621f243e386789ccf137c2274d6f89da35ba732c33902f11e9e3e887a69cc7073c2a283d71c851ede2ff87330e9a1eda730c165023d397e01780748e931f843a482e09cbb0d4c1254e5b8a62168a72cc6510d11) (ReplayFast.packedGroup 6 0x3cac6384dd78c62375a706c0371e6138162a68f049aa70bdc66fc65304b932e615382f698e3034c65245b5806e157c1408198803f150400f41b5987206d47678ca488d7071c17b43af8b6a071a0dac1b5187109c61fd8cce836b037c106858700ee30145d18ba1019e309c7628c7100c6358c0da8cb9055a0a9c0998c5103b60bda0b6c5410ace189471d801e82cf01dc0678c04820b04cc65c40df81be31c403b8c0502ce309c06780d5187232940b2827081bf01dc6028167184e037c63c812d1e3a035465c8ca506a60b4a06fc0df19ba337c23585410ace01dc6028167184e0ebc66780910b32338c3128ca50c3e04bc0678cd5187214841ac8d530dca05ac0b686c68123010c00a879b0f321c8c6c98d6506f6041404886ec875f01dc6028167075e309a235c167184e037c66e8077180a0e5c7028cce88d311ac23484c89c0b01dc60283af819e3c8a0b3c0df19ba01dc6028167072e0e7c1ce8ccf19aa331c21c852b08821cac78c4167875e333c03b8c0502ce32940698f2282cf037c66e8e4118f2150470283af199e01dc6028ec518e2059c21c8cc71daa314409a8cd5074a11bc7068ce29dab00c40aa85f504be38641b14ec580ee3014093812f025a314466a8cb902aa0aee29083530305059e2958077180a2e8c032872b19aa04d409c8c51197200c40aa80e106a600440bc8167057539061d78ccf00ee30140198e4118a23b5461c8135024e33540698c71194a1cac0f28ec48b3f14f42cf4e419c8230e476ac3af07fa333a720cecf1c823292767c07701a63012720cba3174207940aa81db1a8209d478e82f718e20d3c0b381789c1f080c7594e05875e333c03b8c050032006c63c8cc70ac210e61d08eae875f01dc602804719be037c66e8567075e004c01a80330062331c63c8c510a7e3a1c66f80df19ba01dc60280470ace3c9406f8cdd19be338c3128ca50c3e14fc3948f151aca32e40e48ed4875f01dc6028cdf01be33742b383af187238dc3b587a101a632947848cdf01be33742b381e5032e14e42cd43af810601dc60283af0036005c6638c5107d239021d7c08300ee30145d18ba1075e331c1f484391c82335409a8c50887310e421683f707fe13221d7c077180a011c66f80df19ba159c702808301be337429f836107aa390462880df19ba14fc03b8c05008e337c2b3812718e237f40b285990c4a3294138cd5319c5037e03b8c0504e2329406a8c271e72331c00d8f3707fa333c70783af006631e42a68363006631e4707875d0eca3b3c37a80df190d0ebe03b8c0504e2329406a8c271e6e0ff46678e0f19be15c402383af1dfe321a1d7c077180a3ce466383fd199e383c0238ba31742017c1d78c7901be370e6e1872081bf153403b8c05003606240c3825f0392350462881271e2a037c6384f398aa60ecc757c0351d5d101e20184069bef15cc6fb4dcd82aa373279bc271194a3cd603b8c0501a630e2799c03101553cc62aa8f2f84f60662322c2650c893c862a885a09d2715341b046458a960622138c2710c8934fe1c8837884e30e2c7908c7900ee30141388c27002a34fc66f83b3074e331c667854d0ae2370c390875d1d26061a790c077180a09c461380151a7e15547908f2f198e3cc42b2857f199e3c7c1de8cd51b861d7409a8485027231446708cb9006e09fc0cc4f318aaa191c2d14f2f87663c7a796c3cd0b71382e12882b69a7f01dc60280450082321c6af8c3884e3191c03b8c0517462e847968cb91e4e335409a8c5106a600c40aa8d3f049605e413883311c153cb603b8c0517462e8409c813319aa3144290803102aa3bd40bd85050861383e03b8c051c1e0e4401a8cc68c8b19146714f199e3231c2795c077180a191c7938f29826a3352793c3bd0b513c963b583789e470ff461c43ab8afe0eac2d34f2187163c7e32385a89e3b01dc602812d024e32e413d8c509e3716340d841d983b20bda707c077180a0e2c1c88e0e9e33049c6284077877601da78bc5210935007e00f81cb030d3c56012826303113c3e1c780511bfd3c2e2af81989e0f3c3c3cd4ec58a56065a75dc555032d3a9e2a480251d4d38ee3918ef29c4b109471d4e198eca1bd40c4459f889233822cec02d1aad037e70c8cb880ef01dc65280df002600bc0168029198e31e461381cb00f60e2c31a40df9aae1674667805b01be3c1a2cec59d19aa167c03d4e0f998e154c757459f98e2116c61c804900ee32941c583c119ba15ac1bd876d0e66167c7628c868b3f0e2c638845b187201241e08cdd0ad60dec3b48d1b00b20ed4663875b1ca231422cec0df1e16309a06fcc7119aa167461c859f00aa037a689c02d03e918d62a681871a260d8a2cfccd518e2167461c805507160ea471283c1199e331c66e805108b600842b5859f088d167603b80d119490ebe2c08555036606c40cc8d01032d0d562b0819881bf01d4015812b18a101de74d80770776335203bc0df190e01647128cc70c6a314403b8c27003a0ebc61c859d19be0d546678e370ed2346c223836319ba14e42c083c10c8e169203bc3af1872037c643859d19be0d546678e370ed2346c02c863518a200a403b83c1077e0ed466e8cd50eb6331a6f8c561032d0eb60148e0e86ab0ea403d40df81be33741e0807a869307940cb40df8ada0eb466a8e9b075e30e4025863518a2))) (q (ReplayFast.packedGroup 6 0x11327acc63101aa297249bca5d005e035451347a5826a2dfa318cf7f1cca18c426184b5005e00ac22646319efe1e9449b863108023c8606889fa9ccb05140a387b58a4205ea318c01313ee00bc016802b149a3df45208e6514b21ed42bd83c10c623c82732c5450c4e3594391879b07f629441c7856b0b3138e61fd8a50926f03543d2840101a628ea483c40114f51ed625a84c308a51eae3d5876306c1193632686ea8f4b241c7bf80130f6a1e9473281cd0a8e061c39087ad126e28ac0178b5a926f07dc17882e70b5a188c2ff8571126e00bc6958b4a926f0bc41738d2b14351e9617881f103ee0b9c10e8f591ef216b4311893713ee1e4c3d28d2b0f5a38e450d4937896a131c1ae83f1028a051c0168f7d14820f5c49b841702f53de6515802d15d93d662a28013039a061c39087250e521eb43d487631eb23dec5304f598b5a188c2ff87930ae23de2732ce65007600bc5034e65942e00b456d47b5920e3dfc00987b51efa39942a381870e421eb417882e703ee03545308d2b0b5a188c2ff857114a11ed617882e7120e08740fb81490296354406a8a611eb234ac2d6862314a215c402385ff06f21dac3da4b3195762cc41508de09eb329341c88f789ccb03545204a4589de3d62483ca45120e052c0a380d11cca03344fd4e6581aa291617881f11efe29147c68f7d1cc93e2e0228df69ccb0bc40f8814b028e3e2c44a490785e207c47bf8a451f1a3df44838a410a8e188c0098145028e061c392873f1f0e28ec0fe8e650471241e25a84c71efe00bc1f882f103e229147c68f7d0296051c4838dc10e4a1ea43c980d1019a29da483c02f0296051c56d83d7120e07f40668a6c9f1b3df426384b514c23e34515802f07e23e4c5ad4f8d81aa29827bdc3d706c9291617881f1098e052425a814b1aa20fc45228b5b14c20f5c0e7889e948b12d4263814b029235441f88f7f005a0bc40f885ad0c463e444fb8f8d148a06c42b285811ef629627c8c1cf1f223e4e1eb889e9f23035450b4f8f88da0ada7c6c1fb0ae601143dbc7b7033d3e2e0fe80cd14753df67c58f7d14b93e2e0e581cf15d13e260fd8d469f0f052c0a380cc9f0b03345394f8386260d0271dce3b1ac93e06029838f1a053dfe0a4814b00213df60e68a409ef7052c0a48d51149a00b401b89f7147a0e7475b4f7987fa29427bbc10902bd02d627080b49eeb026c0a94f738ab2155c2254f7189a231c27b7c111022e00427b6c425092a11327b5c1c104393da6332866b0a6d272627584ed13913d9e2688f509ecb13447a88d170a1d3d8e2688f511ec3345c2884f5f8e2e144a7aec51301ae1c26384878a9eb702940ac44b9897e12e42404f5982c63d5e38b850e9eab33b467883211e7e058c2fb8f53816e102a6edc42509fa0dfc24a8dd908fe19cc0808dda9ea30c1c04a81529e9f0c9c19a86e49c5318bc7144f4d991232341cd8bd48d53134c3ec86a89e9713a468e421f8c36086e10f82e504351e1e26686f70f0d1b3e3678f498c160ccc3624f3589b63cd27a3c1b9044e1f3a7a2c42b01d13d0e02f81ac9e831f1c6cd82b49e7f0c8427a86bc9e7b13fc6b94f3b87a6022a79bc55b032d33760758cdc9e6b1b6468e4e038a66380a798c4d30d4d038e32b80e29a7702dc69d4f2b8a0635ca39ec55b03291c7e38f873c9e53157c2ad86b29e4b0dd42054f23837208a40eb46a98b96134c3544f1d89a61e1a78cc5571c5137260d28dc8990f1bc43b745d18bb6174429b47bb862a1aea3bcc77908c91ee63dc8629094a321c3dd4f1389b613ec365832f1a3a1b0c36285d51dd53c362fc86bc9e1309441434eff99f61a9a36ac4db0da906be2c381ae9dd7160c6b84ecf99da1af2762c2571c3310a407446d58daa331a6a5c1ed19c7156c0cc4ce1884a11fa66ec65d050d335602f8010999f17e43dc4cc78bbe3472652c0651a611ee63dc86bc990f1dc41ee4c7986421aec677816298e303bc0a84c5585d607ba628c4a507b930e62e5883a984f0c9410e4c05885e13225e8c6770d751de63bc87e69793157c0ca47d98fb21dcc1ee4bc583da06fc2f54ba38072394a5d0c5570ce214d42f54193806e064a3c4c1010ce60ada2cfc16301ae10f6382871c8087010c21e805300a22f1221ec04317a2013c5e44043808601140238c54877300b40cb42718af2067a071c0e304b906d602f8eea82cf18c42d240df8af618c42d1401781be100400b41058ac20ec4757407780be10f200bc0170a4a338a00bc10519aa01dc6028c3901a632940678c27002e055403b8c0502720ee40c14105987201dc60280cf184e005c0698ca503b605540188167020a331c00d8ba3174214840bd8183064e0bdc071878901fe338412f82750a920d8c70c8c7882cf041466380df00ee30141c88270820b005c082844119a904160828c2702ce3ce466e4167820a309c00b81b5190e01dc6028c39073e059c0698ca502aa0fa400381c903ca31e400c8d4b1ac9059e2cf8016820b059c61c401780ee3014628801702091d7e0198196802f314403b8c051e5231c466e8f35194a01dc6028017036a321c61c804101be033c61383530a4218dc7628cc7073a14fc3af83a5199e368c3b4876d0e461ccc7898eb303ee091a3afc0df083e0fec1ea8ccf0ebe0d82762c3b11e1939061a98521030131c603b8c051872) (q (ReplayFast.packedGroup 6 0x27dc51d805d147e05140a3812f0f6a29521bec1030126007c01f8145028e03544fd806100be017450d8a0b140605ec2908a1f08b60df43b68733076d0df6505857906f90ede6fb84011455040e049801f00ae016c02a83b71cca040c52880d114f50ede51f80d114d5040e049801f00aa21940a2814702f605e4173845b076e024c00f805510ca016400287ef020604ac54b4103803e00140a2814702f212f43f7809300aa219402b84c300b611fc17382f100b2085c081812b14d121965198a548fdf3b44376c3b500f5040e0a48145028e03440fc88650256041c51e8951059203fa049c01f007e0bc40a284bd05ce130c0a38a4914b229cc0678a0f00ae016402d8e65156a2bcc10b8b15163211fc2bc845b02f6024c3f78097081e220a049c07f017a0df440d87690206024c3764a5980aa01745078ab51cca04bc58c401f803e023c52c83c38ab200bc1da83c294b3007c25a84c31cca39442264a13882601ea204c2f105ce052c0a380cd081208620dac4f518f104761fe8a82803f007c0da811c902339941e241b5902206d426384bd142615fc2054a13902206d4047863b0a9e29641d3c3a70b4920460a582f1142607b4047863b036a05141738147019a08644088d689427284c0a28147081e05ea52cc4c7097a102a509c08f0c76153c72d85ee8de300dc22941b5811e18bc0da8a130a9e38a42bd86f09427007c08ec11d14b2035451141b5803e04740da8a1301aa2962526c2f105ce18742008216942715ec047862f05e207b42ad85a2836b007c04782f103da288c2bd855b1dbd007e04782f10292052c00f81b5148235440f68a1294830fec520839d072e2a2a520ca1b071e285a0dac01f0716047404781b5073e0e741cb80d514aa293452883e717462ca2519c0d114fd28be391879b0b2d06d617881b503da007c08e808f05da27dc5158a070c4a072c06889fb07fa286c1c9838f143e285c318803913fe10fc517828904d228dc31e8916836b007c08e8149029635440da89f7142e0e3c50d83fd1e4106d60a581491aa204741ce8b34803f047400f8a4101aa04740da814b02923544526811d0ace39cc519879914a2364c7184a41823a007c5208625168206d60da8a609427156450941b5880206d25a0c11d01aa007a520c11d003e03545208541146629442b580471d0d2aee54f8b2d024e2aea594ca3d024e2cb451f4a3387fa04740dac0d301aa28ea00fc01f1cca287a0b6c0531a05007e08e8149029606d451989f7142e3544503801f02da1c8c515879b029605246a88a070a8237445944a33823a28cc59ac0d514992a2e1fd8b4a946704740a481450296354406a8a410a820064519879b0e46062412f812f026a28fc51e80390be928ce0a581491aa229042a08d671ba238e45304a1387ce38a20dac1b502390dee023837a836b284c6eb853f1d02346c3cd8e731b123d646e8856d14662a2c5288b6f16ea2bec06782a3036a29ea545c3fb07fa29840678a8a94672d041fd8b349427375c4fb8a131a7215a42b68a331c4e282a69cc0210a7e34e42cd4dd78a7e375c2cd879b1a3604e44fb802106c5375e2b3856b1bae04e45944dd7827228aa594c3fb14352c362d78d9c823b04740a282e7028e05e4326c17b076f14941ad411d8c9a0edc58e8149028e38ac08e828d05420a945798b291efe3df45868d971eb201143cd8a0f1a36375a768c149028a12d42618ed101fd38ae7bf8e2b0c993df61cf8399141e00bc5884e2b956a38ac015812b153538ae7158ab49eb315a42cd4e2b825e283a6ebc02f00562c443ad8a9a965b05240a3846f023d2c3629f8541162200ec56a464d9cca2c62318c55907620f0e1f38372876f3dfc047854f14920bc41db8a0f07862c6431d864d161a14c42f781ed006e18c2586c63b1c552046209817a8c9b18ec2a7864d0de310342d2464d85e20b9c2bd8581043219322a3c54f0a8e168a1e1c08f0c763c9a1dbc3b7011e1bc458c83c30c7616a2378c02b096a130c244844c8c6304d454d45a78a9e18ec1de85a0876f023c2a7802f00722c341db85a71536283c0a385650b0215fc5798b15008a049c55a863108ae37841468e1b0e621dac1be464d8296051c0678f848c730a4446046318292051c08f45a78b4a151e31c8b2c832b0edc2d3408f85e207c47bf8631164229240ca8b11161a00ec01c8a9b005e004c3268b1d15aa370439481d1141e05141d885471bae2c540238397102203b404786f09baf1cac7ac4547963a2b546e087230f36151c50785651bae0e5c58a83fb164a3dee31085969baf2b540e8889c8c9b00ec56a8b2114923704390875900722a6c0178a0f028e3dec3268b150b022bcc70d8127051a378455a464d8aa62b545908dc10e42151c54d8f7b162a375c59084c7097a12d426187bf164a14dc2d685710c993dee3e48f59824e2ad2586c039153600bc5868a0e832b18c45248b211efe0bc40f884c7096a0d741eb83f11eb2074456a802d006e283c54d8195161b04d458c4195806e0d7425a84c3161a06542af8452961b00b45078191161a0e741c88b1d07562c52586c8df006e2a6c0168a0f029205140a3812702662ad45868de1023e0b2424b817c9eb312d4263835d07e218c45248b2105e207c47c949379cca2dfa318c6311efe3d6451389371ef300ac25a84c31cca) (ReplayFast.packedGroup 6 0x159c2cc879b0e46362c0938b308083024c43d80b30082004c4084041802a024400a804107da22b2020c033000a072402087231aca034c2008a6c808301043b480d31cf6241a020c14b028e011c022804115f629ec10a80cc915b051400340b3962a011c00a8145029602cc00a88ad012121ee049801510f62c540238091002622b62b58015028a00cc56a83ed000e072449b487b802a051443d80470ad622b41f68091000e004c01981c915da24de6e18d64915b15ac00a81450c4a22b41f68dad000e004c01a803303922b6c2a08e3a915b15ac0238dfd1ce521ee00a814516de0fb40488a61000e004c0198b4b03922b7c7398d451ac902ce009801b00322c4456a83ef03d602ca408c09100291db6408876d1ae1204625e82e705da130c32d86ab0d851ed61ea87a58a7e0d823b6c5af0d7e18b430e45a5840629ca1bcc3a106f1111e69186a686f30f9c6a140ff806603fa105c29508ba26b20bfc06508f9023e01d808e81ff156c0f5819681230fb46d6408f83ce3cda00ac17f011e289c1d48b6b07822e2c00a8b5701fe2ba42a6838b1bc605fc00a8b5701fe2ba42a6802707160d8a047c145028e1ed4223817f00d6023c00a8489078a0244543805d06f2082a048c0cf14ba00545ab80ff15d21534013817f07163b540484379811e2dac023817f0716357c581857906f1082e07f817f05e205140f7801f081a001a047c01516ae03fc574854d004e05fc1c58145028e0e945bf820b155204bc09c8ac7167a05e40328ed506a6023a105c17f074a1e9207fc17f0b4a2dfc1de8b8b01fe00b451380050066023c52e801516ae033c1058a868b4b03fc0168a27006e024207fc17f01fe2e2c1e083bd144e2dfc2d28e0d115916960bf80ff17160ef45bf83c10122289a1bec0ad012503fe00a817f096a130c1be8a27077e112c0bf837d144e0efc5bf86ef167a03fc09b8aa881ff05240a2828101fd0df60bf814902960df45b583a500222dfc0328447825e2b1a1bec17f00d6164400a83751021005643d817f076a289c1d88b7f002a024609a8aa8802b0054574803b02fe0ed451383b116fe05240a2813901fe09ec59e401586fa2aa401c817f076a289c00a837d15520ecc5c5854107422dac2b583b116fe0e2c0a28447173a1e543cd80910e462b1c7558188888f28ec1bec17f076a289c1d887a482ff05fc1be8b57088e1db4543806100aa01742d2476d8eda29aa43dca6114b916965b58a27158e0e545248b7e888f111c513817f10f62a1c02e8ac7025e24dc2d28b7e90f7111c513876d86fa2d5c53080cf14b9111e0a3817f007e12f4261876c86fb05fc2238059144e0df4590805f10f5111e1be817f088e24de5908a27126e04bc563805d10f7034c543444796060df4590844702fe0bc425e82e70986015402d80571cca2a1c10b8b6b158e2dfc23f81f908b6259a1bec147088e05fc01f84bd09860df4513876d80aa016402d80571cca2a1c5818b6b158e2dfc23f857908b634f443d876d017a1ccc76c437d8b4a2dfc1be88ad82722cf22d2c147028a28fa223c447144e0e741c8839b17162dac5bf8a5902fe018454380d31641111e0bf805b16d60e3449b417f82fe29742d28b8b011e111c5ab820b150e22b40678a26915b22b42238f788417052c0a3820a915b111c5ab817f011e16945c5814b028e22b4105c3fd019a2dac105856b071e2c0c0298378915b2a1c0bf8a5d019e01d4513444782960524223801086f3052c0a38378888f052c2d28b8b005e289c0bf808f14ba051c2238b6b0ad60e5c02380cf150e0de606681f704160de470b8b02888f00bc513817f14ba0ff40678a8682ff16945c58145028e29845ab853f115a2dac1fd8b991efe004c0148033144e2ba41ce8a3d06c2111c1ea8b7f000e2a2c290841f048205fa51eca6116ae1d9468d86f50f362a5c7398b3d16420df61a9837d174922b62d28b8b14c22d5c29f8145029622b455a8a3d07aa2b3405581c903ca2ba40138e930eca1bd40c34acd828a051c0148031144e2aa409a87b58f6a2dfa51ec56b14c22d5c29f8145029602b40038013005200cc0e48a2715d2011c0c38a3d0e41298601a8a60956b0e5c1c78a2716ae00a4530c3e91b5922b62d28b8b15160fa45ab838f15160fa45ab83d50b4a2e2c456853f0ad6006c530836095170bc40a2814b015a001c01981ee94c3011c3ae8a3d9b2634fa2d2ca8b0b4a22b67258a268b4b2a2c79c8b57028e16945818045115a2dac1c885791b46212c3b68733033e07dc05e8dbb150d22b658182f102920b9c176814b07fa0fec2bf8a87173208841018011006600c46f38ae915522e741448269115916965458f3905e20b9c25a84c30b0206c45308d2b14a2191c0188a3d0b4929865458f3916ae2dac530839116420bc40a481450296004401981ef113a001c11a841111c92a5e2a681450296061c78a81c91e662aa2545cf1f011d29ae03d8a2694c3131c25e8d5f1c26102a51fc521147d29663238f2694a305240a58067002129262208127155128fe73b8ba4947b15442294a3b88922aa2519c4f502c5280e29d859893ef135c18586a692a3043433b8acc910733cc1a04865873a0e7c5a747ef80ce3c6a1dbc7370ea90df60a281470a4a05fa081c145028e05ea049c09302060df406880d313ed0df6081801f06fa)))) (q (q (ReplayFast.packedGroup 6 0xbac1788b5a973b0bac1424b99817e00425c7c797050d196e12a865a97170a141438037032d2dfe1d883f096f70ccc59081bb0196292469a822096eb03ec271815903d60a2a2dcc3d10b712dbe12980108e2b0c2426b871515b52dae273815896cf03fc1444b038d062c0a451c23111451bee37d875696a708645a9821c96b73bdc17b424d849a0bac14c819d04412d5e0198eba96a7017c0d947cf84621f3a5a7c25505ed2d2e05e8162968314bc295868e967b0bdc0df85369107220c6c141d984de076259ac00f024522e611588b89663015443d4b2d8376010468381ec965307bc592c26f05ed2c8628383350d8d2c7607d81589633139c054815904f607d258ac6170a6d2c461158d58960719f429b4afb94160602579c1bf1e592bb627981628fbb02a40f847cf85fe3c743e787dd05ba1bf41a14ae9865a0bda1a4c03306912b9607d80a902b12b7e2e18f3095b7135c7a8477d8efa135c3898f50849307d40f981bb04912b560aa8282959b08f40c781bb03dd2b1e1bf84828c07180c303853695871a5c6b74a6189c62982408c39f1021280e2b68a0295770e3c6ff4ab5863e3c323b6c5670ed92aa629e8f5885cf152c1734aa5808e34fa54fc4f31eed06562a9819495370c0c6384a9780623bd2543c05d1cc12a0e0228e0e94ab0c1c5354a5189ea29524ffc31b14a11a8e18589fe875b016c1d6427180a609c2028c0511bd50cfe19f86a2949314145244a7f807637c253dc4e90d5d29de0338d9a94e700ec6e74a6f864233c467684f514aa05843398101090129b6266851094d713547ba4a698a4a107a530c0ff0ab6066452ec0f902b1295619086ba82a30c2c26b870719ea054466e8cf894a313c45e84a4d89f60cbc36148ad89aa22b2524c331019605ba520c253010528fe2598158947b13ac268850e9477295c52a84c894570464763443d82c610f406c4a2789e604240b04a23891a144a50fc4ef0d2e14446b7877f0bee33c41ef80b702c5286e2878a179ada1aea507c507066a1b0a505c6090161020e10c821d01063352503cc55050927fe26b815293f7041c0ae47158e2a1f74353496789aa025c06b87010e0633c43b88c5102c524de2f486b0920f1bfc0b148ad812e054a43dc3351d7121960228eb2902314fc7748e1c8faf346c702476d8a763a9231ac4df07963892315c0571aa91696084810b10e515c645d822b11b9151e0a4814b016512d6236868c87571aac1bec51f0db90b9e1348188823b080c45740cd8cea388a048c3e70bd501063158041019a024c00a82f1028a0b9c1f6811d042e08741d58a230122286c528887b002600cc50b8a41140e001c0e486348123010406683ab144600547328a1f01260e4c048803506f90eae00a862b05e20b9c08e821d0082033404983ed1cca287c07f8f3907f639545038a17143607240138546823b18ac7328093002a04742d28581075615c404843ab8126131c25e840b1e7212d426183ab14a1169608e8041019a18ac7328a1f141e024c00a8a230b4a28ac31285670eda286c528887b0062285c4ff83991d6d1db626384bd1e49169608e85a51b65047602080cd0c5627ec7328a1f141e0054505804b023a286c3b68a230726374a3b6c041019a00547328a1f0c5627ec505804b023a286c50780931e72285c1c68dd2823b282c0498a0f10f60fec50b8a2b0eda0474511476d8a7e0e6468145a58b4a024a315ce650082033450f8093002a05141f6809107fa298400380130066286c50b81c9140e151e1c68634819b03340028029003d0fbe029876c874f014c3eb437d942e00541f681450122001c0098033039218d45034215804e15340c34041802a01041f68092808301040a2814b06f901060208015000a007c01a821516220fbc1c8839b162a0e9c58c43ef842a0fbc58a8041023a00521f7c005003e085400a8041008e0fbc57985470af615c40fb876c8a8f2bcc592862b0fae29ca1f7c5810a8d085600a8041042a16040a281470c7605ec2098e88842b085400a80411022001431580d314dd08560028041002a06741f788110c56001400f803101a6085409a8a7e902318ec002801f0b5e15ec526861b0ae11db62bc8e7087df00541f78041033a001426384bd0b4e15ec205862b85e20b9c10c8f868ae3153c25a85af0c5614dc30e876d081317ac05385ec87df005402083a7098612d4002801f006a0eae018844c874f153c1d5411d8afe153c31d83a6808300540498041071638f408e8397073a21945a58811000a00c455d411d8082024c00a838b1c7a2d4c048839b16f60e445b3800500622a940938b2d158503364088092816700cc00840418082024c58e80b301a60472059c01516ce02cc5728033012102ce02380b316a6006c00a81450a9a034c54183ed0802001c5c781c90ae2370c0c340b3802a00d41f78dac808301041fd8093008203342048a51006a00c40198b1116b6189405944098126010406685a5002a21ec2048b1101a629da43dc559087116962d28014819b024c00a80cd0b4b001404840cd80820fec43d853f0082024c17882e7043203345798b25102200c454d813516320e941fe85a51165033620480d314de03340228d0290f701041fd82f105ce0ff410e87ee842b2a6c0698a68819b131c25e84b509860ff46a340b3828e2b6c54f854116b6) (q (ReplayFast.packedGroup 6 0x9b2170c4fd1fc10986051815883ab1cd4170826103a940762ad85eaa03717542f28b0285370b0c14d5019828e18d280bc5030a6e2c0c30a86c68e270c2c38946598cb210ac12e5015893611423f1c23b064a1f8a12dc69d04b60bda809c00f001202b269dccf119da34ea808c5df0dae403e2708d1c8fcb0bf43f24adf860a2b7a806c2c70e1e2a6a790cf210b99402e2008eeea0130c9c167835aa00f14ac30e47cd82161f32802ccf119da28cc79f80b70bee0882801c357181d1946328868a9b5b0cbc6d64f238afe14da535c6c914151cde791873714d508461758210842710a4213825c810f084c04347cd863619dc3e689fea003069410b4fff854e085a7feccf119da1e241758d3a8fc706ec3ef87e30e3234ea7fdc5a30aa211427fcc55503e93fde5248ff59a6a3f1a7f9c30f06811f7e18584d70e0e33d43ef4ff1864a3fc269dc3211a753fc60dd8ff08e273b543898ade9fe33aec30d85aa8fbf1a8c3ef86a69fdf06ec7dbc3311f6d3fb6072825c86ab00ec1aa4feb847e0c941ad4fe98aa219c27f3c32504760d6a7f2c1f103de3f8e0198f0a9a5f00cc0188282962b0cc469746118c222c5271ccfdd1c7202ba7f0c40b06fe107a7efc5b108153e4e3368f931fad3f760058005015d3f6e3668d209fb313d419081609faf19b427086b29fab00a475e4a33864228ca7e9c4df07e212fc2294fd18a0e032c524861b0fa23f3e749840d0f8d3f360e0809f079d3f2e2ab85f29f8f032c7e34fc98bee02dc10d4fc78c1a086a29ac5350a621a3a692c495084a0d9c69247158b961c527e2c6e1165d372608a8dc8832306441454fc38b161a3a108c6bf04213f061288fa49f7f0f447124fbd89fe1b1a7d3cfa705053eee2ad85ec9c3f1a7c70f421184220ad2309c6130c3214da7dcc425092a137c1b3844a821f045408780109f6f032c5248fb300c6085a5a7c69d169d3ed6018803305153ece10e82170faf161c0d943af8fae1e6a043c087075d39ae2748e6b1e952cc659880749a7f139c69f4fb19ca239340ac4faf8e0e3d427d6c42508a6113c24a8e3c9f5710ac2644fa985f60d0a7d3cf9f032d3e967d18b1c8f1313d419087889f4705547d0cf9f0ebe0a0a3c4ccf119da1e22735c0b10b5e39aa7cfc2830abe0a1a7cec673090d3e6e1e9840a9f330bbc21a4f9780ca048a70cc29904a63862574c25115d13e566788a9e848b09141ad4f93850a156c5c54f9186b60c9c0bd45dd89ca177435947b989aa025c3dc4f8d86b230627c3c6d701693e1618a834284030c5c676874504021d227bfc3170e913df667d83429ef316243454f7786520b7a69ec58b0d152b6e69e8ada9eeb0ca4368835a9e670ca47994089898a02241e8846a9ea71304259844c9e671b4416f4f318e1a0c7c6788b4a9b7715ec6dd4f278ee21c141ee80d7078e3d4a387c70f06811ee6117831f0bf21ee276fc60f1dbd145628a80da9c5339340148e289e4b04540878da69e431ea43ce4f1b9e76186400881a904413bae02a8059042d09de175827703dd39ae5078eeb016122e645c88d89baf07ac0ac427f8d3213a453d8f4b04fe09cc735815884df355c6eb807283c309bc0f04df1831a37c278ac6cd01693c362c3861c9deb140c36286c30c1e2c0a76fc6151ed11ab633585e50d5914be2be852f0d15053e04b814e9db302740454ed5861622b267ec30b19f916e62e885b90a6d357e19084f51abe3cfa768c69d0d3e14da75dc61b0fa2162c5a94cef864233ba62ec25105652cc602b8b3097bf2f7c623812718b93ae60958bc283c3078417b43b7876e2f7a759c2991ddd3aae07a82989d4b190c2d14e938796102a744c2f71d0f13142054dbb8afa1b1a6c3cd871b7607c20ecc1d903ca09ec51f4e818b16017c0d84e798afa1a2a73bc3c10b510436279832113fe04346af4e17863a385a297c52f0b4539c613a82f69ccb0f1c1ee4e61837e16e272dc18d01ee0a0a72accb718da04b45ff4e2b814638aa71dc5831c061a2a677c1bb042e16ac05b85f719de28ca71cc009024538c60d382189c57055404e8b6f050530be60a8bd9019e30ba714c00b015938760138ed49c2f17e45a58cef99de3cfa709c135196d2b962738ae49c1f08f40dd86b8959b176c5664dff8376060435cc3310d7137c605181ec9bd7041c14d4b1d89c62c726ebc0551ddd374e18782c506811c9e39386609b9f094c07082829b870bac1444db385fe1a926d6c6850d8d366e25486ba9a5b1d3c1a24cdd95aa0bda35cc60d1a590ede60d80cf1865080610086b883a70edc0e947e599ba22b230bc3330c2e08642c58b20835f0cd428381af0fca2c826b8c6ab05150b7e30482de8d6317743584d6f85fa22b26b2c0350899290617182eb1481357e67781608f1329443c481609ab312bc25f83f09a773cfc69d8a3296f7186c5bd4ba38d3e06fc17b4b4b89ea2d2a37dc6fb01b12dae0548b6a85bf140c3624299818e2e8a100c2df04020a620b1c31d02c535460648e789a8f05241298cfe973303145cc4d3f81ee3d6a576c0bd063a2bb269ec71319f11cde39b87109a7336ec0028db895ab077c56a4d3780c606c2691c0f101ee0042683ccf302b93376387834299ab33cc1a14c798cba36f2638c2eb04ea07b25e8c66f0a6d2e9607d81829747030400847e58fca34dc02f887a96b7) (ReplayFast.packedGroup 6 0xf441e981c719f5291668f8a2b14ed281e2828a2b1a322006723840a8d533d44400880901321aa2477c007185d22f6276831505f635ea44ac4ed062a35ea431c513015f35dc1a2400f801e0024057471784aa36aa2c7c4e90d6500f6319803c87ff0c54561403d816e316401e87170822105432483ff0c7a0ff42c780c9159a343460f8eaf151603ec0dd8c7d0112142437083250b562d3c4318f53093622545a9858b1c22040444f903910a122562d581a71ef9218e0518e188b1f1c5c3248c590c860ff431e83ff082a104463e803d0112227c28486e11b0e02dc28483510b1e1224289877f19e2218c5198850836b06d4431458f9e9a017c02e8ce10d1a163c081817b01f6214c337866704ee2e8c29b4853940e350c2284717807a31640448411082a19241ff863d07fa0fdc7eb85090dc222540bd8fd70e2e0c9406480b7028a138c58e8db91a5e0bac1778219087638944ea8853113f133c26688ee8e2f2ff438b48959a721c5e58e8ed684a70bac1288b5282d7002412980f51f4d00f6284816b011218f47eb86e1082205c4244863f0182032c62c80b70cfa291444a80fd031a00f421f828a8cfb144c3c08cf50e0e227c816403d81fa063401e416b8a12022431f864302ca05ac06380c10196141462c8411082a18f41fe8fd719c21b840b889d50a261e043838cf5117a010c33e889f148a07d46a187168c7f18fc1ac8c20948b02b40c68c551a5d22567558894916b0c8445f48a988523b2a09ec0710279227e45a889f11521fe676a87f8916b22d45224ae9828e2ba262cc0890a12316264dc6e118fb177c7eb4c5986ae308e31e8c219fae1b8260fc0c3037634340f780330159307660e8cc10722332a5f9c38f17e530761cb839d1975303617f8f848be7156c2f94bfd9f6a36e2522c8331e3a20fa45ecf430f3e382a45ac227117a1c5445a49af8642291238bc71701aa308c60f8c21183a303429d839d1a05214e289878119ea214c1288d3316a6162c241884490a73e8c17b8b1b14ae03545104845935e21144298f1d109919f66468c5918fa19f474b8c9a97a715442aa82848e2f2f4c5fe8bf317d61c5c5fc4a1b862a2d02455cd150d4922862768a1b0a1e0c7c18d878112ae054440c4863917e03dc42a41b589da286c0da831f0636218a44ccf690d65211644c88ab114204344224adb95b613b4287878119ea201c7b28cf911512b6e405890315b622aa81fc4ed14353e5614888d49a472dbc6918286935f13bc522850f06420c643bf8f95135d40f60a286e10d2213a4264503b9a860a2a81cc4ef0dfe057a81bc4b105013b2e1298eca8773156c1dc4f5789de3d5c0af503586260d0a819cd35043540c60fa81ef1b6a0bac69742819a860a02817c66f050920d626784d1099a20d24eac48d09222752602ca7f05031134140844a887710ec602502d868e3d72815c70702a520b64de892f14aa20b27c0c70714a911a61f98469070a2a2c00f47178a7e3e020b0c71702c1409e2778f5702c1405658186c69fef00b47474edd8d36094476e4f9b8922239a696ccf11a59370e2aa85511b6a07d40f780311b853df60dd8acd0b713d3602e805f18b9022604486d11c5714240c14db3899e36ca70cc09d1a12077c7154de9884a38941f9847e83ff11ec0ff49bf899e13344df4d6599e2360a684c14519f72dbc17b4c9f8e9a1442641ccfb068907fe0ff88b0988307f40fc8c8296830bfc7be8db2966b2d3c2dc467d993e2f641cb8c9a81ef0c74522408981121b4477240898c12140c2848b21011203dc33e80fb09c62dac44a887b166a2d04620841506e61f1c2268c43897e102a620c41509352f466208bd90266310a44ac1651c3119f6044869b028a0cd43048b2104a219f434182f7174603ec58e81df17a20a2239bc74d0a2503de5e480899fee1cdc04482510c122c847d282bf054a21ec05b8b1d011a03dc23dc2310456225207bc3451a121d52044c4110e6e1b2404482c5124a26d44aa8f471351022628186091642022443d8f9b0a0621ec3048b210012001407b812308f611dc238840b096235940ac4c41991a2f5409a8c40811302246dc8b1c81131824590869b0da202246f486810cf6409a6f4cde90486105458e80350a12126c2b88f4d11cd022619a869b01120cd407b86091642051434d85351c660bdc139901516391bee37d8344a02b142401a8415202940a624689c49fef182459086491fed409e0a28b1d09c63ed4712866f07a214da044c0f7028a2c742718425006a38942298273011137a66f48b1c9f372cd444d80af16392cd623d8f9b1edd226e0058b348e6f1b4446e46a98b960c2435441ff844e226a0a1c31d028607fa04dc09b0b8e1cda811c147204605ba3a4c4e11b021aba0ffccf10e8a1d240ae81ff052d3f8632e8fe08e370c6438d50258abe19c2107c20f055d408e17b8ffd85563ff24b3c31d017a259a7fec0e518eb195c12e4bc989c629760518a5c8a2b025c28a88ac9697018c6994a6194c207b221ec0bd087929ce18f8b4a8e7b0cac7fe419398ea2f2439e8dd514e6064c7e9502184063202136c2f904d9407e1e5843507e129be27e8a6e9b370ce40c0469782322922100cced0d2e366c1004deb85fe1a9a3a3c4e31c4919562c486548e371c6c3a38dea8fbb17843ee4deb849e0b0c6f54fe181d6))) (q (q (ReplayFast.packedGroup 6 0x2ab6731835d0c3e079c5568afd16da011429d862116e2160c5bb87e1073e3b9c220813315412ab673185610d3e131417a84bb096619542c28aad1756188400b4aad9cc616141ae8f5517362c1c29d80450fc20e7c773844102662ab27aac62102722e04220813315553d0e1cb80451cdd1e562b6853d0f2a166459c86210c622cfa7a0c3d706c12a261fe8a889e5b2be457e837916093c4602287e083cf1a7c34c81e69dcf2d945a88b830b0a398a766c69f0d32187c3108a2903cf079c7dd4acf87f628b2349c0450d3e1a7434d8e630a6e14e47668ecf159e1a4c2368ee6959f3c445674ee78d3a12ec34d84c10d161202767c12d15893b3634e869b1d9a2e545aa8693073611b45be4ecd8d3a1a6c1cf839d16c22d4423686929d970e5c1ce8b4c9d8f14ec7bd4eab96fa0e5c5104e9796c60e4451c437d8d321a6c1be4e919d2228845b2839116a13a467488a19072a2d32748c38d0736287273cc69d0d3639e2744cb3907262cda742ce85071e0e4c5a84e8596ca0e645a64e6d87862e7a731c69f0d3a158429b4e198d3e1a7470c85370aca16147668d6716b9391e5cd8e7316b138662ad855f1c3215b45828b090c4e398a70cc4791d922e7a6fdc5250db9375e2b5856d15f9373e1e18b6c9b730f0c5c0416d9b7229f4538816d151936e66c987591d6a2c1c71b8afc9b572da45aa83911449368629f853d16bd361e2e184469adb09ec6ea4d4d94ee0fcc712414386260be4127833d02861d3a69cc2eb1ffd340e2fc8ac299bb02f466e4cfb861217142234cdd89de133c4834ccb89de111a660c32b202932ee1e58d4c993f006c2a2836299370efc7254c7d84fa3f8a62ec02b1b1d315662a8bff026e2f0a62ac13902663132621c131179931060f28a7e96af04d462547ab83ca2d5a2bcc5791b411e4e1eb80210f561e4a3ddc4ed18aa1eea617c4ef0a2235b45284a1789da285a19fc2f90466171419f4c23820e0c648134c218db21aba60fc4dd02b130267b985eb0d3e39b23e6c24f0f992ff61198fa8948309543098a4097e70bfc11985c51dfe3ea25f5c6290df21e125e8c509020618d2358c6d70d612ede6b685128ba7174c79645e38bc619a43594bb39d02307a5c5c31f207d28fe0a2827b147e2c92354c15508a507860a281e109661aa20a7c4d5029d0eae31e83aa85cf008c1734ad586063dc2178c2f1008216ec0f8472d80a61cb250fc321143d256627a8f54888f133c22348ef80ca3d0245bc31b129d054e17e815284b7052412d485389da3084287470f88de21122dcc31506220c3c4ac4469891a24f20e2c3090d49054e3878152801f14240e2818106b218cc0074281832e0a2a13bc43f050d03de05e80f6836b0c4c5134163817a058a01ec9491daa205a007c1c50a1206041a886d702f6040c0078e91007a022420884150c7a126c58e84e3084a03ec27e82810cde199c0da85b904ee0e0c56a8e88836b1224289877f19da142424d84fd1f423f7417582ef04a234cc10e84691c2219cc44f81b510a202f452888be801f0714284817b007a003c4778351116e18f43248415082205147cd8a4502ae05544298b3504ee130466e4b5b89fa11fa4eac4b718852116032838882c3058428846b98b1a14da31fc7810a21003e31988b7038a00f404485090c7e05ec0c0835109c603ec58e86d7082a10440078fdd166a12dc25f8425081629dc08f821b18ba2754289878119ea2f4444f86b910892cd6227844d0cde00d41b94adb89222772522cc2f15b62edc06a8c08940f34d423e48ef838a3b9245bcee7038b18cc0e248a19bf62a9235ccc4101a61ae45e545b98a6e06fc2dc46b9916e042c45746a984f6375a0e2c03d038a022428484150d521ae41208c9a8d73141435c84111142102c1e9863d18fa1b841938eef02e240c424d818d1edd228664d83271dde11bc24d46b986ae326a354c415007a141420881c50112142463e86e104820d5c0b8863d20621aa420584bf206d1aa601e8411082a0714284808918fa1b841208357064e05c431e9031106a3bbc1ef8a450f8e356c7cd85130f0224040328147031e063435483830222369c59a46a99136201c5b781511142235c33b88f28cb7307432d467d89da35ea32dcbeb17e62fe20e2c633007a141420881c509121054284865b0dae0c9c1ab8eef02e220d424d842508de102c1e384b107a63dbc28980fd0f021c1c140865d0d52229a32dc0890a12308a140d03b08a507163198509011200f42828415193e1b8419381711dde0d641ab81470822001c0e2840b097e12c426283d107a60a046e7865b0d720a0c175821d0cf91ae607e827900220bdc031821b038d196e25f84b105020f4c0038eef18b22e7407e821d1ede2ff44ea865b185d071601e84150a12022464f86e1064e0d5c208817106b2071432e866f0cce281c1c188ef0d720bcc5ad48ef800e19f67cd88ef0cfa2b6e06880d31765281e41a89d515b507161f98505028e07146a1828b1f320a120e2ceef00ca1f1c003845101fa03d40e2852b00220e245038f6b1f3623bc32dc67d188222ea0e2c45101ea03f403287c7171610941c1865b002214dc0e28f3a993f18f47eb4c59897e12c42274b8b82d62e2c1288f9698ab327c3f34a17942e1442610cecf0efd307e69a8ec71d092ff677780630a0a051c522840b098a) (ReplayFast.packedGroup 6 0x2cbc51c80d3152503365b1834d16aa2d440cb857500f21a6c31e86490c662d645898b5d0a7616b423c879b0f32364c0288abd07de28641bd80cd12012a262d687e18c9e388a3d5c6990d360d5c29286e28f4f1aa4559477b856a3642377c0530fc1065e7be81968cab12cc26086ef0895083634f869b041a3c321f7c02d077e363a0cbc6550aea0d3403c8b97175a2d8c29f877b174e065c59786270b2a1e646c984011cf6013454941978ef62e9c03c869f0d36065c295861d03ee08341f78b0a832f14fc03c81970692299c1eb8de30f49065e0098021032e1e8e0f28a668ef703fc0f38a67165e03442008a928cab19547be88f90c4a188459781e7174d1cce5d78b63202a2ac2378c0371e5d1ba62c98b848d5300b41df8ebc8cab0d345be837d172d191e09c8b1a869b0d341de85930b9b1304259844a8b2716d47a94529955616d45cf446d87ae28ea1a6c0790d321a6c1a6846d03ce191c2948d6911d623a447288df0bf2170c1f78b0488db16a42aa816700f21a7c179869d05d2190c29b8b2f0b02086408e8b0a869b15540b38f1f069a190c5d6434d964e01e417982e91ad20864459822f11c904760fd88b280f30e2c03c8e9b023a0d346a18e910b2611b474b45939d360e2c1a68d4300f204747488b7908db147c23641678af6059a294c4c50966079c3d583f088db1a6434d86430db90d3608e838b0b520d3479c811d071616a474d80790c863dea1a6c4c509660d3453f863b07e10d3617985e10c8e07c208ec34d1d3601e41c582ef1b5628945b48a7f06aa350c1ca8ae51d56047421f844105760a1a1a6c0791d360de41c58d43069a11b450e83930a422882236c397073e14845b243799d9628741c78a18869b01e474d82ef06f228741c9838f14420d3450c437980f20bbc1ce8397073e2d345b2834d94fe0d5408e8ae5087e11040c18353050d04760828a7e81bb12ec7434079871601c46f28078811f12ec34c8b970a3e19241a6407f86ea1a7c26282f5097612cc34c82ef00fe29fc2b083551cc6350c0e486b90caa097c2b2858507aa03740478b831756110421f82871752193c33087c10f36165c30f8bad081e0d32047ce630b0a159425d84b30d3e131417a85610caa1ae41ba8699023a165c763861f0c4a40c40478aad17022e9c59f851f069904766a183d514fe07243cd87990f4e1d64541811d034716b431085cc823b0de454440dd9e5a2c1c2d686211e423b1a03fcb5100fe2d7c08e8af91a3229dc14683fb08ae11b45ae8b610ace0374327877a823b15b41fd8b5d01ba1e643ac8a831c0103762cb8ec70c4a2d640f38b1280ff0dd434f84c505ea12ec17484b305de157c39886b90caa2a0415a8b331f2a2be203ecb511b422d641d58b6280f301e46aa838b144a286453f8d4300fa14ec2c98a290bc223e203ec079143215847318585145a12ec259869f098a0bd432a8a350aca0e2c01d837900fe28a43d485ad0dd2193c51885b500fa285421f8a01026e288203fce630b0a28b46a183d514fe07242b08d55144a0bcc1bc8eaf03e228a47668e4280f31a7434f80790a6e16142b286b9023a0e7429f838b1bca283451683fd13fa080c025807f142218943d18eb480ff3b340f38a290b5a1eda03cc11d07320e741c580498abe156c29f83fd009200fc032806700b628145068a21145228c44fe856d07f628b42d6820300f23ffc51a40798c9e0a542948733034501262af835d09661304378852b07120fec1fe855f0ab614fc1ae8079144228a451889fd145a1c3c23685670b5a281451a80490c9e01fc29583fd00f21c3c17484bb02de157c06e841709661304354817a81bb1a6434d85210dba28e203fc9fd05e613144fc808b004201fc00880dd190d04766aa811d144a0e2c6f24d558aaa3c8a08ec39b06ba0e2c5be8fa71aaa390408e48af83f622ba08ecac51ffe2e5468c8b01052a0bcc17483fb07fa2e44110811d150939067ff82f305d20bbc15e87ef149239046954d559ffe2e543988b930c9e15241ae80650e5611bc73a8ea10aca0ff45808b91150a01141018d55051a068c3978e230b5a2e3407f80cf14b5355625984c11aaa114a7d3c06b07160bcc17482ef167640dc7d380650e5611bc5ca8ea10b1a23bc1fe8b9116020884542829102393e3e68c8f8f14ed40e63198b78951f0ff454750379d9e2cea7ddc3fb175138061fe8a788d731a7c34e86b89acf1a7c34c8fbb0bd607ac1ea89f900421e922dfc5bf1c4509de220827681231a7c34c8e010a4e187c8188d6701222e6a818c69f0d3202445914dfd808e37f2816c69d0d36162c3444fff8d3a1a6c7ff4f798d3a1a6c7bc5015871e3b027ffc58908da1a227f1c3fb16b9041601d82f302093ed62b68b130a7e166c29f8e688e631a7434c827d204910e65808045163e2e446fb873101aa296c3b585610872368c5b44e7f86ae1a42318c63116d20ff40698a848c633c0473f8fb517210416082863103e13ed62008a849f4f0e2c3e38daa9f33346c64f4e078d3a1a6c344868b08ae0a347034f8582722df27bec6990d3637ea7bdce9716f1381e70385789e471a7c34e8f229cdf0e5c0238e6e83cf19040f34f718a7e0e747104a818d3e131417a84bb09662d8432a8b4c8e5b0e5c09c872d019e01745404f6b827204cc5514f5580ba1cb2773c1371401)) (q (ReplayFast.packedGroup 6 0x34ac0fd87ef14e1008600985f70a76000403c8b4d0f26294c739879b0f32346c0108c9f143900860008b4d002614ec03c802119362d94029875b0b6a2a82029cb4d16e63b047288aa08043015402c816c802700040098b4d16da03fc529802106be2da40f38b1706c22dc403c8e730f36346c3d283d500a618f45bc436186c2287407f8a5303ce2c5c34c869b0c5e014c0688a7d1fee106436e8b7886c303fc52981e701aa2c5a1afc1e7162e03fc529863b1cee035450e40139aaa004c5c680ff03ce296c58f80d5069b0334512401387f6004c0f38b591736159c0668a2900360d340f38025174d0d365ac8079170207242c98b9e839312146888d88819b0ea46f2401386be07240668b23069a344400940cd819a2e6c07f83b914c6035451640cd80f239cc3cd8d1b0026033400d802114520eb452f40cd8a7e01e41b1401380f23cdc06680130f690d7e03c82f305d22d645ae8b130ab61ae457c821903f633944598045075228620e4c07903920d34723855b0d7238621a6c53f00f22c9c2b3859a839301e43cd8d1b03922c8c07f8a4b00421e941ea80530c7a2cba0e4c7990eb207245cd855b0d722c1c75a83fd151907263cd8d1b0a7e01e42b38625039223941d283a9069a156c0298d6707aa006c1b0434d970228a43ad88110a5107263cc8759039208e617982e9041b34ac3f741c985e60ba410c81c90c7a07c458283ad03f6219451441c980f22c2c0fd886511660ea451c40cd8d3e1a642f9407d8cba1732029c69f0d324072028c0211e81000600080510912164a028c00109121732000c07900a20334000807d03922d4459c8b870a7a15ac764879b0f32346c3ac8d93202a11b45518a2100a62bfc69a8f0f1581014e0298e491b2e15e4560828d08ae18aa0e4c07d000201e40e483bf041a28e42b58ec90f32364c2368b62841b07241df800100fa014403c851f0a7a1a6434d86dd0d22187c324841b067215ac2cc879d0e7e1e646c986990d3623d4476890111fe133c2768787171608e4589846d1421072603e805100f21a6434d81c90a3e275c4ee89db0ad6133c276850b0efe1e046768cf50d761adc16a831f0d4e18842d68d490ed9072603e8001019a2d8c290853d0ad6197402880790d321a6c177859b11d223ac471879b0f32133c5c5903f1a36364c459831b06421ccc23688cf109600dc51c8dc900e901f6028834d172a2df4066869d05d21a6c177807d0a561a243458471158a0acc0e486a9144907260968b3a832f18dc106407d80a20d345ca80cd16fa000434f869d00fa065c2c58536832f2cec03c8b01032e0eec51241979c0e160c5c883a7150a04b4562847101c22a1a03ec65d0edd0096324837c800300041a680cd16fa2e4c34c855f0d3a01445ca807d171a40942da8b5500f213142598025163e0d2452d83f107ae23b2012caa7004a15141b187610e7e1d746c982ef172e147c1be86910c66187c19c8b910f2638dc52d8a851f42072411c81f703f63a04580407d8d360eac5cb40018d36000429f853b00f9000606681970f361e6468d87591b261ba40008b4516be11b451883ef15961e441af446d8ad62a92000cd9300a201e42af800116c2364c34f869d0a6e162c6d18af8800301e41b180011cf50dee26284bb096613040f3837a832f1ba42b580cd00f2065c2da85990c3e0df45b18b49156200941b1875d0eb204cc51c83ef15a61e443548b0a832f01e40cb435f8d522c220cbc5990c3e0df45d740cd819a01440cb835f1761065e066819706bf147c73f41978e6212cc260845300f21bc413d852b059e0a8c7038b0a819b01441ba80790d3a12ec34d84c116a22e1c3988b85019a2a8c378852b0d1236c434540cd86ea1a74260869b097635fc7538afe80a30d341ba80cd0b7e014432a83c480a316fc06681970c3e15d41a680790e620efc377846d144a28c429f85950f361e6468d8d93202a01445008a0506be1bc2236c197019a1bbc2ba834d00f21f04378853908da39a42a4446d8de214e403c846d158a2284028446d8e622e4c378852b04f6358c2368b010eba0b3c3ac865e8f830334398876f8966130422946ef80f21cc41a68b551b4215d430f85950f32364c0288abd0eb21e6c3e08b5f0c9e12cc260866104be114c378852b1ac60b3c57c865f851a386a2dfc07911cd152630f847980f216521afc53f00f214ac2ad8d6306be28c45cf8b091c423444501435f8a7e193c2ca879b1a361f047b8835f0cbe16fc514446d8a9201e4710437b97020d2423640cd832e187c2ba834d06ea01e4066837b16fa14fc2ca87991b26014456088e70b3a0f121bdc34d08f2065c1bd8633172d0dee23c834d032e03343d383ef144a01e45c88b970c7a2e342a286ef0b5a0dec2ba86750ede1dac552437b8a8a15d41bd88a19be61da23d3cb3b0ce60dd425d82e905de13045628487056e117c14988d08ddf1a6c3774479819a065c30f857500f23a8c3cc8d9300a211e455c83ef154a2852377c41511d511e603c85750c3e3a8c3cc8d9300a214fc37787a708f22a9451c44798aea187c03c8ea30f36346c3cc8d9300a214fc37784790f4e18f44508a888f4f0fbc3d34a8980f23a8c3cd853f14522a2451885b51d6e2802450c5750c3e2284751447988f218cc56483ef1ee228b223ccbad15a62c2c31b83ef00ee) (ReplayFast.packedGroup 6 0x2fc45fb838f180110e6188834288671b3449b43ef97d6144a1ddd02b0f010ee600081ee86f30de46d5409b860e026a1d6c00105e608ec0f741d9847607621d5c13318790ea6268834c874b06d46798f82874312346bc438d891a0424813437b9aee0d0216fc08905bd0d867c0878086bf0ce4715434d8a1a345c56a4349863a10f215dc2c706810a8e36b8cc6853f0b2477e429b89c2113213ec25105920a1a13dc2ff1ba509de68b851282bf02dc0af42158c6e02c2106c23b1a19079e27b847e83b30c946ca41c9839a08520bec7370fb505b660e8395073e0e6c65e416789fe13220b0c38d07262fb2082c39917e903fe277831902c1033618e8cdc812309441648150811f093c14d407f862a0d0203ec69b0c6901e614f8e9480a70c242e284cf0d4d01462a2805080930f9c22284330c7a1aac6048517083d00ee2d790070bd5006e68e8f4b09b605f2009c4db1841000602980010036004c2da80491ed63b9a000c01b00020d54009827d0b6a2a7401d80538dda000201dc1351429006e024801b0a4a2e2200dc001009229fc01d80130b6a0124000835504fa2ce400d8d4280770bcc1f483e703e22e2434c869b0c921b7200dc3b51ed62882009c0010092004c2b086f109661304227401380920004731835504be00ec03c85bf076a0ecc1d08013142a2cec59c8b45166e14f4023801b168e160c2c58b4315ee3d0c3ca4013800216fc1d083b3076a0d54177828701ea0124731807900fa160c2c580131882014c03f8a31144228745168a0d0a7a04c41d38a051eaa27f203fc58b027204b45c28b6515fe295c560853d0e59014e024805280270004731807d0b16160c2df83b3076a01e400984391449004e00085bf076a398c03e858b0b060e842b2856100f2004c04887990eb201fc57e8b711f162c5a03fc0011cc6159403c8dfc8027004c50e407d800216fc1d083b506aa0bbc6de804909761a6c260847d100e240447884f100fa28d45108459143901f634c88ff09ae0bbc09c8151171214943c0851111e901563248dfa80a72df409c8a2480930124000835505de09da024c00114fe0414000835505ea0ba453f81d90575008603d8a388037193c70a8da90cc1004e5088a0d1e0228b2000c0010036004c010834d16d100862aa8d55143a0f040b3805316e1004e00d8013000201e40108b4d16d215142aa80491c1a1cc45508b731d821d7402a8ea516f101562b2857b0afa2dc45bb85ad0c9e1baa024c00105d20bbc59b80490afa16045bb8afd056a3e52024c5551da1008601083fb0036355402487310b9a3ffc04740499aaa2cec7c28d5500f20ba434d82ef074a40dc475846f0f8e23844778b950cee233a010cd55003601e417982e9041a2c7c3188b0080370004010801b1fc62d3200dc0210036012400980550c4e187c0008079143a2dc45bc8b17005a065c57e807d0f562cda03ecddf1aae2afa02ac00100f212cc2608049143a0eec5b285270f36346c3ad8aa10b6a112a024c0cd159d006e010800100922dc400d800116e201ac2c8807900aa0f1481c88e480ab2dc481c837d16f1006e00d80130002187c3138b79162e065c6eb8055166e04e41be8b6480ab000403c873106fa2dcc0e48b6480930084009807900921cc41fd8ba900aa187c3d58bac80ab14ec02a8b0701fe280a02acd19051a0a8c5d585690c9e1654408879917061f141d2867908ae29da024c021002614ec02a83fb074a164403c82e905de2d0c024872b1f1e0acc5648b07119e0a4c349405580420fec5c18139168501262c68589160e3c445d54021802614ec03c85ad0ace00840b681e700aa01245088b0f04f604b455b86470d360e9423788eb0f8e2384711867516550126010805503ce05b42b380130c4214ec03c8699009209ec68d807d069212241d288e911ca192403f801b00a21e942e587a311390d26009853b000201e41a485990f321d641af8b5f0abe1ae45408da515f10d7e03c801b0f4a04e45c2855f06f50d265998b39168a1d6c2da8a9c80fb01f4009802103ce18842b3816d009209ec68d853b00f212241d28c9f00fd09ee2b386210a7601e47794049802614ec03c8ef31432004c29d80790966130468d805113f20d242af80490912112a02ac1e702da159c00986210b5a14ec03c827b0f361e6468d87590f5a0d7c39883a900aa286451880511d8227e41b08a00875339143f740558e62346c009853b00f201545418af9161201447608a4715320d860f28d6c80ab004c3988567151e015402281a1051a159c2d68f790a761f841fe8a9086bf01e450882391f6a2bd213dc0130a7611e20f3c16d0ace004c310853b000201e45a68b17143a079c774807900a2294c0f28c7d1baa2dcc13d8ec11541079e00d85670c4214ec03c82ef1d461e6c68d80510f4a294c1ea81e5000e3e8c6ea416d802614ec0008079096613040668b4d162e014c1df876d0f36346c0288a5303ca30146ea4053805a17dc26284bb1d1e102a010c021019a008411185670026188429d807905e60ba40298a190b321e643ac816d041a2be20b6c1fb10c9012651083a5009103fe7cc879a80a701e473987990f5a00842b380130c4216b402985ff03ee07ec3f78a0c80a701e400986211ce6008406987990f5a159c2d6805280ab0ff4538405384460bcc17485ff07fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3924560427186ca0e4c1384365967209945c2427196e6099459b426785de0ba415a8b3915fe18e45c341f983f2099c48a85c3122d099e2e585c5131d07e64c9891b0b8e265a027ca35142a0ba41778a0d056a18e2022c045009e00820e5c69f0d32153c2f541958002065456c8aef04ce2a520cacaaf04ca09a454e411d8002065456b8a4b03a22c8a022c1a300420e8c03d800115ce2cec58f82ef144a006408e82851726099432288c30e421d6402281cb04720de20e5cb1f00022b9c0cf8897039a072c0fc4045944a2cec34f869b160201142bb8df7172a2e441d7858316d209c431981f70c3904761eb800115ce289459d8b1f16d20f9c08e836516aa153409980d5154e296c22a8b951c3a1e9a22acd351d9d047659d8b1f05e60ba45808631172a381c2c1811d17210f5e51282e905de0f5c11c83af05690f5e5128b3b1a320ebc5808b9505220f5a1f3ca2516d20de41ca843f16f90f5e5128b1f05e60ba40ce83d70c662e4410c88ae87af2cec1be8f84875f2cec3e38ece87470a94010436580021a7434c82ef089215741418670854b1a6434d805483f3296c71e8b8c8347068c01041cf8c4a189c5c18b9b07320f0c5ae41c9898a12ec25984c114760e6452741a386ae149434841a1898a12ec25984c103f23e220cac0010342065457541a1839a072c52f419f80020bcc0f68e3d077106560e78a42809f190c2d4402191ce013c5cb802116f211b425d84c1033e15f473c81a1054a065423f419f91ce013c5cb802116f212ec260819f08fa121c0d18e8d1472296479c8b2f01aa299a0cac1950345067e0cf88f08347377474b419f809e2e5c22b81a1033e2ec20d0c69d0d3615f4344419f809e2e5c2d4802116f2115c22c8b89082e126a08ec2190239013e0108b7900f628e41cb800115e215047378dd08043067c5c48021009e2e5c2bf8194809f00840008af10a82068455881c90e461e6c39287a9009e2ec41fd8bad06ca0fa40d18a6686cb15a40008af10a821a7c34c85971d8e187c7698ba683470004578854107aa0f9c5d381d10345082e2ae86b88393000457880230d3a1a640c482e704be372c5d741a18042067c2208b888043067c5c4804f17622d8c010807b147206845cb81c915a611bc78b41c9824e2ac40008af10a9a110c5d78f051a222aa20d0c3fd14b22a4c0698b2e80432d8c0d08b97073a00820d0c00115e22d8c2a68027033e2e24179857f0f922b4c0d08a390b4e29645d381ef165e07243948763024e2ac41b283d507ae299c0aa8006834315fc25984c100b611546f38452833f013c5d8819f03422e5c2bf869f0d3a14dc24484b30982154422541a180022bc45b1856907320ebc6c4419f809e067c2c6857f172e082c0d0839f1d5228e20d0c04f033e16342bf820b00ca2c2c0d0856d1471082e5d88b0b091212ec17482ef09822b4c24082bd0415067e244804f1762000457884bb09820e8c5cb8541033e3d643cc87590b022b4c2408ded14ee2c2a2c0c04f0746067c23680650ada28e40d08d63161506860008af117622e5c2a08f590f361c8c00c818904be1e643ac856908da011409a81a115620a3401c85f51a6205c4166456d80ca397a0cfc04f17620e8c5cb8569091211b425d84c1073e28e402d83fb07860ff41c48bad174e2a4c2408ec71cea1e6458587590406012c0cf404f9ffe16240278b97074612cc2608de70895013e3e38ad308da3ffc5c4858114721d9c585856d009e18dc1cc8b6307f60f0c1fe8bad174e2a4c2d6862104061eda31bc7c715a611b42c08a390ece2c2c027800115e215046cb828d1ef116063e38ad31ffe04bc5c4446d969201ec51c846d172e160431b8b790f8e191a31bc00115e2150400c83970cbd16065d8846d172e18dc03d8a3916920004578858116f234645a48f95161516062a08019072e37444d382c31e0d11b65a4807b147211b409c8b8888db18dc2368e79176111b65a4863b0c6e01ec000869f0d3a0bbc2368285131a2604148829316162b4c2c0870f0a6e2de42a98e968c6f18dc32a8b790b1a01ec51c8b49025a04e4569870f1711195631b869f0d3a19e45cb85810caa14da33cc00115e2150403d8a39072e2d2400c865f9ba204e4099879b17122ac4391864508862eba31bc28d16920004578807b14720064174869b05de2c2c15a82b30f8e2de470d872f0e46191409c8baf171218dc23881891cb215045cb465596920004578807b05de15442a98bd3175e3a5c13288c28c8f04b4569446d80021a7434c82ef08d918ee0008af10d3a1a6412f82651fd22eba236c46d1fd118de0008af104ca098c5d78443156118c617482ef0ce61dea1d2c2c7074918ae212849308950f8e0ac844d089e00d42ae83e306e517ce11b8d7a8b9b007c0f7414b865606ec1288d011a8e052c1788d2f00223d3480045bf86523ef22cdc2eb0505165646482c711b9007e2a3801e8b2708c47d4457b846e218a2bcc7370ead0aee17c82ba8aeb0c84513848d1ebd1586117831f199d14a619185288abf13b455a4555863e340a2a4cc33204232a22a2c325047616aa29fc4ed0a2114ee384850c8a731b346b945298592382a293c5c51995145e1908a2689e33ebc3c04485899e26ba23cc6f70d4d0ee617983b888db110c141444589da1ada21ec27715a90d36276834c871f) (q (ReplayFast.packedGroup 6 0x1a143e8414b8d020732056c09d01460042030c60b0d8d017e04c8097102d013e02f82f1009e0c946a381bb05da34bc041835b015a0a1c141854700c2052c7cf861b1b7e17dc0a284bd0986051c0f589011b7e051c42885f7097a130c6af87e30202121c1dd895104ea235a1ddc8f304eb199430941eb90161fa43fe8d5f021a0404243880280bf013c19281bb19fe017c0f5827484a70b541dd41eb864a0d6c056805f03d60a2c0dd8b4f0aae013c129850907460f0c6a380830146032c76b43c383d60a2c2ab86ab1a8e16bc31684090bd62e64054817a87470874586821684a7017c056832506b6094c1d181eb1ae10e8e7eb825380be0c940278cff0376094c13ac1ef031e00cc520425380be0fb4056805f03d60a2c2ab8275064a013c67f85eb0a6216bc1294275864a0d6c36d88f480bf013c680832519fe06ec0f6818d00be2dbc0618fb280bf06ec0f683251a1a156c5a7861307be017c2a240ad8376013c19280ad18e20bc417b40ad864a06ec05681ef009e09d417b814702aa1932030c06100ce085a056c04f0b760104680832502aa06ec056852b0bce37bc1d18216875f05845f443a3801606ca056c325009e16ec0208cff00622902027c2ef00020a0c19282f3009e07b4697835b0d321a6c07a80ad1bf5013e192835b0a4a0bbc000828305e61a6434d832506b60e8c027821d0c661b721d1c6990d360c941ad86dd05de000414180fd05de000414180f5064a0bcc1d78b1d02f60e8c5cc821c875f0bbc000902e87471a7430140ad80020bcc1dc81ed0c5a020a005c00b000a02b20a9c4d5012e054a1bec313045633540b143798386174a1b2c66d16ea3f5a17ac61b07bd0ad6038813e854b1234287429380921b0a148c6810cf614da147c48d147909c6277816284cf0bfc77f834284c713a407c8f5a84730dfc5ad420b862a0aea101c1bb013a030c79d41d18b7639920e7c4251bb1073627f86c083930c5417c84d7201906c63838cf519fa341435241a389f6136c36180490d89068630a860f0a6d067e149828f18fd065662d829118a504763368fad1fad01262c184a11a3901162d785850a6d009e27b8eac804b1a3c76e86888043009c010802505de1a6c17481a3004e01240ca819f11ce011403d811c833f1f1c15984b4832b012402288e7032a067c03d8a0d072e0ff457e419f8346012402288e7032a0bbc17482b500f6067c7ca8a15072e0ff459b419f808a01ec4738a35072e0ff45bb4195804e00840128049004e008417982e9042e0df445d819515ea29c40fe8633160d06560ca8a75040618cc5934197899e13b481f850f05aa22aa0cac6330341037626784ed08f1013e0188dcc8093012408081950d3223a401080270912013c05b851f11c6133c7ab81651095013e0d18197009234dc2c38027009e0372024c1a3032e0084013804f0d3e131425d82e90d360bbc024805f081618cc786419580421a6434d805500f6068c0228027009e04762c88379033e0084013851f0912068c00086990d360bbc1be843f0c7a0a1422081951196233444b88c7023a13b41f487871189065e01081a3008a009c02784890b22000417982e905de00941be807b11ce0de428f86330c7a10fc0cf8691043a0a1405b8197088206520cbc6990d36225c0cb811d02e20fa40034197919623344248485118d013e17782e90b1a1c3c7c740498f3e0adc0d6402791ce012402285910346008400082f305d20bbc027865d050a06c40cb8e8507f61ae41fe85630c7a009c1cf839914322b747f18a79054a09945898d2b039e07f44a540279d0a0fec0d8804f0a7a00045718b5117060e74013856714421914152872316361e6c0e78596832f00840d180450092013c32e800105de0a1429e81c915c60d940cb86b90ab22e041528b1b033e073448c41978b222d942b58eab1b720744391879b0b2e3b1c3138b83032e2c6a0e8cb650b223aac0008ae3098a12ec25984c11b823f5451d41c9809e197400082ef050a0e7c1c981c915c209c450e83c316da07445b885671d8e1e6c3918dc11faa294a0e8c00115c2065c3198b17033e0734313891683632ce474483a30732016c72f8b32809f013c59c8e89168a0e6435c855d1665013e0e8804f03620e4c1cc82390416098c13386b91b9e3a12133c55d0aae2d62131ce6d16bd08e61cc839304721ae47f1855d1f7508e634f869d1d0a2dcc5b8855d1b39082e0d883930002159c0e48e8516e62b842248aa11d8e35146c541c9854a08e20d8c1d1009e00045718b8504163a142c686b907f6155c5c18b810ace18842d681b10f5e1c8c6e08fd5039106c602c85ff03ee06c2105c00115c6150434f869d0aba11246ce8537154636e45c185651b16188451741d1873e0e5c1ce8b8516ca082c5a8404f944228c41c98399143a082c50c4049808a068c010800105e60bd4177807b11ce099c1d1804f04c628245108a31073228642ae844900923abc1418a01145227e40f981d084c7000417984c505ea12ec25982ef09820e7c1ce8ae3170a2d442ae844900923abc1418aa3170207cc51d81d184c6074444b43a396720e7c50a4267941a0e7c57f404f80020bbc32e828505d2099c5048a2104ca0e4c0278a1d0f8e0acc502828f1181099e00082ef0cba0a141cf839715c62d9400c83650c8a099c39087c70eb2) (ReplayFast.packedGroup 6 0x1b6e1988d2681cb039436d46c98d9239aa374c0e5047607642c286db80c6048a367c6d31a411b1627485e91a160f2c0548b6b08920fc2310c62118190d861b08a6c8d830cbc34285e28d7318d420680208d6f0124022847c8d57183c29e46a9884a29ba349c36d06de06842a68eb30d073f3c59045e38a06178a340c0eb033d19e62808f6f02dd19c62a885a2813f027c05280108aa315442a7858e87030e040d546678d0e360232fc407090d195601a8f6c8c23067c2748fad0b1d047607d811d033d17fe27484250cda03ec24a844e8a5b13a429645e38d861b1c30486e68b6f018437340f1885604440788ebe8a9b32ec21482988a63138429845498a060a4a296c5030a6112de07580f901e604ec0808eb2889b1b6449b44418bfe04f21e1c4f70bc50cce3368d0a854308dc3f242078666068a0f1c3691ed9077e11b826683a70cbc0d141ab8a0233820cbc1df0a9102160b888dd010a088c58e80fb09c60cb411b8231032e06ac0b286550cbe0a8408782170436028c10388a50cde199c30141ab9492065e0428b1d065a11ec2db867083172e640b740858cca05cc47a84cf03a6094407d8b1d085e05c412f8145010a3b7457486e1000200842b38ab105120e2c011865d032e2e2421f849516c627242a68e050a1e1d943c086f519ea07140c5419781f602145748021065a12247a983690882197c087408582e623d40e98b1d02e203ec2718207032e122404281ab023240a20d5c4e301f62c74103832d0882292401a81e307861132042c4e301f62c741038251032e199c337808505e605cc47a81d302e20cb40a280a31e4a2cf4454801103560af43439028872f2c7407d8fa503be0a0a103c085065a0944144803303be29fc087839708a622a429684b70022071c062816e832f199c337865d0cca05cc47a84cf03a605c458e81970cf207143ed874d0a1e13ac10386110d0a2712103c17311ea074c12880fb163a10bc0b882071391184659086111dd919e60e98171125d065e333866f0cba2c7404282f302e623d40e9866502e20cb4128814501463c9459e88a9002206ac15e86730d06065c4e741d38cca05cc47a825101f62c7421784bd05fe023419681450cf23c2414482bf030a15240ef8345036e074c453467984a21974337866714362d0448083111176387c2b04671814611022dbc25101f62c7432f810f00660a240518169085e05c40b984e3028a090c0ff867103c6071c77685b707861efa338cedd1f8a2ba232fc6550542059458e825101f610bc0b88173065a051404e80851dba2ba45a785490dc20a24337865f0ce2090c5974671842e08843018e5c8cbf088c32f4665963a094407d842f11fd197e10b81fe8cab2c741288fa51a5e0274087444191523aca217cfd70cda2d9a1e1c65d1fae2c740b8817301f60944212842f1f420afc47a8655088223d44f4848d078519567eb88f520520f0e47a82430786328a1cbc2510ebe0a22103cb1d01f6138c17981450a0204645158425115213242db8397010e38cc6d680c5040e1b847268bde872f028c14c40b38376095c0f780b30b4d0e461cb8cc5072233321cbc39d072e32fa1c3c4e31a52114a1bcc3cb0ada098c0a284e10d3213242d6861306f210a429b8d511f9a3a4c1c380108a7f117468b846e89a7134c29f464d85860b144c3464789b61aca322c4e10a711176266853e85270ca4272829288b3117422c8c5e8c773544110463985c6343a310c7570e9a1882133c5c304cd18de62f8c6508b231822d7c5af1fbd06261348727031118c671786ae8c5b0224505462b9b0633cc673426789a6099a313c4ef19f5189667381071a0d188627684cf0a2117fe38587528beb04047ce45e3884a124c24045d3866212d22cccd19140d150611d8fee855b0ab465c418784ae3d1200cc0190a821c843cc8187046a16622d6c4271975169e11e8d0c885b0dcc1f2c3e507c210b22cbc009000a048a14ec2a1053a03a222ac45515a916460878a488b1b31240938be282b7056c2c4c5091b3508461978210823b138408e43a585f20e920b0c39502c116161718d388b030b0c3e640278926009a030c33300c115de26c862a8adb13942f145698bae2bca2b3c00115e10fae0ab83eb000d075618081d484030c5c100424d85c609322b2c89b1c71158e1998eba8ac30cbc80b427f828a09fa2a4c0011649151e1978ef48a7b13fc14886c28a3f056c284851f030114e627f853186520a4a28fc4d1100e147c25e81450d3218d420684bd0a3e12747cd85130efe33c46c1827111763e6c289877f0a12126c35885a900f6239c676807117fe2fe41ab83590d9a2f644808f3f0e7a1894469451f899a23b226bc425092a08e2149c6cd052614e226acd0b0bd202a45b585b5049112f626788fe897706ec3ee437b86f6143a0d1c6cb034512d634c82f689670ccc17b426d8582093c13644a189da3d82242c4ed0ac111e600788f488df0c0c456446d892e2b1a216c42d099111563838781051d11066418db2881313ec36743e989de360a1f3ca331f923cfa1ebcbff18da049c62643c38dce02243704295899e143a0fec6cb14f5053604a814c833f13a40ac419583fa067c0ca8c56833f0a540cf8c7a83fb32540cf8c5a83f717dc2a481fd03f630aa1ddc3b5077e1142143c3f9100109d6160834483d7))) (q (q (ReplayFast.packedGroup 6 0x101c6a884051a52096c2a285a3055a061a2d1cd331a7a121a2cdc23b07be18646c0858f0ec61842240c1a503b111fe27e84810cb2195c7fe868b070611fa2bec1cf0a8201a223cc1cf00d208ec0f58ff0888b1a642708e24877723e447f880706a31c4c47641678d36059a14dc48309aa19cc2fb844484df393c22541cf88f210342a78479097a073c23c850904de05ec26b8bc91aad09be23c81cf077e0ed4206841500d20d441ab835904de3bbc016802900561f140f6859b05362e841dd41cf88f210340e7854f8a3e1f020e7c479081a10542a7849500d20d4451584fd0a120dfc2be867907a60b846db81ce8afb14240188035078a15f436e829b884a0a6a2bec3511b763fea2a7c06906a211e41ac808b092a11e420a837f06d20f142a785a30faa15f44ea8dd881173bbc088867907a6022a2a7c54f1ff116d62f48d0b0b6a07d228fc4cd0a3e21323e3c4ff1b591f167588d131aad12f60b284d688f301ec03485090f8a1b5c23c84bd0f8205c47cd8807087a23223e2c7a714d11f0e25e87c19176198442847bf912619844bd47b78a26144424884ed13b9015e02b805b19c1046e08d87b48cff19fc29b47b5945605ec3d8c0ad02aa044e08981868f5f253407b886e8f3b08343ce81ee81ab035456188be8f5b31545f38b57196d049e0938c668a831a5c2a047ab847606ec6a5820c8b5f3c0c0f6436b86d636d42ac85ae86d700d41b581fa8f5314ac77847a5945605ea261c4c30cb11cbe3d28661116a1cba3d3c02117a117ae3ff88df11d6134c47443b786a20bda0fdcbc503e90356330885501a70c7c0fd8ac281a30edc0688bb901aa302a068c3b701a603445da45af8b5e17aa3d2c855108e1554427455b83da156c37847a39dd639322adc1f10ab607b2240c65909fa3764240802105ed1966260865905ed1e7e26784cd12d90ab60898da70559120632c847d09020e1469941cd8522073221cc22b0871192634282b8842b192410a45d38376174a3cec0331b5d1e6e1b483c48f331acc77c875e8f2b02c419a900a8f272ffc0678c248ef705247d5406980d238aa171c2e301420042259c69b037612ca034c50903020514034869b09fe109427184c907a62f2419a83f70cf11dbe0948cb68e5f13bc483464d8e5e19344d14765846e08ac4ba472f8c9a1cba399c11b0226004200ccd9300311cbe16389808baf255413d897887c70b144da407780ee0f8a2dcc5c3045e18a21f1c25105790e062f385d70a6d0b8e171801081d3338c399406981d22b940344239800239c2078c31f116d022e08b8f6f1b4e022a034c509030203a4078850109c62f245d28b1d013a3dbc008818b0472125414c83851c222ecc03d8068847310941c08b348357051435c40e981d214240c0872f1492051421284e3179206ac24484950042389428983d30f161bf44e782391456031c14c8d291c1108e62dc877a8357138c2128145035608e41c280211c4a0f4c69483e28e5f05945e4811702221cba320c641083d1c26284841e83170cc40c54391996e319c0978be6871f0d54785844a85df144c38480da81d3051435c80e885d30e441c742e39b4e0f3a074c0e9099e13344f18bc909c6109428481810a02051434c84c907a60f447b7876f1b020e0c0d58487091219cc1fb84ed0a0205bc1868bb70d7503a65e48509030203a4088876481d32f2427184250a120604280814505de05bc17182e9061a13241e98791070a004469480e88f23109428081ab090e1224339903e85df2f2427184250a12060428081450182031c14c8d2901d20bbc1fb84c88f1f00ac0cf44d593aa2d6a25dc4bb09a91dee15d899c8eeb095c25a456f8ade0bfc6d98deb0be6193c3d8476f94f6163c2ef86e48edb06ec11e81ec8ecf01e40d385d107591d9614c81170e5f3dbc6d3872e843301e434e86030431049e0938c4a8ec705540dd804f14c11d86046833e81cb039410b46839b02163a2d6c507028a1a64131856d0b5a15340d0868310f51ce617d84cd0132171c3b18a6d094a0f743ba86fd0e721d823b1c2fb0f021e2c39a86fd0ec3075c16e8bfc86f314141bc41d78132171c0eb475f8bca175429b475b9cd606023acc5ab0ea70abc32b8fc289a73b5468b84d28e9716ec6ac46938d36141c65d84290b5a0cd4349473f8b86121239dc6d11e911cde26785111a2a3c72399c35507e11bfe7988ed48cc313bc37f82708c4b0c4c31245438a8619843e1874a8d3b1a746ae47038d3a16b2347c07101b1185e0108406894730641ac8c2885b3170c1178d750c520b6416a873a867f01c406d433d8a4634820eac5250a42330a0b1c0bd01ae1c043818cf10ee231440b141b985fe0c4419e87510d2a2fcc2e281b9067e128c0ea44bb847a12ea305c1bb047a0cc40a3869b0a0e0184305861705ee16ac32b82af0d1d1cc619687311ddd0c5e11b8620811f0c5c0474731821e3c94397c3d31db11cb611888bc8e5724f438a89de86cf0d9c24d8c58804b2d3c0124729860a361a2e0c2c511050c261848321099e1444561877f0f0233b467a8a51038a1a9c327856f0a8617043c747278fbe1e0207fc10701fd1c9663c81c48e4718342a24721910e041c4d6471b8c823d2a387c5d101650a8e27482a28deb02340cf46ef8e36360a376cedd05922c0c0c78b9c8dd70c541168ceb1569) (ReplayFast.packedGroup 6 0x6420a81170222051c1bf838b0d2213f422b86e50dce3d3c0d78183005636ec3384033833600dc019819e805713a47d882cd0c9a07fc6168c8f19162f5463d804d06ee0e9c3b58c910f4236dc0678c95181e2aa46a08eed1aa600aa016c50903021c24284802d01121b8408e8182805300a43c7402d8086142434881470a1200b40c140438e12190c284807510f61b8427e8183059a193438480c3003218cc31e858f01a6384426a8651088610fc2c5819f1fba392c0ff8043191e322c55d8c8881a7347c1c1865103fe065446a40758f96045c384850901a6022400786e100ea3174014819f0305034e08887090a121a4406184fd0032034c37086330c7a037c06a840a81bf13f4284847507e640f40c140d587a60f440e38183028e163c66f8df881a70b3432684fd0032182419a86c708e207fc7cd8c8c81870064121401f8376007a051c041039e0bc2034c673142d011e34f8fbe806315442d0402b97ba324c0998c4480330064208804700d200ac11d8093030e0c947f3801903761424051817b00620b3c3b3806900561c8c00c40319fce0c9411d81bb159a00c40f08df10c061db40418d47082a0082051c69d169e0b3a00cc069030e00ac7f3823b0376142400c804702f601e65b580a90ab5011e034854100550066034802b04760c9406980c9003206ec3d185ae8033034c034802b0476024c0c384570a121c241c5837f003206ec19282f7019603240618fe7047605ec03c80a3059e28fc0f6401984760eb40e58a39172e2de45978567008e15ac00c837680f33f9c0dd807908021512051c17b014602b46848257059d034e034802b03b2061c7f383df0b0e358c156407d828a01f2015c02b007710343d3402b8056153a016c3f70e8d00ae0158415005601a4808818701aa01a40b880d302ca14040168f3d106a00ec14f83fd1c2219cc06f8900807701a40b88835030e00b479e87b70f021c1c01d40df942e0c6c18f895481a701a4193850102de045c51581ad01aa061c804810100560d6c15f8171005a3cf420a80b5106a1edc3c1870b01be034c08d813d0bd5046e248896881bf2b6c09e88ea805700ac0b282ac805701a4193802d0a120b8425883d30cf2107c06f802b005e3db206fc02d0a120b840c380d500d2107c19383d30cf212c40688a970ca9035628480df02f603540b2806904820ab206fc06901aa061c0b880b7005a3cac120851f0e5d0356034802d09fa090428482e1097e12c406a85a906fe0ef41d9826f08f9035606a8069048200b428482e1096212fc03d837f076a0efc5ad8e9d1ed9035628480d502f603540348241005a142417084b1030e107c1f980df03d234743e140df896205643e18a7b089212541e240d580d20904016850905c20f4c26284c7096213f4193816f0cf20fe420f80d508e21e6a06ac4fd097e0792045c83f13360d344fa402d880200b201dc8c915aa201a018c3b916520d6a016c08b030e01a4284803b1f221e94167802d1dc2370c06f402d807600c4714807b082a0efc1fd85090116061c0348f91059e046c016818f1aae035471d848282371424045818700d200ec7c882cf006201ec20a84fd03da07d417582e502f605bc74e82890aae02d40fd403187f61424045818700d200ec7c880930236002c3da82cf037e3ddc3008605082a18bc0cb81ef1b6a0bac018803505123da417485ea837f046c284808b030e01a401d8f9101260b3c0df81978696065a0dfc5090116061c034803b1f220b3c20f83fb09fa06fc70187bd084a079624a847c837f13f419486c30c1e14f40bd86ad02de0dac23883c48237022c0c380d081ab0ca4355404586461a7201dc03b0116024c20a83f500421d1a01dc34f1c06371c034808b030e13f42fb8509037e00ec7a584e9161a011402480d5084a046c24340d582e20354167834b04fd03561ad830d0a3e035201dc08b069e00ec1dc8290837f0d3c7018dc709fa061c0df8a7b03ca3d2a0dfc34f1b8e01a4045818709fa142401d81fb03e20b940df835b0c3a1bc41c1858302b212bc23e841f077e03421a7c08b0d360a46049825885172f5c0678c1283bb30c45ed80cf182d055e27786ee811701a412081870516022c0f4900f0775022e034834f051601a412081571c060774284829102f6000427e8147145605bc04582f70222063412e429180d209040ab8e0303ba07cc01d84fd030e153c0a38a2b02de12d408880b504b90a2e03481710a9d0796274819f0886109435b415789fa077403481870a121a6c19486c30c1e0a440ab81e50d5a01a412083ba83cb408c0bd41578c1e061c27e806906521b0c148869b03ba051417b840303ca02740ab83531c6a19bc145415780d2061c6c284fd06521b0c33d869b04ba055c1fa877a88070774034869b0652051417b818704822c7427e86c31ffa0ab20eec1dd030e403c3e18069048205c41dd42ad89ae1c2212cc3f50e8d007e0d28259003e0bda12dc23b03761e72049c0410126073e2dd8a8a830f11e403481cf0a1215f411d8357009e040c19281bb02f6061c20a86dd096a109424a84d71bb20aac23f4187840608ec1ab804f09fa0c940dd802105ee061c36e860d07be151406482590cb21d1c5e484031aa2096c2d1425984b2069c3874187864a06ec01082f7040613f427484250e8e2f241e8859b0192)) (q (ReplayFast.packedGroup 6 0x1c1c00c84cd045200f47a88f47108508a628987810e0e13340e881f19ea2078e7a3883e83bb1c1c3fc41d19026134c4a241678912133400c85130cc21e14382849510fa059c42e4191911a3c7442d411b86fe09e2088c491110103c6248887c81a7225c78e88ca81873c7447d406b8cde03f40c840518b86171c42f4037806e030c08d822915b60c7c276802b00d61b5c2708d1d0b9e1d2435786630b7640447c38699099a14242888a170f0219cc3b8805101a5030e015806b0dae08a434c84cd0a261e043b880c301e205c41518f4b0b7604440f883c707ba198404c8860822301ac01586d701e23d2c26680c314f616ec28987810ee22e2c33980518d3207c402883c71c5a0f7422186f481e3030c015806b0dae00dc11485090032001c2708d1d01e2017c320827e81e31424015806b0dae138435786631a3a17642e785371f0e030c00c8699099a2e2c33980d389fa0e0c708817b028e0c9c08881191c4a09741e9846a8187144c3c087710efe00ac03586d704521a6426680c3028a13a41518f4b0b76034c4888e2501323992069c02b00d61b5c7a585bb054605c426684e9028a1a647128051078e09e41ee809910ad030e28987810ee200ac03586d7099a0064137800714ca138422281d11a3901ae01b870880a31a640f883d309c205140238383070a36040694037882a0144276801906fe1334288877f04f2030c0358037051101ae00c802b03ba00640158171000e030c035826f04b1030e1bf8051099a13b4288877f04f20064015869903c60a240a284e90186122421284d7023a11140238dd907a6071c7fe83b6818713341bf805109da14443bf82790032030c078886683bb12240ee427999da33c427e89591fb209e452840f1899a13b428884fd050e03c442b428789da14443bf8cf109fa25646178fd904f312fc2fa40c3899a014427685110f0a1c143bf8ced00320dfc34c831f0aaa2e2c56186730bee1984144885b028a13a404c822701ae02dc24a80c283c70064015849503b901ae2668051063e2e2c56186730bee12541bf8dd9090605944ea4051803208a4266802b03c608a4035801906fe13f4266851304f201444bb8911050e08d42e380991e9629ec78c811680a31334330805084f308a40358019005605c402f800704b31254612406b803208a4266802b00d6078e24487bf03bb10946ec84d709c21a640a3832702220464222804707a6071c7b782f706d2078c63a8279089501ae00c837f09fa08a4266851300d625dc48880f1846a171c04c81dd07dd01ae114806b0a2600641bf84fd099a014418e80f1204d01463c286f9111e218412c80510b8e02640eec5f7022d01ae28987810e0e006411484cd005605c402f800700d624447a8881e80d7144c3c2870506fe096406b82ef016e02ec0358359051630541d883bd18222aec0ee4289899a13b428887810e0e0a242aa885706c21fb2144c85b14aa1fc2143c86d1222207c277836084ff306c113894684df025c04c880c84b3089c117894283c713840f1424390ce308c4a942298c8a00aa112cddb110907fe26789e283f70bec17f893a83af12444e94089846a075a016c02d011101d6115807483e305143a341e5828e1a4a0f0c2eb072d073e1918d9e83970a9c5a541bf803223c2027c23b009d06be27e8de882870b040a141ad9aa23c6a0cdc3b91651065e16289a8830f0c44189886881e3040426b40d5899e0bfc1bd40d39a52184201bc14501a500ae77280f108ae00dc00c80d50f3e25e40c3802b051a065c18a84ed07fe1eec2888d150add065e4b787cf1221035601b801901e2061c11580d4809b21044a3871513c900de07889bf006e25744b18019120a01340cac7371e3a172c25287d8806f03c44df85090032061c01581191456060c01b831f028e10943c884e309ae185a0c3c0f10a121b04015416f858a2492078c501028e142401581191456060c06080c701e1059e1138099067d03c62748699084a34a4023865f0cce1842067c311044a3ea2028c5c7045218a2015c019019e24bc015822712c100ae00c802b00a2033c497816702de061c28480f0830f13b439b89cc82df00640158051019e142457d80f1006d059e06789bc822f1e047938784819f01440158019019e142423d80d501e302d432682cd192e1c6c0c140df928e24e422e878b0dfa339c49240d5913e035445e89e50f9e27d206ac9450c42251a067c0510056142457d40518032091c049802b0a12035400c80510112091c049802b0a1226fc0c18181019e00dc0788ac312c217e44e540cf965e096405840518032091c049802b0a1200b402880cf01ab060c069cf4b14f613a42ab80470bdd033e2f8889f194e033c4f2862113c50146015850900a21d6c0c14051803200b41238093005614242f88ca70302107c3ca8a0f016206bc1c5837f0f9611dc1fa8c81193a059c6d183eb0ed2034460d8d1b076a014464c40cf819e1ce43e788bd13e5033e26680cf112a0ffc17f89410bf2243a067c9430b862522061c4fd050e0a6a044c07512be08d44824075845e089c496404d920a02644ae404386222c447d48944806f27444b289311e8e2702016c237045608c4485402b805a1054015802d0a121b9c2ff8182805714240c0802b097a00b2015c02d0a1200ac43d84150dc900ae01685090186) (ReplayFast.packedGroup 6 0xf4442803d044a00d4284811b0a25044e336827c806b00ac146803501bf00f44f2406989e2144a01ac4ed006a05c409e403580560a3401e89e501be00ac76b8feb007a00d40ff8069023a0b3a034ced7007a00d40ff884d0056051406f8f4b0bb23fac192823f0d320864175803d02261dfc03485128227173c276815f005500d627680df00563b5c7f5823f007a14443bf8cf119da00d47a585cf02b2221201ac4ed0a221dfc6788ed70032037c30f803d005607dc089877f003200ac01e860d110a33b4678823f064a34ec1f381c1038600d20afccf102bd037e015828d007a279406f816782e213b409ec019007a24e47b1883281bf00ac146803d13ca00f436b84ed01be1dfc67880190c3e00ac0fb813d022722146c18112827b1dfc01e802b110a08fc179411393560c2449140df83fe144203fc4e11ee6403a030c2310e7100f613c802b007a006402f8279008f011c015405f8a0229240f587d11a42032c23884770b323b6c10f40478a02018452482151fe900f601e804700be01fc118873913e101fe00c894680bf00f4266872d054600f4023801901be08dc49f4047807a133402382a300be0bec4db82c51fe61d5c3a684150f6d017e00c8947008f0a8c266803d0e5a11743c586fd0f061c2c3bf8745062a0064015827901be088c02382d70676292420a8fc70202059c0ce813d052e2482023c16f00fd00f6023805f007a13a413c81710d32006428081470a12035e3728a7b1e96155c2f785b11a9d017e01e805f01ae210404c84cd1ec6295425287110ee60f742e389f081af0264266850909da11747b187810f0a1dc438286f9055a20e202fc047007a14240c18019128e0064003802b04f21334284845d0f021c1c3b8893f1026025c45680d707ba0b541e38ac30bee017a06bc5bb08ba1e1438287810e0e13342848097115a053c16a8ac30bee188c06b80db016e04cc17084b11a3a0d64801405f81960b82026c099050e20ec61482351f19011e13c804702e2013404c81951399013600c892e808f00640e884ed009900f613c803d02e2237201ec03d003209e401584cd0a1209fc11f86d71f2208fc0a384e1008e044c7e3403d803213340e884ed00be10543db87810e0e33d401e82591e3a210a0e8c4cd0a221e04383803d0e6e295441f403d83a200f215eced512890a8e13c82918d2e00aa13fc9cf094220b2026c04d13e909e6284818104fe09e42848291054602640ca88908547006442e827f8a12060427784cd0a221e1437c87050f021dc413c84ff0056142439d827f057a00ac00c827909de1334288877f19e2360c0f58924852300dc0bd427f89fe1cec26684ef0a2207ac151427984f20a441b042798f0a1be438287810ee209e4266850905820af400c827f10b90b0613c888b04ff09e400c827f0f021e1437c87050ee2133428488fd128e0af604c82ad8b8e08d41ee80d70c520f1c05b85f705c109fe284811b8efe046c20f4279899a0d342848181099a3b5c3c0827919ea0ab436b84e91a3a16ec3b8814504fe006442e42ad80320b0213cc50903023b5c3bf8cf109de360c3c08771028a0064266802b04f213a436b8d1d0b760ab415e892904ff026413f83dc857b1b5c2748d1d0b9e17647f58699047e0c94277877f19e2051410c82eb02bf1b5c11f83250e92044c3038687057a086c080815e855b1b5c2748d1d0b9e0da201ac1a7034a00d213cced7003209e43c08cf5055a240a13cc02b04f21dfa179c3570e7909e611f83251a760bcc6768cf107ce138c0a28279082a35321b4cfeb047e1dfc6788ced02b30f9c089c6d71f0e1d240d382ce806b10942718d29022605640088035070e3db46f38fcb0c950d3653684ef06990d86266834c869f0b14439434d8a2213b4449434b862a224a178c001003d0ba678e89b485cb295449f42c191223c7442e42ad9e3a251a153ca9b14aa246a151c77f19e2360c4d8429b9536295448c429189de29b2146c4ff0e750a2e164804e8513093c2548f7e850f171c61c427f878e111212cc6a314aa25220f8c4910a760cfa01bc4e90a7100ae01b896b03e200dc015827f04b2132c0ff853913c9096612c8171110a385c4f0427f805600dc13f8f3313c909fe015803703e209640b8827f044b08940eb427f806e22147af8a7284b3134441941f1806e00ac0f881710cc222120bec17d00a507c60f884fd003200dc015825913ca24e413f853113c509fe4f0826f8efa20ca12cc55513c107c60158f33006e27940f88037005609bc015803703e203dc12c426f83ae376c12cc171110907c6015803700323ccc4f289391066026e2768f6280d3376c0eb4037806e01a404d809912f206562668194813701a400c890c80d31334015803700d219840f88f47013605c4448409b805600dc03481f11e8e27bc04d883e83e300644a281f102e21334330885c83e3204c389893e80d301a401581f104533ccc4bd41f180d2006401b84cd09da14443c08cf501e325e478e890c80d3006401b802b1e6601a407881f1082a2b6a0f8c4cd08ba1e04383841502e207c40b3c491126503c6034802b1e6600dc114406982ce00ac79984cd04b2198421280f11126376418f806884b3006401b84cd0a261e143828661082a21747a3822701320cfc43f416780563ccc01b848902ce08a60b885130f02)))) (q (q (ReplayFast.packedGroup 6 0x1234275850f0f161bf4036803d0bad0186030890c80df251413d892480db1234275850f0f161bf458888fe809b0c4415d40038112003c02884cd00560134478902909d6144c3bf87810eee1dc4715808b0d92000c52487d1020219cc23284ab125e02641ee85c71395000e015800f00a202240268e2b11e240a404586c9005a000c2fb86150c1e1a0c2dd83ef11b5000e015800f00a202240268e2b11e240a404586c9005a144c3c087710efe1ddc27584cd164219cc048809903e23d7417780b700de01b443d810108ca12ac21183dd07b2171c2e4836312be1d7405c800281230224026892e811713ac059404d80a205c400780510a0e14c4266800f00a20224047848d09d614343c08f330056024402680cb1a4229243e8835706b22c5410f82eb0b662e3a026c00f1e66022404784eb099a1234286878119ea001c2f8808b1ec63c74026408b99ea1c1c07882bd0115030e11a892e810f009404381c7113621ea048c5f1000e33d438384cd031e04f439b81dc811f00ac47840898122022426681bf091a13ac286800f00a20cd4061811709d239ac04786150c1e1afc08d8edf11321c5c3af411b8f061c2c3c087710c9a13a46c084b70b1e067c2dd875f011a109c0cb83da811f2dec0df848d099a13ac286877f0e8a2c8404782d106c9023e339808e822f1424044818281870144044803d1c55024604481bf00a2003c015850901221b9c05885f716f627344b084cd091a13ac28687850df216e44e54091899a06fc24684eb0a1a1dfc3a283350a1238ac305862d0bc619cc01e808f92c206fc4d189870216023a044c00f00a2059c0288171001e3ccc1dd40518a1206040078509033a05bc266802b11e21234275850d0f0233d43b8877f0eee046c00785030112064402880c30122186c3e88673037a217c04c8235022d06f6275873710b9030e0288503099a1234275850d0f0a1be43c087710efe1ddc194822f0c5217dc36386730186217c04c811787ba045c255837508c1030e7a3885c8113133424684eb0a1a1e0439a838d05ba0b5406180891b0e2512061c78119ea030c49f411b801e046c284819d8a5a05ea08dc00f033a046c72b804e8237003c76b8f33033a214426681bf091a13ac286878119ea1dfc6788aed071a0b544bc84cd1b0e1a94121865d0235067676b8145001e0ca434d802b033a06ec11d84b30c361d643e8419d9e66067444884cd037e1234275850d0f0233d44458adf0f5d067626681bf091a13ac286877f19e22bb41c682d512f2361c4ba419786ba114a0cac25101f610bc58e418d810e063209dc0eb01f203cc09d81010315063e1538a9b03f227da0c6c535164105be799800e82cf141c298414f8a0614c203bc69b15d206f41978251028e2e8c0c7818d1606043c590807710f5046e197869b04a2051417b81bd17460b2472d86ed1a4614a40318d5a801f003c48040c5858e15ea007c02b001e031408d84cd11e21eec33b814f11a9057e15f8364829f0ce428480850301046e1af800e818b003c22e878b0dfa082c46440b3925e1e1c4e6401f803e1a742ed85d10c0638c200fc23d03760cb40a285a703de0ee404e801f05ee085c06280b2807b2f243988165018e030414c8d291d89003e46e8901007a003a089c6770ef1024642b873710d500f60b8802b11e2133402f8850801f00f4048800f100e1334276848d0a1e1dfc67689ff1ec6249424684cd09da143c7b187810e0e053c075853f0226246201ec091001e00ac01e811a827b013440a411b801e20fc27687371025022e0f18812807b1334276848d0a1e1dfc67689ff09a63d8c01e8926801f022c76b8327028e00ac00781bb096a037e06586e91491035e1ef854504b6069c3af400f8122003c276848d099a142c3bf8ced13fe035c4d8855512a9035e048800f0116133406b88390aaa207206bc4ed091a133428587810e0e053c29f80eb022626542aa894c81170244276848d099a142c3bf8ced13fe003c76b808b01be046c06b882a823708ec27684cd0a161dfc67689ff0f0226c42e1811a81bf133406f84d3136615544ab40df9362155440c408b8122003c04580de823733d427684cd0d4e0b5435e85f70db5022e145808b101213b441187291071037e048800f09da1234266850b01be20742aa89ef0e7e20e206fc7810e0e1dfc67684ed115a134c16a86bd13de17e44bc400fa022024400784ed091a1334285877f19da27fc41480d78efe33b44ff84d31369022e24684cd09a6022a007c0911dae0c9c403824109da1234266850b0f021dfc6768707115a053c26982d501d61aec04586730592094414f800f056e16741414091805606fc27688371ec624f202fc3210719011e4ff8872807b133401e828f0f021c1c52a829b105a02444a2403d8e5627a201bc31d071900ae01b802b0032037c023803d0d92017a01ec037008e13a434c80df0a0200640a280350a12035c01e813d0236065c06f802b003224e41188a49082a04040eb844113a5011e06f80190056057c02f815f008e037a0afc03d027a00640fd811b13c626a449c89e50462133c187867c82b30c4c2e0413d806a00f44de411b8522037e2848035030100de7158035805600d401b811b0032017c06f411b82ce00de01e88850236006401a803d09de3b5c4f0893913ca33ec01b89e28237) (q (ReplayFast.packedGroup 6 0x2432043c50902f6021c49b8b6b01520d642da40879a7e19b405a856d01f60d5c14040779dca007600e894d003a01dc0218087033a031c0588171037e031c289878112f62074028895504a20b240a8833312f1031e2468970816305c428987810e0e20747b3890c810f010c0ce88f102e202c4267800f0f021c1c67a8087103902c6283829312f101de00e807712c100fe33b8980803b00fc00e80f50162010c0738433133606fc0218433018e1e0467a8707010e208a063c00f051e133c41240b18086139c0548b6b003223c42468507066a1a6c0a383cb09922f2401e840d086210d42a68b3104260fc46c68a44807f031c021801d01ea141c0a38e2b052602c435c88f109d6123401f80d2816303d40638f331c5500fe27584cf001e1e043838cf5016219740938cfd0d4627dc075808d007d049e4078cfb104103d600e8125018e26744ca855509a2208a076c1711315039e00e8077130d034e4128f651235031e00e807702e2261a058c1c519f2203a04dc127026604b461f4035979a2f9c0948bc2804b12fc04d401d804a007401a80430a0e0a4c47f4035899e007401a8043037e1234275850f0f021c1c67a808701620092060c437197502c60b88806810f1a8c67e8cf913ee0234075865d007f16ec0c74035804a00d400e81710d9a00fc478848d018e12340b880430c5a141c34d8147099e003c3c0870719ea32ec0f280c10d4627dc046874a806b0074012869b028e02c4507860f010e0b2401a4087803a00943168335048900d604386350069031e13b81968183204c0be88388137137c1b38452810f160c19a8147010d009600e80250a1206440c14025808614240c1803f010a0092045ca45081a3172012c5070796051c34d84e7099234fc19a80250182031c04540258a0e0cd40a3887b1136039c7cb8e930c1e18540e38025169e178c2b681a0807f1a6c0b3401d803a01dc069803f0136034c07680430d623f5c2dd8485107103b60b880d3813614240b780428137026c0698e2b024a0624478805101da133c04289a481db15544e540d3939e026e092803f028e05c4021809b01771ae4478409b891a2edc040c55f107100fe0b88840803b010c208819d013606740d8801d11e228f43c087071ece19b46858946803b13440ce81b111e228f43c0870719ea03d447e87850e0a13ac28283d50282051c4fa869506161a8c67e86a50d4e023400e80eb01da19742dd85bd081a3f4c010836f06da10b465d854d01a610842568081079202ec171803f0de502ee11789350de602ec347409b81360c7c26881bd0cda342c478848d10a617e449f41bd863e13b426888f10362214c5c5850f0bf617f42fc86750f0233d44f7830b01ba150c35241b1891a23c20cec1470d7103d6275848d1ec9000e001899281a722a407a80e71ccd01de06980771299063e0f28fd282df19b405a85dd0dc901de0ce80d30672051c2848979099e0bfc0b783350c5a178c37389750eca02c42fb861519ee17144868019037e00942758d7d0a220c3c3c0878b12aa33d437e80771b660d1432e82bf173905be069897905fe133c4bd84ed062a17cc4ba81258822010a069c18f01a60c44021812510461044362899512322ff43ab874d0361049626882fd19d210e448c816f0ead034e0c780d3037e08ac1888d7d1335034e0c78339024a10e43ab874d0ea233d406989910363047c206898c831f063c0cec04306be3f5c1f68b1c832f25147b3883e831f0d7c0c7822b0622062447884eb032e133c17f83a0832f23c404289f507c618b4246857b13dd06465728042831f0624478822b062202146be818d80a226d20c4c1ab005505be3a6800f037d059e80c8042823f1244289403980720dca032c065023d044e2f286690b1d01b6089860f0c2a1afc03640f189c203c209ec71f0409046e3578d1d0aae151a08bc74f094e3592019c4e91e5200ca08ac2eb04aa0e8a036c4e100da1e62089c503065e1b1c80d84e10d663984036407f884a01fa06bd00f0baa1d22051c30b036100260098f350aae1b6426d8699064a08ec0dd8fe7014612d4318817704e6184c06b825d0012404c3d5410b87e611ca078c6b31fae3f92067c1bb06561dd205cc65b02da0eba059c0bd0bee0b62057c49d0b3d02460a284b2811734240c681c68113152c0c4406f846202ba036c6630cd21582028c48d09da0c6c33b8051093e40fa030c74d144501464ff810b0225010e00188ec803f08f419681470376007a007c4eb0549000e0368051022e003c0218a6b099a00ac001833911e21234275850f0efe1ddc281806f00c229243e8861b01960404339846708ca0dd4210840b07a60f440448565033e1e5c125821e81131f4452481150b222c0c1b88669070d0186030897480df01b40218117099a00ac00188f1091a13ac287878b0dfa0c44067822b0576339c48c8195124901b6007805116f6045c0218a6b0056000c266833911e21234275850f0f161bf43b28345057e00f41b2864c8087133401580030672003c478848d09d6143c3c586fd0f0233d4284806d00de1b9c690802d008603c2037c06d00060ce40078051066a14242f184cd005623c424684eb0a1e1e2c37e878119ea18b40908dd301a60b1c15d83450622088c0788fc714920ac4174806e80db000c0078051099a045c5bd802b11e2) (ReplayFast.packedGroup 6 0x9ac3538345030a16ec11181f4804b00dc2848183004a010c2d680c8804b01dc0c480c90a0e033418284cf00ee010c01b869b0a1223c4275848d001e1dfc3c087830f161ddc67a870b0dfa1a9c35285bb0cba03441638109068a0394041867309ce051409d80250992108421484650202062c05580a516fe126a072c7650462243420d8b6b12d203ac15a40d180863f4401b88f1091a010c27383cb03ca10341f889b9082202340548071005a0bba066c043019a22440688037139a0be4163831106821d5c3a68043023e10344ed40d19fa225e2066c037139a0be428484ef074a05644f486c11369032601b8ee480ef38ac01bc077006e01f67e8804280ef00dc7ed807d006e01dc021407d819223c4021807d1dad032606484eb11fe33ec45340c99e6623e203bc1bb04761a6c28182f50fa2186c06485450ad2158c660820f0bce173201bc0370a92010a01bc043006e051c05d8037003a01dc18284cf008605c47998455001e1e043c28cf50e0a1a9c2dd8839103a08bc26f83cb03ca10341f88761105d01de0218037028e01dc05d4079881a034203bc03702e2007422a883e806f00dc04380771336133c330886e806f01e400c88f109d6010c34d80cd060a00dc0a28b6b0152139c22385bb0241033600c88f1091a144c3bf8cf1112209c44bc407980863ccc34d8079028a039407b80cd02fa046e24680ba81ef133c0a2804312ea222c07b86351dc5039603b80431e6627bc448894512f213bc11a834900e210340724079823601e4066877d0c4e1fca066c85d019a243203cc89100f219844bc411b9e6627bc01b88f1023617dc2df87c70ce6222c0ab89b0823724fc4ba811b111500de2678455006d0486281901e8237089c08d40fb81f618e208dc271017a0c7409e4115847a16aa087c40d10610426163831101a900de3f98037103904162ef80f080db1384036811a81f740b407d40898a0a0222067c149019d040e0a385d280ef097c03b40ff8d6e347207ec22d037103ee17587528113051c2a640238046022207acf630fd9039e44984ed1ec61fca04fc4eb013d039643e898d13b2276c1808526808f224c0238886817321d467d8878816301ac09089171236133c2f940ab89be113c228842906de062a04fc48b0161014e4e380531385026e339824c8107141c2db8a0e80f3133c268883e80d701ac28481810106097c03b804300d61424027823b00f205ea041c0430156026c041848d011f06ac47840838136050405c84cf01ca13bc287878119ea1dfc678809b09ce0514041825f00ee08fc0358509163a03ec35c88f1001a0e3454f88a905aa02dc04f86a50cba106c24d844f08a2109c1b68603011d039604d81410106097c03b832500d6039416f889281cb026c0a2806b0d6a049c35c88868173020c05c809b0282097c03b806b0a120394368828d11e20034246810918da106c24d40e5828a1ac407a80ba81a312444ed40b981061ac40358890815701ac772408380861424035817b163a03ec0c0808301560d4c7d0825102061ae4006840d00f600d2055c50900d605ec07d80ab036234947cd40ab810614240358181053e05ec07d81030d720034206849b00f60f5a041c50900d605ec12f807703020c94081812306ae0d6405586dd163a34fc281861b197610a40f08082815734fc07d866d0ada0a0204dc06b1dad023e613821b03523bda042c65b017205b40b0810480f306ec03c4035813600d2035c0430822097c03b80cb00860214035817115ca092a035c25f00ee29240558251022a0214047825f00ee0cc40a3850902d2060c11d8353091a01ac7d081db0472073c1428443171101ae0a3833104a2387c05a80e7021e03f41b7806b1df617b40008d59197502ae04784571d16226c2cb8115010a097c03b8509030608ec055848d01a2103424d40d18f2630d2042c0ff04be01dc524808f08ae142412f807701a205c41988147174a021416880e503c23e7c70f821702a20872068ce2b04be01dc065804304be01dc198811506b6051c06881bb0336179c5a783a281a3045412f8077053e023c52484571d16226c2cb80ab01a10456021825f00ee142408a8fd10dc9045612f80771492059408a41238d361a6436e411586ae097c03b83310a12013c091887b0dba0d647c98fd70ada0452091c25f00ee013c0a38509024609447c986dd1dba08441ac90331641048e047845704be01dc027816b0246018c1ac804f0662142410b82eb1f26059a072c2eb01c9023e047819d11e1059e7e886dc82a32d3c6ce40ff84be032c03b40e783820f3a063c3ab179501de0738077010e007424680c7063a3d7c51340f5831a27d2063c0430a1203d40b382c904a2010c07f86b10282031c00788910f0205443f9416781fe3ccc09340ff8086142407a80ff0a1205ec0a0c2c91f8103fe07f812790e6014444940ff81fe049c0218ae51dad049e267800f0f0233d4445805310b903fe78a889081eb2b940bd40e781ce23c2015c03b0055039e00e81891dad034e35c802a818f133c26887f48163133c37b8052810f253400e8077008614240bd80870d6221a44bc84cf0162243412081bf0bc22c647ba805f12f502c63588979099e02c44aa82510592031c3e98724818f0c8c3c482288163133c07f408780863b5c043886912ea25e42778cfb15ca))) (q (q (ReplayFast.packedGroup 6 0x27c4528888a803f007c0c1406f8ae63a0a035c49316b501a626c8e2480c324e413789e280bf31b43b78c4c80ab30240f94051862634b45134045808a2372026c459195d011616288d4808715743234041820e09d408b8142807f00fc0638139026e2eea01fcbc718c204d461d403d845e0d22001c003117100ee00188f6806f000c4f64033860e053200ec5bb0bb6010400e40198032030c4e5402b8006228a012c00311b1006611b8231127d004600188f4801f13cc1be400380d60494015801109da00ec00780031ec6245a001c00f0076000c015877d1231003e01d8003001e00f2008c03d000600ac0198025104e26643be891d001f06fc2468044800700ac019800f0a1200ec268803d006e13b401f80031ec6246c0df8019143e01440088870807f00dc276803b005600fc7b18918807f00f401b84ed007613440158033001e14240df823b008601542f4848d007e3434287903f011a094a01bc02b006d00ee015803310450046065814701be07640818011130500ae015805f091200ec268806909da010c24688f109be109403c80a30c7d00ee019804309221034417402b80be00ec0268069091a13b40df802b01010136019848d037e010c41b8813060212444178829049e0b0c0308741009900ee34c805f091201bc2768075037e01f402184e5010215b401d40819ec611a203ec0750d32017c244803309c2010c2b688370077109401d8147023214042648df5079a1a1c33f4075891a017a037c05f00d3009456d840d0085011600781bf04761c9c51e4011837601140d38381075a0042030c025008633c41f48813106e0674073405f80be13b41d48033100d017e21e80250066210202ac6990bd200460bd8147065606ec10682f7014e028412b8b990902004201ec0331c5500ee76b80338086104402181450236017c01d80550086003c01e8379062a13b401980b10af2164a01ec05f00760ce402a803300d6010c00781bf0976014401e897f062e260a02fc043028a02ec02a817100be01442768055006601ac021800f130a25f4030891319f60de44c44061807a015202fc055006601ac01280ec80ab00ec0218145017601ac019857510dd00ee019806b006f00944ce40338086104402181450d7200cc16388f109d6123401b831501aa00ec02a89ee8077010c00783790b1200ca01bc48d09d600cc1638025007601544f98037052a01bc4a14055891a0314019403b80660b1c01d848d00aa010c1bc800e80ab00942bd888e80a708dc47e403b82b600ce02181450d7200cc01d817111e215d4428404d9a4a3f847dc403b824a010c0a2811b00761a841828033099e13b40358043028a003c28780dd0f0216ec67a805300aa1ae40264055806613b401d86a1001e010c035830501ba16ec267850f00a61dfc3bb858100be01540a283cb081a0084065850514923f3465d87030202108423183750816184c1b68d59014a16444cf89a1013e247a02ac0b910b1014e27381bb01522f240f983cb01d10136029892a80772734021800f06f23b92019c025120100b605484bb0bd2083200ec1bb06561a74301823d03760cac34e8115034e0bc42e881ee801f049401d800f028e00cc2768043005a1ae400e81bf10363d8c484401d807600b4007801d08aa1fea016c02500860f2c019803b0a0a007412f81470a1205c406988f10b02123402686e300aa00b41238b2f194610c421d8c47195609a40c94055807605c40a380d311e2003c00e803d129e00dc4ab404d8076010c0b8814701a623c42468033003a160400785090d321b14131802d048e103404485130f0a1e2c38286fd0416256c4a7833f065a0234777819f0936022a019c03b001e051c0128977009a01840198042809b00740a38025008605c44b282c70af61234019c6b912e5003e0218411008600ec0a386b90362144c01d803302e2003c00e877f0f0233b43838ad5010100ce01d8043028e00cc35c8a2311e100ce021803b001e00743bf878b19da1bf410584110abe272a007c03b0086051c05d8025008600ec026832700d200740198305099e1a8422a848d001e1e043c28cf50e0a1a9c2dd810f00aa104441e405580e20094021840d0042137c1e58505028e08bc19f868f011a02dc1f88eef06de0f946c78a4500aa2ffa034c03b02e2013601d801d0066009402181470d7223c4275848d0212273a019c03b006605c40128043003a051c35c89eb004a11544204033824a14240c180430076051c05d803b003a0094246803313a203144f94033891a1a6401280430076007412f81470a0a0f2c362803300ea091c20685130f0a1e0c3c587050e161bf402689bb00e20cfc046819f01d60304218813f194209946394061810e009422a881e80770494030803b1115018603484ed00c206fc01d807d010603d442b4083804a155426880e70fd501f6030807c80d301840df8043007600944448861035600943fb84d100d2103408840618076020c0308868810700ec012889280c3157c03087e6807714240bd803b00fb023c021403b8aea00ec012897a8077010c138807d1c2e33c43bf851300763b8a03ec27119e21dfc021866109a2288c0478025023e043a012c025019201f400e40778fa2186c07d4037899e13ac17c8043058e12340078b6b015203543c0878b01d60b6c3a18cf50dfa) (ReplayFast.packedGroup 6 0x30dc66c8c8519b6313c025878d05cd005e00a808d17de28a400b8c03004701541f98d60802f02745fd8a29002a008c00b80850171008e32780cb145200546a18bcf00462f04051c05507e610d204ec035180d02360248077005a335a044c9cf0a2e21da042c0290215020644587f3054221da017c05900520202008c02f002101ce226801080d301a4008406f83460042004c009002101ae367801080cf074c0084065840e0042031c3c30021017e236801080bb07f400840138026004202dcf350021016627b801080af125c008405589f20042026c6cb0021010e3698010807f05d4008402d8a4a0042014c51d0021009e26e8010803f136c008401b802213740a28173037602c400d801f004e3ec40148c1f015a00b4195825705ee130414e859500222a7450a81351672148c5a4402d80220b2c00680648053009c1018d28804f004401380b10036069432682cb00c6019c00f8173028a1484478804300ae0132013c0110036016403180b1034a0b2c0b98c1f005a009a00fc011003602c40b984dd0052307c1308e99003e069403182cb0a42009a00fc011015a1ec42158521003d00a6008801b0052019c031842500d500a600880f309ee006c058817309ba05147d880ad005201546e282091ad60044014803f03960f0a02ac0f9019100fe16981bb096a0bdc000876d0dbe16545a44029802206ec69a858b1c4e06cc19582af05521a1425a80010eda008436f849700b5009e71f803e8037004400d80b1059a19340248029004e06ec0b9805d0f5a016c5f38cb7194a37840068cb1011e106471f841d00a9017603e8011003602c416680490052009c0b981450dbe13ec259805d007e038c3e8405d842600347fe817f1a65016e72a83910272310a02bc0e3096501161eb80451d722f32022c135025e30fa01ac523002100b629180348053284c0084027804e006c014802c8063124c0084029802213dc014807b00e6125c02b402d802200a405882cd0c9a081c0b9807b00e6016c24c8042804f01240088031003602c4166864d005a081c0b98027008723c4006868d0099009e00886d5008614bc0134043802202142098042806300442098011003602c4166864d005a1b5434c84dd028a010c02e8031008a1484044807117c602845f0405d8022010c2bf80490a4a028a021c0111792010a024c5210021006e008805f019e0cac0a281bb096a02c40b9804900de307c056805d0b0a07a4292801a80df004402f80b1019e05140dd832b0d3a05cc5e481130332004436a81bb1c7e01ba024c01109ba2974008805f0daa02c4067814503760cac34e811303320124037c1ad0151012600880d10022017c05882d30572033c0a281bb06561a7426e8c1f015a01bc3d982210092146c29180571cf901be0088c1f00cb1484061405f8656034c0088065016216541698c1f013a1374130814500be01bc399864880df00440328c1f028a02c426e8261013a0b4c2ca805f09660234066803f0f6601ba066c33d0021023600882ab0a4a293202fc01103760cac34e86df1896017c0668d5717ce148404640cd86560ae401a86890f66033202fc01118961ccc6338035025601ec24b805e81a7183408a4085878a0212068c0b102e638fa032c0f900c903362c1822080cb0194065c40f002103260dd8d4b1a19019600880b105a605140dd832b0d3a05cc71f80c900ca0ae415982570c7600440588583019a09241aa902501950336008858317423a7c2ac80cb8aee39f469086888193045430185db0b4d0196008832b018e16a401085210022038474e80b102e638fc0dd814500aa0194543808504420fd428c843480ab004426e814509ee10941c78054818f104c00840059b32001476140c580e2036a05fc6d90021028e05f80c503aa028c66940c580ee029466240bf817e2ffa060c31913f501f620b801080a70f8421a404587f2211201dcd85136100de6908960805702d448c4025939624bc2e389bc803f13dc68c859903cd007625382888007237411888a70006383c2b84003846e007c00e8571028e000c111801911f606ec0b986991e2603c4402804500a617a418a807c803f00742b882230056009401d81bb046e041401b401d91ba15c40018237003a00ac00f8036803b08c42b88003044603041968147018a229c0dd8173100e072400e88c8818b1024480401d9a022d3c00e83b88007031420980028187055401f40038056000c0dd8223018503160628417018103160628223000600ac6ff841e818b088c2078003005606ec061cfb70301030647c823711b902fe60080a117e102ee5ff8c0101162fda053c765014d02e604f88f0810f05cc008402f805e0dcc2958086809b18dc0268cad08be32d2026c45b009902c60bb8010815727844ba89f1111620e437f89ee81531d7c12440a791b608bc45840a58736239a051c39d11cd02861cc88e6813f123c473408f872a239a045c39311cd01de1cf88e680df0bb403b404b809601ba01cc553007101c603888e68113318c659812f17c900fe0458089007d02360998e12808b01146808594811700fc2c6812b025e2ef2044c129026204b45df40439ca6010c1b9408780b60fcc0348388803b06ec2ed801d017e0e8a042c08511cd020e117896681031094604407d82a6278203cc4f50c5500ae015802480eb)) (q (ReplayFast.packedGroup 6 0x1e405e89e5004225aa003c001067205e400080050626004403d81df001208dc00389b507c62514312807919ce02dc05e89f50e9e25e43e8861b0e8a026c0484007800200141898011001201ec11b8007124a189403c80bd128e01944864007800e0474002800100f608dc478815f00a1001e000800500f6002411b83390c9a006c028800711e200c44bd89b700822672002c009000201ec11b8339110a21cc00f800f061e1fcc0ef8011112221741a78ce70e9e1d443aa87430df20014166886f00360234005805d009a19747a5826d03d21a02005c86910e621bc127800105f233b434c814500f608dc19c804711260cdc37582010bf200743398629036e16ec26182f71e96163c0258653006a3fb425c4005800201ec11b800910e6221400787f319ce1d5437c874f19da0c3c0ef889100222174002811d008d0016000807b046e0174026866b201e16ec2ea86290bee073401c800d00090026000807b046e0ce400482510016221400787f300262244011826710ba061c04880168027002c442800f0fe60654004400f80f6000415087130029002e000831311da01ec0ef8009067219940bc400980020ce4009809d0012000403d82370032264417c90350e9e33c4189800b12d602f4007815d11e204043428062803300040048313002601ec11b82a103be00944cd883f003600644bc402580020ce40bc801300da01ec0048001046e006c003899d12f6006616380bd00b21bea003c001062601ec70b894d0576001c3a740098026000403d82370672221443782f90032224403680170012224c1a1801b0eaa21a437c85f90c5216ec0168f4a8033000403d823704ce1c4c0c3801b0fe5004e0008013110a21743e78011002b2244186806f002d004e009893913220004189807b17fa1d3c67881b5058e001c47889e500fe07ac4f180fd12d5004e000831300f608dc0ef80111232251417c83430e9e004c03389468027001c000401180f60124000400980fa0202003ccf1002a06d47ec803500ae23c2000c0cb00fa00044f080191116004441c802513e2009c003897514e61c64383846f00ee2652003c07d0032000400888391116278401280270026016c2ab80bf13e2025c192800900a6001c2f7870d14ca070c70f8cf119da401428b80750396017c4f3402780fa000400c89f113c2222c008883913de02ac38a87e3127d009603e814f008601ac4f789751daa02f418e870d19e2289c060803b11e100660bc801180fa000405889ca80030004058801110ed005667886a90a2e23c2008c07d000202c406589bd0022009c00c892f004a02640108961002a02f418e80ae804f01f400080b1002200ac036804d00ca268c01b80a701821c7438280c7004d00ae03e80010162032c4de8011139a031c0388021014e258405e803d05b2036427985f70e0223c43e38cf10182268a010c02d1a41005603e80a702c62582008c0010162004406589bc802301f400080b1139e385c4b083d5002200942e1802b1399004603e83d5000202c44e78e1712c2051402286df0066031c0108011010a37846c7800d005e0052022c0010162273c70b8961005600ce063807d000202c449780990032273c062870119e2022404588f080571a64058801b010a268c086811d11e100060bc802b0002053c02d8073001216ec019800b008a210470b881c8017002c4f2404580b616ec0048083117500ce3f98893110a1ee4434400180021fcc4488713011d0006015817901960002005ce1712d5000647f835100aa20cc000884100d6010c6b980b31039000603e88331c2e207419281bb047633bc69d80930fa62b7c411804f051600040cd800b0f521f5c5a9402b82f200ac02280cb00c21c4c4a282350b8e00ca022c83f102608d42e280cb006701f41a380070be2128a015c09f100e02fc0198069008a0c0c015406980fa053c4a3832100b6004c2ab80bf0e1a33c40658a27068e001c2f7893d14ca0f442224045915a032c49c4033860e08d404a8069008a00cc07780cb00ee2642022c235008a1c4204fc7f310ba0c1c11a8069011f032c4424085828a0212013c07101b1007e013801f11221c4c3f9405f8ce6017c00840859a02006a03fc04d1b0900c602a84250062007c026808500fe14cc07f814a811700c4354402f806200ba042c04d01ad01fe018807e80f701f447c400980e60022011c02310ed01de05f80b480af040402b801080d3145402cc0c700e1012604c823317fa1d54022c7050053031c062402391221f3c442401180f601240348021000a004404f812f11e202ec51b8059010a37d2008c07117fd001606580c7008a00146378ad115a60284045807718d231ac0088bcc800b00141e080550092008a002c049018e2f345688ad318da02940478c6918d6001401481ae808b0124636402380f62b445698c6d179a029403b8c6918de008c0224037817a00da04ec01b02f102360168c9680d301f42d4405385ca2782025c055099100e62d28720802f0c4c1a54001847606ec0f68001041a16ec1928b2d009d005600a8017009200b4668808f19ad008e0298038802b005400bc02d180d00560168015014a012466b40158196005c00a8b8d16b2154c7914015802e023403480150046350c1fe83fb14ee0014051804a80d300541f98068811b00b4664404b98ee) (ReplayFast.packedGroup 1 0x10006021c4034003819623b4000803f000600146b787110e0a025c0144005800200fc46e40018196000403d82370012001400389a90c4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26395 : (runProg 6 (evenMask 217) (s26395,get4 s26395 0) p26395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h94 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4301 u20 20) u60 60) u84 84) u124 124)
  have u81 := (R (R (R (R Z4302 u20 20) u60 60) u84 84) u124 124)
  have u33 := (R (R (R (R Z4303 u20 20) u60 60) u84 84) u124 124)
  have u97 := (R (R (R (R Z4304 u20 20) u60 60) u84 84) u124 124)
  have u8 := (R (R (R (R (R Z4796 u20 20) u60 60) u72 72) u84 84) u124 124)
  have good : Claims4 f s26395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5079 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1161,Z5964,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z6873 u64 64),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u1 Z201 1),Z5276,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1353,Z6144,Z1353,Z1353⟩,⟨Z2238,(R Z7577 u64 64),Z2238,Z2238⟩,Z3042⟩,⟨⟨Z512,(R (R (R (R Z5416 u20 20) u60 60) u84 84) u124 124),Z512,Z512⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2421 109),Z3392⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5595 u60 60) u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1800,Z6636,Z1800,Z1800⟩,(R u113 Z2605 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5123,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1200,Z6004,Z1200,Z1200⟩,⟨Z2083,Z7017,Z2083,Z2083⟩,Z2841⟩,⟨⟨Z283,(R (R Z5321 u20 20) u84 84),Z283,Z283⟩,⟨Z1394,Z6200,Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z7670,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3158⟩,⟨⟨(R Z561 u76 76),Z5444,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1569 29),Z6474,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u104 (R u80 Z2479 80) 104),Z3488⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5659,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u104 Z1845 104),Z6682,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z2675 u124 124),Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5191 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1242,Z6046,Z1242,Z1242⟩,⟨(R u106 Z2177 106),Z7227,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u104 Z2882 104)⟩,⟨⟨(R u103 Z341 103),(R (R Z5340 u20 20) u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1414,Z6268,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z7748,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3258⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5504,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6518,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2526 49),Z3563⟩,⟨⟨(R u93 Z1082 93),Z5724,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1863 104),Z6759,(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2743,Z3843⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5221,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1316,Z6086,Z1316,Z1316⟩,⟨Z2210,Z7346,Z2210,Z2210⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5376 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),Z6368,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7846,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R Z747 u16 16),(R (R Z5539 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1735 u33 33),Z6564,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2558 113),Z3635⟩,⟨⟨Z1128,(R (R Z5811 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u104 Z1951 104),Z6829,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2776,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5086 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1179,Z5976,Z1179,Z1179⟩,⟨(R u103 Z2022 103),Z6894,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u65 Z233 65),Z5302,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1358 u94 94),Z6152,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2242,Z7633,Z2242,Z2242⟩,(R Z3046 u124 124)⟩,⟨⟨(R u12 Z519 12),Z5425,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1509 29),Z6440,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2435,Z3399⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5606,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1815 u97 97),(R Z6652 u64 64),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2615 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5135 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1205,Z6012,Z1205,Z1205⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z7030 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨Z293,(R (R Z5325 u20 20) u84 84),Z293,Z293⟩,⟨Z1401,Z6214,Z1401,Z1401⟩,⟨(R u45 Z2305 45),(R Z7684 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3183⟩,⟨⟨(R u12 Z568 12),Z5453,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1583 93),Z6486,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3495⟩,⟨⟨Z981,(R (R Z5677 u60 60) u124 124),Z981,Z981⟩,⟨(R u104 Z1851 104),Z6692,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R (R Z2679 u84 84) u124 124),Z3813⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5195 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6054,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u106 Z2182 106),Z7241,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u104 Z2886 104)⟩,⟨⟨(R u103 Z345 103),(R (R (R (R Z5349 u20 20) u60 60) u84 84) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1440,Z6280,Z1440,Z1440⟩,⟨(R u109 Z2328 109),(R Z7762 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3292⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5508,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1637,(R Z6532 u64 64),Z1637,Z1637⟩,(R u49 Z2530 49),Z3589⟩,⟨⟨Z1095,Z5742,Z1095,Z1095⟩,⟨(R (R Z1894 u33 33) u39 39),Z6770,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2753,Z3854⟩⟩,⟨⟨⟨Z139,(R (R Z5232 u60 60) u124 124),Z139,Z139⟩,⟨Z1327,Z6102,Z1327,Z1327⟩,⟨Z2217,(R Z7361 u64 64),Z2217,Z2217⟩,(R u106 Z2989 106)⟩,⟨⟨Z455,(R (R Z5380 u20 20) u84 84),Z455,Z455⟩,⟨(R u93 Z1492 93),Z6382,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2365 109),Z3317⟩,⟨⟨(R u80 Z757 80),(R (R Z5548 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u106 Z1753 106),Z6580,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u49 Z2577 49),Z3644⟩,⟨⟨Z1137,(R (R Z5860 u60 60) u124 124),Z1137,Z1137⟩,⟨(R u104 Z1963 104),Z6839,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2780,(R (R Z5057 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5092,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1187,Z5984,Z1187,Z1187⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6972,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z2828⟩,⟨⟨(R u8 Z250 8),(R (R Z5310 u60 60) u124 124),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1369,Z6164,Z1369,Z1369⟩,⟨(R u12 Z2260 12),Z7639,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3050 u124 124)⟩,⟨⟨Z551,Z5430,Z551,Z551⟩,⟨(R u29 Z1555 29),Z6454,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3455⟩,⟨⟨Z929,(R (R Z5622 u60 60) u124 124),Z929,Z929⟩,⟨Z1822,Z6660,Z1822,Z1822⟩,Z2628,Z3769⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5156,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1215 8),Z6020,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u106 Z2166 106),Z7112,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u104 Z2872 104)⟩,⟨⟨(R Z297 u72 72),(R (R Z5329 u20 20) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1406,(R Z6232 u64 64),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z7704 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u12 Z575 12),Z5463,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1593 93),Z6494,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2511 113),Z3505⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5702 u60 60) u124 124),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u104 Z1855 104),(R Z6712 u64 64),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u113 Z2713 113),Z3821⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5205 u20 20) u60 60) u84 84) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z6066,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2186 106),Z7285,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z356 8),(R (R Z5357 u20 20) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z6290 u64 64),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2333 45),(R Z7790 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3299⟩,⟨⟨(R Z694 u16 16),Z5526,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u80 Z1642 80),Z6544,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2550 113),Z3615⟩,⟨⟨Z1114,Z5752,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6809,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2764,Z3868⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z5245,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1336,Z6120,Z1336,Z1336⟩,⟨Z2225,Z7390,Z2225,Z2225⟩,(R Z2994 u124 124)⟩,⟨⟨Z491,(R (R (R (R Z5405 u20 20) u60 60) u84 84) u124 124),Z491,Z491⟩,⟨(R u93 Z1496 93),(R Z6400 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2394 45),Z3325⟩,⟨⟨(R u80 Z806 80),(R (R Z5574 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u106 Z1758 106),Z6588,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u49 Z2587 49),Z3672⟩,⟨⟨(R Z1145 u94 94),(R (R Z5870 u60 60) u124 124),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1975,(R Z6847 u64 64),Z1975,Z1975⟩,Z2784,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5103,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,Z5992,Z1196,Z1196⟩,⟨(R u104 Z2067 104),Z6977,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u8 Z263 8),(R (R Z5315 u20 20) u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1382,Z6184,Z1382,Z1382⟩,⟨(R u106 Z2279 106),(R Z7651 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z557,(R (R Z5440 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1565 29),Z6466,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u104 (R u80 Z2470 80) 104),Z3462⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5649,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1832,Z6674,Z1832,Z1832⟩,(R Z2651 u20 20),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5187 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1223 u20 20),(R Z6028 u64 64),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u106 Z2173 106),Z7165,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2877⟩,⟨⟨(R u8 Z303 8),(R (R Z5335 u20 20) u84 84),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1410,Z6252,Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z7725,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u12 Z585 12),(R (R Z5478 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1606,Z6508,Z1606,Z1606⟩,Z2522,Z3534⟩,⟨⟨(R u29 Z1044 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,(R Z6747 u64 64),Z1859,Z1859⟩,Z2731,Z3826⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5211,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),Z6078,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z7336,Z2197,Z2197⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z5368 u20 20) u84 84),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u29 Z1470 29),Z6360,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7833,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3306⟩,⟨⟨(R Z722 u94 94),Z5531,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u80 Z1652 80),Z6552,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u113 Z2554 113),Z3619⟩,⟨⟨Z1122,(R (R Z5783 u60 60) u124 124),Z1122,Z1122⟩,⟨(R Z1946 u40 40),Z6822,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2771,Z3877⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5266,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1343,Z6132,Z1343,Z1343⟩,⟨Z2232,Z7559,Z2232,Z2232⟩,(R Z3023 u60 60)⟩,⟨⟨(R u106 Z503 106),(R (R (R (R Z5412 u20 20) u60 60) u84 84) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1501 29),Z6412,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3335⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5584 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6600 u64 64),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u49 Z2591 49),Z3722⟩,⟨⟨Z1154,Z5956,Z1154,Z1154⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6863,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2796,(R (R Z5073 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5082 u20 20) u84 84),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1167,Z5966,Z1167,Z1167⟩,⟨(R u103 Z2016 103),Z6875,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2817⟩,⟨⟨(R u65 Z221 65),Z5279,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1354 u94 94),Z6146,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2239,Z7614,Z2239,Z2239⟩,Z3043⟩,⟨⟨(R u12 Z513 12),(R (R Z5417 u20 20) u84 84),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1506 29),Z6430,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 (R u103 Z2422 103) 109),Z3393⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5596,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u103 Z1808 103),Z6640,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2612 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5124 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,Z6006,Z1201,Z1201⟩,⟨(R u45 Z2096 45),Z7018,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2844⟩,⟨⟨Z290,(R (R Z5322 u20 20) u84 84),Z290,Z290⟩,⟨Z1395,Z6208,Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R Z7672 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z562 u76 76),Z5445,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1580 93),Z6476,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u80 Z2480 80),Z3489⟩,⟨⟨(R Z962 u17 17),(R (R Z5660 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1847,Z6684,Z1847,Z1847⟩,(R (R Z2676 u84 84) u124 124),Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5192,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6048,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u106 Z2178 106),Z7231,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u104 Z2883 104)⟩,⟨⟨(R u103 Z342 103),(R (R Z5342 u20 20) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u12 Z1416 12),Z6270,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2324 109),(R Z7753 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3260⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5505,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6520,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2527 49),Z3564⟩,⟨⟨(R u93 Z1083 93),Z5739,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R Z6763 u64 64),Z1864,Z1864⟩,Z2748,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5223,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,Z6088,Z1321,Z1321⟩,⟨Z2211,Z7347,Z2211,Z2211⟩,(R u106 Z2978 106)⟩,⟨⟨(R u65 Z440 65),(R (R Z5377 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z6376,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7848 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3314⟩,⟨⟨(R Z748 u16 16),Z5540,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1736 u33 33) u42 42),(R Z6568 u64 64),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,Z2574,Z3639⟩,⟨⟨Z1131,(R (R Z5814 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1957,Z6832,Z1957,Z1957⟩,Z2777,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5087 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1180,Z5978,Z1180,Z1180⟩,⟨(R u103 Z2029 103),(R Z6900 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2822⟩,⟨⟨Z244,(R (R Z5307 u60 60) u124 124),Z244,Z244⟩,⟨(R Z1359 u94 94),Z6154,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2247,Z7634,Z2247,Z2247⟩,(R Z3047 u124 124)⟩,⟨⟨(R u12 Z522 12),Z5427,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1510 29),(R Z6448 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2456 u40 40) u64 64),Z3434⟩,⟨⟨(R Z908 u17 17),Z5607,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1818,Z6654,Z1818,Z1818⟩,(R u113 Z2616 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5136,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1209 8),Z6014,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2122 109),(R Z7106 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2867⟩,⟨⟨(R Z294 u72 72),(R (R Z5326 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1402,Z6216,Z1402,Z1402⟩,⟨(R u45 Z2306 45),(R Z7686 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3195⟩,⟨⟨(R u12 Z569 12),Z5458,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1590 93),Z6488,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2506 113),Z3496⟩,⟨⟨Z982,Z5678,Z982,Z982⟩,⟨Z1852,Z6696,Z1852,Z1852⟩,(R (R Z2680 u84 84) u124 124),Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5198 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6056,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u106 Z2183 106),(R Z7247 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z2888⟩,⟨⟨(R u103 Z346 103),(R (R Z5350 u20 20) u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6284,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2329,Z7776,Z2329,Z2329⟩,Z3293⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5517,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1638 80),Z6534,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2531 49),Z3591⟩,⟨⟨Z1107,(R (R Z5747 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6772,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2754,Z3855⟩⟩,⟨⟨⟨Z141,Z5233,Z141,Z141⟩,⟨Z1328,Z6106,Z1328,Z1328⟩,⟨Z2220,(R Z7369 u64 64),Z2220,Z2220⟩,Z2990⟩,⟨⟨Z459,(R (R Z5381 u20 20) u84 84),Z459,Z459⟩,⟨(R u93 Z1493 93),Z6384,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2383 45),Z3318⟩,⟨⟨(R u80 Z758 80),(R (R Z5556 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1754,Z6582,Z1754,Z1754⟩,(R u49 Z2578 49),Z3649⟩,⟨⟨Z1140,(R (R Z5861 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u104 Z1965 104),Z6841,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2781,Z5058⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5099 u60 60) u124 124),Z35,Z35⟩,⟨Z1190,Z5986,Z1190,Z1190⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6973,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u8 Z258 8),(R (R Z5311 u60 60) u124 124),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1370,(R Z6168 u64 64),Z1370,Z1370⟩,⟨(R u106 Z2269 106),Z7640,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3051⟩,⟨⟨Z554,Z5432,Z554,Z554⟩,⟨(R u29 Z1556 29),Z6456,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3456⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5623,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1826,Z6664,Z1826,Z1826⟩,Z2640,Z3771⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5162 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1216,Z6022,Z1216,Z1216⟩,⟨(R u106 Z2170 106),(R Z7117 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u104 Z2874 104)⟩,⟨⟨Z298,(R (R Z5330 u20 20) u84 84),Z298,Z298⟩,⟨Z1407,Z6244,Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z7712,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u12 Z579 12),(R (R Z5470 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1594 93),Z6496,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2512 113),Z3506⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5703,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u104 Z1856 104),Z6724,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u113 Z2714 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5206 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z6068,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2187 106),Z7320,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z359 8),(R (R Z5359 u20 20) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z6292 u64 64),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2337 45),(R Z7822 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3300⟩,⟨⟨(R Z695 u16 16),Z5528,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u80 Z1649 80),Z6546,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2551 113),Z3616⟩,⟨⟨Z1116,(R (R Z5758 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6811,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2768,Z3873⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5255 u60 60) u124 124),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1337,Z6122,Z1337,Z1337⟩,⟨Z2229,Z7505,Z2229,Z2229⟩,Z2999⟩,⟨⟨(R u106 Z492 106),(R (R Z5406 u20 20) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1497 93),Z6402,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2395 45),Z3327⟩,⟨⟨(R u80 Z807 80),Z5576,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1761 u97 97),Z6592,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2588 49),Z3675⟩,⟨⟨(R Z1146 u94 94),Z5871,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6849,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z2785,(R (R Z5070 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5109,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,Z5994,Z1197,Z1197⟩,⟨(R u104 Z2068 104),(R Z6981 u64 64),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u103 Z2833 103)⟩,⟨⟨Z267,(R (R Z5316 u20 20) u84 84),Z267,Z267⟩,⟨Z1383,Z6186,Z1383,Z1383⟩,⟨(R (R Z2293 u76 76) u124 124),Z7653,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z558,Z5441,Z558,Z558⟩,⟨(R u29 Z1566 29),Z6468,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u80 Z2471 80),Z3463⟩,⟨⟨(R Z934 u81 81),(R (R Z5650 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1833,Z6676,Z1833,Z1833⟩,(R (R Z2652 u20 20) u60 60),Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5188,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1229,Z6030,Z1229,Z1229⟩,⟨(R u106 Z2174 106),Z7177,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u104 Z2878 104)⟩,⟨⟨(R u8 Z306 8),(R (R (R (R Z5337 u20 20) u60 60) u84 84) u124 124),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1411,Z6254,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z7734,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5479,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1617,Z6512,Z1617,Z1617⟩,(R u49 Z2523 49),Z3536⟩,⟨⟨(R u93 Z1070 93),Z5716,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1860,Z6748,Z1860,Z1860⟩,Z2734,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5218,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),Z6080,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,Z7341,Z2198,Z2198⟩,Z2942⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z5369 u20 20) u84 84),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u29 Z1473 29),Z6362,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2358 109),Z7834,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3310⟩,⟨⟨Z724,Z5532,Z724,Z724⟩,⟨(R Z1654 u94 94),Z6554,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u113 Z2555 113),Z3620⟩,⟨⟨Z1124,(R (R Z5786 u60 60) u124 124),Z1124,Z1124⟩,⟨(R Z1947 u40 40),Z6823,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2773,Z3878⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5271,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1347,Z6134,Z1347,Z1347⟩,⟨Z2235,Z7567,Z2235,Z2235⟩,Z3037⟩,⟨⟨(R u106 Z504 106),(R (R Z5413 u20 20) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1502 29),Z6414,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2411 109),Z3337⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5585 u60 60) u124 124),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1789 u33 33),Z6630,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2602 113),Z3735⟩,⟨⟨Z1155,Z5958,Z1155,Z1155⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6864,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z2802,(R (R Z5074 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5084 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1172,Z5968,Z1172,Z1172⟩,⟨(R u103 Z2019 103),Z6876,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u65 Z226 65),(R (R Z5282 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1355 u94 94),Z6148,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2240,Z7618,Z2240,Z2240⟩,Z3044⟩,⟨⟨(R u12 Z516 12),Z5420,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1507 29),Z6432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3395⟩,⟨⟨Z883,Z5604,Z883,Z883⟩,⟨(R u103 Z1809 103),Z6644,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2613 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5125,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1203,Z6008,Z1203,Z1203⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z7021 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2847⟩,⟨⟨Z291,(R (R Z5323 u20 20) u84 84),Z291,Z291⟩,⟨Z1396,Z6210,Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z7680,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z563 u76 76),(R (R Z5451 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1581 93),Z6478,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u104 (R u80 Z2481 80) 104),Z3491⟩,⟨⟨Z979,Z5661,Z979,Z979⟩,⟨(R u104 Z1849 104),(R Z6686 u64 64),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R Z2677 u84 84),Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5193 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6050,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u106 Z2179 106),Z7235,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2884⟩,⟨⟨Z343,(R (R Z5343 u20 20) u84 84),Z343,Z343⟩,⟨(R u12 Z1419 12),Z6272,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2325 109),(R Z7758 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3261⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5506 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6524,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u49 Z2528 49),Z3572⟩,⟨⟨(R u93 Z1088 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1868,Z6766,Z1868,Z1868⟩,Z2749,Z3850⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5229,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1322,(R Z6098 u64 64),Z1322,Z1322⟩,⟨Z2212,Z7351,Z2212,Z2212⟩,Z2979⟩,⟨⟨(R u65 Z446 65),(R (R Z5378 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),Z6378,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2363 109),(R Z3315 u124 124)⟩,⟨⟨(R u80 Z755 80),Z5541,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1737 u33 33) u42 42),Z6576,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,Z2575,Z3641⟩,⟨⟨Z1133,(R (R Z5815 u60 60) u124 124),Z1133,Z1133⟩,⟨(R u104 Z1961 104),Z6833,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2778,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5088,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,Z5980,Z1181,Z1181⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6964,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u103 Z2823 103)⟩,⟨⟨Z247,Z5308,Z247,Z247⟩,⟨Z1360,Z6156,Z1360,Z1360⟩,⟨(R u12 Z2249 12),Z7636,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3048 u124 124)⟩,⟨⟨Z531,(R (R Z5428 u60 60) u124 124),Z531,Z531⟩,⟨Z1553,Z6450,Z1553,Z1553⟩,(R (R Z2457 u16 16) u40 40),Z3451⟩,⟨⟨Z926,(R (R Z5614 u60 60) u124 124),Z926,Z926⟩,⟨Z1820,Z6656,Z1820,Z1820⟩,(R u113 Z2617 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5145 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1210,Z6016,Z1210,Z1210⟩,⟨(R u106 Z2164 106),Z7107,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2868⟩,⟨⟨(R Z295 u72 72),(R (R Z5327 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1403,Z6220,Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z7698,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u12 Z573 12),Z5460,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1591 93),(R Z6490 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2507 113),Z3498⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5695 u60 60) u124 124),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1853,(R Z6700 u64 64),Z1853,Z1853⟩,(R u49 Z2682 49),Z3818⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5199 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,Z6062,Z1254,Z1254⟩,⟨(R u106 Z2184 106),(R Z7277 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z2893⟩,⟨⟨(R Z347 u72 72),(R (R Z5351 u20 20) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6286,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7786 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3294⟩,⟨⟨(R Z692 u16 16),(R (R Z5518 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1639,Z6536,Z1639,Z1639⟩,(R u49 Z2532 49),Z3613⟩,⟨⟨Z1108,(R (R Z5750 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u109 Z1905 109),(R Z6778 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2757,Z3861⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z5234,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1330,Z6114,Z1330,Z1330⟩,⟨Z2223,(R Z7382 u64 64),Z2223,Z2223⟩,(R u106 Z2991 106)⟩,⟨⟨(R u12 Z460 12),(R (R (R (R Z5387 u20 20) u60 60) u84 84) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1494 93),Z6386,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u45 Z2385 45),Z3319⟩,⟨⟨(R u80 Z759 80),Z5557,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u106 Z1755 106),Z6584,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2579 49),Z3651⟩,⟨⟨(R Z1142 u94 94),(R (R Z5863 u60 60) u124 124),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u104 Z1966 104),Z6842,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2782,Z5059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,Z5988,Z1193,Z1193⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6975,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u8 Z261 8),(R (R Z5313 u20 20) u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1380,Z6180,Z1380,Z1380⟩,⟨(R u106 Z2270 106),Z7641,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z555,Z5434,Z555,Z555⟩,⟨(R u29 Z1557 29),Z6458,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3458⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5647 u60 60) u124 124),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1827,Z6668,Z1827,Z1827⟩,(R Z2649 u60 60),Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5163,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1217 8),Z6024,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u106 Z2171 106),(R Z7157 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z2875⟩,⟨⟨(R Z299 u72 72),(R (R Z5331 u20 20) u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1408,Z6246,Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z7716,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211⟩,⟨⟨(R u12 Z580 12),Z5472,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1595 93),Z6498,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2515 113),Z3528⟩,⟨⟨(R Z988 u81 81),(R (R Z5705 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u104 Z1857 104),(R Z6730 u64 64),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u113 Z2720 113),Z3824⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5207 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z6074,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2188 106),Z7323,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u8 Z365 8),(R (R (R (R Z5360 u20 20) u60 60) u84 84) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1468 29),Z6354,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z7825,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3304⟩,⟨⟨(R u80 Z708 80),(R (R Z5529 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1650,Z6548,Z1650,Z1650⟩,(R u113 Z2552 113),Z3617⟩,⟨⟨Z1117,(R (R Z5776 u60 60) u124 124),Z1117,Z1117⟩,⟨Z1924,Z6818,Z1924,Z1924⟩,Z2769,Z3874⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5264,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1341,Z6124,Z1341,Z1341⟩,⟨Z2230,(R Z7511 u64 64),Z2230,Z2230⟩,Z3011⟩,⟨⟨(R u106 Z495 106),(R (R (R (R Z5409 u20 20) u60 60) u84 84) u124 124),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1498 93),Z6404,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2398 45),Z3328⟩,⟨⟨(R u80 Z813 80),(R (R Z5581 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1765,Z6594,Z1765,Z1765⟩,(R u49 Z2589 49),Z3679⟩,⟨⟨(R Z1147 u94 94),(R (R Z5872 u60 60) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6850,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2786,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5112 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1198,Z5996,Z1198,Z1198⟩,⟨(R u104 Z2073 104),Z6994,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z2835⟩,⟨⟨Z281,(R (R Z5317 u20 20) u84 84),Z281,Z281⟩,⟨Z1388,Z6192,Z1388,Z1388⟩,⟨(R u45 Z2297 45),(R Z7659 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z559 u76 76),Z5442,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1567 29),Z6470,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u104 (R u80 Z2476 80) 104),Z3464⟩,⟨⟨Z936,(R (R Z5651 u60 60) u124 124),Z936,Z936⟩,⟨Z1834,Z6678,Z1834,Z1834⟩,(R (R Z2653 u20 20) u60 60),Z3795⟩⟩,⟨⟨⟨Z87,Z5189,Z87,Z87⟩,⟨Z1231,Z6034,Z1231,Z1231⟩,⟨(R u106 Z2175 106),Z7181,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u104 Z2880 104)⟩,⟨⟨(R u8 Z308 8),(R (R Z5338 u20 20) u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1412,Z6256,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z7735,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5496 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1627 u16 16),Z6514,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2524 49),Z3542⟩,⟨⟨(R u93 Z1076 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1861 104),Z6753,(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2736,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5219 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1304 u81 81),Z6082,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2199,(R Z7342 u64 64),Z2199,Z2199⟩,Z2946⟩,⟨⟨Z406,(R (R (R (R Z5370 u20 20) u60 60) u84 84) u124 124),Z406,Z406⟩,⟨(R u29 Z1474 29),Z6364,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z7835,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3311 u124 124)⟩,⟨⟨(R Z745 u16 16),Z5533,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,Z6556,Z1712,Z1712⟩,(R u113 Z2556 113),Z3632⟩,⟨⟨Z1125,(R (R Z5787 u60 60) u124 124),Z1125,Z1125⟩,⟨(R Z1948 u40 40),Z6826,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2774,Z3879⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5274 u60 60) u124 124),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1348,Z6136,Z1348,Z1348⟩,⟨Z2236,Z7571,Z2236,Z2236⟩,Z3038⟩,⟨⟨(R u106 Z505 106),(R (R Z5414 u20 20) u84 84),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1503 29),Z6416,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 (R u103 Z2419 103) 109),Z3339⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5587,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6632,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u113 Z2603 113),Z3756⟩,⟨⟨Z1158,Z5960,Z1158,Z1158⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6865,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z2805,(R (R Z5076 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5085 u20 20) u60 60) u84 84) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1177,Z5974,Z1177,Z1177⟩,⟨(R u103 Z2021 103),(R Z6877 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2820⟩,⟨⟨(R u65 Z232 65),(R (R Z5300 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1356 u94 94),Z6150,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2241,Z7625,Z2241,Z2241⟩,Z3045⟩,⟨⟨(R u12 Z518 12),Z5422,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1508 29),Z6436,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2424 109),Z3397⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5605 u60 60) u124 124),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u103 Z1810 103),Z6648,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u113 Z2614 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5126,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1204 8),Z6010,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z7029,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2853⟩,⟨⟨Z292,(R (R (R (R Z5324 u20 20) u60 60) u84 84) u124 124),Z292,Z292⟩,⟨Z1400,Z6212,Z1400,Z1400⟩,⟨(R u45 Z2304 45),(R Z7681 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u12 Z567 12),Z5452,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1582 93),Z6480,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2490 49),Z3493⟩,⟨⟨Z980,(R (R Z5669 u60 60) u124 124),Z980,Z980⟩,⟨(R u104 Z1850 104),(R Z6688 u64 64),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R (R Z2678 u84 84) u124 124),Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5194 u20 20) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1251 u72 72),Z6052,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u106 Z2180 106),(R Z7237 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u104 Z2885 104)⟩,⟨⟨(R u103 Z344 103),(R (R Z5347 u20 20) u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u12 Z1425 12),Z6274,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2326 109),Z7761,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5507 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6528,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u49 Z2529 49),Z3575⟩,⟨⟨(R Z1091 u81 81),Z5741,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1871,Z6768,Z1871,Z1871⟩,Z2750,Z3853⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5231,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,(R Z6100 u64 64),Z1323,Z1323⟩,⟨Z2214,(R Z7352 u64 64),Z2214,Z2214⟩,(R u106 Z2982 106)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5379 u20 20) u60 60) u84 84) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),Z6380,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2364 109),(R Z3316 u124 124)⟩,⟨⟨(R u80 Z756 80),Z5545,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u106 Z1749 106),Z6578,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2576 49),Z3642⟩,⟨⟨Z1134,(R (R Z5857 u60 60) u124 124),Z1134,Z1134⟩,⟨(R u104 Z1962 104),(R Z6838 u64 64),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2779,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5089,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,Z5982,Z1186,Z1186⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6971,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u8 Z249 8),Z5309,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1368,Z6160,Z1368,Z1368⟩,⟨(R u12 Z2251 12),Z7637,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z3049 u124 124)⟩,⟨⟨Z550,Z5429,Z550,Z550⟩,⟨(R u29 Z1554 29),Z6452,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2458 u16 16) u64 64),Z3452⟩,⟨⟨Z927,Z5621,Z927,Z927⟩,⟨Z1821,Z6658,Z1821,Z1821⟩,Z2626,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5154 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1211 8),Z6018,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u106 Z2165 106),Z7111,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u104 Z2869 104)⟩,⟨⟨(R Z296 u72 72),(R (R Z5328 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1404,Z6224,Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z7703,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u12 Z574 12),(R (R Z5461 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1592 93),(R Z6492 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2508 113),Z3500⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5697,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1854,(R Z6708 u64 64),Z1854,Z1854⟩,(R u113 Z2708 113),Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5204 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z6064,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2185 106),Z7278,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u8 Z354 8),(R (R Z5353 u20 20) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6288,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2332 45),Z7789,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3298⟩,⟨⟨(R Z693 u16 16),Z5521,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u80 Z1640 80),Z6542,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2549 113),Z3614⟩,⟨⟨Z1111,(R (R Z5751 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u109 Z1906 109),Z6801,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2762,Z3866⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z5244 u60 60) u124 124),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1335,Z6118,Z1335,Z1335⟩,⟨Z2224,(R Z7387 u64 64),Z2224,Z2224⟩,(R u106 Z2992 106)⟩,⟨⟨(R u12 Z471 12),(R (R Z5388 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1495 93),Z6392,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2386 45),Z3320⟩,⟨⟨Z776,Z5558,Z776,Z776⟩,⟨(R u106 Z1756 106),Z6586,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u49 Z2586 49),Z3670⟩,⟨⟨(R Z1143 u94 94),(R (R Z5869 u60 60) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1969,Z6843,Z1969,Z1969⟩,Z2783,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5101,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1195,Z5990,Z1195,Z1195⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6976,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z2831⟩,⟨⟨(R u8 Z262 8),(R (R Z5314 u20 20) u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1381,Z6182,Z1381,Z1381⟩,⟨Z2273,(R Z7642 u64 64),Z2273,Z2273⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z556,Z5439,Z556,Z556⟩,⟨(R u29 Z1564 29),Z6460,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u104 Z2469 104),Z3460⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5648,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1828,(R Z6672 u64 64),Z1828,Z1828⟩,(R (R Z2650 u20 20) u60 60),Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5180 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1221 8),(R Z6026 u64 64),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u106 Z2172 106),Z7158,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u104 Z2876 104)⟩,⟨⟨Z300,(R (R Z5334 u20 20) u84 84),Z300,Z300⟩,⟨Z1409,Z6248,Z1409,Z1409⟩,⟨(R u109 Z2318 109),(R Z7717 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u12 Z581 12),Z5477,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1604,Z6500,Z1604,Z1604⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3531⟩,⟨⟨Z1042,(R (R Z5706 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1858,Z6741,Z1858,Z1858⟩,(R u113 Z2726 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5208,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),Z6076,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z7332,Z2189,Z2189⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z5361 u20 20) u84 84),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u29 Z1469 29),Z6356,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),(R Z7826 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3305⟩,⟨⟨(R u80 Z712 80),Z5530,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1651 80),Z6550,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2553 113),Z3618⟩,⟨⟨Z1119,(R (R Z5780 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1943,Z6820,Z1943,Z1943⟩,Z2770,Z3875⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5265 u60 60) u124 124),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1342,Z6130,Z1342,Z1342⟩,⟨Z2231,Z7552,Z2231,Z2231⟩,Z3018⟩,⟨⟨Z502,(R (R Z5410 u20 20) u84 84),Z502,Z502⟩,⟨(R (R u93 Z1499 93) u94 94),Z6408,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,(R u109 Z2409 109),Z3331⟩,⟨⟨(R u80 Z819 80),Z5583,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6596,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u49 Z2590 49),Z3716⟩,⟨⟨Z1148,Z5954,Z1148,Z1148⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6855 u64 64),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z2787,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5114,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1199,Z6002,Z1199,Z1199⟩,⟨(R u104 (R Z2082 u72 72) 104),Z7016,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,Z2840⟩,⟨⟨Z282,(R (R Z5318 u20 20) u84 84),Z282,Z282⟩,⟨Z1391,Z6194,Z1391,Z1391⟩,⟨(R u45 Z2298 45),Z7667,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z560 u76 76),Z5443,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1568 29),Z6472,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u104 Z2478 104),Z3465⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5653,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1838,Z6680,Z1838,Z1838⟩,(R (R Z2654 u20 20) u60 60),Z3797⟩⟩,⟨⟨⟨Z88,(R (R Z5190 u60 60) u124 124),Z88,Z88⟩,⟨Z1236,Z6038,Z1236,Z1236⟩,⟨(R u106 Z2176 106),(R Z7187 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2881⟩,⟨⟨Z340,(R (R Z5339 u20 20) u84 84),Z340,Z340⟩,⟨Z1413,Z6260,Z1413,Z1413⟩,⟨(R u109 Z2322 109),(R Z7740 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3242⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5503 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1628 u64 64),Z6516,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2525 49),Z3547⟩,⟨⟨(R u93 Z1077 93),Z5723,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1862 104),Z6757,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2742,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z6084,Z1307,Z1307⟩,⟨Z2209,Z7344,Z2209,Z2209⟩,(R (R Z2967 u42 42) u60 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z5373 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),Z6366,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7844,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R Z746 u16 16),Z5538,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1733 u33 33) u42 42),Z6560,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u113 Z2557 113),Z3633⟩,⟨⟨Z1127,(R (R Z5804 u60 60) u124 124),Z1127,Z1127⟩,⟨(R Z1950 u40 40),(R Z6828 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2775,Z3880⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5275,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,Z6142,Z1349,Z1349⟩,⟨Z2237,Z7576,Z2237,Z2237⟩,Z3041⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z5415 u20 20) u60 60) u84 84) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1504 29),Z6424,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2420 109),Z3341⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5594,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u103 Z1796 103),Z6634,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2604 113),Z3758⟩,⟨⟨Z1160,Z5962,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z6868 u64 64),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R Z2810 u39 39),(R (R Z5078 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26395 ok26395)
