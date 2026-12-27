import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s24936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422362691) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 7527082316872943042590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 828737101985349640) (lf 14027399365) (lf 14027399365)) (lf 131407344877742)) (node (node (lf 109961364447366) (lf 1135001675037114412) (lf 109961364447366) (lf 109961364447366)) (node (lf 93091568025198314593222676) (lf 7896125303430559924288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761491) (lf 8781587010278994346006) (lf 1761491) (lf 1761491)) (lf 206716105719864)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 1130493676490096662) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 8707800041680603316260) (lf 15101321431) (lf 15101321431)) (lf 3211559)) (node (node (lf 122056462221454) (lf 138551887888456) (lf 122056462221454) (lf 122056462221454)) (node (lf 96716463925156082222497824) (lf 1130512371275055172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16577847527) (lf 1153035867104346182) (lf 16577847527) (lf 16577847527)) (lf 3514795))) (node (node (node (lf 1597579) (lf 16107044899) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674252) (lf 7527082324569524437036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 1153030365385375752) (lf 59928820162629) (lf 59928820162629)) (lf 13577312604388730732592)) (node (node (lf 13758472331) (lf 963877534721294388) (lf 13758472331) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 1130493675550572552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 140748628738080) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 210014640521278)) (node (node (lf 118209782145171) (lf 100067101294636) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455200006170) (lf 138004279394336) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 876645) (lf 8781587019075087368230) (lf 876645) (lf 876645)) (lf 3424567)) (node (node (lf 1466531) (lf 6346391613663047041048) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1130533262801600592) (lf 581699) (lf 581699)) (lf 131957033566408) (lf 3309935))) (node (node (node (lf 10000375941) (lf 918817891968114712) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 9298023799943902789678) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062963875027697804) (lf 78068547059726) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7986913395)) (node (node (lf 96217938911367) (lf 1135014321366990912) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 1130493675819008012) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843353) (lf 1071965570347876384) (lf 1843353) (lf 1843353)) (lf 3326211)) (node (node (lf 18143619751945) (lf 123156980039726) (lf 18143619751945) (lf 18143619751945)) (node (lf 8389107765) (lf 1130538757407031332) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 1062963868517138480) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 819750800901554310) (lf 7379481339386699038744) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 1130538762373087342) (lf 1630279) (lf 1630279)) (lf 139104396091627) (lf 3391869))) (node (node (node (lf 10134560903) (lf 864777994370547742) (lf 10134560903) (lf 10134560903)) (node (lf 7717953587) (lf 9298077846437966217268) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395977) (lf 1107966880112705556) (lf 53331750395977) (lf 53331750395977)) (lf 974903)) (node (node (lf 1243022086067363858) (lf 1135024762163740739) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 4362543159) (lf 1130512367651176462) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 7674593222366639472676) (lf 2056395) (lf 2056395)) (lf 3244303)) (node (node (lf 828746454143238280) (lf 117659958689846) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 532543) (lf 138002668585008) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 8560181064089500958776) (lf 15906676901) (lf 15906676901)) (lf 3244369)) (node (node (lf 3288637449) (lf 9298023787849274884120) (lf 3288637449) (lf 3288637449)) (node (lf 44535120453641) (lf 882780298318970888) (lf 44535120453641) (lf 44535120453641)) (lf 7584211023) (lf 10940039198)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691805772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 9297978755151535980574) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 7231952413996934955016) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946225)) (node (node (lf 5033287691) (lf 864786790262095907) (lf 5033287691) (lf 5033287691)) (node (lf 134702322573477) (lf 963880277192065096) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728661) (lf 747687700647411744) (lf 1728661) (lf 1728661)) (lf 2056427)) (node (node (lf 47830836387863) (lf 98966650126366) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532897460) (lf 1130511268676403222) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332555735073) (lf 1153035864822644772) (lf 53332555735073) (lf 53332555735073)) (lf 3457321)) (node (node (lf 35736342749209) (lf 131955086458956) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238511067168) (lf 1130534361507938372) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16577781927) (lf 8707908152260916215888) (lf 16577781927) (lf 16577781927)) (lf 3228003))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 819749695416352812) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 9003056017858387312648) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 141303419363561)) (node (node (lf 13758734477) (lf 864791188510081078) (lf 13758734477) (lf 13758734477)) (node (lf 65424767508519) (lf 1130511267736879112) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430036119) (lf 130849266073632) (lf 14430036119) (lf 14430036119)) (lf 141304224686273)) (node (node (lf 118209782145159) (lf 11543363628) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056381) (lf 138005219033120) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 882806686598234160) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 55528894341157) (lf 7084261376612771282968) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 140754334384208) (lf 1630403) (lf 1630403)) (lf 15906726059) (lf 3457393))) (node (node (node (lf 13221798021) (lf 963877532842246168) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 7896125293534955274286) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523106831) (lf 140747018076174) (lf 44535523106831) (lf 44535523106831)) (lf 2007157)) (node (node (lf 95668115988618) (lf 1135017070347386952) (lf 95668115988618) (lf 95668115988618)) (node (lf 105015642742935) (lf 1130511268005314572) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 1071971067906097184) (lf 761939) (lf 761939)) (lf 3547567)) (node (node (lf 10330428900450345598996) (lf 105565196386356) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1581245) (lf 1130511269750145062) (lf 1581245) (lf 1581245)) (node (lf 7315726437) (lf 1071984262045827120) (lf 7315726437) (lf 7315726437)) (lf 3293511)) (node (node (lf 8486322024707295297670) (lf 8855220865286147522584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 140754334695542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507057823917) (lf 3506557))) (node (node (node (lf 11208351879) (lf 963857187447791646) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 9298023804341949300790) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502292552) (lf 7231952420594004721684) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 135805928259798)) (node (node (lf 10268876947) (lf 1135039060579942512) (lf 10268876947) (lf 10268876947)) (node (lf 466999) (lf 1130537656418992142) (lf 466999) (lf 466999)) (node (lf 8389369933) (lf 891802890870849572) (lf 8389369933) (lf 8389369933)) (lf 3162391)) (node (node (lf 12684796045) (lf 109964048269376) (lf 12684796045) (lf 12684796045)) (node (lf 4228243487) (lf 138005084799024) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 1153049060304551992) (lf 7449944167) (lf 7449944167)) (lf 3408215)) (node (node (lf 7046733833) (lf 1080947480969461784) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 1062924286098145288) (lf 57729259970569) (lf 57729259970569)) (lf 7449960495) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 1597518) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 7896125284738862252062) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012041) (lf 9076626821371245559816) (lf 15638012041) (lf 15638012041)) (lf 62129722695761)) (node (node (lf 13624254603) (lf 1008901980485607470) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1080976068271784012) (lf 101716973625493) (lf 101716973625493)) (node (lf 2007189) (lf 1044925280483049504) (lf 2007189) (lf 2007189)) (lf 1711436585126035516)) (node (node (lf 84023517438318590189256710) (lf 112160789856286) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565532881048) (lf 140754333909014) (lf 105565532881048) (lf 105565532881048)) (node (lf 1585320401457250336) (lf 891803990382477350) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506477)) (node (node (lf 1297071879269629976) (lf 16107044942) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115624304824) (lf 1130517868967493702) (lf 106115624304824) (lf 106115624304824)) (node (lf 925801) (lf 9076861048134287851600) (lf 925801) (lf 925801)) (lf 3178861))) (node (node (node (lf 1409392645) (lf 774708756306296856) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 7896125292435443646508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 1153056753664835592) (lf 112713566560397) (lf 112713566560397)) (lf 132507057856721)) (node (node (lf 43432789794827) (lf 1080963977066709046) (lf 43432789794827) (lf 43432789794827)) (node (lf 93694038668630720082395158) (lf 1130533257969762312) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 1107986671322202144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304157569216)) (node (node (lf 7896026202252887867526) (lf 138550008840236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 1130504672546062372) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 1062950674377408560) (lf 1876131) (lf 1876131)) (lf 3506497)) (node (node (lf 1026915284114751620) (lf 9297870665461944008728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940561512800755778) (lf 1130538761970434152) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 68726792478765) (lf 3408249))) (node (node (node (lf 4764803079) (lf 774708756708950046) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 1008901980485697582) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465414) (lf 7674593210272011567118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980549861)) (node (node (lf 10134659219) (lf 1080976073842098252) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1130534357749841932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1108015258624950304) (lf 778315) (lf 778315)) (lf 3326217)) (node (node (lf 10268893333) (lf 117659824472116) (lf 10268893333) (lf 10268893333)) (node (lf 16980091061) (lf 1130533259983028262) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1108015258624950320) (lf 7315693637) (lf 7315693637)) (lf 3391821)) (node (node (lf 7046750245) (lf 7379508360984463310872) (lf 7046750245) (lf 7046750245)) (node (lf 1035937878814244998) (lf 8559955857719852957704) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 139104127590605) (lf 3408255))) (node (node (node (lf 13356032135) (lf 810742501865848876) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 918834384776822838) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178579145) (lf 1107967979624333334) (lf 132505178579145) (lf 132505178579145)) (lf 135805122822326)) (node (node (lf 10268876933) (lf 98966247473176) (lf 10268876933) (lf 10268876933)) (node (lf 4362543157) (lf 81367081902100) (lf 4362543157) (lf 4362543157)) (node (lf 794719) (lf 1098968476816900132) (lf 794719) (lf 794719)) (lf 3359007)) (node (node (lf 1540236) (lf 123158187999296) (lf 1540236) (lf 1540236)) (node (lf 12953575599) (lf 1130512370469748792) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 7674737355146901635140) (lf 7449927751) (lf 7449927751)) (lf 3539287)) (node (node (lf 7046897673) (lf 6715389548831227346974) (lf 7046897673) (lf 7046897673)) (node (lf 128106595147973) (lf 738665108900970504) (lf 128106595147973) (lf 128106595147973)) (lf 110620845065368920025317422) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (node (lf 130303739076749) (lf 6641611587432091074604) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 8560172030501967134728) (lf 15772262603) (lf 15772262603)) (lf 13577312605488510992464)) (node (node (lf 42334217674757) (lf 864790088998453300) (lf 42334217674757) (lf 42334217674757)) (node (lf 6936804533563976614036) (lf 1130480481410842632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 936839987327189024) (lf 65426781003799) (lf 65426781003799)) (lf 1153060609606910140)) (node (node (lf 100615985504407) (lf 131951999451166) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 138001057775648) (lf 516147) (lf 516147)) (node (lf 141302345490641) (lf 1107976775717486630) (lf 141302345490641) (lf 141302345490641)) (lf 3391797)) (node (node (lf 417827) (lf 138552827412566) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 1130537660177088582) (lf 140750441922744) (lf 140750441922744)) (node (lf 131957033582820) (lf 9076861061328427384936) (lf 131957033582820) (lf 131957033582820)) (lf 3162479))) (node (node (node (lf 9463472261) (lf 864780748853870616) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 819750794927980590) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 9076861010750892507148) (lf 130306155323533) (lf 130306155323533)) (lf 1085498367919587536)) (node (node (lf 9961448981879698046982) (lf 963877535526600768) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407757334) (lf 140754333794312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101255881) (lf 1107993268392067104) (lf 15101255881) (lf 15101255881)) (lf 3187075)) (node (node (lf 13745439023113) (lf 109962840309806) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 1130531060825522212) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 140749836845104) (lf 1892515) (lf 1892515)) (lf 3195205)) (node (node (lf 3691372583) (lf 774702704026288152) (lf 3691372583) (lf 3691372583)) (node (lf 11953940561512599404548) (lf 1130538762238869612) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 68726792429613) (lf 3539321))) (node (node (node (lf 2617434119) (lf 810737553727979550) (lf 2617434119) (lf 2617434119)) (node (lf 7583834161) (lf 7084369478396991160372) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434573) (lf 8781587005880947834894) (lf 62127843434573) (lf 62127843434573)) (lf 2023543)) (node (node (lf 14161207443) (lf 123151745400899) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1130494775464869902) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1108019656671526944) (lf 1827019) (lf 1827019)) (lf 3244301)) (node (node (lf 101715094446217) (lf 105565330604086) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 140754334040102) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 7305793459875714990136) (lf 16443580645) (lf 16443580645)) (lf 3457359)) (node (node (lf 3825524745) (lf 819738700300075032) (lf 3825524745) (lf 3825524745)) (node (lf 44535120453701) (lf 738665108095631368) (lf 44535120453701) (lf 44535120453701)) (lf 8855504637150434525356) (lf 3539327))) (node (node (node (lf 83572078723204) (lf 900827139401121836) (lf 83572078723204) (lf 83572078723204)) (node (lf 64324987297813) (lf 8265105215404137693238) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 9076545764274534137878) (lf 131955422757064) (lf 131955422757064)) (lf 7986815033)) (node (node (lf 12147925125) (lf 112160387203096) (lf 12147925125) (lf 12147925125)) (node (lf 4362543129) (lf 1130533258775068692) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 7674728330355460833316) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 86441664369572614550798358) (lf 13422411848) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 1130534360702631992) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 1153035866970128452) (lf 16040927463) (lf 16040927463)) (lf 3408225)) (node (node (lf 90068884478223274941366282) (lf 7527055295275178770462) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455614601) (lf 6789149491433807593480) (lf 114912455614601) (lf 114912455614601)) (lf 1080995317913796782) (lf 13087719478))))) (node (node (node (node (node (lf 90117) (lf 13423370312) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 810734799580200990) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 936823494652854280) (lf 128107132035269) (lf 128107132035269)) (lf 1974385)) (node (node (lf 109961364447364) (lf 1135014320024813612) (lf 109961364447364) (lf 109961364447364)) (node (lf 101716973740197) (lf 1080969471202017344) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 9076734915458884042774) (lf 1728659) (lf 1728659)) (lf 206715971502136)) (node (node (lf 17044108140563) (lf 138548666662936) (lf 17044108140563) (lf 17044108140563)) (node (lf 106115288719513) (lf 1130494776001740822) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321375) (lf 8781587017975575740452) (lf 15101321375) (lf 15101321375)) (lf 3227943)) (node (node (lf 122058542669974) (lf 13690847308) (lf 122058542669974) (lf 122058542669974)) (node (lf 11806208975238779568176) (lf 1130517868833275972) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 1153049061244076102) (lf 16040911047) (lf 16040911047)) (lf 3539297))) (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (node (lf 1062952877763625100) (lf 810742496161595436) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 8560226073697495678984) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107241)) (node (node (lf 112711552835723) (lf 1008905279020490804) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 1130494775062216712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 101158828245024) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 210014103650366)) (node (node (lf 100615985488007) (lf 105564659515436) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 138004547862560) (lf 1564861) (lf 1564861)) (node (lf 876647) (lf 1153049059096592422) (lf 876647) (lf 876647)) (lf 3359035)) (node (node (lf 1351717) (lf 6420178589958019465240) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 1130534362313244752) (lf 614467) (lf 614467)) (lf 7449976939) (lf 3342703))) (node (node (node (lf 11074117765) (lf 918841536568459288) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 7527172397661583638574) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062962225558880396) (lf 891790796242812942) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577896691)) (node (node (lf 783713206178758790) (lf 109964249645128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 1130494775330652172) (lf 135802102669479) (lf 135802102669479)) (node (lf 1646745) (lf 1107994367903711264) (lf 1646745) (lf 1646745)) (lf 3416479)) (node (node (lf 31338296188949) (lf 131953073193006) (lf 31338296188949) (lf 31338296188949)) (node (lf 8389107757) (lf 140754334023716) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 1071971067906097200) (lf 1990819) (lf 1990819)) (lf 3211591)) (node (node (lf 1035927981531652258) (lf 7527055291976643887128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821735768226848834) (lf 140754334629998) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 132507057873069) (lf 3416479))) (node (node (node (lf 11208302727) (lf 878307491057238046) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 1135006070466002996) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 7674584206371291693076) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575)) (node (node (lf 1243022086067363844) (lf 1080987063388209219) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 35737953558553) (lf 1130517865209397262) (lf 35737953558553) (lf 35737953558553)) (node (lf 137453853360330) (lf 8560036937906308562980) (lf 137453853360330) (lf 137453853360330)) (lf 3293455)) (node (node (lf 253979) (lf 123157516910646) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 138004279394352) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 1153030368606601272) (lf 16443547813) (lf 16443547813)) (lf 3277139)) (node (node (lf 7046832165) (lf 918817892102406168) (lf 7046832165) (lf 7046832165)) (node (lf 57729259986953) (lf 891787497707929608) (lf 57729259986953) (lf 57729259986953)) (lf 7584210991) (lf 10603749406)))) (node (node (node (node (lf 1106053) (lf 639011) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 7527136360068471586846) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077641) (lf 7305739390291907379208) (lf 15638077641) (lf 15638077641)) (lf 62129856913489)) (node (node (lf 80396297311661228071944203) (lf 918829992434565166) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702322573461) (lf 1080973869248528456) (lf 134702322573461) (lf 134702322573461)) (node (lf 14161584277) (lf 90163174998048) (lf 14161584277) (lf 14161584277)) (lf 2072701)) (node (node (lf 47832447000599) (lf 100066161770526) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845495992472) (lf 1130512368188047382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585320401457348688) (lf 1153049058962374692) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309867)) (node (node (lf 53328528793625) (lf 138552156323916) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806208974138999439392) (lf 1130537660042870852) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15503777959) (lf 8781695128555888640080) (lf 15503777959) (lf 15503777959)) (lf 3260771))) (node (node (node (lf 872488965) (lf 16912449603) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 7527172396562072010796) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 1153049057083326472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192074449)) (node (node (lf 918828891447050372) (lf 963870386754863158) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508503) (lf 1130512367248523272) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650839) (lf 135247849455648) (lf 16577650839) (lf 16577650839)) (lf 141304224555201)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564851) (lf 17181925408) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 891813885987192880) (lf 1925349) (lf 1925349)) (lf 3375425)) (node (node (lf 125906229502117) (lf 7379409281792660979736) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1130533264412213352) (lf 1663171) (lf 1663171)) (lf 9224444023324234301610) (lf 3482023))) (node (node (node (lf 1105927) (lf 1008889885857701912) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 8855355985369596788782) (lf 62125695688749) (lf 62125695688749)) (node (lf 61028331806735) (lf 7305649321597894688782) (lf 61028331806735) (lf 61028331806735)) (lf 8389566517)) (node (node (lf 95668115988614) (lf 112163272900684) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968320663) (lf 1130517865075179532) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 1107999865461932064) (lf 761931) (lf 761931)) (lf 3178761)) (node (node (lf 10330428900450345582600) (lf 109963242962996) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980123837) (lf 1130512369261789222) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 1099005860212703280) (lf 7852597349) (lf 7852597349)) (lf 3342663)) (node (node (lf 3288653861) (lf 9297942723055982067736) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821735768159698950) (lf 9076437670186895654920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 13355835527) (lf 963877533244899358) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 7527172402059630149686) (lf 16308953267) (lf 16308953267)) (node (lf 12396716465226540220488) (lf 7305739396888977145876) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 135805928259766)) (node (node (lf 12147925139) (lf 86871619387416) (lf 12147925139) (lf 12147925139)) (node (lf 3825655833) (lf 1130538755930636302) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 936838887815643172) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 12617678988) (lf 112163071557696) (lf 12617678988) (lf 12617678988)) (node (lf 516143) (lf 138005219033136) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 9076861034940148318264) (lf 7047274567) (lf 7047274567)) (lf 3424599)) (node (node (lf 3825606665) (lf 1134990677303214104) (lf 3825606665) (lf 3825606665)) (node (lf 57729796874249) (lf 1071931485487104008) (lf 57729796874249) (lf 57729796874249)) (lf 61030076637231) (lf 11677319203)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 9298077834343338311710) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8560226109437932765320) (lf 1153022668803866632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129722695729)) (node (node (lf 13624270987) (lf 1135002774548742190) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 8855401037858544992332) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154513055892) (lf 1071946878649925664) (lf 134154513055892) (lf 134154513055892)) (lf 14020088509751603462204)) (node (node (lf 84023517546404981246148614) (lf 10603839518) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516157) (lf 137999715434528) (lf 516157) (lf 516157)) (node (lf 1585320401323032608) (lf 936839987327270950) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3359023)) (node (node (lf 303139) (lf 16912449614) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 1130531063107223622) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 860233) (lf 9076870055333542608976) (lf 860233) (lf 860233)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 783715955561054232) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 8855355984270085161004) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 828739301008474124) (lf 130305886871693) (lf 130305886871693)) (lf 141303419347153)) (node (node (lf 25840603750407) (lf 918839882200670272) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104730989123407855654) (lf 1130534357481406472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843415) (lf 140749836845088) (lf 1843415) (lf 1843415)) (lf 141304157438144)) (node (node (lf 7896026205551489900678) (lf 98967723868206) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056371) (lf 1130511269615927332) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 1071957873766367280) (lf 1925351) (lf 1925351)) (lf 3522881)) (node (node (lf 1026919682161262724) (lf 6420241640352802766872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953832472922519257092) (lf 140754334580840) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 1543626759) (lf 878296495940796446) (lf 1543626759) (lf 1543626759)) (node (lf 4362477613) (lf 1080959575597367342) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644900102929465358) (lf 8781397854696597929998) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664461493)) (node (node (lf 12013707411) (lf 1135019267223158860) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1130537656284774412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 140753326932000) (lf 778267) (lf 778267)) (lf 3391755)) (node (node (lf 101715094462601) (lf 123157382692916) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548461) (lf 1130534359494672422) (lf 1548461) (lf 1548461)) (node (lf 7852564549) (lf 1108016358136594480) (lf 7852564549) (lf 7852564549)) (lf 3457357)) (node (node (lf 3825606695) (lf 7527082313574408159256) (lf 3825606695) (lf 3825606695)) (node (lf 8486466154191170060422) (lf 9076464691784659927048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 139104127393965) (lf 3441023))) (node (node (node (lf 1122313) (lf 819749701120606252) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 7896125297933001785398) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 7674584207470803320854) (lf 132506252353741) (lf 132506252353741)) (lf 1112522164304265398)) (node (node (lf 12147957909) (lf 100065759117336) (lf 12147957909) (lf 12147957909)) (node (lf 3825639449) (lf 137998641790996) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 140748494602276) (lf 6510338079) (lf 6510338079)) (lf 3408159)) (node (node (lf 12617678988) (lf 131954281152576) (lf 12617678988) (lf 12617678988)) (node (lf 12953575583) (lf 1130517868027969592) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 8560181070686570725444) (lf 7449927719) (lf 7449927719)) (lf 3391835)) (node (node (lf 10920940896786848202788) (lf 774706002561171486) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 110514274869385) (lf 6789140484234552836104) (lf 110514274869385) (lf 110514274869385)) (lf 132507192090799) (lf 12080144436)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 7084333445201925619756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 1153029265873731592) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510992432)) (node (node (lf 9887797121270128132100) (lf 878307492533633076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759972) (lf 1130481580922486792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 1044926379994693664) (lf 65426780905495) (lf 65426780905495)) (lf 1139548161054703804)) (node (node (lf 118208171548823) (lf 138549069316126) (lf 118208171548823) (lf 118208171548823)) (node (lf 516139) (lf 138001863180320) (lf 516139) (lf 516139)) (node (lf 17248821457) (lf 140748628820006) (lf 17248821457) (lf 17248821457)) (lf 3424565)) (node (node (lf 1351843) (lf 131956428636256) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 1130538759688732742) (lf 140750441906360) (lf 140750441906360)) (node (lf 1080992019110461640) (lf 9076870070726705397868) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211631))) (node (node (node (lf 10000343173) (lf 864774695835664408) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 7896026214343152943150) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 8781325797102559870990) (lf 130305886822541) (lf 130305886822541)) (lf 1153054011731837136)) (node (node (lf 9961593105863866925062) (lf 1008911876090257472) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101717107957927) (lf 1130481581190922252) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255833) (lf 140750642249760) (lf 15101255833) (lf 15101255833)) (lf 3195139)) (node (node (lf 31337759301653) (lf 112161863598126) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575917) (lf 1130533259848810532) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 140750642249776) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 88859811120685952352403462) (lf 6641611576436974796824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758963909) (lf 140754334613612) (lf 13758963909) (lf 13758963909)) (lf 68726792233005) (lf 3187075))) (node (node (node (lf 4764917767) (lf 810734798842003486) (lf 4764917767) (lf 4764917767)) (node (lf 1466419) (lf 8265006135112823734324) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 9076861011850404134926) (lf 53331750412361) (lf 53331750412361)) (lf 974963)) (node (node (lf 945853788350218387) (lf 131948912164899) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953558581) (lf 137998239137806) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 140753863868448) (lf 2056415) (lf 2056415)) (lf 3260685)) (node (node (lf 10268876937) (lf 109963377180726) (lf 10268876937) (lf 10268876937)) (node (lf 4362592311) (lf 138001057775664) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 7674728341350577111096) (lf 15638241477) (lf 15638241477)) (lf 3490127)) (node (node (lf 7046897703) (lf 7896026202248525037592) (lf 7046897703) (lf 7046897703)) (node (lf 57729259987013) (lf 747672307484590088) (lf 57729259987013) (lf 57729259987013)) (lf 9298226494919463764140) (lf 10939990040))) (node (node (node (lf 900803497552822404) (lf 918841537910636588) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93089501971846011145191444) (lf 9298167919530025418806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131956429430988) (lf 828744798566744086) (lf 131956429430988) (lf 131956429430988)) (lf 7852597305)) (node (node (lf 1220741) (lf 10201186328) (lf 1220741) (lf 1220741)) (node (lf 532537) (lf 1130534358286712852) (lf 532537) (lf 532537)) (node (lf 778319) (lf 7674737337554715590692) (lf 778319) (lf 778319)) (lf 3522847)) (node (node (lf 86441664369572614550798350) (lf 117661166649416) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1581121) (lf 1130537659237564472) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1153049061109858372) (lf 16577798375) (lf 16577798375)) (lf 3440993)) (node (node (lf 11745468587) (lf 783713201815928862) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 7674593206973476683784) (lf 15638012103) (lf 15638012103)) (lf 1080995317913796782) (lf 12886237248))))) (node (node (node (node (node (lf 155653) (lf 13691543628) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 7527091324072197799966) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 1044909887320358920) (lf 15638012101) (lf 15638012101)) (lf 62129856946281)) (node (node (lf 1006739467) (lf 810743601377476654) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 918844280381472840) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 9076861016248450646038) (lf 14430134419) (lf 14430134419)) (lf 2072827)) (node (node (lf 17044108140551) (lf 94568603549726) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288703129) (lf 137998776008726) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 9002947946860493013028) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 122058542669966) (lf 117661435084876) (lf 122058542669966) (lf 122058542669966)) (node (lf 11806208975238779568160) (lf 1130531062973005892) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 9076861042636729712710) (lf 16040911015) (lf 16040911015)) (lf 3162467))) (node (node (node (lf 1597587) (lf 16107044931) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 7084369473998944649260) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 8781587002582412951560) (lf 59928820162573) (lf 59928820162573)) (lf 141303419363565)) (node (node (lf 11610988677) (lf 1080962874132160564) (lf 11610988677) (lf 11610988677)) (node (lf 1499191) (lf 137997836484616) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 114354578391072) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1720439936224313406)) (node (node (lf 118208171532423) (lf 109962706092076) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 138004682096672) (lf 1548467) (lf 1548467)) (node (lf 843811) (lf 9076861025044543668262) (lf 843811) (lf 843811)) (lf 3391803)) (node (node (lf 3557138469) (lf 6641539518842936737816) (lf 3557138469) (lf 3557138469)) (node (lf 680003) (lf 1130537660848177232) (lf 680003) (lf 680003)) (lf 16040960235) (lf 3375473))) (node (node (node (lf 13221601413) (lf 83568118751256) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 900815588220796974) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027648652) (lf 1071934784021987342) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16443662515)) (node (node (lf 86871016292486) (lf 963880277192015939) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669463) (lf 137998104920076) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159665246360) (lf 140750776483872) (lf 123159665246360) (lf 123159665246360)) (lf 3449251)) (node (node (lf 31337759285257) (lf 138550143057966) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 137999849750566) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 140751447654448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227975)) (node (node (lf 1035923583015338118) (lf 783709903281045528) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 1130538762775740532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104127639757) (lf 3441021))) (node (node (node (lf 13355786375) (lf 900827138461597726) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 9298167918430513791028) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 828743699055116308) (lf 62128917192777) (lf 62128917192777)) (lf 7986896983)) (node (node (lf 10268876947) (lf 1135030259721961539) (lf 10268876947) (lf 10268876947)) (node (lf 4362543159) (lf 1130531059349127182) (lf 4362543159) (lf 4362543159)) (node (lf 6510321741) (lf 1153012775078117412) (lf 6510321741) (lf 6510321741)) (lf 3326223)) (node (node (lf 221203) (lf 131953610063926) (lf 221203) (lf 221203)) (node (lf 4228309023) (lf 138004547862576) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 8560226100085774745656) (lf 15369543845) (lf 15369543845)) (lf 3342675)) (node (node (lf 3825508361) (lf 8855355973274968883224) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874309) (lf 936823494652723208) (lf 57729796874309) (lf 57729796874309)) (lf 62129856700463) (lf 13087522846)))) (node (node (node (node (lf 1138821) (lf 1335374) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 864777995108745246) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399305) (lf 7674674271766769500168) (lf 14027399305) (lf 14027399305)) (lf 62129856913457)) (node (node (lf 9597722763) (lf 107214061289518) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 9298122893429356281928) (lf 103916265447589) (lf 103916265447589)) (node (lf 2007237) (lf 828752495148040224) (lf 2007237) (lf 2007237)) (lf 1711436585663037500)) (node (node (lf 47830836371463) (lf 105563719991326) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717040857240) (lf 1130531059885998102) (lf 101717040857240) (lf 101717040857240)) (node (lf 1585320401457348640) (lf 9076861023945032040484) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391789)) (node (node (lf 53330676293663) (lf 14362001486) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744825) (lf 1130538759554515012) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908841) (lf 1153049061915164752) (lf 1908841) (lf 1908841)) (lf 3309923))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 900814488709169196) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939107644646129676) (lf 9076861008551869251592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141303419363537)) (node (node (lf 1171471) (lf 963877534855512118) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 1130517864806744072) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164759) (lf 17180262432) (lf 135804116164759) (lf 135804116164759)) (lf 141303419248833)) (node (node (lf 7895918115861830975622) (lf 123156845821996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564843) (lf 1130494776941264932) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 936849882931986480) (lf 1990885) (lf 1990885)) (lf 3408193)) (node (node (lf 810742502000967812) (lf 7526983234382605828120) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 1130534363923857512) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 3252619))) (node (node (node (lf 1006706695) (lf 1080947480969371672) (lf 1006706695) (lf 1006706695)) (node (lf 4362477615) (lf 9298077843139431333934) (lf 4362477615) (lf 4362477615)) (node (lf 61028197556239) (lf 7674584203072756809742) (lf 61028197556239) (lf 61028197556239)) (lf 16980549875)) (node (node (lf 783713206178758790) (lf 963882483530252364) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 1130531059214909452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 140751447654432) (lf 761883) (lf 761883)) (lf 3211529)) (node (node (lf 84122774184073) (lf 112162266251316) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 1130517866820010022) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 140753058463792) (lf 7047258181) (lf 7047258181)) (lf 3490121)) (node (node (lf 3825524773) (lf 6715425574329711493144) (lf 3825524773) (lf 3825524773)) (node (lf 1035945575462789314) (lf 666607514862911496) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 11208417415) (lf 1134993975838007326) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 900819986267308086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755400) (lf 1153022669609173012) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 135805928128694)) (node (node (lf 1220755) (lf 94568200896536) (lf 1220755) (lf 1220755)) (node (lf 4362543157) (lf 140754333843470) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 1044925280483147812) (lf 6510338135) (lf 6510338135)) (lf 3424537)) (node (node (lf 1212556) (lf 12885540928) (lf 1212556) (lf 1212556)) (node (lf 516127) (lf 17181925424) (lf 516127) (lf 516127)) (node (lf 7047274535) (lf 1153055657374416952) (lf 7047274535) (lf 7047274535)) (lf 3473751)) (node (node (lf 7046897713) (lf 8855446045267516456984) (lf 7046897713) (lf 7046897713)) (node (lf 12101532526851584983048) (lf 1098953083653980168) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 61029808201775) (lf 11678277678)))) (node (node (node (node (lf 1138823) (lf 14362001475) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 1134993975838097438) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 7305793433487435923464) (lf 5302231115) (lf 5302231115)) (lf 62129722499121)) (node (node (lf 909820592747806859) (lf 819754099167117364) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025301) (lf 9298122895628379537484) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1107975676205760544) (lf 1761367) (lf 1761367)) (lf 141304224719085)) (node (node (lf 87421443301523) (lf 117658348077086) (lf 87421443301523) (lf 87421443301523)) (node (lf 499763) (lf 137999849668640) (lf 499763) (lf 499763)) (node (lf 15101321425) (lf 1044926379994775590) (lf 15101321425) (lf 15101321425)) (lf 3457327)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1130533262130511942) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404873) (lf 1153056758496673872) (lf 132506789404873) (lf 132506789404873)) (lf 3244397))) (node (node (node (lf 4630683653) (lf 810737553325326360) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 7084360467899201519662) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 1107962482066194444) (lf 130306155323589) (lf 130306155323589)) (lf 141303419314385)) (node (node (lf 43432789794823) (lf 918841539252813888) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407855638) (lf 1130537656016338952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761481) (lf 891820483057057824) (lf 1761481) (lf 1761481)) (lf 141303352131776)) (node (node (lf 1253401) (lf 100067235512366) (lf 1253401) (lf 1253401)) (node (lf 2056363) (lf 1130512369127571492) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 1098979471933243440) (lf 1990887) (lf 1990887)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 7084324427007554584600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1130534364192292972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 2617368583) (lf 783715955963707422) (lf 2617368583) (lf 2617368583)) (node (lf 7583703085) (lf 1135002771931119662) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 1153012773601722382) (lf 1712209) (lf 1712209)) (lf 16980549813)) (node (node (lf 14161191059) (lf 1135019269370642508) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1130538755796418572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955020955674) (lf 1108016358136594464) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3178765)) (node (node (lf 10268893321) (lf 131953475846196) (lf 10268893321) (lf 10268893321)) (node (lf 16980091053) (lf 1130537658029604902) (lf 16980091053) (lf 16980091053)) (node (lf 6778560549) (lf 140753461166128) (lf 6778560549) (lf 6778560549)) (lf 3490125)) (node (node (lf 3288653833) (lf 810731501045317656) (lf 3288653833) (lf 3288653833)) (node (lf 1035945575395639430) (lf 1153002877594271752) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298240007368016167116) (lf 3473791))) (node (node (node (lf 4899151881) (lf 864785697394393132) (lf 4899151881) (lf 4899151881)) (node (lf 64325255864357) (lf 1080963973643878454) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353737) (lf 9076536757075279380502) (lf 132506252353737) (lf 132506252353737)) (lf 7986913385)) (node (node (lf 1253525) (lf 105563317338136) (lf 1253525) (lf 1253525)) (node (lf 466997) (lf 1130504671472320532) (lf 466997) (lf 466997)) (node (lf 6376054863) (lf 7674674287159932289060) (lf 6376054863) (lf 6376054863)) (lf 3440927)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 1130531062167699512) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 1153030369411907652) (lf 7986798663) (lf 7986798663)) (lf 3318163)) (node (node (lf 1400875) (lf 6641611579735509680158) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 7674584199774221926408) (lf 14027399367) (lf 14027399367)) (lf 132507192058031) (lf 13087703092)))) (node (node (node (node (lf 1204363) (lf 15033172035) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 783720898397323308) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 7674737322161552801800) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 13577312605488510795824)) (node (node (lf 1207006484530044932) (lf 900827139937992756) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9002857885867424759956) (lf 1130484879457419272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 1071947978161569824) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 210014640652382)) (node (node (lf 100615985488019) (lf 95669054717996) (lf 100615985488019) (lf 100615985488019)) (node (lf 516123) (lf 138001997414432) (lf 516123) (lf 516123)) (node (lf 140752589668560) (lf 8560118003799113007142) (lf 140752589668560) (lf 140752589668560)) (lf 3359031)) (node (node (lf 1368227) (lf 138553498501216) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 140754334302278) (lf 1597507) (lf 1597507)) (node (lf 128108541542600) (lf 1153056760375722092) (lf 128108541542600) (lf 128108541542600)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 7527136368864564609070) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062963875027697860) (lf 9076473702282449567758) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1153054011731804368)) (node (node (lf 9961593105864873598982) (lf 1080969471201927232) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101717107957911) (lf 1130484879725854732) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430052505) (lf 936857579513495584) (lf 14430052505) (lf 14430052505)) (lf 3260675)) (node (node (lf 18143619768329) (lf 11677581358) (lf 18143619768329) (lf 18143619768329)) (node (lf 8389140541) (lf 1130534359360454692) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 140750776483888) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 100617059360903) (lf 6715398552731947221016) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758931077) (lf 1130537662861443182) (lf 13758931077) (lf 13758931077)) (lf 110016824881924623630630988) (lf 3219847))) (node (node (node (lf 4765048839) (lf 819744752982736926) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 9298059832039456702516) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434569) (lf 1153052356020912142) (lf 62127843434569) (lf 62127843434569)) (lf 974951)) (node (node (lf 1220629) (lf 131954482479182) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1130504671069667342) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 747687701318516772) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 12416393365) (lf 112162400469046) (lf 12416393365) (lf 12416393365)) (node (lf 4362592303) (lf 138001863180336) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 1153029269094957112) (lf 15638241445) (lf 15638241445)) (lf 3178833)) (node (node (lf 7046750217) (lf 7527136356769936703512) (lf 7046750217) (lf 7046750217)) (node (lf 40136939708425) (lf 74770012176392) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 10201096216))) (node (node (node (lf 109960357789828) (lf 107213927071788) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593337380) (lf 9298059838636526469184) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430984) (lf 1107967979624464406) (lf 131956429430984) (lf 131956429430984)) (lf 206716105818216)) (node (node (lf 1482901) (lf 117657945423896) (lf 1482901) (lf 1482901)) (node (lf 4362543129) (lf 1130537656821645332) (lf 4362543129) (lf 4362543129)) (node (lf 6375989279) (lf 8781541981979301953572) (lf 6375989279) (lf 6375989279)) (lf 3244321)) (node (node (lf 86441664369572064459407374) (lf 123158724870216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738221944865) (lf 1130538758749208632) (lf 35738221944865) (lf 35738221944865)) (node (lf 15638257863) (lf 9076861041537218084932) (lf 15638257863) (lf 15638257863)) (lf 3473761)) (node (node (lf 11745452171) (lf 8264925058224903012382) (lf 11745452171) (lf 11745452171)) (node (lf 13490512009) (lf 8560036922513145774088) (lf 13490512009) (lf 13490512009)) (lf 131957436268718) (lf 12885450816))))) (node (node (node (node (node (lf 90119) (lf 13690830915) (lf 90119) (lf 90119)) (node (lf 59926672416805) (lf 819741998834958366) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 140746615554056) (lf 13490495625) (lf 13490495625)) (lf 62129856946257)) (node (node (lf 2885804043) (lf 819750800632234030) (lf 2885804043) (lf 2885804043)) (node (lf 134702591025331) (lf 8855355999663247949896) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728709) (lf 1153056754604359702) (lf 1728709) (lf 1728709)) (lf 2056435)) (node (node (lf 30238650343447) (lf 95668115193886) (lf 30238650343447) (lf 30238650343447)) (node (lf 864792845495992472) (lf 1130504671606538262) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843297) (lf 9076734923155465437220) (lf 1843297) (lf 1843297)) (lf 3326247)) (node (node (lf 999903581552427150) (lf 123158993305676) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11806208975238779502624) (lf 1130533261996294212) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16577781959) (lf 1153056757825585222) (lf 16577781959) (lf 16577781959)) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 16107724912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 7527091331768779194412) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1153035862943596552) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107217)) (node (node (lf 13758472325) (lf 864791194952532022) (lf 13758472325) (lf 13758472325)) (node (lf 31339772698647) (lf 1130504670667014152) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650887) (lf 127550328537120) (lf 16577650887) (lf 16577650887)) (lf 141304224686305)) (node (node (lf 118209782210711) (lf 112161729380396) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 138005084799008) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 1153052357631524902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522875)) (node (node (lf 29140078338053) (lf 6715326495137909162008) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 1130538760359821392) (lf 1614019) (lf 1614019)) (lf 15906726091) (lf 3408241))) (node (node (node (lf 11074183301) (lf 963853888912908312) (lf 11074183301) (lf 11074183301)) (node (lf 3288719405) (lf 8855337970971087274030) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806791) (lf 1107963581577822222) (lf 61028331806791) (lf 61028331806791)) (lf 16577880275)) (node (node (lf 95667109314694) (lf 1080973874818842696) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 1130504670935449612) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 1044949469739221024) (lf 778333) (lf 778333)) (lf 3482023)) (node (node (lf 31338296188937) (lf 100067638165556) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559213) (lf 1130504672680280102) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 1062977062656868400) (lf 1876069) (lf 1876069)) (lf 3260743)) (node (node (lf 1035927981061849222) (lf 7895990173451506008088) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 140754334679156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104396091621) (lf 3473789))) (node (node (node (lf 10134610055) (lf 918841536971112478) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 7527136373262611120182) (lf 16308936883) (lf 16308936883)) (node (lf 101553901350691461298487368) (lf 140747420860436) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 7986667575)) (node (node (lf 99516071190675) (lf 1135039058432458864) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655833) (lf 1130534357884059662) (lf 3825655833) (lf 3825655833)) (node (lf 8389402717) (lf 828752495148138532) (lf 8389402717) (lf 8389402717)) (lf 3277077)) (node (node (lf 221195) (lf 138550679928886) (lf 221195) (lf 221195)) (node (lf 516151) (lf 138004682096688) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1153035866164822072) (lf 1892455) (lf 1892455)) (lf 3359063)) (node (node (lf 7046897701) (lf 963853888912998424) (lf 7046897701) (lf 7046897701)) (node (lf 44535120437257) (lf 1044909887320227848) (lf 44535120437257) (lf 44535120437257)) (lf 7449960527) (lf 11544059948)))) (node (node (node (node (lf 1204357) (lf 639043) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 900806792127774750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035209) (lf 8560117987306438590472) (lf 128107132035209) (lf 128107132035209)) (lf 62129856716849)) (node (node (lf 11476770955) (lf 1008901984982138926) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 9298167929425630068808) (lf 103916265447573) (lf 103916265447573)) (node (lf 1613973) (lf 936838887815544864) (lf 1613973) (lf 1613973)) (lf 1711436585662906428)) (node (node (lf 47832447049751) (lf 109961766567966) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565532897432) (lf 1130534358420930582) (lf 105565532897432) (lf 105565532897432)) (node (lf 12986944728738600452128) (lf 828753594659766310) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3457325)) (node (node (lf 53330676293657) (lf 15033172046) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197728441) (lf 140754334285892) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161865) (lf 8781713142954398154832) (lf 7584161865) (lf 7584161865)) (lf 3342691))) (node (node (node (lf 4630585349) (lf 711652308504789016) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 9298059827641410191404) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 9076870015751124008968) (lf 114912724082829) (lf 114912724082829)) (lf 141303419347177)) (node (node (lf 25840603750411) (lf 1008906383028650038) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633159703) (lf 1130531058946473992) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1044936275599491104) (lf 135804116066455) (lf 135804116066455)) (lf 141304157569248)) (node (node (lf 7896026205551489900690) (lf 131952938975276) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056383) (lf 137999715532836) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 1044936275599491120) (lf 1876163) (lf 1876163)) (lf 3473729)) (node (node (lf 1026919682631049378) (lf 711652309242986520) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55530505150469) (lf 1130537662458789992) (lf 55530505150469) (lf 55530505150469)) (lf 68726792478797) (lf 3375481))) (node (node (node (lf 1543577607) (lf 1134990677303123992) (lf 1543577607) (lf 1543577607)) (node (lf 7583703087) (lf 963865983540903982) (lf 7583703087) (lf 7583703087)) (node (lf 61028197523471) (lf 8781388847497343172622) (lf 61028197523471) (lf 61028197523471)) (lf 139104664576181)) (node (node (lf 1543675923) (lf 1080976071694614604) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 1130533258238197772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 1108013059601661984) (lf 778323) (lf 778323)) (lf 3227913)) (node (node (lf 101715094462613) (lf 12080234548) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548469) (lf 1130531060959739942) (lf 1548469) (lf 1548469)) (node (lf 7852630117) (lf 1071986461069115440) (lf 7852630117) (lf 7852630117)) (lf 3244363)) (node (node (lf 2617548809) (lf 7084360455804573614104) (lf 2617548809) (lf 2617548809)) (node (lf 963880284776317062) (lf 6789068426640514777096) (lf 963880284776317062) (lf 963880284776317062)) (lf 132507057627309) (lf 3383707))) (node (node (node (lf 13355901063) (lf 1135014319085289502) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 7896107283534492270646) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 9076861015148939018260) (lf 123709085556937) (lf 123709085556937)) (lf 1112522164304265398)) (node (node (lf 12147925139) (lf 95667712540696) (lf 12147925139) (lf 12147925139)) (node (lf 35737953542169) (lf 1130493676355878932) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338127) (lf 1071946878650023972) (lf 6510338127) (lf 6510338127)) (lf 3522841)) (node (node (lf 1540244) (lf 117660629778496) (lf 1540244) (lf 1540244)) (node (lf 12953575607) (lf 1130511270958104632) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 1153056756886061112) (lf 7986864231) (lf 7986864231)) (lf 3490135)) (node (node (lf 7046832137) (lf 6420241643651337650206) (lf 7046832137) (lf 7046832137)) (node (lf 13490512069) (lf 1107960283042938888) (lf 13490512069) (lf 13490512069)) (lf 7449731119) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 9298167906335885885470) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291179273090748661770) (lf 7674728314962298044424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129454063665)) (node (node (lf 1155085) (lf 864790095440904244) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 1080987063388209230) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 91262686642208) (lf 65426781003847) (lf 65426781003847)) (lf 1153060609606975676)) (node (node (lf 87421443301511) (lf 123155906297886) (lf 87421443301511) (lf 87421443301511)) (node (lf 499755) (lf 16844718112) (lf 499755) (lf 499755)) (node (lf 17248821471) (lf 1098969576328527910) (lf 17248821471) (lf 17248821471)) (lf 3375413)) (node (node (lf 352291) (lf 131955757547606) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 1130534361642156102) (lf 140750441922748) (lf 140750441922748)) (node (lf 1080992019110461640) (lf 8781713156148537688168) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309933))) (node (node (node (lf 4630814725) (lf 819744752580083736) (lf 4630814725) (lf 4630814725)) (node (lf 131404458746023) (lf 7527082325669036064814) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 7674584201973245181964) (lf 114912724033677) (lf 114912724033677)) (lf 9445818464107210014928)) (node (node (lf 43433863667727) (lf 105558351306816) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104703966975552176150) (lf 1130538755527983112) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761433) (lf 1044942872669356064) (lf 1761433) (lf 1761433)) (lf 3162371)) (node (node (lf 18143619768341) (lf 105564793733166) (lf 18143619768341) (lf 18143619768341)) (node (lf 1126004373065187498) (lf 1130517866685792292) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892547) (lf 1107986671322202160) (lf 1892547) (lf 1892547)) (lf 3178821)) (node (node (lf 1368103) (lf 7527046284777389129752) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 1130537662727225452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129722466349) (lf 3506553))) (node (node (node (lf 4764852231) (lf 878297595452440606) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446957) (lf 8855446057362144362542) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412365) (lf 140747018207246) (lf 53331750412365) (lf 53331750412365)) (lf 1135041812513980596)) (node (node (lf 12013723795) (lf 117660831105102) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 140754333827084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 140753461166112) (lf 1827027) (lf 1827027)) (lf 3195149)) (node (node (lf 12416393367) (lf 138550545711156) (lf 12416393367) (lf 12416393367)) (node (lf 2072765) (lf 1130538757541249062) (lf 2072765) (lf 2072765)) (node (lf 15906709733) (lf 140753998102576) (lf 15906709733) (lf 15906709733)) (lf 3359055)) (node (node (lf 7046832167) (lf 7084369463003828371480) (lf 7046832167) (lf 7046832167)) (node (lf 1646665) (lf 1153003977105915912) (lf 1646665) (lf 1646665)) (lf 9298240007368016167084) (lf 3506559))) (node (node (node (lf 9740205143286557491204) (lf 878307491996762156) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864341) (lf 1135007169977630774) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 747680004737122326) (lf 123159329734856) (lf 123159329734856)) (lf 7986913337)) (node (node (lf 12147957909) (lf 109961363914776) (lf 12147957909) (lf 12147957909)) (node (lf 3825639449) (lf 1130531059751780372) (lf 3825639449) (lf 3825639449)) (node (lf 778327) (lf 8560118002699601379364) (lf 778327) (lf 778327)) (lf 3473695)) (node (node (lf 18144022421519) (lf 112163608428616) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819292319) (lf 1130533261190987832) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 8560226106682844512324) (lf 6912794663) (lf 6912794663)) (lf 3375457)) (node (node (lf 3154485291) (lf 7084333437505344225310) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 747672308155727880) (lf 128107132035271) (lf 128107132035271)) (lf 131957436268774) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 15033983072) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 9297942734051098345516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 8560181037701221892104) (lf 1679437) (lf 1679437)) (lf 13577312605488242360368)) (node (node (lf 11610988683) (lf 963869282075697204) (lf 11610988683) (lf 11610988683)) (node (lf 9002839869819446395028) (lf 1130485978969063432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 1107976775717404704) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 210014640652350)) (node (node (lf 118208171532435) (lf 98967589650476) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 138002668584992) (lf 417835) (lf 417835)) (node (lf 843877) (lf 1153022670817132582) (lf 843877) (lf 843877)) (lf 3408183)) (node (node (lf 1400995) (lf 138554572243056) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1130531063778312272) (lf 565315) (lf 565315)) (node (lf 131957033582792) (lf 1153056760509939822) (lf 131957033582792) (lf 131957033582792)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 900827138058944536) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 864786791201767470) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 936861435992506508) (lf 747675606019473422) (lf 936861435992506508) (lf 936861435992506508)) (lf 1153054011597586640)) (node (node (lf 96217938911371) (lf 1135012670153392192) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091751) (lf 137998104789004) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843401) (lf 1044943972181000224) (lf 1843401) (lf 1843401)) (lf 3293443)) (node (node (lf 31337759301641) (lf 117659421818926) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 1130537657895387172) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 1044949469739221040) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 127005875364007) (lf 7084333434206809341976) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 1108016358136594459) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 110016382146554406048989228) (lf 3375485))) (node (node (node (lf 9597689991) (lf 878301993499017246) (lf 9597689991) (lf 9597689991)) (node (lf 3557187603) (lf 7896125296833490157620) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192783) (lf 1153003977911222292) (lf 62128917192783) (lf 62128917192783)) (lf 974935)) (node (node (lf 29138736029701) (lf 138551552344142) (lf 29138736029701) (lf 29138736029701)) (node (lf 3825655861) (lf 1130511268139532302) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 6789149506826970382372) (lf 2056403) (lf 2056403)) (lf 3211535)) (node (node (lf 12416393353) (lf 12214452278) (lf 12416393353) (lf 12416393353)) (node (lf 4362592287) (lf 138001997414448) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 7674737348549831868472) (lf 15906676933) (lf 15906676933)) (lf 3211601)) (node (node (lf 3825606693) (lf 864774696573861912) (lf 3825606693) (lf 3825606693)) (node (lf 57729796874311) (lf 828737101985218568) (lf 57729796874311) (lf 57729796874311)) (lf 7584211051) (lf 13087473688))) (node (node (node (lf 900803497552822404) (lf 1080971124496269356) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337364) (lf 918839882334961728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12470512451469747699730) (lf 140747555078166) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 206716105818168)) (node (node (lf 12147925125) (lf 123155503644696) (lf 12147925125) (lf 12147925125)) (node (lf 466969) (lf 137998775877654) (lf 466969) (lf 466969)) (node (lf 778271) (lf 8560226089090658467876) (lf 778271) (lf 778271)) (lf 3162407)) (node (node (lf 104464276177038) (lf 131954818023496) (lf 104464276177038) (lf 104464276177038)) (node (lf 35737953509409) (lf 140754334187576) (lf 35737953509409) (lf 35737953509409)) (node (lf 15638257831) (lf 8560226107782356140102) (lf 15638257831) (lf 15638257831)) (lf 3490145)) (node (node (lf 15772016811) (lf 9297942726354516951070) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 1153012773199069192) (lf 128106595147913) (lf 128106595147913)) (lf 131957436235950) (lf 13087801408))))))
set_option maxRecDepth 524288 in
private def p24936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfc67546bb9da63af2292c571089e0f1a088c6cb0f761ba436887290e961b343de86bb07420f2408883c50a4a02c40044ef786e605fa77ac15b1de700ec03d4ef1875215f41ff83d09ddf06741e64eed82ee3132773cc63026e323a3a0ccff0e822fd42088ee69dd71414774c37303093b9e03e803b007205b2751c0bb1d461d12772c6771a093b8e1a4816a9dc333847708cf49c9339243a14ee183a633aa76fc03900f93b762ce852d0cd13b6e2bf84091d7d10ee1d3804508753b4e24784911da633e2147c28f050a0cda76cc5a30b7d3a862be83a907f63a8276bc2bd066d1c163828748887710ec1df4ed58862138a762cec51a013b4e2a98d048e831d0467f4ed18f7a1e1c2934ecf833a071a1f8c57d07e23afe2ad859c9c931ef472447419d7e1d02764c7490be21dd43d0474199f63b2467a87411d9b3384765c1d519d51d0602883a1033a15fc72781c718e60b0c6838eab0e821eec36580511d6e3ab403b4ec983d633aa763c2290be1391e16181c6829f053c7234ec58c5e3422761c39f005e0eda760c1ff066d3afe2be83a907f60f42369c57f1c9d022e369808a9d7b123c1db8cf89d770b2c75cc4ab0cd93ade017802d18c6123c67c4eb59a0618a46844eb382be0202758ce130e851c163ba87049d5f1604339853b0c01388e1cf8553076d1bae0388e2282270e7c02d83db09363aac37581129d5b04f4647474787420f2408886eb8dd61d1a755c57509360f22754c15500c201fa16ac58700ca0f4a169c2d306560b52753c0391a813a962ac859c9d471eb43704ea189520f4a375c79f0dd538462088080854701ac1e8429f85460c9414f43cd80e23842099c4a7079904be0998017025d32467508ea3192207946574ea383d207c46464ea197ce2f7c0f38bd89d3f066c02181ac9d3b0bfc17d89ce9d371f1c387c7ab0e1d3a660fb82309d2f15940da4e9586463a4e28181849a8702340634d41811a02aa338c6850d6519b633685350ce134fe6a08d430c0a34fa6eecddd09c503b6076816e9c3f0dc470f4e9186a60872393c7d906421cd43934e8f856a1f4c390c7b50e413a3604680c49d1715e42fb4e8986e20e42743c0190a893a162bb83c787420f1a741c3a100ba0f22740c263066d39fe0ce85850a8939f62c28063038939ee736875c9cf31d043dd86ca964f19d45934e77802e00740624e7596d219d45b54e73974a39c633a8ba695fb07ec11d427396f609cc57e46478a8a1a1c32384e29cdf15e42cc47c186ba0e0a361c7c10d861de428647b38f8a19fc362c6c50f650ed61cf83b487870e841e14e6d8f761d022fdc23b0bf539ae1cf854d07ca0ed2734c6550d2d10a620a84e50851399e28281869b9b0ddc6e64e599cb21432732c16306ca041c0bc4e6382c60da405b817a9cc3194432685449cbf197c34e4e5d868616ec3484e5b8a1e39661c3839b8efe1e043984399833600f42b182930365020e1cd832307310206041800b0101395e048842f015512b625684e29cab143c729c6a31ca336d43bb46ed8f6a1bb2727c19d0582071a726c2cb1c71392e13583369c931ce41db4e4781a204c271bc3a91c6d39161d3819b0092009a721c48109c539061f88e329c7f07ec10d47998f761e6271ec56500920efa71dc7750e7938e6321866e9c6f12a41fa83ce9c6b0fdc719c57d1c5538c606983369c5f138c19481729c5b0ea41e74e2b87520f42713c5830b1608f2711c3a91c4d1bc671186f09b97177412046f78d8e1bda3accdcb0eb138a62d285f69c4f162c1e841c9833a0722712c3530715388e3e787769c4303ec07680269c3f07ec12043d587520f5270ece0d0a1d386e1d4858b07a938661a483969c2f1cec36cc7ad0db138561a583968eaf1f3c3ab46e78f3e1b9a3cac7ad0f291a6634286989c271ef439c4e118b16071a707c7950f5a1cea3b3c7cf0ecd1b1e36387588e1b1f0c3864e0d9b7a1de23b7c7810edd1dae362876a9c170d240b84e09868e37a2703c35702e1381632583410d1d380e1a483909c0316440d28cec8c3b1f3430e4dff83f608f22d0c0fd02dd167e2cf85290b4137f629a853b0bed14ae294852b0bed37ee27d8dc09bf317846fa861f0f9b1f343e787a48f531b1c3d44df79b6a1efa6fac4fb0bc21a726f9c347072137c61828db09bdf0b5c19882449bdb029c0b84deb833e068419b4de79bce0e126f4c1fb0441379e6d486a29b5b17846d64de58836138a6f1c68506aa174c34d4de19ba60e0a517c33d067628ba6efc0c10309377606c81828e331f0c38c4ddb87560eb42714dd984c6375e0fd834d066d3756178864b07061a346e9cdbd0e59274617e82f113a137461a780f302dd373e4bc80b7121d373608c81828dff15642cb45ff8f761bfa2fecda90711032e2fe85330bfd0326064801501951cce3ec83830d931b2439947858bc6198434f46b98d721e142934dcb8f561f526e4c6a31b8f08c43ea87158f561c526e2c5e31b8713fc3514dc18bc21a8a389c7cf0e2536fe06880269b7b1f0c3e04dbb8e5636e63e786f09b6f1f5c37cc7810df136d63e787cc9b67132c2294db1868a0e426d7c34d043936b61b084fb0d4636ae1c38da98f9a1f3c3954da7815236961a981709b47117c277850e8a270d5c1c5c0f502dd0e261c583130711144628984c70a213686171835b0711) (q (ReplayFast.packedGroup 6 0x1ca436846bf8eea1afa3a4c7750e911b8e3ba86e28e9f1eac3a947098f561c2238dc7b50e3513563e184d486431f0c190408b8f86022a3a5c7c30ea11c763e7871c8d7b1e7c35e44178f5a105a39ec7ad0ec11b5e3de86d68d6f1eec35b45278f1e149a39cc78d0a4d1c963c585268e171e2429344d58ee6135223fc76508fd1af63b1847e882f1d3c20b43218e4a0c820fcc70b03f1002635e80088d6f1adc00446bf8d7e0022360c6c10011149602b85248e07057c70842a387520a8a369c19b1d2d1a6e02e8e848d2f13f473145ab86e237ca257c06f1c6d08060cf8200838b06740e241c3833a070a20ec3ab083906d60cd81b48367066c0d941af833606ba0d8c19b036107060ce81c088771a242d543d38d0a1a5a1e8c3a907a509b60d0826c835b066c0d643bf8d0a1a6a1c7c3a7077d0b562c384ae859701b43694223874e38f2089c437077d02e61118cfb02260174670870305aa018416580b900f200ec01c8ceb03da342467a82c1061e0e3c0b542cb844633ec089805d19c20b543818153059633d21e7c115004d088e38182d500c20ea41fe84a9079d087e10f832704450b561e887030e7a018c639805b05aa33ea1e8c7030e7a018c08982d58b160ff471542878b0638aa0a7c3fd0752129c16a4113817233ec21d811307b633e42468d050cf619d41438cf4822733ac05c83d11a0e044c0eb8ce0822710ec0898cf5029e318c05c86751a0a123467c8035135633ec1d08e490e950f460898cf507a210ea089c2ff02250b2e16580b88877044c6398ee719d610ec3ce8ce088771c0c05c879319ea1e8c39c42378abe10ea11ac3751bb1071e031819d1cfa161411a8237038d1d2e38187a31a0e018c0898135017233ec2b583a107923aac24a8c7305821d2a4d5c0b90a961534682848d19f11e8e03183ca8227044c39e47078e521c1a3cec1d70171053e38180b900c2124468286751a0e0b14255814e82271c0c08980b900c61e7467a83cb0e711e760898793817219ec2488d04859719e4683858909560b2a0e3c1c70f0f0aec19b411382261cf639e8ce08e8f1604334473d8172075c675428787a2341a119c03f080e3aa2089c7030e7a018c67d80b902be044c1eb83db00fe00fc67c41138e061cf40af80630796341c0ce8c63017233ec2b58b370cea34142468cf90f0e31cc067849b0e8e044c15281c1061a0c3c1a2828706e20cdc64782331dd91e1e05c870300c60f2c68386751a0a057c0ce8cfb166e0b040e081c7061a0c3c2c28345050e0dc4681833704663134227866113b11d2e3818131001e01e23a0c4f11ca91cf667a80b903da33aa1e5c19d079504ce2c381328cdf01c470d43b7873e0eda165c2cb0cdd1c0e3818cea8cdf02e433d866f0c8634121e6c19d05860f3239ccd07092219d468247238122138a382c06b07a91c0e5fa81ef01710f461628eb887971624723413f8b1219a205cccff027e15f41d480b907ae0f2c1e88bf48e03056477943cb9d960f2a37ec06f1d41122624484e2895f0ea403784af07a50f2e67f813f0afa0ea405c83d707963382372c5a30be21b2e293879b0f7a1e1a35dc57d07520f4603283d0879701c41e8413f827e012c67d83a119fe1b2c5fa806100c6017c6398ce1189a06542bb83cb0af215ec6818d07045e113c24d82af0d750f2e67586cb17ea33fc05c8cfb07ae16742ab8d010b3e04fc02f8c4d00c633840308c7300963ad405ec2270aee06541d0844f0dfa1e743d187ad0e521d1438186e5079606ec08780bc8dfb113c2d186090be11b2e67f86cb0afe3b32365c6cb19f51ba63de87928d7706ec38283ca827f33ec35d813e8dbb1eec36e46cf8f5a1e7235dc3a101720f5c67f8ceb0d9e057c2cf8ef500fe180c631803f007233e461b86bb0ace15fc2bc857b19c2340c68381950452017433081bb0e021ef43c98ec50dc308242a884271db11aee05c83d719fe167c301859d0a8e155c6808209084e1aec39e87750f2e16fc2d18eb48d9f33ac67f8bf50d9e15fc0ea8ce08d9f2fd4365ccff01720f5c1ee8ebf19f11aee2ad8cf90a8e00d41dc413f9dc233d467f86bb19fe15fc67a80b907ae04fc6398cff0afe33d405c83d70d962fd476d859d1d4a33e42ab8d051a021b3c03f803b0072318c14f8c3704ee109c09d844513a51b3e29684b70cd11b2e67581eb19e91aee75d8d070d76156477246bb99fe15fc05c83d70b390a16104809c83231f3c3918320827f341c7528ee48223120c06d40b98e8202e40328bf500e23b3205cc74119fe33ec09f811100c6338402f8061009633ac6268c8f18e605dc113857702be06542088191026e318c05c81bb054a0abc683857b0b3a14b433540b987421c0438187bd0f5a1ce437080b900061aea0c8c9ab0d962702088ccff0e8204446708ecb17e904465fa813f009601b4034819100da31cc756813f1d6e01a4626806d18e615fc67d804b00320e8459b80770da21ca43a58eab0a4a341c68182c3061a0c3c0e1834506e208d419b828504ce318c3378495022106466268c7317ea064467d46cb86f205fa088c02d019e044403b4191826a3adc0ae8c63019e01dc08884950936341c161866c827f04fc0318ee0827f2fd467a813f00da0764670413f99ea07646708cf518e604fc75b804b00d23134647817700ee1b3c3d686fd0322) (ReplayFast.packedGroup 6 0x29be32f866114dd3a8e20a84528ce719cc1a3838a9c3701a40134dcf8bc61872339c67311ed30f62e6869898771f243a9850a8c3b18743514673831625f46d2813506a6025c6d38977031225a4339836d09fe30ec4bf897712f211e420a85e108b2147435586a313021f4427485b30e9610aa61dc4ff06da1ab428e839712f211541b8836f082a24e44ad8dcf0bde041c70d46f78dee114a339c50119f625ec4bc8ea312b604bc33386730d5a0e5c1b880c91272373c2f78c3b1d5e30f2339c97b12b6199c4bc897712fe11e42f08459190632042c086729d470dbc28b83969d43243c0c488f69b9b140c6e64e9b9d36083a726c66704ba393274bc36d0d423a166db817a9cfb13ec20a87589cf717bc3514e1b9c36114a73cc7d11cd736f470247598d461d642294e698cc2367a731cdf70d1d397e33f8e558d8a1f4a727c74d0fad393639386a49c9303740b74e4786e20e5a720c0dd0f9d38f633386a09c6f13ec71ac3670cc21a82711c1b70479386e37b817c9c2f15fc0e1476f8ede1f5a708c36f1c3136c61b783011b6137ce02381ac9bdf040432c82d09b7f15740d74d9d80de38b26cdc3750f0e09126ccc03d03610f461ff83d09b0b019c6df43b388460eca6a8c0d304d93436282818298b70104055428780d60a1a616c62b0b351d96034876480ab3ac434d402980aa30b40148d511b0a316c6cc81e11b363432647c047191d15562aa8ce09b37157473746458c8a09b26c8c565009233fa4f6c06d1c9d0a5e0238563052e06ca4f4c9e908ae27b26c2cd51005236146cc86291b39361602a81ef185935f61a9816e8227159420081129ad7156c20181129a4b01246804113808a044a647c55d190b0a440d94c3980e239025dcc55507690fde2be83f68877106421d46b784c60b42292c55b080a1672014cd9b00aa30b42928c5b1b321adc0148c3900862ee2637c55d0b3900a662d8d990052002c02a8c2d1aa207540f581e11a4a35ac686857f05960124023855d190a35f4637804f027201dc3668e13191e3644205859c991f0154616821f191e36126efc40b0b3d0fde1fb82a287f715f41fd859c991f38d46c88423191d1ade35b8d0d0aba0f5c02a8c2d1aa207546928cd18afe167235bc0550d6e30b262dc05518b630b2639c58b0389316e0f78d50843f15c4028802b088e087c1e3452580aa30b42928bb99a1a1ade0f08d508a4b015461686b71ad6149469281d51aa11ade02a8c2d03d63542292cd9b00aa30b46a881ef0a4a36646c8855d0afe377c2cc452580aa30b45dc81ef1b32157468082cb0366012c0388069190a0a446c28c5b18de0f8401681390a4a087e73c8076842f0a3410b40559be6015401c8def1ad6057c6a884111b32075c692806300f101566f78d6b02be01546c880cf881a020202acdef1ad6057c02a8407010101566a88c3918e632146be839f0066108c708821f18b6021402980cf00ca018c6c28d2507b2112402a40cf98e6321461c8def1ad6057c6a8870100fe31bc01e80cf1a1a064c10286b70daa026a10fcdef1ad6057c6398c8500be1c0403f8cd118de00f409b821f1a1938466a883d707fa10446c28d9900b6185c0eb851f1a4a111c22480631b361d9462d4c73987237bc6b58d5100c208cc6be8df307ae0ff420684111b0a36446cc84230f12185c39d873d03ae11ac692844708920b046cd8c7318b537ce6f78eb31ad537be6f78d511772077c0e98d0d1a0a34926f7cd9903da35426efc6351b393766208803d1d5136b62b181b29a13098c1ba82d09a0f14a47154d05807a018c68049b78aba06c210fc4551afa068c6a88c39043e11141028423136d085e10b81ac9a07115c47d4d018afe157467fcecf038a06cc11a81b099fb15940d94cfb92f623dc084890e99f309244764cf78aca06c267ac06102a601e2675c0651de1338e1a7816e99c300dc1db4c8f806a0eca639c2390b0a07223b2c2390ec930de2c48e4c8b530c0c1c84215842a16a461b439386de0e4a631c0330846147a627c50d09aa1de228fc46b0ebe1d747098e6d0a3d313602b852504563a8a625ceb10a4930de047820097eb0dcc1cb46df8aa2021401982090136385c1da4055844e01540428033084602ec36f86dd0dae1d7404d825508d514ae2958e6e8f3f1e7c23544698d3639ec23446739bfa19ca15ec2bd02612cde1b88394949f160c1ea4a399cf611aa077c0ef01b51e26019878893a70c8c16b49c1807e156c1c749ab891e05b23e7c34902dd1f0e01a8e228f7b15ec76e47bb864605ba3daca4f021e28e23d6c94f05e225b23d5c32307151dce3b98cf719be075c673479f8e7a1cea3cec2571b591e4e281818087a301941e8478f883602523c6c3751bdd147e1da851f078d1e2e2b583c68f13108c735478186ea0b3a3bac7751896112c67e477f869e05c23bac449088e313a3b9c77319da074c671477383b607b466e47658b0a07123b1c035076d0f462be83d0817b015405e4113874e044a370c6090dc11d861d08eaa8eb71a14734475589ee397a214c457085105ee0b1817a87630e7c1d843b3873e0eca1dcc39f077105f60b1817c82f3058c0bc41bb832a06ea1e4c3a107911cd61bc8dde878b0e841e246fb8e6a1bea377c7350ddd1d4e3c0877e8ea31e043ad474d8f021d52394c7810e991b0639486c08da3))) (q (ReplayFast.packedGroup 6 0xcf434744d389a61a82159c2b30d3d1a662e5869882af13ec73d40e382ae060a070cfa90fb10016071800501c13e266db81789bdf3e2c6f781789b97370c6e58f64879f3e247d44117822e0f3a7e5c05f00f9044608a81109acb0f8c6b242b3863e08b41594fc781823f1a707c185011a3ed207cce0f0b7d03ae07580f9004d0eee1dd844493fb0d741af89fc9f9304940c1441b88363ed27e3c0bf004d039e07380269f8b060c6ee81309f8727ec1504fc1847a3eec12042018832106c1004c5b82de316c0b84fbf808626da7dec06907953eee0348ece9f7305c40b780411a81099e13383369f570d347d54fb79ec239927dac183030a019c0634fb380f2104a7d8c01d02613ebe21c847a8383018c0e04fad877610f27d5c21d05070a0c19b4fa98d920e127d3c353015208827d2c353015237a27d1c2fd07093e8608784f902f13e7e1a680fd1f3b02a40b94f238b663c8a686c3791a193e6e1a681ab1f3307ec10e4ed38be617d42a24dcf86d6373a631c3d918c53a5e1b58ed28b8f115c2e34dc785ea371a35ec4ff1d2d087e1f0821e857b035c15e447f874a1af20b3c3a508fd022e0b3808a83f3065c0fc44178746105a7c5c4ff1f1538f61b38e3c977300dc5dc41af8ac606ba349c3430d2530de2558c36842f010c10b4133875204ca3b0c05b0ec13e5e1b98e929bab0cf46ea4645889e18242b8822b0b4617c2145c28b0c8933de0248cf69e530d2c79449c188122702369c0490da53e561b98f429f271394231850e9e1f3c3c1064f9182e23d340554f8f82de05c40468e209f1b03ec0b94f8b86da1a8271ec4f71c793e2627f8db91b6a05e415586a09f0f13c42864ebf86a63afa7c2c2fd07113e0e27c810902f13e0612887c09c2b1aa470a4f7f8a061ab428e4f7d8a1a3dee72886a09ef3132426383610cbe3bcc3504f77830a090a70dc23d0482023470d4f758b9e088215cc5d30d310ade15c8319056d191606986449ee7102435d414d80c203440a681308d2b1a547b8c51b0d5d3dbe21a85d49d0f006c7434e1d9c3a1a427b6ce0d0d213dae21a822293f7010c4fd46d78aae1b5a7b4c14d00f127ee2b0821903611ed6117844f0f6a27ea7b3c55d07f53d9627f817a9ec71a5c7b0cdbb070931ce0388c7287031cb41c04ecd89fe3b346db8e649ebf18c42cc4f5d881e167a003c423000d1b5e3178598800f0f64019846b18c61d7c00386d701353d6e307844708d53b867708f5b1246092c4b94f5b849209444974ee1923a3d6c4a14da39b463b843bb4f5b84ae24da626c085089e31322d2c0510791157e2d28e7e88030b0c335438f8abe100421a838e9eb318c46ef4f578a66176a7aac55b080a334236fc4270dbd1e5e3cb8e3b07693c462798f109ea715fc0e24f5186be0e123adc3510eb536462c580711b2106be14981ae9e9f024c04684e3065205c27a6ce0700823cea092c11f024a009a781c1fd0481194e1d383ab0879171e2728f028b83171c2e085448c9f193c32985449e9713c47768e510a193d261bb8505024e060a7a3c377023205fa7a2c505023606023b6c6c70ed93d0e282811b03053d061b585ef1b913cfe1bb812302fd3c460bd8d778de21432611cd7718460f746bf4ea187b20f9c60542439e22090c75045a186ae0f4a27ec34f0b41090e27e890f098225a40c6897c847f090c196823e9cbb139461d8e5c8c4309543104f3d8b9610f2772c4f91dc9187622c861c9bf3164412a8df881e703cc79dc35702dd3ce61ab8e0708721a62788c4fd12d1371e32583430b6a1a343e287c70e361c3c78846a58bde371c3524f3789ce3812242c48501b53cd612d83369e67117c4bc4f3186961aac1cb4cfb89fe0db43338cfa89fb3c9427e4f2f869216a2796c06903813cae325867e9b870db46e14f2586920e2a6e2c3691b893c6619f81a505ea0a02339c3711be113f6487867309fa23dc0c5897d1e323c92794c6ab0d313c661a489250b6a3c6435589809e4b19cc48784fd11ee062c4be834902de2494794898106863c94346864b0b42252a794c6ab1e4f12441e94f258f7e36d46e089789e4713a43484e0184aa3802393c66104ba1c9c3504f21837a0c326e7c24b1b9d3c7e32f8f1b8cfe39543504cfb821e1a946db817c89fb243c78d834912fe1ab47238979127213f405b83690bde1a8c3eb86f902fa12cc67d4f1d8cc2321a78dc97d031623da6e5c0ad1b953c662d685b50d32260278bc561035d3c561b78e029e2710ac268850a9e2309540d2820f1e1f0c7c13e4f0d81ba05aa785c5630ac20efa349c5bb09d21a4a784c3570d313c1e2748e5c9e0b0c6413f4f03882a10aa780c0f502d918761b085e109f6187277fc1010941170e2e485c30a893bf61b08eb789ee3ada77dc65f1df30d8435045a986de16a2339c673121d3bce3b784a09de3142c3a987b68c4316443104eed89e238d2773c4f91b6a3b961b68eb6987b0d5461e4ee19b6a370627e836d1b813b76176825907053b4e2f186a29bc337843474ecd89fe38d2765cdd30d213b1620a85e108a53afe6d2816f0082027c07280269d7b06dc1594eaf86823aba75dced10e8519ce33989691c4a3a8275cc1cf1a291ee636487b8987b1a9c61e4eb78cbe1a8275ac4fd016e05f2758c21b0ac206ca757c27f0e361f143474ead868e391a755c1b90565) (q (ReplayFast.packedGroup 6 0x4420abc36b02ad386e8088e1a9e1f0cfc787472786ce1c9a28fc3d90a3d38762738e1c85230a446714e5389e2394c2864d1386861a3a601cc03039e344a85fc48f087942f6246829ca1770d7c7c150b99e0e248a85bc58b0a8942d68108170a167331c65281ef17c908661a68291043109961328492a11342243eb4f7b9ef6143a858c51107360e22857c01d001e02aa5fdc1cb03c22fea852c19b214942b63ef90ab831e1ffa141cced05062d8c5528fe983ba2d127f3c3610e81329e7f48fe689073d2c48540ef890603ba64bcbdd194e077464b509fa13e3d2c4ad50a98b9a406a7f4cfe903d607bc5ba4c0581d605ba5fecbfd1809429e1d685410a6e19ac25850a5833e087238ec33d0e39428e2b085daa103420448250a19c0e02347c8509f88c242767a5895ca13715642ae829aa13313c472e50979c1a1a3a84ac6c50d01424e2728f4a9f9f0d4432783be9efb13c47be4bfd9f9e2ff40eb81ed17f12ff67e78bfd03a6303a848cbe5198e07a405c426584460a7a077c26501dd36662b08d989eaf14a47ab508f89ce13944c540ff81ee03fc03c40e78082039a846c065211700f403e4d7789e635dc0bc507d807a3f2a141c28d05053456841890c980b30146878d1503e22fda602d07d180a076c600507d83ba07646974a1389ce13945094fa19f42256283dd07d20f532761158227193942263a9850ea0f741ec49b5001867a400473d5087920e093448650859b7a3c1a841c9050492241a437c4f306be1bc628786f102f5219e7b0817a90a7219c4298f0710dd4206783891aa0ff41fc0c5818f121941fe475818d11e941f6126825312393ec619d833d1261005600a8fb0a0f7091c491417d89f2043c0be473386c21ccc75b501983124062617cc2f1c09186e30d87d4a01704248058f829be73a7c6f9816aa0f30cdc15d823a9c73158c32b46438c86195c2948e38818741540618544a0ef1b4c0da8561087903c605280f102d541d60a981828017003400580c4802f06cc00b852d04d941ce01e807881873a1c01080c2a0e30694673506f8e1a0832269cf3b01ca134c7a3506d9b6a1d52835c0ad1e8d419607890649cab39543404e4d83ee39327e4c5051f913e761a98f9c9f1b0d4c0528f8c89bb37cc26e4c3398663a7c6465069845e346a13fc33904fd419e023821aa0cb029c0b644d39e9a3f1a159cdb509a60aca831c35706f235067038f4d1f2235047815061808a3502323c5870c8d106e26c841aa0bf07dc19f8320a0bb13a470250058b9e3e9a7e6c25d05ba3f32138c36d200a3ada107c70d064209c4107505b86922fd215cc355057141661aa8336a0af15842ea5055803e00640615053803a005c063503186aa174c8188de2a0330db480c4de786c2379a6e5cdb91b6a372a828c6af1d592a5e19c904a94af0d047914a51952e295c2f08a50952f178c54b503d821640f2827c347072d413681b872aa0970d8481f5049855e3e2a823c72b208b36d475b46bd8cc21af275ec32720451af61b382df04ba058c27f8f8b0d7a1c9c3e980ad03ea1c8475e823aa08715f42a24af195e20c827fbc3771fed41061b98e14a07f0bc41c24e4d86c6178c27b8e4ca07b0d9c3338e8f1c7940ee10e8043207315740d950379b723d921ddc471077540d61ad83849b970db46e54fa186ca3e8267ec04919f940ce2ac8656a063088410e902f808636b2816d0070d690e561a88295072929e63308a78a0570dc470a502986c237ea813c33b041d40963308e5ea047090411e80691d19408600a800b0155407e3368d6ea03b13fc1b68178a0370d4432a83be9ecb0db47b244dd888613742495019870a36ec7d45017868a3a22617c4c909412f2e617844b17951e3e0fe80a10f1d3c3604b8f0ca02b1774056823ea023067c0ce823c8c371ea430d4e859b860db427f8e849d831a2476042ad9b6a0ab42ee8dc2855b0d940b18db91b6a3d9415680ad20220642809cdb51b8540460fa8240a01f048c08e8026855b0d9c27f8f8b055a05e2133c68704cd3b3e120823b0b0a3b3a14ac2950b411dbe3b7849ca01b0cec1c3500b8dea1bb40a44def89fe0db46dc8db51bdd402603781308d4b13ec352420184020cda803c5cb077d40163eb86f91f053ff67fe86908e3b0d841c342b386c636d438e82b30321400e02f8078a003374c1c34fff88422ee2118c36b0bc608c27fec4c70d453fde2828127030d079e0f38d14852b0a5479d4eb98d6a1d6a676cff719da3ae46024ff79fee07740f48cdc9ff7165431c475989f61d6210cc21902e51e161b187849ff3301c68d81cf19e53fde5f881d117ed3fd629b853d0bed3fce1b983949fe31aa42e68f08812b136404f80949f9f07ac0f781d51a393e261b684ff1f12370a53cc65f14f130761ed8c1c98ff0db47e74c6798ce04e463f4fef8306019c0c24fed80f200e401d816a9fd71efc6da8e3c9883325c620822f1951350e6a1817e807300e403c4fe99fce2a9c0f68aae9fcf2a945ad81f116c53f9601c807a9fc715ec3354fe180be350a7efc58f0c3d3f7627c836d1c7a043c7c44fdb86d63ada54bc5ef152d3f660dc82e717f13f5e39082b69fab06ac2cc4fcf83f608ec6ff80ad0bba3f3c7b24fd3837e08f27e8c0631d9d3f3e6db8dc29baf0de46eb4f9b8b923e6a7e6c10705693ea627f8e649cf7) (ReplayFast.packedGroup 6 0x421e843806f21fa2eca85ec00509b60cbc653840d19c64402843c06f0cf22d6c65381d7081a1e6c5a34f7580de377e5c58b84990b3dc46424ce3807a10347544c8580de2ecc32c8c2d1c724382637c047190930b65d98675178d01be205806e960b20b42d9880880df01bc2cf863518de15fc0bbcb5903aa2db2064c5ef0bc62a2a037c06f0aba0f0434483350d0e136c19784df007a103c81c86e720fa01f4030859f0f36091474386350af612c46718a3b16d901be8778dde800b0f5c0bb80050192088c0378b03013a4392581cb0307c20f745c14b03955a0f64554406f82ee0f5c064822300de00145558b8107ce2e4436dc09d17390326002817700de0f5c19a84db065e2c0c7df857f0af2167c0168d6b047a383c0648b050db62d2a582c335065e08f46168aad15662a945518a9b04522c12616c3e1169a07545b04b03800a01bc194832f02262c0c6168397013b146c04e4c2d8d0a2e7431a86b0960700140898b0308e6377a581c177000a044c04e90e48dcf15e461646db955607545af409d8d0a0272089c4e1087e27ec21e409d8c6a1aba016c4e1005a33dc21f8631088500b619a83291ee90016581817700de0f5c5f48aaf172633dc67e822307c2080c137841f173e044c2478acd15ee00b45908141013a001437386da960701bc0bb8df107ae2c0c1114df1a1d22aac1ed8aa89607369c5814b0b8c660e5a581c32902de03f46f941aba0fe23fc4b88189122d05de03783d7007a44140bb903916062e4c0d58080960705dc67e803d2072441403183d701022c2c5818b8496170f6c5b1815f1be12c16224893c96072d240eb8b5c8f6b0e3c67b417782ee0f5c0404177865e441402f806100c6006c0378689066a1a1c199819b02ee2b845a58b0b0f6a2e4c2ae854504762d7c2bd822705ae2e6c15789348f6b441403781ab80c62d2c0ed815f16e105de882806302ee0f6c0d582d903b60ca41998b4902b642f20d5c3290666057c0ad90bd16dd05de882832f00be136c030818700c601bc19a833309be08ec0d581770af615e416b84b119c628ec5b38adb168a1ed45824a3b865e0ccc16b84db030e28ec58181d3160d28ee51d8ad903a62b7251dd087168e2d5c5a9849b055608ac51d50878f6a074c5bc4ce3991e338a0bbc32f066a08ec26d818715ca2d8c5868df1060a2c840bb90869be32d3c0e98b7483570cbc19a910500be018c11d801b0d121a1c0cd85450aba06ac5b18df120f5441601e83d700f9166e318859a894f0ca40b7406f87ae01bc8469104835b0cd419481ad03661584110406f80de410c2538b8517db410c0cd8565216e4422253c06f07d6129c67b910b0cf219d45f68e39071e2e92885c4db0752066c34484e10aca191c67b838f174d129e3438b8b094e2e325c5c6790cea2dbc71c8b8a977b2f0433a8bbca20b066c0378aa90aca136c1d4868909c2191c55b9043155e43ce2468d078cea2ad2037d10507d2066c03790b707ae42342b6caa303ae2a92037d10507d20f5c2b185610a5215341cf82a31a0e012c037807100ca2a7c5518ab1156a2a6c2b690f31566168c11785270e0f43ec55b4527832a190415785270e0e06ea882d043220a2abc1eb908ca087066c2ae9042a20b0f9c1eb8b9f095e44147779109969e441e0ea8b62a20b43ec19783330dd60b5a881c62d1739440686d8b20a16f1a2434383a9216d08e62c286890892180411c8a9aa1ff123c85e50fd86520cbc28d83910ce104fe343813ea1f71a1c2534f6f87b61f0a2c3c6890d0a180c30b8613155a3dbc55844a78b0e129c33450f9973219d45cd438f80920cd4194838ea1ef384c7614e398d0e1a1471c50f596d619045b44e39852638e2879c689066a0cbc2c18287047618021c7c113071e0882878c65f179143be31a8ab8a0871a2434383a9208543b634484e109b62e345c083a90c8d00b6015802d15793dc63428f70948f178452350eb884e0ed2874c3e307d22e02873c65f147543965c783dd157122b632f88ac9fc71a1c7f150e3974e19e45b950e196fe19e45e450df89523672255c4ab0cd1433686d8b14a1172dc402e8b469f7f1a24343819b074e15942a24bed891a19d45bd4be997262e141ee8aae8a9715342a58b8a97bb0d2c866479b80c6422a000c3d9084215441e3800107690a365ee855d051a33445ed428d8aba1e6c5f5822905191e6e2bc86290b350a362cf855d0c0618bc31a8be917ca0a345f1857d0b390a362d1857300ba111c2f8879b0f421ba43a483c703a60f645ef8be1051a088c101841f091a16fc2a78bec851b323c7df8dbf051a05aa865c36109ce432a86ec5e30e81396e1af84f31cb538761a185b51c39436e0c18242a06b0b9481a50d98a060dcc0c150d7881a3b7a741c293205d15de2bb8e828f2f109c01987970dc142268448ef8a1ab25fc2308988a1a738ec1dc4f7b89e23dea868c46512ed3f261b98fc8a19f041c1b28d76a19b1aac1e9503d84ba40f2826d04d0711432e19e8f871efa1de43c18dbd0d9239ec33b8384a1931ecc73d50c7868e16a2862c2570705430e1c2839b0a211a661a586a90d311cce288839b2095194672885108b8b0bc4399443b8b8a10ea2e8c5d10ca20efa15cc6b505714306276850ca1770dac7be46958c661a527f9c189217505f61b2817c82230d247f940e981d2)))) (q (q (ReplayFast.packedGroup 6 0xa5e5ac8b6d03ae2abc00281d703a62dd41cc8c6f175e30b457b8c85176107c602b844918c504ee5728adb03ae2b6202dc6870eca157c465844915d9001e025806f02261a24342819b00b604ec30181f1176a27ec2b085db15a2080c5b38423000e1124573829715660f0c5d681ed03ae2de45a983990f462ef21e1c62f17850a5e1e0868709b6137c0f781eb03aa2eb45bc8b53059615fc7de84b1161e170c5e0849b119907c602d804b000a154421082971566014401783b50e6e1cfc73686d103e22d9c0f581d500ee2de45a98c8f05962bec09c8b0e83e32acc5d6856b03e207742d28b7916a6197c2008bc0852f012c21085ad0276016c03781130c7200f430180050d121a1c0cd855d20722a7c2248ae70363017c56f413b80b601bc0258113000a1a24343819b027e2ed4210813b175a15745b3861511a22a1c2a2857f16a607542088ab28277012c02d806f022604fc5da8421078200142c6861115222a1c224841315ce00f409d85290362017c19a832909b60cbc5b3822103da3a345bc907520e504ee2c6806f078200140898a870826136c26f8b6703da075c5bc8b5313da1e8c2588b0f1782126c549405b80de012c089844700b604ec2d7813f1756182c548806f0226012c1e0805b088e04ec00285af027e2eac3058a8b0826108c5678b65079207b40318b7702be00e20e2ce83092504fe344868520ad04ee037811300960f0402d8447000a1a24343868509be066c301813b13f615842ed8203052e04fc2e188c31196104c2118ac503da2b1c6378399092504fe025844713f601bc08986890d0a15842ed8203052e14dc09f8423158a07b40f781d7158e2a6456183990b122b4c33a8ad4827f012c22389fb00de044c34486850ac2176c10182970a9a001454281c5076a384c09f4297800e2b320e2c56113f600d40198abd0d2a2b1463781ed158d04fe22380050ebe11aa09dc06f0226012c02d863881ff108c465405b888e15c400286890d0e066c2ae83c50a8a3a1c465842108461e84301805b107e071411280ff0786125432f813f005103fe2108013036600143a187451c261b3c2f8852101fe2edc14b8763027503fe21080050f8604ec76180ff156120fe5b28335065e2d4411e822911191e8634486850baa1d2646e860f16c90f162ae84470d121a142bf83c50baa16bc1e4c335065e08f41e445af8842181c54843c996a22d94307822914a50f162bf855d000a1a2419a8687065e066c3018595153e1084211805b16a22d9411e82291489016e4fd83c8809701bc08986890d0a20fc5c2855d00962e1c2ea862f171d012e41f8b8500de2e0c344804b0c06181c7458b88809701bc5c18af31712111c5798b890ae201bc1e2883f170a15745c18113000a1a24343819b153e16bc21287a115921d24046869b078e2d24025805100b615fc7dd8aa9161241cc08c80c495e70f1441f8b850aba066c34386890af2151400981b30eca2d247438b5d03aa2aa456fcdd120e516be41f8b850aba01bc08980050d121a1c0cd8a9f16ba16bc2b385790afe2e245a485a31d8d16be34486870d0a151474388df11ba16bc5c78629171215c42f8822504523d4c5a44a9f95222a1446585950a890f1641f8b8500de2e0c0028adf08920f143a28a9f16b90f1602b8687078e0f142b38575092a19a45c64a9f8d121b3c3228b890af217dc3148b8e907f2d740f681ef03ae2dbc5548b4900c60f2c41f4a9d80ae11243c5483f97162e3234ac6890d0e1a140cd89fb0ac22b342a285950ba9152e34486850a96175233dc03321d5152e3178ba8879318bc56b413b8842108c57c89fb1579033e55881ef16c901be037813b019e0f2406790fc879319ec5bf406f80de033c85e43b789be124a09dc0cf00de42f409d854d0a92152c5c38695171d04ee0678af3052e15ac0678b27000a04ec5be8b6f15ea00d41db87371cda20fc61b813f160e125402d83c8907f15ac1e08005065e0ccc8458b470792077424a8aa70cda338c166413b800a136c19781f103b607b409d8aa3081a338c866413b852e158c00286890d0e066c5bd8ab7153a30dc2c4813f153e151425a84b7027620fa5bdc00509b60cbc2068ce321b62c5a579cb7b03da2da2067cb2700de38e40678baf178a10045aa81d716d1033e593806f019e2ec45798ab703de2daa579c00509b60cbc2068ce321b62ca2067c06f000a10045798b4f190a2bdc0ae80cf220e2aba642cc8517092bce2008af3168a07bc551840d1d651006343858908012bce0028ddf03ae2d747b78af302ba033c0ee8aa49bbf136c19787371cda15dc24a81dd03ae19b45528b17058a103486d4c858f861cdc2ff8e6d1bbe159c2c48581169e2eb402e85770d361254642866c9bbf1a1c334866b092a0b0c2bb8b4e990b0a942f781ba964f2c9c843806f1c7210346428d07155d32168438f751c7201bc25390e118de151c0028c85161a1d8487b8742990b31bc29489ed22112c9e8438c8500de2c9c6ef50e183de4382593d0e900de2c9c6718e3909be43bc6378492a1df14a44f68675156a07745aa50e980de2c9c6718e390aea0e8426f8baf155e154c32090e90e6e124c63785290ac227b45d58b4f032a1ae42d18bad0c5a30b2874c553000a3b0a593c00509b60cbc86d8b2109b60cbc00290db1c722c9a870c67516d1) (q (ReplayFast.packedGroup 6 0x140cd855d03b62e542a88421076a1cec3ca80cf040606c45cb82d10c0639ba0d8c6071db1033e0008b810006076c5ca8421006600bc0028551076a1cdc2ae839f0d121a1c0cd8dbf136e004c2a2857f050a2d2c5cc81d905262dc2019c00308aa044c00080050d121a1c0cd80330aba410c5c08aab007a40e406781db172a10841688b97153e06c40e242d18d121a1c2bc854511a218a45ce41db8002410c0018455022604fc3178b9c819f0004019904316be000c22a81130c06185409f8b94806700040198aab00022e4c5af80cf009507162258ae0819f00045c98b5f019e07b45b840cf8002076a025c1d7169500ce0cd8033019e012c5588561216e15b20a7c1d71545012e000819b009600f400184550226001426d832f06660ff40a782d1038a3aa486d8eef08462bfc5358b15055e2ca20e2c03d000a136c19783fd1d52436c59189fb157d033e01983a90006115408980050d120cd4343832f03362eac5c28aaf13f6158456690b70a8a2d8c2118b4f0b062eb411e822907fa290a019c0050066033c0e28bad09b60cbc1fe82871eee2c820e2c03d065e0ccc0e28eef05a301941fe814f00fe3aa40af82d0838b0ea43448687033607142c185450ac6019426f83fd1dea124a1e0c15f00fd07165a981d716cd033e01983a90d121a1c0cd8aaf1566160c2a28563156a016e33a8706806700cc552800300662aa42108aaf0c0e17742d6845502260cd419781c50c72292c1e2823d194e01ac1e58e391a0e2ada019c0030c0e17742d68455022600140cd803d00b6033c31c803307810f162ee8335065e09046398a4b045604ea1e0c0650c0e17741d4833506520cbc1e083c5048231cc0eb8b48878b023403c8027078703940b743c18b5a0cd41948221159210941048a32819f001400184550226181c2ee85ad08aa2d7431c8033884200ca02dc0030c0e16b45c284210bba000c22a8113000a18e4019c3fd150d000e000800300b600cc1e080cf17250f062ae90431556103c373806f82ee2e5a019c05b00060004019806f17250a162b385790af615fc5cb8b9b1696168c32081950d7101be00086da8067000c02d904316c607540198b4e80b701bc001828500b50a5e0308f6880b71a2414b805b1566160c2fb862d15710a5e0008aab000a136c1978ce3081a436c58e428580de000c1428001172e440c7b88b9c850b000c019823983de3fa2037c00300de0a1411c8aa500663fa2142c00116bd08e6000805b16bd05de01e85dd000a0cd4197879b1f962d2c5708245045e24e2037c00302ee016c03781ef155101be001817700de1524002879703e207bc54c8e83156a19d455b81d7079a2a8a0f8c58d194d0716112822918e62a8a0bbc00103da075c0f78b711696076c555406f800201bc5ca8b5f02ee2e4c0e28aab03da075c5b88b4b03b71e8c1cc90f8838b05dc5c981ad83de2d7a0bbcb5f0ac21a24343819b0c623d7455581d5169615fc2a28ff51022209c2f08b9680df066c821806f1756158485b8b63169e0754067c05b155d01be0cd806f216e158437583f9019d01be0378b4503ba016c552406f83ae07bc551805b87f24232025cb870ac22e2c876403387ea1baa001c0011722410c5cf800300022e448218b9f07521a2427084db0336158c3238e3921c5001e34486852145000e5d2867521f62e9a000c00100de000c5cf8007174a2d840f781ed03ae2ab45b98b4d0f4639c2003cb6103de07b4556839916e5000e0378001022615742a5855d000201bc344868709be066c00185450afe2d345b081d503a62ab45b98399191e124a001c013136e00040378003066a0ca426f8221000e2dcc64781c4800f2d842ae80130366006c19a832f03d6074c5568b4d036209047a94003800201bc00186291751000e3448e8a8003012c0378113000a1a24343819b000e000c2ae85791d0e151400989b7036600cc2fb83350652180c3148221035a10845b6800115da1d940bb805b157106b63148bba80b7374401c40338d121a1431185d48007012c0018421084600cc5d589fb159900ce003804b00061084211803300b627ec3128ad680b7012c001842116ca033c0f681d716ee2d443d18399005219d45db403380de044c09f81ad1755000e003806f02260f040028033027e076c5d5805b16c61d9430a8b4f150e074c001841283b700cc00381ad83b6016e3448335065e17dc0658585047500ce00380050c0600cc0d689fb159a016c0ed8aba835b180c003804b000a07c45d58b6300022b943b28b4f03aa074c5578003835a2dd2000c55100ae1124235851f0ebe1d7400186e91c2639b436e80010176148c12385be83e3001c301800503b6016c09d8adb03de07b454d8add0f460e64575867515d1076e3b281db168a07bc0f68aa3035a2d1a0edc1dd03ae076c5528b5b035b017c0af907280b7112451c8a9c8067001c025805b0066180c0f880050d0e2d945b18adb0aa219ec3b28737168a39b40ee81db0aee2a945ad849507321d1c73a403380b6012c30181f10066025c003806f000a18fc14b81ef0f1207b40eb873b0db21cf4235846d0a0e19c414287650b0a08e456e8fd1007a0c040d64285850a2d4214bc68717562b942a8867b0eca1cdc5a78e6d0aee125432f87471761016e003862500de044c2b0800700b62d6414b81dd220d) (ReplayFast.packedGroup 6 0x14dc1d485f71186178466040f98362231c1d583ad01f2077427140f98a0607c2000c1db01f233341d48cc5000206c41d583ad09c6140c25f81f19186219422484471d0903e6000813a805b168c07c400183b606c41d483a700022cac58e8b13163e00b45928447097e230a016c6290059076e0d881db10050776461853d0a6e07c20edc53d0a6e11bc23a81db11a2232c0ee81f18bee178459241db8d1611bc29e852f08ea17540ed83a70b7616cc43f88dd06a6077419a80010439077623a853d0a6e17dc1d4801b07560eb401081f109c6331466b8503089e031462441db99a62c8c0f841b183ba06c41d48b1d07b6076c59041b1827606c20f8c3ab075a146427141b18362053a0eec3a7163604ec65d41db87ae14dc297859c83630ea41d38cbb07b233120d6c5370a5e165a0ccc3e91839065e0cb8199064105de6da8156829f033c58f813b199904fe29b85410cd104ee28b8dda82270d841c240e789de13b446b40cf8a3614545958dda800f111c00340a39d0e031a039c2bf0f0d01be29485330bb1016e031870080ab0d24723404b868616d4273869080670d247c7402d9642078c58b400787b201547ff40059b22000e001800119fa0ca419990fe8007000c0008fbf19fa0a4c0028589000e39cc3da8000800f00047df80050afe000c67b838f173d001600180011f7e33dc002833509b60cbc1c78b61169a00cc5cf8579080a08f4111859f005a173c051863b0e060754003828c806700cc001800119ee0e3c5d38cfd052619d45d2403380023efc2bd800319ee0e3c5b08b4d03ae2e7a001c00119fa0ca41998003080e12342478eb30539000e00080030066012c5f680011f7e2e4c2bf8b5f03aa2d2a025c033000606b40008cfd0066066c2b290b70b1a01ca019c00119fa00cc149800315562ad4821805b155d00ce00180010aca066c0258aab208600ca025c003000207c45f68b5f03d62dc2001c0011f7e012c2bf8ca7000215946378cfd052601bc34483a70d0e012c73f8fbf0b1215fc00180cf1ce9000e0018bab175a2bdc59089fb0282087c56640cf83de01be000804b1f7e16242bf8aaf21e62ada025c0011f7e1594025806f154a161c3078aaf0af22aca037c04b00de185c30781db0002033c7df406f8096180c00180011f7e33f40028b65027e107c037807316c501be5a286030d0a15e45b3844716da11a428386ae809700047df8005009601bc5b18b450af22d9c223869b0e8a1cf4073846a80df00140008fbf009601bc08980cf8af2033a089c05100023efc2b3800503aa2d3c5a98447078e1d1439e8f5b01cf107c202822280df0cd41978aa515462abc2bc823d1566111c1148a450b2a294a025c56d0b1a00040398cfc80672a9455790b7029d000e001806f00662abc552814f00de000c0198aaf000233dc2d68335065208847df8589156e329c7418d06806701bc0008fbf02ee044c2c280331726012c5af40338226000467b85ad066a0ca411080e71f7e16140378033089204ea019c0011f7e044c2c0858519ee16b419a8329044205dc0378049000a039c19784db0066101c7bb4033836233d401941b1865e136c19984df030e12c416b84070471044e0008cf70b5a0cd4194822100de11540d886390226039c141899081cf000467e8049074e0ccc26f819b01cd044e0bb8113172d05de00083f32119044e00084070225039e02f808d1d1a01e4722811701ce036a089d08d02ed01be0008cf70b5a0cd4194822100063efc2b38049000a136c19783330b1a410c2bc857b0afe044c11e81dd08122704051807d010241f40038061096e061c16b823900de0a0e224844715cd08e65448a6d1fba283a0eecaab154a2acc55185a3088e08a4764869a83b72d9c0ea8b52822718543038b630af22d9a039c073066a0cbc65381ef050500ce58c8b290cf22c82001c0011f7e00cc2c28003080a044a0d8c6110c0e2eb2019c00100060fbc22a840500e616b47df856719ee001419a8329044218e4019861503de07545a78589194e3a0c5c98baf175a2ec41d080510a9e111c2d18641078e236c75d40338002000c20284550b5a18e467b8335065208841f780731f7e159c67e8005065e2d7c5b38b630742014422385a30c0e15241e388db194e0a0c3a18e830b1243d4768400380e616b422a80011f7e33f42b28005066a1384194832f0666066c11190bf091a0a740019043216e160c31c8033050500be35684c48007000427085ad08aa088c67b844101463efc0028003005e15fc31c803316be2d9c2238607151500be19a84db065e08f4003802e806718544bf402f962a075458b40079f6a090a001c3290002123467e833309c216b422a8223217e0a7400180731f7e001419a832f0af216142c0897b0506197c0f78bb0800700040018cf709c216b422a80a90881000e25a82228003066c00081b1216e151c038858b000e410c0198003000a076c5c2802f08420ed439f86d107aa12a4586804f00ee04f459041db833600040d890b70ac600cc0f78b690cea43ec5b541b180660004821811384724422067c1d5169d001e0038001208600cc0cd8b6316ca07742b090b71689001e0009043075200cc001845502261a1c0cd81ef03aa2eac5a7813f000e162c2e140018002033c5c981ad0065033e0198001170200bc00184550226))) (q (ReplayFast.packedGroup 6 0xeac21e85d7065214dc2a080210146391c3178b6103c62e7a0e2c53d0a5e009419a832909b60cbc29b801b0a82008440881c5018a028c0c1823d13da0e420e2c0250506071207fc02507521a14066881f0a7a14bc00983a70042176c05581db172a2ed45c38ba1159e111c07f41db8026008405580030d0a0e9c149842301722e0c0ed8aca8847115c404429391be232c2dd887c819b009429e852f0752033435686ab0a2e146c21185d70ca60a4c6ed8b95176a2e84223874888470d1c06685170d561ab429e852f0846369c2ea44239bb60f2619a856685a30f7c1f58c14857f00941d48d951b3e111c6c341c9804a0ea465e8c43089633020e2c02507522e5c0e28b9082372c0c5c88aab07ce2e02066c53d0a5e0d240b780cd0236072415f85d4839312445ee411b869205bc70580130042046c0668827003600840638f970392204416881dd83ba1fba168c02518b9077605b87e48393178c2f0888c82373ab405584910792194a066c5971bb6140c28a850100aa0d240b780250c7a020c1cb8703191e0dbc00d8021019a204400d85370392046c01283a903ba1dd401283a9039e07841688d1083bb14dc2a08669004a15ac5e5411b81722fec60140258a7a14dc7fa811b103e0094356849a825b37dc7834025804a376c2ec868b025a108c02e412d865205c400183351fea004c010862d0c4a087432980aa804b16bc3ef811b103e16bc28b85030a02009400d812d03ba176429b85410cd217fc2f580008bff218c41e81090cbe321a2f5c11b103e140c0c487e483bb046c40f85030a0217642d781dd0001176608d881f1fea20b42dfc3570d4e3c9c0b745af8236130440f43c98a2a017602e83c88b2f0cbc19483968b07337c67381d517e50e3e68781d11a5d046e1c785dd0b2e046c27888090ffe13942c1411b9e4a14f429b86011fea046c1b9838f00420d2482d8e030c4a316c2a5c3730a5e004c2a481fb043a3eac0d9411b8b2e13c408d838f1fea177428f8ccd163e0fe41a486290882152c6638ca50e820d641b6836b06ce0e4442b81d710be07ec0398c988a9711042a5850a8b4b0c0c2d54597871e162e40484571021162624882988b0f35e46c083dd184d046e27e811a87270d141c9411b8bba0e3c22a811b1fea18b42c586270b2e1d041ac8e188237162c1c78ff50c5a189c2cb84550bba16242c385a509e21d04287836d0eee218c6da8755023622e22d2c5dd1fea0e3c22a862d0c4e162c7f385979e1211022c4c58b1fea189c3168455071e14443bc8dbd0b2e3c242c44597916a226c2728e051e1223022c5c455071e17742c585972156161e2c3883c8b2f0d247fa862d0a7a14dc72386008b2b33cc68581d719c9162e7fa86270c5a3c2429785410cae0eb61d383ad01ea124a2c4c18f08aa0e3c2ee84411fcd161e42184e509e2160a24dc0550c010e3e1c78ff507560e9c24d8587087a10fc3128d451b1a078c4fd80b88b0f3fd41c785dd0a7a14dc31686270c023c2402a882d10221ffc27384ef0b070d842c0c3b50d450e3e1d583a708aa0e3c21e4577815a3a121c7c5771fea173c2d68455071e20b42c087d11b7a139c34883430fd116062ee8dc30fc915de22a8ff5071e16b42e7862520b6160441684e70aee1a422c0cff50c4a416c3df8db50bba13c435183610ffd15de19e834310ed0a4e14988e9110616dc46a45758b4215b62488f3a8ac714dc29783a90036004c1d385628ad719844564567800608722b1c5991f65154e6f88be88a971ddc3bc8db51b7a370c429454980060cd4194821c8a533fcc6dd8f508a47209c22f88108a43139c19e8e5a8a3f1f940c587de8a33435423190d089530ea41d384a918460f6c25ec3e3182d12a61d483a71ae206646bf449b87560e9c315862308790e6e1cd838488eb115c287446d9cd61de2235c7770a2111a62e58f088883139c27288d4884b30ec70243f98d523c242e6869907f1108e297854109fa195a207c00319fd046e1d4850502363d2485343f986ae00847c843c787560e9c2e783c687eb17347cc43f38496354a1f7cdd31ea10f561ab865685830d8416043cd86ae05ca1c9c301072505761a2815c873b0e9c1d6865509250b0619c904720950a7619e8de083771a146ed415d84c60c0414e415b84c60c041b782cc82a3115c72e405d9bb60ccc194800300ba0b040a883a7075a124a0a8c00316860ea45ce832f074e056c0a8815d21ca2dfc595827521b612f40dd42c18542057414d405d874e0eb424980fd00ba06ec25a83cb113906ee29b85410cd243c4450405d80062d0c0c983a7171e154c1d48b9d0a7a14dc1ce80250036150413a8b7f079a0f5c25a8ce10cd21cdc71d8bc90bfe39b42ba86410ec21ce4588813105820a945ac805d03761a6c11285eb0c022f0a1e6c6850796192c46443cb87522e741d3801b002601ec87243c987560eb45e384e2878f02a422143c59b6a37d21dace510a150e3e1d583a71e79087e34283ab075a087a168c2d1089e111c62842d19a42112462942bf9b4e175a149c29311a216ec43f42938b6616d443d428d8d0a1ac2142c37115f908e686381c8843f140c27141db8416076a0f8c44f1021077642488b9031221aa0edc42710f503e634586ae8003076c00084bf036214f429b88c703ba03e42fb88c30bc233220eec8c70a7a) (q (ReplayFast.packedGroup 6 0x1bac0178b6116ce2d7c0dd8b6516ba111c2108a84805f01642bf80d50b3e0cd4314832f0482070c37581c900060ca436b821d20f616a4017405981aa1a2419a832f0362065404e8058832b15f414386290bf5016687d86fd0afa000c19a832907e21b5c752859d043a151c0ca8233167a2cb459d8b4116022ccc59f82290ae6168c02c839f0a4d08ce270843d06660cbc16b81cb169a2d5c5a88b49040e10843308a26832b000c5a28b6116ca2cbc5b38b6b16ba2da40ca85730b46108401b839f043f19048698738836303540018335065206c40ee809d0b3e180c314862f043a087c11c8233057e001e5a28b6116ca2d9c0038b5c8467057c0018329065e0ccc247848d04660a8416b830c857f0cbc19981cb169a2d5c5a98b51088e081c51683d90cc22d24514823305ad08e6001833506520874197823d07421a145978b3d01722cb459d8b410ae2111c0ca82290b46287452a85f10cb616e4365421f8006087c11c8b2d03aa2a8211cc1cb03c22a8a10fc003168a2cbc0e78aa4819303245238a4483bb2d2c00181dd166906c600181b1166a2d2c0eec1cb16bd06c67f182c50af606c404e8525037607740e58b4d07b22d220eec00301720f6459941bb96ba0f645b041b18006136c19790db16262c540e58b1681ab06ec5d981dd01aa000c5a184df16da072c5ac857f036107760dd8bb300062d0c292857f16b2072c5b641db8d0e15ec33441c989b6137c1658401096106ee0018b4303c62db20d8cea50925053e343832f06660b3c166857b095504ee001868706521a141998589206503560018b4301aa2dfc0ef8b6c81ab2db40018b4303c2072c55c805b16b1033e06a87bb1bb90316177852880f7302c60783df181900b600085610abd009664b802517ce075464d402583de075c5ed402182ae36dc34b401b86721cca009c3391db9000627e80010a5e15041c583d507590006010881f0026033c0d885370a821f7c4018811097219a440b865f04e20afc3f2813b043e0002009c021103e00b400d80130ffe1f7c0c487e50a06376c25f807b1006009428d83ca804300b43ff81db00360084865882d0376077440b8505102203140a787f506721ccc22a81c883bb432c41682c1029e1fd20edc02d215907163ad90a90d69053e07e839c82370ce41778384804b0ea41d3811a800300941d48001029e2c74592844711bd04fe27e831081cf140c28e40cd815a0c0a016c13f019a207c262880909ca076c0738827005a0094278850f0eee36d43ab8e970fde387c0568ec5102104fe24d81bb004a077426281db01ce209c066881108f6178409f8239038a0f1c6c9449b83ba1314073853d0a5e175424d87ef104e2c140ed80cd004a178c23d8d8e893700b41a3849a898b369c01641dd81ce209c01680cd103e009400d80210a4620440628e1f0fde07742f28c5908f612a60548e0a8937152c2d543c5878a1dda061c36f018511062788e96838b19647ca81c50ad50fe61b590dc847300b4012853704720dc40fd85a51f8108e60168537003608e21e3c5370a823e5433443ab98ae41a46aa438f86e237fa181cc9d1881039e79283f9019a207c0ed84f101ce0c0c0168db1078e11041c7850e81cf0c0c0168db1019a207c1fc851f1e920f1c073844103b6142c1c7c7791b7a20b470287f486070fe4066881f03b613c401683c708821fe4149c3b51dd9076e01680cd103e369c2c541ad8bc21d52061c3010d6d028e1b68f82805b076c0168ddb06923c940d68455019a207c297801b002605bc27e80dd036a01e406180a308e218d426285050a3e14443bd86ed19220b643ef814b00ea200a051c0c3069205bc0d68e0b087207c405140c39e4a033440f80c320b6147a061d05b0692391c06141f189220efa0f3c77303ce077c0f181cb1a39079e1c781cd03cd0716181811905a5030e29b853d0a8214bc06180250752335c66281f1189106b60d684c30fd2076c01682930756376c09fc0cd103e147c2828523004a209c40888170bc204fc0e243ab8fbe033440f86990a3e13c41d583a7105a0d2421e8ddb02de139c1a185ad0a0a037434888170f7e1f1427e865f1b6a1c6c3fa86a105ee192c78242938936209c066881f03b61a641d583a7087a16b40168ddb09d60a4a0e4c0250392111c2248c448937180c2b181ac884712442d041ad835a200a0e2c65f1b2506b60e2849b035a108c254449b80363bd43e74423819a207c22d846511b907160ed81c510050a4e3f4882d0686139c141c6c30d2107161d583a7087a0d24066881f003605bc77a81c508b620420e2c3a9074e12a4317858681ff16dc6e740a3819a1aba02ec5510f2d00b626d8537014600b4205809d05061bfc02e402d81460ca419786850a7a14bc07f81db01460ea400d801307560e9c2218293005a0f5c0e2402d883e000c01283a7005a2e245ae8b33170a1814103887f08e221e2016c025084615440018bad16722d8c3048bb9040e00b2211c0030036108c59781e921ae2a92211c00303c607bc86b8aa08527000c5b28b3b03c62eaa0edc1db1c150a0e194832f0c6a0e5a0edc013004202aa0e2c07d0aa503fe58585d681471a14066881f004a0ea41d583a701fe10f42d681c517462e440518ae3089e237c43e84f109ce0d0c7b6850a8147071407f83a7000602e4342853d0a5e) (ReplayFast.packedGroup 6 0x3dc14c43ef867a0bc41f78e048a4f383486043ab8fb6063c40d42af89e63992153cf65202a370a14dcdbd1e6d079627984e70a19073e27886a2837719fc3dc8388825714bc44a88a705de20da00fc543003e0dbc29c866b039e149c1b883730032008c0f2830502560a6c0dd819d033619841538833020e31d40e58c78854f067412381b91062041c63c429b8cc2067468c8c7d03722154083883284130a6c153820918f50a9e15782a71a1d0a6e69b82a718f907960cd801f0646149c0d081e4839f149c00f836f039e21ca0f2c0fd0531073e1b78371110e091c1b9885d064614e40ce80190a8606840cd866b03ca073c14d82a1071a0c147fc8d57195a1c0432f83ab097222aa0f2c5390a6206740cd8cdd19e60e340f38ce70b3a07642088bf0839f0dbc29c8371110e091c0ce819b03ca073c0e881cd0ae23fe46a684111d4915c629c8531033a066c1c681e7180215ae208859c83cb14e4298819d0336346c1c681e71a1e16740f2841117ed158e2738d128a4f007c1b8836f06e6149c428885910ba21540ce819b048e06e40d28cdc8a4f007c1b787f7003e058c29383590fe21f9c33082df04ba417c38f8eaa8a4f007c1b887ec88e317bc05b8cfa875722bc0c58836840b062c73241958bba0eac115822918a9007e008801f0a2a1a1419484e1040a149c1cb86af000e158c0ca84710155158e28a868506520e5c29f805b036111c62388fac8a4f14541948397040a13f429885150d0a138429f86ad000e175c29385630a363eb2293c5310a861a1432b8545176d08160cd84fd0a62150c28a86850cae149c59f8b69033a072c5aa41b1833a066c01b820516c500de0ce819b006e06c459c45678d46181c28745638ac6239c2db88d28ac716ec2da88ce8abf06740cd85948aa7160c2a5cc01039e343a2a3c19f03420d1c19b45459052192c3f8454186e60d2c6f5453d8a7e14c46d383530baa429229bc19d03421e021c0c321070114be29782dd05b620e2297c83505c6225a291c6850a4514a633b8cb28a4f21c432588808a470d5c6f5451f86de14561a48dea805b0dd40fd824106a60cdc134826b005a027c052802689bf116475144d389a63ccc4bf44d388ca116c4c844c58cc2258a255c90108be23ea24dc507093627a44f2449b88be118c4f1443d9226115c48843c99336115c4c8433580060cd41e4821b0c4a082a21dc3731e6110067b0817887bf174c7d343d586f23a4a0ffc1ff08750f460848d7687970de416743c7867217121dbc2490f810eb61a185bb005d0e9e1a48171074e05ba0b5c0a520ce05aa1d4c1851fde087a1d3d0d9059a3e5a1cec33d1d960e1a199c3571bd90c4e2e98fa4805b07ec11d8de9005a086a181c5030e690b3e2818e930002060a155c3611ef90aa632582f121910a9e15582a71a31082663e82a918ed026e104809a859b02340208000858b06141918170857f140c1ab816f02e23d347498183011a0002062c18901890a362ab859a850f169c048841c800300046c24033800200ca141c0011f9109de0008c0484eb00047e740eb800203aa139c001201d045e000811684730004269423380023f1a10fc0011f1d082e0008e1a83d3000475f41dd8002170a0edc0011da504960008124832700042e0414f8002193a09dc0011c4103560008e60804f000401340599c5614cc20e403f89ce13c47be850d0626425a017c4e709e20a0a003c03f000e16340178ca6807f03540178329065e0e4433884c10101001e0178007007e000c5ad8b2f03ca2a9201fc003007e2a9c0ef8aa0807f000c0f081eb1661001e02c802f00060ca4199800702760a6a003c0590652001c0308ef502dd001e197868501aa00bc0f4832907221acc003803f1db612cc260828d0c520f440ed8335065e08f403f81dd00be28ec74e8b5a800f035401780070d0a1a1c81983b6813b0b8c80c4007865e0ca41c8828d091e064c0a78fe30d760cd4314862f013a000c194821d0c06077411c8233000d07a619783290722000c19a84e10d0e1a14137903303d2123c04e828d0c5e087421e90b51dea07a600181e916622cfc13b8aee83d309cc13a827915e9016e2ab805a832b000c0ca8b2f158a082c5b24007800e2d7a0c9c0631de9016e31785d680b300bc0018b3916ea077c5b1402f805e01640c98b630006078459c405980b63acc02c405b850e2d140f48aa509be136c0318edf09c2016c71741e983d2087a143c1d1043f000c5974205965e07445a241c9a10a1cb20d8c1e3036106ee42a824710a1065600181bb032a2cea0ddc207040a2b3a0d8c1cb169d064e7598aae80b307bc00181e3154100de00181d703c62cb2017c00101aa000c344833509c21a1c19484db065e01640ce857f059610042a2859f0dae3a942a3855b0c5218d410e843d005e00dc0c990db16362c8c0018b13040e28ac0f08421084e2ab47538aca832701a4270843d032606c458186eb1701064e00084e1087a1a1c344819d0a8a151c20081bb17422e945d386411746000c05c8193073e168c2b786b90f221b8456581e11d4e2ab20ddc3d907ce01a40d886eb155506c619487011d4e05ca0cac209158100de0018b61165e2d9c5b28b5d16d22dac0c980370b4610841cf856f043d00be00080d500b215fc36b859f0c6a13843438689033a15142ad843d0c52))))) (q (q (q (ReplayFast.packedGroup 6 0x160028b29042e071c66a803107fa330a018c005006210346654031806a333c00183b119710016655800517de00d40184005806a333c002803b992a078c65540058076327c0318035199e00f40028caa809f078c002803d192901361348484807700d466781d7195500d601a8c9f00fa013401d8bef000632e42ae803d19d6330c208805118c2013c0af839900fe167466c805f0af21f0c6238c4b19a9013e01a804f193d014601a8c9f191e013a026c035193e0134027ccb103a632aa026c035193e01f401d8bef07ae057c01a8c9f000632e42ae803d1bb20fec2ce807f18e2330c2bc805f19560f6466a8c47199602f47ac80288077119c01ac139010a2fbc0018cb90076318401a8cab00a2311c026804f0e7e1b4403b81e107ba32547b38cc2809f32ac027857f00e200a4205828c80e302145f7804f007631842bf8003197215442058ea519b20ee43e181e1084e0f7464a8c351986010c038851e80a3013c09c808517de000c65c803b18c200d4034876507ee335466183dd00a201dc3668e130f86336404d802903c2017464a8c350086147a04dc559009e15fc7af404f810a2fbc665809b010a2fbc1658c71009e000c65c83e7027200ec630803500ee1b3470987c319b2051461a8e8307c9051600183b3197104e60428bef007631840a2813919620b2c63840858756325465581df0e0632c201dc3c1010a2fbc031803b02b201e2042c3c1191e021464a440388423ffc303879e87830f045f7809b813632c21f2c55519290f061d58c951962077c655409b83d632aa042c1e1195501f61f28c94809307bc6554003891e000c655400583da0f02001c003192a02142038005188e017c024807c810b02145f740578eca3352001c00303c6333a002c003199e00140f18c94800b15940248003199e02145f7809b00c600142078cc30b0a015c66a844f0f360f5c3c58c4d0e8a30d436789fb0c8a00a204dc003199e075c64f4085800600c60f78cce800732ac0018cc31ee62fbc61c81d5193d000e6558003188e31842028ccb1ad6100c61a80310a4a327c04282230a9a3252042cd6b186a0214201855b083e10d404d80288a4b35ac61a80850806156c0e58c951ed6088c014841f0137026c36a87990dce191466a44058a4a10140018c47089215a42ad8cd08ad3311c6558cd5045608fc49e40038006017c0348bef08cf327c0ea8caa8007119c64a8049080a32ac0018c9f03a607542b445258af214922b4cbef07830f04658454d9db607845f7446787ca3d5464f43e5839632aa1d8c4210c1615a41f2854d0762111c2d187370e761e643ca873d0be216f4233836b09ce3df22a3c4e70c961ecc70243bf86ae0efa29fc45f0a21031619c80c48a7b13c477d43b9806a0ee20ccc3e50331148e16e903c8007000c692451f8006340214bc03b052d0afe29182be8757000c682428788660a1a107c33f041d0e6e16f8e5e86fb3fbc7e2436586ea41e21aac33f1c9909de1a7827685c30634437427f86d61a92114c3651f99086e1b78e14840b14440cacee70eed00de07a8f9c804707ec802401987361432008c7e7002206541024011806e00643f3821b06a60044011827f04521fb213fc7ed1c4a05bc06e83550ff614c42a18657214a16b441487f10a8a09fc17083750fed0d561aa90a5033a00440cf802303421fec3ed81890fc20de42818dd7047a0cd4313851c86ab0eac3fd427f86fa1a343e2871b04fd0b8600880231bd60cd45e342299c8e0dc419a8546843714f43f34037806e1f9a0cac3550ae100de12687fb068e429406685cd0b9e08940ce8037105220143fb84e90436416c82a81950c46157a10dc6ad10363bb43e88dbd09fa38143f840378a3e0dbc1cb862f006d0336102853c80331f9c00c82e1068e429406685cd040906560ca8c5d044e349a066c347214a067c0cd821b015213f43f680cd06de14fc29882290ba9033629f85310baa16b40ce80cd112622144458887068213a434887bf1b7236d42bb8ca120b62154824901c8aef1ab4776888e819b0674114837320aa15dc31280cd0b1515de650822718910b8600c829985321fea153c68520b10a6612687ec845337ac0ce8b15165608a431282a680331f9c29f8539033a067c00c819b05320e3c2a38347050a152410d85f71d1a189482d42998ff61f9c0ce819f0336096441183f510520cf41b082990fc20de411e880d0bba13ec35187d90d9215f41c2429984b206740cd857705320c8c1ba82d905c2074c0ef90a503ce22c43178ce485330a647a84577833a067c11e823b0bba15da2c6cf650456370a159c6610565162e6228229187d157e0ce855f0b16346c0e88d4c8b17072c0f18d228afb077c0e98c888a8306740cd8583039607845fc420590461a1429f85390a86148c2be851f06e21fdc3f685f90bc6081440d86ab0cd639a2102c5410fc2148c27f83710fda1a1428f87f708821f5c37c8513040a1f6a2bec7fb104615f43f0852306ae162c1c587da8b17062417e8ecd0fee0dd43f6858984a217f46e2457d8ff6148c411853f0a72150c1bc83770fda1fdc2fc82510bc619ac3308d528ae71ad4784427f85b6097413f45718b9a42921fac35507e9151e1b885468a831a142a0452f8c36370a0d8d0a50dae06c2153c19f03422c9419b42998e5636e46da82a681ef) (q (ReplayFast.packedGroup 6 0x383c7054399874a0e8c0b184f30316313a141c50507d906b627984e7035907c61d9881c822304440f8882b0732139c141439987663c941fd42cf86f204ec0bf41f182223c94088813507320b3a088c1110766212c14184e51082139c4278495076220ec34c884d108a12ac32f85e1079506b61d283a302c606346274111822206b41cc87fc83db139c2938e04835b0d240b78101021206b477b87e2835b00cc035805f073e0e840f6813d035907b61cf83a1091e30520d6c48f196904460f683a1074a13b424f876b0ef604440c784030ffa0e841d284ed093e1dac3e981f10d3220940d6880e83e3201c70380971e760d5c1d083a509da127c3b4874b073e0e8c272842d0b5a07c2201c4ed080a100c285440589ce20aa201c509050504460f6840307420e94276849f0ed61dec28684e7080a20ac3f1835709da0e841d2849f0ed61dec28684e50a221d9c3d787710dde044445984fd1132102445e9007081f19241ffc65f07fd102622f88b6822313f479d80dd02920b6408886a90812117c407440985ee2292202c1ed09da0e841d2849f0ed61dec7bc850c88070e841d284ed093e1dc437d818b20390e36042816c83db0ecc27b83a507420e3447288d908061f4c3b581ec880713dc32f83b30d420d841b588bb112240ac6fa88e287f70e6445d438d876613f4451838d0f5e197c204438d89ee0e941d0838c87db0d241b9819a871b1d9c0f6414d829e0532141c283063a0e321e5c3a507420e8c27a84510eda12721d9c4b3097e0ecc1fd88c51e4a13f4423889f05ee101c470864b073e0e8403a859307da0f2c34143fb8766100c1fd8f2509fa10141d283a10cbe0e3424e836d0ece20bc42d87af08130bdc7954405880a101e3558574880b21b41b6838c8807064c1d943ff85ee19fa1fec7d31f150fee25984f709fe064c43443f78b1e19f2141c3a507420e8c27b828287cb140435684730a390f2e39487b687670ecc3fe43c1800e138a1dcc3531b4a027c0b780a5033d0ece2598399102901de152807687630e6442342b78e562a5a113c2b5056e0c54113838287570e9c0c143a986760e0a1d3c3531b4a00440b7439986c20e3203bc66d00ed0e361d283a10cbe3adc27b876e870311643ac43098d5a413a176c5ad077d0b3e289883a859b16b47d642c98fae3b9214cc33d1cf619dc7a8428d851a085a141c4d505050a363b587d31dc90a0e3b481ec84ef0d147404275a03619547e1427398ce301a11cc259071108ce1b081f706760e0210fc1fb064a09a410e8de90086009a10ccdb91b6a163210bc4c9098e07b632f849c83d30d5c6a041e78c3e1f346e141e385ca0bac16f89ce83bb140c0a7818283b70cec86241d989ce39e477640cf819e138a0e8c5ef0e8107361ab90a0838f301c0ec8d1a8363009c04f817080771cc43a9872b1b6a0d8427884e70ace00ea0d0c7a50f4e36d46de8ffc80230044166419f80220f2a0cec011059d00b6008802c833700441d4419380220e9a000c011000100ce008803282ef0044141415f802209da0a9c01104e903ae00880ea829f004413941178022045a0a2c011047104ee00882328273004410f412b80220772092c01103b503de008812481ab00440c940cd8022053a042c011027501f600881e88063004406a40278022009a00fc18b219d0046008807d02a604fa008c01f033a066c0f3807d025614e429885990b3a0044314853720220dc404284110061007e0ce819b03ce04ac29c85310a861664314801120220dd43354011833a066c0f3812b0a7214c42cc862f00fa067c00880f705f60bd417f8835019a20e2008c0110532080c00f40f7806206740cd81e70a7214c42ce83ff08120f5c09585990c5218d43178ce71a6234b46998d290272111c20140cd9b5e007a03ecdd101ee03340af819d033601f40f385430fe240cc17685451a6903de1ab819b033e067403e81e7025614e429885990c5e087407b80cd02be1fc43f382fb20e103de0cd807d034203da066c7fb033a066c03e81e70256007c1a380cd0c5e429203ecdd102a601f400882030289054e0958539003e0d1c0d8817680fb04ac29885430a26195c0a98539033e066c45f8897038e1b5c03e8cf1034a3a4443a41c782a6144c45f85310a86195c03e819d033633c468b81d11a9505de095838d0a2905660d28f0e82a7066c0ce815319da14e429884c30b39054e0bb837b0612054c0ac837b025614e40ce854303421acc0b7832305ae12ec334417782b23cea0afc2530021051600f87fb04a61f9a095c145003e080c008812a828b04ac00882530ff504e60ce819b19d234440e68d2a825706740cd8ff90abe14e4298856a817b139c277845b0849026e1b58dc8810b13f4095407f89fa0c2a03ec64b112d01de331800280e30694140406582ee1caa02ece651b76368202bc1f7046101461a18f070b763a6a027c65f000501267318ee4807b0bc414e403b89ce0e7201ac379054d00c60ce819b0b0615042a540298cbe395475b400585920b1c19b4003995600d46678003197200141f48bef07b6330c03283d7009d0016014800517dd00a601a8049199d001601a8ccf007600140148035199e158401e8d99195606cc0f682191961001601a8ccf000632e465581ef03ae078c0f68bef193e32546588005186a1b7c02e8057188d) (ReplayFast.packedGroup 6 0x35e01d8915006e26540af8951032625bc1b0899902361cb46de838d1e0e261405381dd01ad05266e680d782b2258201bc305006e05240fc80d7125507fe17e90b081af25bc4cb8507131a068c27282b9130901b616380d700d907e60a4896f006e265c0fc87310ea614fc4c64149806e265c182803b122a263422f87cf01ba3d341ab84fd1e4a03b44a888fd05ee14443bb877b1b6a1bb40ab8149127e021e08082ce806f0c141ab838712de07fc2e6898d010e13944c280371f3e02a447e89511bd20bf419c893f01d717bc6f34087931a0c1401d891503fe17341df838712de021c49f837907ea07ec15383df051226144a880eb08e907fe182838712de24ac19d8357131a0e7449f83fd09ca26142e885cb200e406c3268951024a1ccc0ff845508b600c47fd897a87fb00ec48a8305070e25bc495898d073a24fc1bc836106760ff44c284571fce17740f443fd860a0e1c4b7803b122a0ff479d80e51c0e3d3416780a1022d0ff647e801985fa00621cec3610676055c1248daa870f00ec8208914860b0c144cc4087836e021a182c4e709fa0f2c4a841f984ae0bec1c4406d80da04c20dbc4570bde3f9a0d1c45f0bc23f9a077c50f01d71e0c3648a96819b117c70e40879b4e261201dc03b127e00844c6405d8ef239ac4a8403b8076033402e892b01de0174495902b03f1017604380eb132e01741b881a31e622652075c357017717341fa83bf205e37a2043c0bb12560c1405d892b06ae021c0fc40bb817625bc85481b6819b00ec4cc80cd125603ac077c255132d03ae49580ef03f225440a9899509ce03aa077c0ef060b265c12b80bb12dd03be07781f984a625ba077c305132a139c0fc40cd933200ec0778951068203344cb805d03f60dc46e587bf1e4612a44c240cd933200ec0778951068203344b7838712c202741cace2511f90e1e0fd836d06ea372c395903e819b03340a9899481df0d4c27f80bb12de05644b080ef036f09644cb4159867a38d46d4903481df07ec1ba823518fe099c03ec549037e04aa02ec25912dd00ee27f836d00762544077896f06720e1c395872d0e5e36e46da870d0e321c2480e8f650d421a8c08080ad0cb217740ac899906ae0e544ca82f10cc225843c681bd036e07cc495805d00fa23f21cac03b01de25bc0ac899909fe0db44a88339070e1cac6da86a30bba36e47b280ad203a0404350872f0e121cb438c870d06ae1a1432c82f11dda25843c681b7037a07cc016892a83e706940f986751e323c34787415986da25444b78339070e1cb46de872b02b20e54495415992a225bc1b68339070e1cb46de87190e1a3c1c4c2864b02b10e56204905d130903be01d80ef00aa1aa44cb83950d56068c4ca439592a224ac1a48345834a37cc64541a386e213fc0fd83df1b9626143bb8f9281df0d2401d895113320d04077899502a6265c0d18dc71255068e1b881fb18fe16ac58b86bd00e625820a9c6ad00a903be01d899909ce2544075c1d91c0a25846de8404819b139c1b884ff03f6008c6e589850eee11d44c6403b89fe0db41a7803b132a374447e80ef13321a14766896106ea098c11a8ec1066e24ac0fa81fd044a25bc7c282fd06761cac396904d1bce10046da870d015a177408086a10cb21e340df81bd02a6033407585ad0542068c81342258d560e52077cdd111fa13fc1b680bb12de1c7419e809d0e561cb44b08db91b6a36f41ba8263203a1a8435181010cb2177416b81bd0efe03bc1d189851e0e24ac0fd8f8d041500ee01d8999017608942838eb8844b00ec4cc8685069e0db4043896f044a0e2480682e5125608d44b04225869e1cac6da8eed12c2098c3bf80fd04e9021e3548086807708944cb80bb12de00ec38e42258222139c11284ff06da204c30181f912de14841ce90010e3a153c3958db91b6a3d9435086a30c8215bc22586e4860b0d143568087810e2cda0fcc36d1e9635dc7be83fd12c102ee80b8087860a0c0404388fc80bb30f44cb868504b20172043cecd12c101762c4893f03f613fc1af81630406413402e838912c21cac11a83751b7236d44a88337203a1a8c814833904b604142ef8191010e02ec37181f8881336d46dc83530152263434b9029127e265c2e78de882b3369c49582f11e3203740b6809704a60562202c9510fa21bcc39687791eca2a5c0f280ad12de26541a4836f1b8617741cb86ad132e37146e3893f1c3e24aa1fec6590202030a1fdc301202d0e861b9850507423baa0c3c50501ee061a1d1c0a1014e009a1ccc5590aae0efa0f8c505090206040c282c501ee0cbc39141ad83ee026a088c11103e20e8c40a83990fba06b41d987e2873320541fd84e707320a0c3f143fb89ce0e6440a83fb031e13f443088991e92076445443fba1961ff21e5c46d0a190e8e0888815079607c41fd882b07621f8c1d883fd07461a64412880f08be100e3288dc087470ec41fe880709ca0e8a1fec7e303161f721fdc82b079607c43fe83fb101e116c25a880087f70fec11b85110f061b2454b87f287f7063c3ee43cb822212dc28988e087671eac7a143a5812e382a114c2290e420ff211bc481096a195480d80fd0efe08dc2494287850e0efa1d1c3a50746058c2798c4e8763141477583731c0e3cec1d0c011030505462778150835b06b427387fd06920e641c587dc873f))) (q (ReplayFast.packedGroup 6 0x3c842ee82851b8602b43ea88fb0d8e137a03ec42b031605ac7128da70a121394249907f0b560dc40fd83531fe213f448184f503b2381447987bf022236d46e185dd071e01f4039442b82d638946d3850909ca124c83f85ab06e207ec1a9843b0a2a118c21586851e76381c7a682a701a60a3c0d884f104163c8428585dd050a1ddc056875709be244a215c42b09fa242221dc16b1c4a369c28484e520fe3fc427e84f109ea147c22b891281f3141c07c40f18d5e1694339837101e207ec79d8e07054e039421d44a992120764485449389fa05ac25485211b4e142424984d108c6145648c818b120113460b58da70a121394278851512320ed4220442b89ca246c48c851f1c0a16cc26887c70e9e10ac04b8da48a43241c0c588ee892705ac2548da70a12124c22b85151225124e0b5849309e23fc425484f51b4e142427285150a3f109448d45158316131a284c8f90316244227ac8f103162422263c49f11f512a679284928793141c23183c884f309e4776449f86d202dc144449d82ae2642249c35302d611b61c5907e86c7115c4b6416b8a0a0d4c1b1837903f606140c180bf02d603da1b1c3630a0a0dcc0c1811f1dd60dcc7f78353018e00340d844678a0a0dcc1cf436387660d8c0c788ef03e20d746d388f9015a0a2447d436383e202b449b8f4912b20d8c6d3846683e33e340f84469849a24ca233c93712d60a244b6402780d6009a232c6611d1e3bb2227c45b12d910ee10584359bfa35421d3c6a708d10afe0de878c83530de415f416582ca097c11941a7834e06a41d3442d8d6a3332213c6af1c310a4e2788292812b0de40fd835301e20f0c167813b022e02540c242b79b720ada210cfd70fa510461918e0e81e30d4c07843df8746382a1d3c3a707bd102e273850f1c1a3c1a204c66121cd101627d8de682231a1c725400982220022200c1110d810ff6088870a87bf044439c43bb82221c921d3c1110d7d0e5605681010f250e1e1a981dc86b30dc41a381fb1dae16aa184c30f1fb102a62e780a907750c16134813a848307ec1a983791f36099c0928241018202fc0af42d382761e3a163c0a707190ae627789e68567037478c4139818204e2154c34901da3e340d8813b1e420a1214ece0b1bda03b4050814f059d0a5617b8546823b36c47a58a7280bb0b8c7db404b9b6a3e2c32c8db9203a040416981bd1bde09a41d1403d8c9600f201bc11d0a2601744b784fd12a20ce408e804b006e23f40c482ef122a0afc1ac837706f2258449f825d0b7e265c128838305661caa08ec999023a1304025411d80ba25bc27e89510c9604744b0866102930e6c71a84c705510476025805d12de23f401b8189122a13f44a883610a060ddc7498183074e24ac08e89850b76094c6ea411d806e01744b788fd0312245402583771d26140c0c1811d05fa3fbc1d3892b029224fc05f83a30719052602e896f067a09240a441dd82e205bc020814586ee07740468e9280bb3c94025805d13321aac798836f12c2064c48a88fd025e041c3368f1c80bb3c940258193122a13fc47e84fd12a20174495864b028a258471a82798cc20e6a0a2c34900960dbc1cb86ad1b8e265a02ec4fd12a20d0402587cf01ba369c4c284e905ee192c3478eaf0f8a0974362896106de0c244cb85910d05012e4ca8037009624fc02e896f031a063c48a88fd06f209e44cc86851e763d341ab814501e6039409d82cf022e07f47818337051635442d083bf0c4a37f213cc36109ce0a5449584fd12a20bc4325825305390566095821e80bb012c49f89950692017449581591332139c27e89511c0a192c3e2871b1c923c620acc995009624fc02e84fd2056265c1a4898d08be17844a8892b1be6069412a8e0119de02e41cc840b0dcd01760ac89991b4e261427284f1131a115c27e805d0a1505660fd83711c061a1479d8e071e9a0a9c069828f013e009c792803711fa3c840c5828501822452025c99509e200dc1b5804b12de06340c7891511fa05644cc84e7067a0a5449581f7049237444a882b912c2097416d87c1053a3c0407a872d012e1c34578827904190ae67a380ad1e82263214ac037031e0e52144c5ef08ae39f20a4c7c102921caa0acc037031e144c47e404b932a13c40ac899708821f443eb8dbd0ea60a244cc84e7009624ac6d3829513090a264ca8159132e11043eb875309e20a244958da7130a139414ac4630a150a264ca8e07012e05644cb84410fa21c340fb824b09fa254419f81a5041905664ca82891256369c4c284e51fe2266427e815912a10a2627881f709fa254419f8289133238541b9836f122a25840b187268513139c0acc1591c09020e14a808283f337dc77641598f7e05266da81571319035e2788457082a1a5c05b85ef0ded00ee2328fde806f00dc27d898c806f00ec48a8037132a035c21d896f057e0ddc1bc8961127e05244cb815904a23a5c19c87d912a21b240798da111f9052601d8915006e265406b82bf06f224fc21d896f187a0524495415986c209446d58e9682930e744c640d7933200ec48a8037132a064c4b7833d029223f406b892b06a636940b780a5013e067c0ce893f06ee25841718de70bde263206bc14911fa00ec48a8037132a064c4b78503131a0e7449f837907aa1cd405f80d6829300ec48a8037132a064c4b781491331) (q (ReplayFast.packedGroup 6 0x6dc0e9850f0f061b2408d823704ce0cec01f8a1881df00ac0db81d31386139407782371375037e01581b7036a074c4fc89a309ca0d84278850f0f061b2408d823713e900ae0db81d309e228f40158a41081600fc50d402b836e26fc0da89f706da074c2788a3d09ca143c3bb8db902f2040c082877b0dda1de47bd87410ade0e2444484950cb608dc51a82f7147e1d2c0b184e5082a02c42f384d502ce11fc20083bb01be0ebc0a5802b085106de0db81b503a6074413682e103fe284a170c1ff09ca08dc00d8a0083ff07fc10c846a84db074c0e881b709e2143c3c186c90eee09b40da81d3002e420c0ff426d84323e120e8c1b503a607442728a0b004229fa0e8c1d303a213c428787771b72124a0e8c1d3036a13c428787771b6a055c50641b783a206d40e981b704da139401089e284db074c0e881b5036e13cc28787830d9209b417080b7007e26e20dbc9ad09ca06dc4d7436394d23c1c5124335923a0cd449d434793ba278420589b4866b13c420542918676099a144cf071251099e17e90c2836b06d401f82671276074c4c18285873a249a133c267127a074c0da826709ca13bc23a87830d920d84477828506763e8a142c03f1239099e272803f036a074c13384f10a1e1e0c364892904db0d74124900c84cf13940db41b59e9206d20e8c9df137e27740e984e506d60742116c2e51dda36a4113c33b076d074e83f81d3031e3d2428288ef11e623ec47c82e506ba19841448157015a1f4c3ec81810e421b24080822683a706d47a481d3031628344fb8a0b09de139410ec36b0bde16020e9c9dd137e277c24f89a8839708b415841b592b225ac0d9c4e50525061e33089d682b326442f1893c8243178c54140f192be424c4c1407d927a0924494407380e6063c4b589752132248a039c90311da426447c4047930616ec494404386c625aa012c1b5008e010c1e64017807e009400b8eac809b07ec0ac4017807e0134797803f00e600940268f950ce60dc40fd8347002e39dc0058335066e09b4296853503f606cc7e04017807e0094039804d0ce60dc40fd83471c3e17d43128187002e3822026c073004a008c01f80730d52009403e8507009a03c47a483fb06e213c4005812118fe06f474685448243423c484843d0a3d03c60e585aa809b00fc03986a9211e00941b881fb068e01f4078804d202e3e6c1338291024a38fc10e838f0c5e18cc0348039096a427c848404d80fa00fc012807301e21aa4056804d211e14dc254836d1e2101361a3804c81e30dc40fd83471c3e17d431281871c1208740788291202d03c60fd8017843a010c00b8ece80e700fc01280730a0e03c2039c4fd007e00940fd834700fa141c0e98f490d5e1a142d5903108f61494652836500e6002c0908c9883a700fc012830d0b55009601f8f25007e00947f8807d08ce074c6d882850a6e139c85d84830cc200844af4467807e00947f8807d08ce13c426f850d0ef236f42a5854d0042264c79b894e89bf139c26f454d928a3cdc499454b921214e679b891a8a6f246c4818ecd12cd119e141803e83a7119c01f4025807e3c9401241c7838e34e468f81d51825071e0e381eb03a50096012807d1b4e14da031c5e11279009601f83470a0e009435785391e9a018a29cc07d096a141c2cf84d308fa42ca012c07d096a00921fcc4e501ad00962cf808100490a9e2728538850b241c49a8ecd11dd035e153828507f2264406b8988854f24641fc8906850b250c4838da3127909ae2778ea283af3bb44ec4159837a056419b41b38366189410e41cb9c3e0a1415d81ca805b0a140de802c83970dc40fd82a7030e17d4357418786e207ec1a38ec1066e17dc312854882b309ac0df815880f317844e2406380c607042d480788243072c0eb80b9198e157414881b2809b0dcc7ca8f49061a0e4200ec1210099003e00e800f20a6061a110d03b044115160fd83471d6238222a1cd3f0a8236243068d8e8a8318243098d8a83a7074c5ff453b89ce1394526453988c60fe229bc50708f61494666453388be2552077c4f101dd14c6487845b122514a64a5845b129d149e2789088806b07ec01a45258a4a117c22b89888a4b264423189828a4324dc249c69712d90fd64c9845713150e2627986f083e30e240f1c1e303e10e260f182fd05e227320f8c9d705ee29620cdc2fb049a0e2201fc03f046e3e340f88da700fa141c0b5819b09e20fd4272894d1306244454b833900360bc43958de7089640da1fac3611f0e394c3c186c90a42068c2f784931b5a0fd454b89548a432a5c4a741f1896e01f401f82371292141c47a82f7062207c21e7c3610eee0f3c3c144df92362514010899289a3340c47c403f896e141c3598da7211e0d4c03e84fd02de00fc2488cdb062214a201fc2ab12ea00fc4a444bd86da0aac4864493952e24ca21dc361023510ae6118199097a35c220ec09f083900fe325803e883b029407b426984d20a9a0f8c35302de32cc35a86b3092206c62e683be83373d242828da706a612040768f8d03e2066c7a7816f03620004197806b09c612c420e853b0a6619aa0b5c5a1077e173435a40f98a0a0de40c28183023e04ea069c45f122501f60b583531b4e124c0fd8e2520fe0dc475685ab0a1210ac279818b00fa145407c89030d0a3cec7038f4d054e034c14781b10416) (ReplayFast.packedGroup 6 0xa0200fc01f003224441b68019007e14944c485110eee36d46fd8982803f0ec400c807d211e007a038c29b0ef1011e7a58a04807f00fc02a8008807f0a0c00c86a9211e01f4284801f82ba262a00cc01f0a0a00247a4801700320de40c281cd02090066023803f01860cec272818f003100fe023801709ca00fc0c7807106760062039c33b0672247a023c01f0a0a011c1f68042808f007c004804701f2141400b8f4d07da01ca023c0ef003e030c22b80170086026402340ef89ca00fc00f80ef07620a4c4ac40ef802e1394278850f0ef236f4141829306c501c6149892080a30bdc19f8070807f3d2400f401989e20d8400c401f803e23ac01f8051003e005c47689011c0e16dc04b821b11f500fe01f907f00120dc40788051807e007c004801711da41fc1b8902b1c06240c16c82910b760d0c7838db10f8a1f1c27a871b0e1e014201fc03f003e09ac00f803f002e1394279850f0eee1df43d48db5120237044dc85b70c4100fe00f803f01de005c00484d106da13cc272850f0e823dec2ee81e911da061c19d83cf11e507a61ba81e881df005c27284d106da13cc2878f7b068e1de43c18dbd0d920a64481403f803e0024815801709e623b4268840b1205007e01f801f0a2a062c00b89050b6e118c27884e51cba142c48d87791c0e1d2c04b85c71225007e00f80ef0efa1ea401f8017123224142db84630c410ace85c8974807f005c004803f031641fc81582b2807f007c00b84e501de0bac48684f1120a0d8401f42eb801203bc3bc8dbd2056005c84040ef8f061b243bb8db51b72005c272800909e63994175836d203a370c7c582f30202177432c837503d2141c35980ef05c23ec468482d902250bce490803f12b10bb60fe8c5a85d70d2400483710eee372c0fe801718b509ee18c827a803f13c400f42e1862232cc0ffc2f31d3900ae05681fe803f13942864009803e0024015828185061422109c24b0135007e00f82128437370472785c6803f007c015828104363bac0568017120211043ea871500ae23b210dc4f10502007c004801711da086c28a428180560a0c140428589ca1d4c3a68f12850313c4004818b003e005c28a89050437118c07f401f803e084e004802b11de062c141890680a30694325827d05020c7c06e8213012e3b8a00fc02b003e4104028802b003e1aa4004818b0b42192410d890b05d6075e8128eec803f00ac141801e820b0a44481401f85c2005c015801f020a075c4d8410583ae268408289a683af127c0eb4051898e23aa00fc285093e27ac142849f1b62139400f805113a90b86015828305c2002400b818b09ca0bb4504829308ae2852176c18b06d613c41768f070f7e36d40ab86a10cc2281a176c4e513e627c422b829285c300240c58017050a00aa159c4f11236241421e8e5c850b3d24159828514290ace6d88f49050a139400f8a0300a307dc12381a500a10a46479810511d9075e4dc89eb025a075a142c4e509de09de22b821c84eb13c41da869c84e7118c4a1422b88c226020f9c2471d310026004893b005600240f9908f076208ac488415d89e2143484e87791b7a158c79b8649129a03f40ae41f384e60024488836b1ca617bc7a481f284e70024115c021130507ce7a58a70808f264c0238343005d0026115827303e6115c00483ad14a908ae015827303e60024141845704560eb450a422b86d6080c22b84e504ea27ac7298ecd069229dc6d88f1114c608ac1a2427583ee0d0c78385bb0f7e1f1c10c870f074a0842139c1f30187115c00b8928803f27cc4dc81cb0ef2007c6de8db1018507ce004801703e609b619a8944845f248472e896683e7002400b85110eee36d40ab84f1125239744c940f18a0e109a00fca29003e26e206bc0791391030e79b8a228013002401580b58d52168424887ce80130024015851907620fe2004c00908ae00ac1a584e50132005c21e893d11f613c449483691e2235dc078850d1ca63df411781010ef21df4115865901861c3438c8709129e0bdc0f9409988c6115c27290411e923d2c53a40098056125400b80d71e120ec42d085ad0c92026405a84e509e2143c3bb8db9120e24740b180091ec902d627284f10a1e1de438c87771b6a055c6dc88fb1252244c10c901d01e204041c9840d04e60acc4a7409981ae3332004c4e509e2143c3bc874b0eee36d46dc893d11de241c3f584150b8e40747c580b1016a196c6278099020611fc00440d789ca00ac35480d7076200aa135c463120108e61b38464841f0d4413a41ff88ae09aa0fcc6150a81015e1258056819b13bc06641e586de09da0e9c33b0f39074617d823880ef125403b41cb831607920dbc18f087506d600b803682f3017c01c416783160f420a5c64905da083a03ec017124d00fe19d8018805700ac01f807d031e23e203ec02b1306005c01f8285127500ae0158457007e01f40c788fa80fb13940158457007e005c49e807d12520d7419d84f11cb104160fc8f0681df25d41d6892281bf0da40b18fa9020e097416e86f30dea3e241908721039500c601883be807f010c015c1d3036e00ac06f81b50a7603bc082835f007e432c1488a1e820b27e44ff84f1081600fc4f740ef9396268c27885270a1e1de43c18dbd0d920a6206fc02b036e074c06f84e5046e006c51b40df81de00ac06f835f09e6)))) (q (q (ReplayFast.packedGroup 6 0x46a095c36d025508c61cc8e6e845f0e6c350421184aa084210fc24b195101761ad818900b9086e3698f17088500961ab8f0b0049086632f8e5f1fb508460d28cee802723fc00984b311f2101c48184e909fa064c01b88eb11e2192c1a08048841f1aac28e415d8cbe0572009c01311e904b60968eb68027004c47f88f909fa0d842df890309d223c470287bf1b6a3adc0f241fd84a60bec1c1415d8cc2276a078c4ff02b902d61ae803c802723e447a88ff01e22404009820f04320de41bb80b5019627140fe89bd1b4a17840568793083a084401b420f802609441ae820f04320ddc47942198a060eac7494211892a198c3368d52841f0b943c287d90d921f5438a87d30e4219847c08317062a08c41ca82b483fb27141b081e9882a17841c0401391ea23ac48088fb20521f64364835f002507962598036802713f400988f0830f3b9432f87d30d8a0fda0b3c58f0c3103c647c890111ea03c447685b70c3a23ea094c12905ad04ae2f1841508b204aa0aec5ef016e026a095c0b70eb104963568e10823b1cac6da815711f5044619382ec8017387c811800b0a89041610c872a81c3038477c40f184ae23b2077c1fb06ea09a206fc2f51d3902d6477825111e9026627e88f080f3178c03c404789ce059a00cc6630a8d005627883670cce030c2648f7c800b001400a80ef0a0e1ad42ba400580320dcc2788015000a02644c485251306197c2f08df504ea1f4c3ea84cb09921dac36384a108a60404056817e803302640028509000a09c44884015808e00640238015000a002401b84fd023a01be160894c802b011c00a8009000a00dc05a80df01e201bc1388f7902162812078c2710582280206fc2711415030e71e810b03f9011e00a84e7000a002454a84fd0186298200ac0ef002a006627e8009000a063c0c580190222062c0c78005141628042918e1506de281200cc10514210056077801506ae001400480df01e243043bb8db51c7a0064820806f14cd006686087771b6a006450580470d520c047ed8b3713f1037e002800901be04760028111a08225aa082d0411501037e1ab80df003243045058a010ef61aa4362840f07a5037e1ab8a8114be28443548ff120560e5c5188a4906de0cfc06f8a7281fb1b240db40ef89fa03ba078c11d150103be0028099129a0014061c03f131502660048036809b0ddc1a981fb009901be13180fd041e1dfa021c2f712910016002818f09ca005600480370cbe0aaa002c01501320054004803709e201bc2728019121a148c4ac83770cbe0a544ba868506ae381c0e68c5b02fe010c4b6808f04ea00c400285dd048a24da026c04d0222172409581251fa501360fd837706a637a42a4809f009a0cdc11d80c1043d01be2728009002a00dc278806f013313f44a4406f8cbe141c17b829512ea05ac324867f00863bc2027c64902d50056061868509ca002401b8019069213c4077806f1c0e073462d808f016a02641b98ef70a4a0054002804f0a1609143bb85dd20d902662728009006e006405a8e070692316c04780970d0a246448284630b6e0a143eb87b70e2238f448581e5013213d206ac6a9084501be004803709ca006406180ef0d0a0d2405a80d506e61f3c70381cd18b6149481090af1dee023c0278491026200141df824500de38a206ac00909ca00dc00c80c309e2143405a87771b6a1d5c3bc891908c60352077c685001200dc7f88f3b01e20dcc292804f03f616ac14782a8809f13c4272850b0eee1d5c6da877901de00c4027894281e313c4272891908c6142c3bb87791b6a1d5c06ac04f1225030e06a84fd018503be7ed893c8187002401b834901de3a2416c80c308ae0fd4089894e818713c4272850b01e2255c498865f067e069472080c281e3139428587791b7a3974702891e81df002401b818709e21394077850a81ab002401b80f102ba13c4272850701aa04141e4850b20a207a20fec6671de507a63bb8db51c7a36c40f4410581e2002401b815d01aa13c427285070792142c82887771b6a04144a28441133d04163bc8dbd0eee36d4082894314ae24ca0f4c965088224d206ac4fd09e2002401b84e501aa142c0c3c45707ea197c14a894e81ab1ddc6da8e3d01aa09046d88fdb126903561b98e0305521de46de87771b6a03520aec4e50032246c0ae84fd09e90576291890b06de380c16c81138cbe151a078c00909ca13c428687791b7a044c078845705120fd2077c7791b7a1ddc6da80ef1e0e3f6c48e4113801200dc08984f109ca14343bb8db51c7a08bc1a4815d1d12197c3aa80030bba0b0c7dc823e82bb3f6c1364113801203c2082c441093903c601b801f09ca13c428687791b7a1ddc6da836f1c0636c432f87551fb6000c2ee854d05860e3a077cfdb128903567ed854c81871ddc3bc8db50e3209ec3504099867e197c75b875505ee1a0418d860d0421013e20a85e11bea37ec2288497063a135201fc65f052900c62728276803f19b4027401986da059a004c01911f200c400c803f00120bf400b8099031e044c3958db51dda2572004c507003e00fc0c780090062381c2b98faf0a4a10b2018c03f0032030a004c00906ea00fc00b801901860d5c62d81fd022207a42fa85f301aa00c2061c18f2196262a04cc33b067208dc510407d831e099a01fc01f003225aa00fc01f0032) (q (ReplayFast.packedGroup 6 0x1c600d836b00e2246c27382931ca501c600d80af11d613f4484836b040a01c40ca89051a2a052a057c01b06d600bc038c1b504d213946d389108037006c05980af0426251403888ee820b369c00240b3803602cc27e81b5005e00844c9894f00e223ea059c0b3005e13f400d8271055102ce00d8da706d201be84782688037081403780af02c2084c27988ef04e2065417b81b5126e006c039893d03fa112c6f340af842600bc79281b5058224da037c36906ae0814279802100de13f41538037036a0acc34c900711f625b44a7880b12521eb454b864900e604140fb81510376079c3968e071bce197432d80b3015e1c3404b85e9034e0832153c357043e09ae2b69006843f001413588f880df00bc0de8f25036a42a410f84e500de25aa10fc369005e09a40da414b83ee0dac7ed82f704d21f4410c84cd0295081610284f11232241c74b87d70ea6034c288420589fa08144a1893d0496100a102c205043d09ce2738992843f00844c881b50042178c065821f125108161028021132200842f18f89021206f447d4205856600dc153827304090a9e161800512020a9c47c42c39e4a0acc01b836d058609ac03742c392e625ac153893685773e84486404791e2011c4ab425b9c4a00ba100c25b04010ace0048017005d0abe01788ec801707ec00541ed83da259a0e5c1b5005d01c603881ca85530aa44784251805e27244e5825113890aa60f68902852717bc489428f834a2412146ce2d1b3a01ac0bf428185ea425213ec2f7043109ee4e381ed139508ce4e382c1137d086e27e809b134907f6279835f05e2079e0c68866817b139405e41bd9b4e00ba0d7c6670551030e27b80c2832b04d414041878936004a0bdc4d1002505960c582ae82c309bc1094005826a00120a8c24902c904661248232822f07b401b402f9e4a00ba066c6d3035e3c5c74f84dc817b13cc13d402f817a248c05e851312ea00bc4b5815112d902d613e831903f9012e27290c0805f02f44918019017a02d427e80cd09e224344a4804b12ea139c4a4833f083e12dc01780368097012c2618969089e1442025c357200e1924486836d0eee1de46dc8db50e323d9480e8f8b1b863adc77680ad020219642ee803712b214843c68375037a381c78c804b0746037415d8484819b006405e80b50a0e25cc48680cd0d6a168432484b7006e061c2618968822b12dc01b40bd896e13f405a80bd006e04540ca81170df20b2208bc4f306be05ec286851108920a3208ac2c1129d02f605a801909fa24242618114816b02d4289897509fa25244b68019098602f412140b5803213f40c689090a26246c2738117210602d4483411789ce13c40c68f010716130c08c8531076a045a08cc3231d79045e2ee828e822b14c400d40e988b6006a072c7bf0bba404a066c923019a25d200cc019076600da00cc1170a2613b427e908f0032249c48f8929052624c200cc513022e039479285070d663c04810838b064a03a419180f5092a130c23b8e2d003204647a38d43059e3a9c022816105b2045408983f4822b423c27682c30b0e39744c04019a11e045410d83610032079a10dc96b05663fac4ac411787160c940748f0106463c94289906501b602841d1841b022e05fc02f806904350b3608989308437141c35984fd20f6086c7fc42c389da10944c5429b92be116c4ad429388ae109211cc10105be097411c422b9fb60a6c3e841159316259c115829281cb13f448f894f129a05444ab40dba0ca036c08a82d3022d036e1bc82cf030603941e184d701b50ae622f85e104e90ad6299894e855739e40ab401985be00620fec33b03f90aa62108e3c8533117c49441e79242259c096895c811323ec22f85e103cd00be01785b901110a561d18172819b25cc066896c832f426c2ce408982c614343bb8db90ef20db47298f7d1eca40740cb85a30ade199424c83fd189e11340448416803f007c01b4291885e10cc31b428f86c2073a144ce270e0907be0f581ef195d007e24a801e850b264c22d8980843b13bc22d821c81a7034c48c427384e624ea140c699000909ee1da8ee484d71394134424b84d6250a109c4fd1265026e27e809b126503ce0fb82128137026c27e80f31e4a252204dc4fd013623c46d3800481370a141ab828909fa03cc48f894912aa0a0427881f7049609ec2f187d3006e253c04d876b0cbe117c10e80ad09923bfc77b428989fa03cc142904112910a1627e80f312920dcc1a4827b006e13b4478891f12ae0dac0028eb70686139c70587d11c1e253c6de84d9043a1a4422a82cd0a510a062208954829b05347f08ef6824317bc090427f8ea61d446d9850a82b317bc0ac427b8f9e0e840b8420189c2080213bc66d0812000a128c0cd1365075e17281d6845b13b415c40f3845a24cc11680f304a109ae22f893c81e703cc1a8837b0a0e23bc135800484a308b44a290cb031e3744477422d845a13f44a7851311e20bf40028251073a247c0da8de30c920862116c4fd04da09444a783b3006e08b4712891e845b13f40fb8249045a197c4a3906b04fd09b627e90cb12ad09ae32a902d0eb509a686090450eed099e359901e84af117c4c9411d823a089a128c18f11e10906325867f0f5e1ec43b38dbd185d08fe1b48eb484373a7c10d4237864a274a06dc32501b504161af8189020a) (ReplayFast.packedGroup 6 0x240447688f30cbe23bc03c8bbf06a9007600d8f251b4e00140c388f9036623ca00dc283006e3c9400d801d003e012c002401f920223b425588fb0cbe37e200ecf2500360a0c01b83571c0e13c4076801d07463cfc056806306d605647ed87d50fae1c5400f81f3125d007e278805712520a6413f401d89e200140c388f9120223b407f88ee803713c46d3801b000a23e4477803111f500660048019006e005c27e80251e4a145400e8909120a380425a859e803b002428a8591002e062c1578255011100660048f250032369c27e85151c0e025c32f8591003a2424475890505ee0a3c340833f04aa00a43d8831b20dd007632f800903163b9447882810fa50066002818711f202f4475401580123d3470384f104b641fc47a80051b4e02844918015006e141407c80f7030224dc77080ad024206b200ac00904b623d400284fd1292381c050907f12e63d34278852312b2053c1bb817f015a25b422f85e101ad00260048015003e09b2004c01d0012001400a83610032008c00f84fd00e6011c01b807d096a14a2023c3570012001400e90070c92005400f84fd129e0bf4054401d803e13f4023801d123d011e00f84fd12aa02bc00a401d803e002427e8955002a001400c831312ae253c27381a2802b007400f800909fa001400c89490506012c01b8015128d0076037801f09fa13c4484801d1292432c0048005003e13f40598956803b002427e801f06da00640028023123e04d41b88349032a255c02384e7068600dc00e87770a19007600e82ad128d01be004800500de369c00f84fd12aa247c057c1d3129d01be00f800909fa001400c894912120d241388ecd006e251c00e82b508d5014e1bc814f037e1e3418282d6807702fc3c7401f80a60024002801f06f602cc27e85070d6600ea029c009003e0dec27e85070d6a0dec01dc13505c1007e05780e90032007c0048195000a00ec48d8283006e012c037403b81d2002400f8195003200140118931067e0dc40b1836d0076259c16e825d02ca041c37986f51f120c8439085dd03ea388c158403b801203a41a4801f032a00640028271006e00743bb8511096a0a1200ecdb51b723d9480e8dc31f1602b408085dd0cb21e3c15f8085003a0a5200fc0af01d20024002801900760a0c025801e807703bc27e850700a6246c48c890501a6244c01285110bc21ddc3be8db50f521d5401b84b508fa243c05c858f0076081c30c405381de002427e850701fa00dc25a847d09a614443bb8db91b6a3d9480e8dc31f16014c081856f0cb604142f080b10bce20844cf892f034e009405c4105932624a401281a5017103f6138800881df041400440e9815e25d4004800500ee02ce1ab826a8153197c33f87af0f6e36d43b387530eaa43042888447042d01de28386b50aea25d2025c3490539006e07786851e9a0d6416740098012006c27e809912060aa42788f3709ce432c01b87bf0f9223d41418db91b6a1d4c4758f651b86143c22588fa8037002479281cb003200bc04a81bd211e197c25e82688013002404c8f250d0a0064283802f03960254189801b0eee0714025894c803700646dc8db5003608d47728908801302a479288fb00ee00dc00482830d3223ac2558403120101de79280b30d32410403b40b38cbe23ec2558901078a1442054c0a9039600dc47a88fb096a03a447b40a984b6054203bc8eb06da087a00dc53d0575006605980770152006c1418037000a0d240768e0b07460dcc1cf84eb0032065413b8f3f015a018e1258063127a035e13f87d70ea902ce00d809b003202bc4a240a9816601dc00c801b013600dc054833906c224f403e84b508b624e2059c01b01360b04054c019126d01de03b84950152035c05980190036026c820827a81af006c05484950032026c1378507019602cc06b84ab199211ec6d389b304a200940d28c9281670064797827680c7018c4a140a98036125400c809b04b608ca03bc019039623ba038c01d0745006603b801900e2065400d8373000a0dac04d82831b4e0d247058037073e106c26d8fdb0fa21f5c3a990c10a2213342738455050a24c47d6905f042a3cd2038c077003213c400d809b016602a40da80710a1a139c1398975073a24c2038c01b0136006403b80a9006e14140da80b3000a1a141ab9007096a390c324851100e2055c22d87d901fa25a2038c01b0136006405984f10a1a1334288800504de25b43d6892903ae0464038829a815302cc00290c10a22139c08b8975050a264c17780a9073a0b3208bc00506ae401c324827c81671ddc3c18db50d92055c0db896c80ef006c03b837301960064002836b013609bc1418da706921f3c7058159083637b405081cf029a1f5c5f587530a22115483b8c9303c232a203bc01906d6006c04d8159039e1f5c3ec87530d9206dc4b6853f12e501be03b81ec80330064059801b01360a0c08b4019803602cc00c8283006d00660598019037a240c47d869902ae12ac3284019803602cc1b5814b00de006410f406f9fe201ba0a5c507019611ec2928159199102ce00d80b3036a052a059c01b013602cc0de8151858223d20a5c01911da23d41ce88fa81670dac12d821e80e30ddc100401b803601c448340af89ce13c41e540718036081405784fd11d6242403881b5120a244c0ab839d0fa224346de81950a71))) (q (q (ReplayFast.packedGroup 6 0x3522070c141027a317a06bcbd5026e2f5a06acd5b1abe0f7460640d38a0a0f02065c33b03920e12061c2a104c60c3a057c1ff05c231b4047c141182502361f08d6480d301a4215819905a101a6215806907ce0f6460f406998320f846b9403386c20382018c0af00d22464019899f096600dc260890106ae13f40ee8030806702344b9868b015e023c27e895505e2192c26084b3006e00cc4b2830b0cc635bc3218d6c806702bc259803700d2246427e8955011a25cc178850306ee060c0808032811f023434586b0811b01a4000891880d301a4024890080d3023c01b810900d202344cf80bd85ee00ca047c4b3015d023605781e5011a25cc0c48069056e3fca046c407015d01a627e8954806713dc32f8240802b00240c4807c800b0014792807c800b007c0598001013202d41144001850613f40008037002a064c03e80b30a46007a000c34900663bdc09c8001006e005482080331dee382c0468193018e01a40ad807d003e02c400b864b04f900060c980af06e600cc0c18193011e00140008da709d63bdc056808901e602c2047c0331dee0d2409c400180663bdc705808d0f9e010401b80150692004c7dc9003011e04ec0fd8000811f064c23d80cb000a02bc054808708b23324612813d190100ce01b801506e60d2409180331dd2136c70587cf0082053c0478337057a0e42019c123006500061b980bd1dd2060c00087ce817b0dcc1a484db1c621f3a04ac0950173012403e409585fa0bdc27e8094816f07e42a1860f0c2e365a002c00514a1004e0028012816b001426240b3800a258a058c005128102be002899a815300144c3409b800a29ea04cc005122d02560028a5a811700145324089800a24b2043c005131d01f600288fe80f3001450b4077800a2a3a039c5031d263d3c0ce406f85f20b9c4ac406d849e09344b9406380d6293a017c015006e3d140178f4280af005425d8036809f37ec3ec86c903b5012e04880aa8093005408a4047800a25c44968249128100fe002897c807b00144c38941122e263c095899a805718bc110401d89f603aa00ac4fd098200144a98f25003a192c0158009000a005406d891705e213e41af8f1e80570014004801d0682261c32584e90d1e1f143e5871b0d9200ac49682f1034a02d2015c005002a02540248916802b130400a84fd003f00144a94015802a007c07a802a806b1e4c0c1802f86463ee2015c50302da10440b7401f8056007a010c02112f100562608014805700144a083c7049238944964015800a245c0028015005627f40b183411282206432582f1131e02dc7128f01125a025c0fb8249044e00f46ea872b0e5a132c2d88db90e2606443868719011608fc74c826104be3c3c08685ed034d00ae260801f9e4a002200dc00514f1005600d8513002a0f1c1248e251261007600285131339006e2898944802f00144ce40159e4a144c4ba400992e2001612d8009000a063c0c688eb002a00dc1598505002e23bc07c803b005d005e0048005031e096c00a803709fa23c40c688eb1e9223cc16d8017023a23b200ac25b001200140c784fd11e20054481849505e2011a00ac0050012063c12d801511da006612983c6802b0024002818f031a096c475801506f20d5c09c817f04de3d3479d8e07092a00d40fd809f003201b40a7843504890056002800904b6063c0c6821b11de00541158902802b096c0048005031e23bc0c6821b06f6141c1e382f119f2013c10c400584b60054004801f00360d24744801d000a062c27e802b1212012c186402b803a00ac141803e8057002400287cf01ba369c0c589051e6e192c3e2871b00a1007627e88f1003a1f3c06e8da70055011e089803680570abc79b864b0f8a1c6c78c401d81320acc11684e702f6109200dc01f00360074002803b005600dc28280f9005f1cd4163402b803a13f40158948803f096c00a801f005e011c141809b007f00fc01b4047801200bc0c584fd09ce241c0238037122612d410e8242808f00240c5803f121100be273809911de0aac47d401f8036026c12d801511ea007c015c03f0029007e01b8f4903b2256200dc25b20fe002200cc1b1009a0a2c01a4015802a006400d802b050600dc017801f1206001427e89570a46012c4b3402f80560a0c01b894506d6026c7928903000a148c6d38e0b0142259c7ed89310f9e264c04287d50bde3cfc38a80ad03e500ae004891b03163c94481401b92ea006679d80d51e7603741ab8f4d09e2006c00c80f9006e007c47a80051b4e401c27e89230c92252432f82f7067e00a61ff87af0f6236d438c8f050d41007e04a802e80370d5c00c809b003600dc1598f49200e256432482788037006404d801b12b2148c00ec25b11e9006e49b8019013625b408b85ef02ae23d43ea81bd1e8e1b1c015896a803300241ab846c802b13c4004801500ee0d244cf8f25120600140c58e0b1bda028448d84fd02ee255c01b82571326148c2f08967029e3bdc05680d6802b3d341ab801500320a0c01b801b09fa007400f8029006325542918964805300a433385230186253c26482b8805313c44af865f08be17846fa82750fa61324076876b010e128200fc01d09fa006c79283571e9a23cc47880ed04720b3a00ec01d00360a0c01b8f250136032c336801f0a46259449089350bc6197c1f9401f8196) (ReplayFast.packedGroup 6 0xf5c1bc81831dea05540234023800a0094281851d0c06009c01283d7003e03040118e33002e001c1bc85030306123c0b68ed501b20e8a011c3d706f2008c146850521be060a013c0150d160004359402588e60012011c07b011a015c6af401b8036099a00fc3791d26001200cc2ff05f60ba44eb401781aa3a8460483e11ab1003e03a801c8017104c034801c8013129426784a2800b13f400c800b002e008c00c800b002e003c00f864b1f1a00140048e7b0f7e36d403c83611d6e02c407c8036801f00140048049003e02640d58da707de13a4054400b800a002400f804900fa0bbc19c800b0062003c04c81ab1ea21cac6da80b8801f0064002801f001e02cc0b580b50106192401f400f80320014004801f009201f41778f49006e0d840b586490049002e342868b00320014004801f009201f41778603036200543248361004a00dc043800b01161964007400b80320d4c00580bb0161003e2408f8d0a0a01341bb81271fee12c4271800f0126009a012c4f71e3d00660028009003e02240128019006d0096002800906c200a4044801f009201f4177833900761a2c342803d0902009404185051bce00cc04384e30bba19640278015024e3fdc25884b5018202fc15180590666014a012c0050012007c024807d05de0ce41b08029007600f41c2872b1b6a36e401283570d0a022404c8dc3013a3d9480e85dd016602b4080802d022206946cd8c8c807b06ac7a680f88077005c002800906c2007c024807d05de0ce401d8101007a0e143958db9203a0264093809a807b00140048049003e06ac7a48107016500ee0148005009200ec68681aa8077120400b800500120d840148089003e012403e82ef06720e14065872b015236d4043902909f610140188ef90bba196401683790a0a399c01d84b50962030404280d31c661bac35980b5046e0a440b9402d800a002400f804900fa0bbc19c8361070a1cac6da808709f63be432c84050bba36e40148099013a3d9405980ad057e1e3c1c6808500e100a604480b1010e0014004801f009201f41778065044d002e002800906ba007c024807d05de0ce404c81ab1ec5001600280b10016022404381f70002026412380f0801700b4018801f1fe2005c0058e05004713a46d380a88017001405887bf1b6a01e2002c02d006200141b780010132007c02a86a9002e0d0432580290112008c05484e9001603943474029805a00c4002836f1c06007c02a86a9002e192c1a08f2f00fa000404c83491c161f3c02080dd0052014401b87170e3636d43e28f8b1b861a4c32c85dd01da02a410583df06623c84094402d8c06000404c8005003e021c03b80a908b200f41b685e11b8207a43e887d5015a36f43d48a57002e1a1401680890b6e164430c4077810e00146d38f150bc20224301801f019a38041088dc70462005a02bc3eb07c2358201fc367045d00a617b865f09ee00a200ec03f00ae23dc03b801d007e000412180fe80ef0074000890e80bb1aac79c820e803b25a40488077003a28bc1b08105014624944bc84fb073a1a8401989390fa236f4783897700ba243c06d84fd13a1028e062890f00bb028c01f804900ba23da062c979020a0074492839d12720de401f85030306198432f895b024e00da048c077130100860ee830717bd00761b08105007e007471288f702361cac6da805d121e0ee4010405d818a0792010c93902ae25e200ec94b1ba2252c03b8981067a080c08288f7003a243c27f805d12b603f40108938803b0d3403b8981067a041401f81dd0772256c49c82e3003a25e203bc109007e01dc19d8031187a249203bc0c901220dec4bb8077121d032601f83a7021225fa048c361020a00fc0d48e071e9a05144ad80f3206a198439580031b6a1a7c04883a7019102460d481031e9a381c2818685039a02ac3c98091095904261b0810502120742086c65f006d04263958db51bf625e2082c03f0486140c08286851e76381c2448491050d0416121810512b60ddc7a484fd006e012401f850321b604044c088f7017a252a082c4fd0209041e330864b029104164a586611302192c1cd8e3712f1040e61e80c8814713f44a54077807e107c0ba824300ee256c76684c1002501de01f807702ea090c051872b033625a203bc93900ee040c07ec2a5124a03f44a5410382ea090c01f80a30e562a5c4b440a39b6a3b940f24077807e040c379872d083e0db408280a3040601da082c12d03c901de03b836d02ea090c27e8a5d152e29f41a48e0b0f9e3c9462d80dd0026024417b900b151a140424083c0814705d412185130026028c0f24103807e36f4783841f02ea090c4c08513002603fe13881e481fb256c003823481eb08246968d2b1a520f644ad40f38cda29bc00140b9a052021a03cc157010d011e0b6816f1fca017c74a4015817200c400a8079002e011c04c409b801202d40418032808f0024059835b05c6020c02380b51e363be432487d903621b241d48088808f0024023864901660d6c17180b501173c6c041c4fb010d011e1ab85a1077e06c4803862520c6011a03cc0150062020c3548078810700540418079800201e2041c01506962fd404c40158116005400b80830009022e0458015816604d400a8ecc811700c4354809b0cc208a427e808a81df024c24440eb9c4e38aa074cd470c0e)) (q (ReplayFast.packedGroup 6 0x4007801700da00dc27b804900ae0204019801105fe0db41b3890b003e04dc00984911852303c32583011211005e0248057010201b42cf87bd002e30c200fc03709ee00441b68367121602f46d88908803b00dc27b891b06da0042007c057001d00660348c088027012402b808100da2f443de8bd2800700140248057010201b400380030f7a04cc02e400780da0432002c057090e123c0028019000e004c0028057000e0064247848702da35f427180450095004e6f283bd00390016002848f0f9d00160248013027e0012009c059003d0016247804900ae02040098005015d007e00f848f091a01247ce8cf70046007c2478f9d19ee123402480570041007e247848d0092015c111801f00470c441a78046803f012402b8081000a007a010c081053e007e06f803a803b35f40b68ed50155002e0058d831aea0074610400b801600fc0268c1a801730ac0208d7a800b002c002401b97ba001200cc5170009005e3568004802b1aac002401185fe1a84006c7d30d8a0152005c4bf091e121c24682648003001402484fd003e369c005816f1bda05c405080250a06000472b84888003002c0b7848f003e002c0ee8001060e369c0b78ded02e202840cf907b00a600343c980c700d612cc25f80190cda03d2006c30701a203dc25f90090032005c336815d1a6d002e00f80310a060c8c19383291d2a3fbc0c1800d014e0e8c008814520a6047c06784310036002c00a84bf0b3d0036010800d00a1008628183231fde0e3200fc01f1c4a00ba00fc4fd0042008c00980010622007c65140218056008c0108005012e00040f081eb004e0294027402783d607840a2830703de40e464640218046004c00080050062009c1a9838700420be40f14027800a00c4015802300023a7c810907b00522f641ea8379004e418425f8be101d601745f1803d17ca01d411e82cb03be2f7a015c00502da03ec0284025865e0ca40ce816e8047008c00280130002009483d83d506060de401380bf097e03ac015838d20c2146c00b402b800a0004011802520f60c0c013837900620f5425f80eb017e004c015838d010a4184188808f00e500ae1bf8042804b008c0028029006a019c0128fb902d200c40098001062200aa01ac023000a00a42818e95058a077481090af0071007e000801e8053140c01a40118a06029c1d1842f028a034408f87bb0021009601280710002001402d816d02e20c8c0148031095e019202dc46f0622004c00f8d3880a305c419483230a060b140b680ef033900a62458028804b00140b680d102e20c9c1918503058a381c01880230002039c24780391e9201440098025097e005a012cf490dfa018c0128f570e090146222843f0832016c20d8289001500e62598130806300c40308297007205b2018c5030f26060c02f83231fd900ae015814702862f32015cc0102823192011c00506a607740008da71c4a004c03780231b4a05bc2818077061e300400784b90cda043469b402386a6077400083b900462564126893480470d4c0ee80011b4e3894009806f0772008c01b810b035e06e403c893680470d4c0ee80011b4e3894009806f1b4a140c0b78077013e02941dc80f70f263cb4015802300620c3c5fe86610af63042015c06f126e00c4184402386a607740008da71c4a004c03783b90046070c6d2809f014a05bc0ce832d0656140c03b824d126a00c4028830f17fa071c0cb802a80f3148c27e846880a3000425c830f0cda04346084031827a003c0ea84b9035e00da011c35303ba070c0008e250032008c02882590061008e7128da50a060d4c0b78077014a07740118bfd0aa63f5481c407782f20a5c0c040758c5611e2039cbcf18d6010463440718a360012036c4b30009013e1888c32808f030c188403b809e304c6b380470076358c1f88d68809f304c6ae804f1acd01a601f8c0a80cb34ec69e8041180d0026004800480bb01745f08be7007e2f8a02ec05d196e010465f405d809a007465a4059886e26aa02bc4bf00090156019868080a731cc70b81c1001501460368936803b0fa400e404f87ce0072026c3e30039011e1f0801c80830f7400e403f87b6007201ec3d9003900ee1f5801c8067164c00e401b9c4e006a016c0e101ad00a607d8072804f07ec0884009805223ec2f08e0b0026002421c8f2908de007422a802706ce369c4768903068616d40d08166801300a400484b9003a00b422e88fa805b23ec00080131b4e00a400484b9003a23ac280805d0bc237043ea87a90b1e186447685b51205002601380370cce0004152812f0cda23ac0878c831c7a043c3e987d70ed61be4004817d089223ea014c02700260004475803102a60f9447788fb08e200da013c0131b4e23b4013802904aa164401388fb0bc2000447588f30a5e0dbc2da8225120500a6478802711f617840098da70c060d2412a81a51be638042958cee804f00c409288f2804b18e401880b70a8603a42a1860b0c22353a00fc2fd0085005e00e81ff0622020400b401b8cde1c1411d4011830a060c1be8011094d0056012801f003a009c00084bf0c060054345801a804f036c011401b812a006a012c0a701f1008e000807e803f0de400f800508e63dfc03f850301c5007e06d8023003e02fc060802508e63dfc0af81f0804b000404a4023800a140c011801f0182) (ReplayFast.packedGroup 2 0x1c024806d00ae00dc000800911ea0bec0068efc8003001c002804900ae0204036800f000213f418880df18221ef46078133003100060018001001e001c02b806d0022007400d8491002a001402480570102005c618800b05aa00b2008c0070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24936 : (runProg 6 (evenMask 217) (s24936,get4 s24936 0) p24936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h60 h63 h64 h72 h78 h80 h88 h103 h106 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4011 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,Z5238,Z1091,Z1091⟩,⟨(R u108 Z1855 108),(R Z6818 u88 88),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4362,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1333,Z5719,Z1333,Z1333⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7373,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z512,(R (R Z4747 u8 8) u72 72),Z512,Z512⟩,⟨Z1440,Z6240,Z1440,Z1440⟩,⟨(R u109 Z2409 109),Z7541,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3500⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4866 u8 8) u72 72),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1627,Z6536,Z1627,Z1627⟩,⟨(R u113 Z2612 113),(R Z7775 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4033 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),Z5434,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,(R Z6855 u64 64),Z1936,Z1936⟩,(R Z2866 u64 64)⟩,⟨⟨(R u78 Z282 78),Z4448,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1358,Z5976,Z1358,Z1358⟩,⟨(R Z2212 u44 44),(R (R Z7422 u64 64) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z554,(R (R Z4801 u8 8) u72 72),Z554,Z554⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6328 u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2491 49),Z7608,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4922,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6612,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2680 u84 84) u124 124),Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4087,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z5540,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1974 u110 110),(R (R Z7070 u80 80) u88 88),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u49 Z2895 49)⟩,⟨⟨Z343,Z4548,Z343,Z343⟩,⟨Z1394,Z6048,Z1394,Z1394⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z7457 u80 80),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3327⟩,⟨⟨Z576,(R (R Z4821 u8 8) u72 72),Z576,Z576⟩,⟨(R u29 Z1507 29),Z6396,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R Z7662 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩,⟨⟨(R Z983 u84 84),Z4969,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,Z6696,Z1765,Z1765⟩,Z2762,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4211,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1261 29),Z5623,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2041,(R Z7200 u80 80),Z2041,Z2041⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4687,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨(R u20 Z1418 20),Z6136,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2325 109),Z7493,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3385⟩,⟨⟨(R Z612 u80 80),(R (R Z4843 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6464 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2555 113),Z7699,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3691⟩,⟨⟨(R u20 Z1001 20),Z5010,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1825,(R Z6783 u80 80),Z1825,Z1825⟩,(R u63 Z2795 63),(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4016 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1111,Z5256,Z1111,Z1111⟩,⟨Z1860,Z6829,Z1860,Z1860⟩,Z2844⟩,⟨⟨(R u1 Z207 1),Z4377,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1342,(R Z5762 u103 103),Z1342,Z1342⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7398 u80 80),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z519,(R (R Z4771 u8 8) u72 72),Z519,Z519⟩,⟨(R (R Z1461 u84 84) u124 124),Z6256,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2450,(R Z7545 u64 64),Z2450,Z2450⟩,Z3512⟩,⟨⟨Z783,(R (R Z4872 u8 8) u72 72),Z783,Z783⟩,⟨(R Z1631 u64 64),Z6556,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2616 113),Z7803,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3769⟩⟩,⟨⟨⟨Z35,(R (R Z4042 u8 8) u72 72),Z35,Z35⟩,⟨Z1155,(R Z5446 u103 103),Z1155,Z1155⟩,⟨Z1946,Z6871,Z1946,Z1946⟩,Z2871⟩,⟨⟨(R u78 Z293 78),Z4471,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1369,Z5992,Z1369,Z1369⟩,⟨(R u108 Z2224 108),(R (R Z7430 u80 80) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3305⟩,⟨⟨Z558,(R (R (R Z4805 u8 8) u72 72) u103 103),Z558,Z558⟩,⟨(R u93 Z1488 93),(R Z6344 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z7633 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩,⟨⟨Z901,Z4926,Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6628 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2714 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,Z5553,Z1203,Z1203⟩,⟨Z1984,(R (R Z7081 u64 64) u80 80),Z1984,Z1984⟩,Z2946⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4584,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1403,Z6064,Z1403,Z1403⟩,⟨(R u45 Z2298 45),(R Z7464 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3339⟩,⟨⟨(R Z588 u44 44),(R (R Z4827 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6412,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2523 49),(R Z7674 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3649⟩,⟨⟨Z988,Z4975,Z988,Z988⟩,⟨Z1789,(R Z6712 u64 64),Z1789,Z1789⟩,Z2773,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4231,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z5661,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2052 u8 8),Z7238,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u106 Z489 106),Z4716,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6160,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2337 45),(R Z7503 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3422⟩,⟨⟨(R u78 Z714 78),(R (R Z4849 u8 8) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1567 29),(R Z6484 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R Z7722 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3718⟩,⟨⟨(R u20 Z1005 20),(R Z5032 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1834,(R Z6788 u80 80),Z1834,Z1834⟩,(R u63 Z2802 63),(R (R Z3992 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,Z5279,Z1119,Z1119⟩,⟨(R u108 Z1864 108),Z6837,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2852⟩,⟨⟨(R u65 Z227 65),Z4403,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,(R Z5792 u103 103),Z1347,Z1347⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7405 u80 80),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z534,(R (R Z4775 u8 8) u72 72),Z534,Z534⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z6292 u64 64),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7569 u88 88),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3533⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R (R (R Z4879 u8 8) u72 72) u103 103),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6572,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7810,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4062,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1172,Z5475,Z1172,Z1172⟩,⟨Z1957,(R Z6883 u64 64),Z1957,Z1957⟩,Z2878⟩,⟨⟨Z315,Z4498,Z315,Z315⟩,⟨Z1381,Z6012,Z1381,Z1381⟩,⟨Z2241,(R Z7442 u80 80),Z2241,Z2241⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z562,(R (R Z4811 u8 8) u72 72),Z562,Z562⟩,⟨(R u93 Z1493 93),Z6360,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R Z7638 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3618⟩,⟨⟨(R Z932 u84 84),Z4935,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1733 u42 42),Z6668,(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2743,Z3859⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4194,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1210,(R Z5561 u103 103),Z1210,Z1210⟩,⟨Z1998,Z7099,Z1998,Z1998⟩,(R u106 Z2989 106)⟩,⟨⟨(R u65 Z434 65),Z4608,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z6088,Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z7481 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3359⟩,⟨⟨(R u108 Z595 108),(R (R Z4832 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1533 93),Z6432,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),(R Z7680 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3672⟩,⟨⟨(R u20 Z993 20),Z4981,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1814 u103 103),Z6758,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2777,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4318,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1316,(R Z5672 u103 103),Z1316,Z1316⟩,⟨Z2068,(R Z7305 u80 80),Z2068,Z2068⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u78 Z496 78),(R (R Z4738 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u60 Z1426 60),(R Z6185 u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7509 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3460⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R Z4854 u8 8) u72 72),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1581 93),Z6500,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z7733,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3724⟩,⟨⟨(R u20 Z1009 20),Z5210,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1847,(R Z6794 u88 88),Z1847,Z1847⟩,Z2810,(R (R Z3998 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4029 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1140,Z5418,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6842,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2861 u64 64)⟩,⟨⟨Z266,Z4427,Z266,Z266⟩,⟨Z1354,Z5956,Z1354,Z1354⟩,⟨Z2205,(R Z7415 u80 80),Z2205,Z2205⟩,(R Z3208 u110 110)⟩,⟨⟨Z544,(R (R Z4780 u8 8) u72 72),Z544,Z544⟩,⟨(R u29 Z1473 29),(R Z6308 u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2469,(R Z7576 u88 88),Z2469,Z2469⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4892 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6592,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7835,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4078,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,(R Z5524 u103 103),Z1193,Z1193⟩,⟨Z1966,Z7029,Z1966,Z1966⟩,(R Z2889 u88 88)⟩,⟨⟨(R Z321 u8 8),Z4532,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1385,(R Z6028 u64 64),Z1385,Z1385⟩,⟨(R u108 Z2273 108),(R Z7451 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3318⟩,⟨⟨Z567,(R (R Z4816 u8 8) u72 72),Z567,Z567⟩,⟨(R u29 Z1501 29),Z6380,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3633⟩,⟨⟨(R u20 Z941 20),(R Z4958 u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1737 u42 42),Z6684,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2752,Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4202,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1219 20),Z5587,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2033,Z7148,Z2033,Z2033⟩,Z2999⟩,⟨⟨(R u65 Z447 65),(R Z4631 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z6120,Z1413,Z1413⟩,⟨(R u109 Z2319 109),(R Z7486 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3375⟩,⟨⟨Z605,(R (R Z4838 u8 8) u72 72),Z605,Z605⟩,⟨Z1553,(R Z6448 u64 64),Z1553,Z1553⟩,⟨(R u113 Z2550 113),Z7688,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3684⟩,⟨⟨(R u20 Z997 20),(R Z4994 u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1819,(R Z6779 u80 80),Z1819,Z1819⟩,Z2783,Z3886⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4332,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1327,Z5693,Z1327,Z1327⟩,⟨(R (R Z2079 u72 72) u103 103),Z7330,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u78 Z502 78),(R (R Z4742 u8 8) u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u20 Z1430 20),Z6216,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2395 45),Z7523,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3465⟩,⟨⟨Z747,(R (R (R Z4860 u8 8) u72 72) u103 103),Z747,Z747⟩,⟨(R u93 Z1593 93),Z6520,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R Z7747 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3759⟩,⟨⟨Z1065,Z5226,Z1065,Z1065⟩,⟨Z1851,Z6807,Z1851,Z1851⟩,(R Z2835 u127 127),(R (R Z4004 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4012 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,(R Z5239 u103 103),Z1095,Z1095⟩,⟨Z1856,(R Z6821 u88 88),Z1856,Z1856⟩,Z2840⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4364,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1335,(R Z5728 u103 103),Z1335,Z1335⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7375,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z513,(R (R Z4749 u8 8) u72 72),Z513,Z513⟩,⟨Z1445,Z6244,Z1445,Z1445⟩,⟨(R u109 Z2412 109),Z7542,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3501⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R Z4868 u8 8) u72 72) u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R Z1628 u64 64),Z6540,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2613 113),(R Z7786 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4034 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1147 u88 88),(R Z5435 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,Z6857,Z1937,Z1937⟩,Z2867⟩,⟨⟨Z283,Z4451,Z283,Z283⟩,⟨Z1359,Z5980,Z1359,Z1359⟩,⟨(R Z2213 u44 44),(R (R Z7423 u80 80) u88 88),(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z555,(R (R Z4802 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1484 93),(R Z6332 u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2495 49),(R Z7622 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3589⟩,⟨⟨Z883,Z4923,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6616,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2682 49),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z5542,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1975 u110 110),(R Z7073 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z347 u72 72),(R Z4560 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1395,Z6052,Z1395,Z1395⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z7459 u80 80),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3331⟩,⟨⟨Z577,(R (R Z4822 u8 8) u72 72),Z577,Z577⟩,⟨(R u29 Z1509 29),(R Z6400 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),(R Z7663 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3644⟩,⟨⟨(R Z984 u84 84),Z4970,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1786,(R Z6700 u64 64),Z1786,Z1786⟩,Z2764,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4212,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),(R Z5630 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z7207,Z2044,Z2044⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4695,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1419,Z6140,Z1419,Z1419⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z7495,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3388⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4844 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R Z6472 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R Z7704 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3703⟩,⟨⟨(R u20 Z1002 20),(R Z5021 u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1828,(R Z6784 u80 80),Z1828,Z1828⟩,(R u63 Z2796 63),(R (R Z3983 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5259,Z1114,Z1114⟩,⟨(R u108 Z1861 108),Z6830,(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2846⟩,⟨⟨Z218,Z4386,Z218,Z218⟩,⟨Z1343,(R Z5764 u103 103),Z1343,Z1343⟩,⟨(R u106 Z2171 106),(R (R Z7399 u80 80) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3158⟩,⟨⟨Z522,(R (R Z4772 u8 8) u72 72),Z522,Z522⟩,⟨(R Z1462 u124 124),Z6260,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7556 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3524⟩,⟨⟨Z784,(R (R Z4874 u8 8) u72 72),Z784,Z784⟩,⟨(R Z1632 u64 64),Z6560,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2617 113),Z7804,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4043 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,Z5464,Z1158,Z1158⟩,⟨Z1948,(R Z6873 u64 64),Z1948,Z1948⟩,Z2872⟩,⟨⟨(R Z296 u72 72),Z4490,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1370,Z5996,Z1370,Z1370⟩,⟨(R u108 Z2225 108),(R (R Z7432 u80 80) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3306⟩,⟨⟨Z559,(R (R Z4807 u8 8) u72 72),Z559,Z559⟩,⟨(R u93 Z1489 93),(R (R Z6348 u64 64) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z7634 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩,⟨⟨Z927,Z4927,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6656,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2731,Z3830⟩⟩,⟨⟨⟨Z88,Z4103,Z88,Z88⟩,⟨Z1205,Z5555,Z1205,Z1205⟩,⟨Z1987,Z7086,Z1987,Z1987⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4592 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1406,Z6072,Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R Z7466 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3351⟩,⟨⟨(R Z591 u44 44),(R (R Z4828 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1530 93),Z6416,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),(R Z7675 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3651⟩,⟨⟨(R u20 Z990 20),Z4977,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1791,Z6746,Z1791,Z1791⟩,Z2774,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4232,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z5663,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2053 u8 8),Z7239,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u78 Z491 78),(R (R Z4734 u8 8) u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1423 60),Z6164,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2382,(R Z7504 u88 88),Z2382,Z2382⟩,Z3427⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4850 u8 8) u72 72),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6488 u88 88),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2578 49),Z7725,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3719⟩,⟨⟨(R u20 Z1006 20),(R Z5034 u103 103),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1837,(R Z6789 u80 80),Z1837,Z1837⟩,Z2803,(R (R Z3993 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4025 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1120,Z5283,Z1120,Z1120⟩,⟨Z1867,(R Z6838 u64 64),Z1867,Z1867⟩,Z2853⟩,⟨⟨(R u65 Z233 65),Z4414,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,Z5803,Z1348,Z1348⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7407 u80 80),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R Z3183 u61 61)⟩,⟨⟨Z536,(R (R (R Z4776 u8 8) u72 72) u103 103),Z536,Z536⟩,⟨(R u29 Z1468 29),(R Z6296 u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7570 u88 88),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z6580,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7813,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4066,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1186,Z5477,Z1186,Z1186⟩,⟨Z1960,(R Z6935 u80 80),Z1960,Z1960⟩,Z2880⟩,⟨⟨Z317,Z4519,Z317,Z317⟩,⟨Z1382,Z6016,Z1382,Z1382⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z7443 u64 64) u80 80),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z563,(R (R Z4813 u8 8) u72 72),Z563,Z563⟩,⟨(R u93 Z1495 93),Z6364,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R Z7639 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3619⟩,⟨⟨(R Z933 u84 84),Z4952,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1734 u42 42),(R Z6672 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2748,Z3860⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4196,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1212 20),(R Z5562 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2001,Z7103,Z2001,Z2001⟩,Z2990⟩,⟨⟨(R u65 Z440 65),Z4614,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z6092,Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R (R Z7482 u64 64) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3363⟩,⟨⟨Z599,(R (R Z4833 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6436,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2530 49),(R Z7683 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3675⟩,⟨⟨(R u20 Z994 20),Z4982,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1815,Z6762,Z1815,Z1815⟩,Z2780,Z3883⟩⟩,⟨⟨⟨Z141,Z4322,Z141,Z141⟩,⟨Z1321,Z5674,Z1321,Z1321⟩,⟨Z2070,Z7312,Z2070,Z2070⟩,(R Z3051 u127 127)⟩,⟨⟨(R u78 Z497 78),(R (R Z4739 u8 8) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u20 Z1427 20),(R Z6188 u88 88),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2386 45),(R (R Z7511 u64 64) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3462⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R Z4855 u8 8) u72 72),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1582 93),Z6504,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),Z7735,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3735⟩,⟨⟨(R u20 Z1011 20),(R Z5214 u103 103),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1848,Z6795,Z1848,Z1848⟩,Z2817,(R (R Z3999 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4030 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),Z5420,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6847 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2862 u64 64)⟩,⟨⟨(R Z270 u8 8),Z4428,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1355,Z5960,Z1355,Z1355⟩,⟨Z2209,(R Z7417 u80 80),Z2209,Z2209⟩,(R Z3209 u110 110)⟩,⟨⟨Z545,(R (R Z4782 u8 8) u72 72),Z545,Z545⟩,⟨(R u29 Z1474 29),(R Z6312 u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2478 108),(R (R Z7577 u64 64) u88 88),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4894 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6596,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2677 u84 84),Z7844,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4079,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z5526,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z7064,Z1969,Z1969⟩,(R Z2890 u88 88)⟩,⟨⟨(R Z323 u8 8),Z4535,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1388,Z6032,Z1388,Z1388⟩,⟨(R u108 Z2275 108),(R (R Z7452 u64 64) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3319⟩,⟨⟨Z568,(R (R Z4817 u8 8) u72 72),Z568,Z568⟩,⟨(R u29 Z1502 29),Z6384,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨Z962,Z4966,Z962,Z962⟩,⟨(R u106 Z1749 106),(R Z6688 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2754,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4203,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1254,Z5603,Z1254,Z1254⟩,⟨Z2035,Z7165,Z2035,Z2035⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R Z455 u77 77),(R Z4633 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1414,(R Z6124 u88 88),Z1414,Z1414⟩,⟨(R u109 Z2320 109),(R (R Z7487 u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3376⟩,⟨⟨(R u108 Z606 108),(R (R Z4839 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1554 29),(R Z6452 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),Z7689,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3686⟩,⟨⟨(R u20 Z998 20),Z4996,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1821,(R Z6780 u80 80),Z1821,Z1821⟩,Z2785,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4336,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1328,Z5700,Z1328,Z1328⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z7332 u88 88),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u60 Z3067 60)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R (R (R Z4743 u8 8) u72 72) u103 103),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6220,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7531,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3467⟩,⟨⟨Z748,(R (R Z4862 u8 8) u72 72),Z748,Z748⟩,⟨Z1606,Z6524,Z1606,Z1606⟩,⟨(R u113 Z2603 113),(R Z7758 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3760⟩,⟨⟨(R u93 Z1070 93),(R Z5227 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1852 108),Z6810,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2836 u103 103),(R (R Z4006 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4014 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1107,Z5249,Z1107,Z1107⟩,⟨(R u108 Z1858 108),(R Z6823 u88 88),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2841⟩,⟨⟨(R u1 Z195 1),Z4370,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,(R Z5753 u103 103),Z1336,Z1336⟩,⟨(R u109 Z2122 109),Z7390,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z517,(R (R Z4769 u8 8) u72 72),Z517,Z517⟩,⟨Z1451,(R Z6248 u88 88),Z1451,Z1451⟩,⟨(R u109 Z2421 109),Z7543,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3505⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4870 u8 8) u72 72),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1629 u64 64),Z6548,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2614 113),Z7789,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4035 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z5443,Z1148,Z1148⟩,⟨Z1940,Z6859,Z1940,Z1940⟩,Z2868⟩,⟨⟨(R u78 Z290 78),Z4455,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1360,(R Z5984 u88 88),Z1360,Z1360⟩,⟨(R Z2214 u44 44),(R (R Z7426 u80 80) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z556,(R (R Z4803 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1485 93),(R Z6336 u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2498 49),Z7625,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3591⟩,⟨⟨(R u20 Z894 20),Z4924,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6620,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2708 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4091 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,(R Z5543 u103 103),Z1200,Z1200⟩,⟨(R Z1976 u110 110),(R Z7078 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4567,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,(R Z6056 u88 88),Z1396,Z1396⟩,⟨(R (R u108 Z2293 108) u124 124),(R (R Z7460 u64 64) u80 80),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3333⟩,⟨⟨Z579,(R (R Z4824 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1527 93),(R Z6404 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),(R (R Z7666 u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3645⟩,⟨⟨(R Z985 u84 84),(R Z4971 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1787,Z6704,Z1787,Z1787⟩,Z2768,Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4216,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z5645,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R Z7227 u88 88),Z2047,Z2047⟩,(R u63 Z3011 63)⟩,⟨⟨(R u78 Z486 78),Z4703,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u60 Z1420 60),Z6148,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2331 45),(R Z7500 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3390⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4845 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1565 29),(R Z6476 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),Z7706,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3706⟩,⟨⟨(R u20 Z1003 20),Z5025,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1830,(R Z6785 u80 80),Z1830,Z1830⟩,Z2797,(R (R Z3984 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1116,(R Z5260 u103 103),Z1116,Z1116⟩,⟨(R u108 Z1862 108),Z6831,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2847⟩,⟨⟨(R u65 Z221 65),(R Z4392 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,Z5777,Z1344,Z1344⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z7400 u80 80),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z530,(R (R Z4773 u8 8) u72 72),Z530,Z530⟩,⟨(R (R Z1463 u84 84) u124 124),Z6272,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R Z2458 u44 44) u64 64),Z7559,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3528⟩,⟨⟨Z787,(R (R (R Z4877 u8 8) u72 72) u103 103),Z787,Z787⟩,⟨Z1639,Z6564,Z1639,Z1639⟩,⟨Z2628,(R Z7807 u64 64),Z2628,Z2628⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4044 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,(R Z5465 u103 103),Z1161,Z1161⟩,⟨Z1949,Z6876,Z1949,Z1949⟩,Z2874⟩,⟨⟨Z300,Z4492,Z300,Z300⟩,⟨Z1376,Z6000,Z1376,Z1376⟩,⟨Z2231,(R (R (R Z7433 u64 64) u80 80) u88 88),Z2231,Z2231⟩,Z3310⟩,⟨⟨Z560,(R (R Z4808 u8 8) u72 72),Z560,Z560⟩,⟨(R u93 Z1490 93),Z6352,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R Z7635 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩,⟨⟨(R Z930 u84 84),Z4928,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2734,Z3854⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4107,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1206 20),Z5557,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1993,Z7087,Z1993,Z1993⟩,(R u106 Z2978 106)⟩,⟨⟨(R Z352 u103 103),Z4600,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1407,Z6080,Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R (R Z7467 u64 64) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3352⟩,⟨⟨Z593,(R (R Z4829 u8 8) u72 72),Z593,Z593⟩,⟨(R u93 Z1531 93),Z6420,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R (R Z7677 u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3658⟩,⟨⟨(R u20 Z991 20),Z4979,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1812 u103 103),(R Z6752 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2775,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4247,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R Z5664 u103 103),Z1304,Z1304⟩,⟨(R Z2056 u8 8),(R Z7247 u64 64),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R (R Z4736 u8 8) u72 72),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u20 Z1424 20),(R Z6168 u64 64),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2383 45),(R Z7506 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3434⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R Z4851 u8 8) u72 72) u103 103),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6492 u64 64) u88 88),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2579 49),(R Z7731 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3721⟩,⟨⟨(R u20 Z1007 20),Z5047,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1842 u44 44),(R Z6790 u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2806,(R (R Z3994 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4027 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1131,(R Z5290 u103 103),Z1131,Z1131⟩,⟨(R u45 Z1873 45),Z6839,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2856⟩,⟨⟨(R Z244 u77 77),Z4422,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1349,Z5805,Z1349,Z1349⟩,⟨Z2189,(R Z7409 u80 80),Z2189,Z2189⟩,Z3195⟩,⟨⟨Z539,(R (R Z4778 u8 8) u72 72),Z539,Z539⟩,⟨(R u29 Z1469 29),(R Z6300 u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2466 108),(R Z7572 u88 88),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4889 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z6584,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2660,(R Z7817 u64 64),Z2660,Z2660⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1187,Z5510,Z1187,Z1187⟩,⟨Z1962,(R Z6944 u80 80),Z1962,Z1962⟩,Z2883⟩,⟨⟨Z318,Z4520,Z318,Z318⟩,⟨Z1383,Z6020,Z1383,Z1383⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z7444 u80 80),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z565,(R (R Z4814 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1497 93),Z6368,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R Z7640 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3620⟩,⟨⟨Z934,Z4955,Z934,Z934⟩,⟨Z1735,Z6676,Z1735,Z1735⟩,Z2749,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4198,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1214 20),(R Z5564 u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2030,(R Z7106 u64 64),Z2030,Z2030⟩,(R u106 Z2991 106)⟩,⟨⟨(R u65 Z441 65),Z4616,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z6096,Z1411,Z1411⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7484 u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3372⟩,⟨⟨(R u108 Z600 108),(R (R Z4834 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1535 93),Z6440,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2532 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3677⟩,⟨⟨(R u20 Z995 20),(R Z4983 u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1817 u103 103),(R Z6763 u64 64),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2781,Z3884⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4326,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1322,(R Z5683 u103 103),Z1322,Z1322⟩,⟨Z2073,Z7318,Z2073,Z2073⟩,(R u60 Z3054 60)⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R (R Z4740 u8 8) u72 72),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6192,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2393 45),Z7514,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3463⟩,⟨⟨Z724,(R (R Z4857 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1590 93),Z6512,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R Z7740 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3756⟩,⟨⟨Z1042,Z5222,Z1042,Z1042⟩,⟨(R u108 Z1849 108),Z6798,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2820,(R (R Z4000 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4031 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R Z5423 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),Z6848,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4432,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1356,Z5964,Z1356,Z1356⟩,⟨(R Z2210 u44 44),(R Z7419 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z550,(R (R Z4799 u8 8) u72 72),Z550,Z550⟩,⟨(R u29 Z1475 29),(R Z6316 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2485 u80 80) u110 110),Z7582,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4896 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,(R Z6600 u64 64),Z1659,Z1659⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7848 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),Z5533,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1971 u110 110),Z7066,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2891 u88 88)⟩,⟨⟨(R Z325 u8 8),Z4539,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1389,Z6036,Z1389,Z1389⟩,⟨(R u108 Z2277 108),(R Z7453 u80 80),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3323⟩,⟨⟨Z570,(R (R (R Z4818 u8 8) u72 72) u103 103),Z570,Z570⟩,⟨(R u29 Z1504 29),Z6388,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R (R Z7659 u64 64) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩,⟨⟨Z979,Z4967,Z979,Z979⟩,⟨(R u106 Z1756 106),Z6692,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2755,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4206,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z5615,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2036,(R Z7169 u64 64),Z2036,Z2036⟩,(R u63 (R u60 Z3004 60) 63)⟩,⟨⟨Z459,(R Z4636 u103 103),Z459,Z459⟩,⟨Z1416,Z6128,Z1416,Z1416⟩,⟨(R u109 Z2322 109),(R Z7489 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨(R u108 Z607 108),(R (R Z4840 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u29 Z1555 29),(R Z6456 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R Z7696 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3689⟩,⟨⟨(R u20 Z999 20),Z5003,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1822,(R (R Z6781 u80 80) u88 88),Z1822,Z1822⟩,Z2787,(R (R Z3975 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4340 u103 103),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1329,Z5715,Z1329,Z1329⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7341 u88 88),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R (R Z4745 u8 8) u72 72),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u60 Z1432 60),Z6224,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2397 45),Z7535,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3471⟩,⟨⟨Z750,(R (R Z4863 u8 8) u72 72),Z750,Z750⟩,⟨Z1620,Z6528,Z1620,Z1620⟩,⟨(R u113 Z2604 113),Z7761,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3761⟩,⟨⟨(R u93 Z1082 93),Z5230,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1853 108),Z6812,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R (R Z2837 u103 103) u127 127),(R (R Z4007 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4015 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1108,(R Z5250 u103 103),Z1108,Z1108⟩,⟨(R u108 Z1859 108),(R (R Z6828 u64 64) u88 88),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2843⟩,⟨⟨(R u1 Z206 1),Z4374,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1337,Z5757,Z1337,Z1337⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z7397 u64 64),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z518,(R (R Z4770 u8 8) u72 72),Z518,Z518⟩,⟨(R Z1460 u84 84),Z6252,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2435,Z7544,Z2435,Z2435⟩,Z3506⟩,⟨⟨(R Z776 u77 77),(R (R Z4871 u8 8) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1630 u64 64),Z6552,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2615 113),(R Z7796 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4036 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z5445,Z1154,Z1154⟩,⟨Z1943,(R Z6862 u64 64),Z1943,Z1943⟩,Z2869⟩,⟨⟨(R u78 Z291 78),Z4470,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1368,Z5988,Z1368,Z1368⟩,⟨(R u108 Z2223 108),(R (R Z7428 u80 80) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3304⟩,⟨⟨Z557,(R (R Z4804 u8 8) u72 72),Z557,Z557⟩,⟨(R u93 Z1486 93),(R Z6340 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),(R Z7629 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3596⟩,⟨⟨Z900,Z4925,Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6624,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2713 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4099,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1202 20),Z5547,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1983,(R Z7080 u80 80),Z1983,Z1983⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4576,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,Z6060,Z1400,Z1400⟩,⟨(R u45 Z2297 45),(R Z7462 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3335⟩,⟨⟨Z582,(R (R Z4826 u8 8) u72 72),Z582,Z582⟩,⟨(R u93 Z1528 93),Z6408,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,(R Z7673 u88 88),Z2522,Z2522⟩,Z3647⟩,⟨⟨(R Z986 u84 84),Z4973,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1788,(R Z6708 u64 64),Z1788,Z1788⟩,Z2771,Z3877⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4220,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z5654,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2051,(R (R Z7237 u64 64) u88 88),Z2051,Z2051⟩,(R u63 Z3018 63)⟩,⟨⟨Z488,Z4714,Z488,Z488⟩,⟨(R u20 Z1421 20),Z6156,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2332 45),(R Z7501 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3417⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4847 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6480 u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2575,(R Z7711 u64 64),Z2575,Z2575⟩,Z3716⟩,⟨⟨(R u20 Z1004 20),(R Z5030 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1831,(R Z6787 u80 80),Z1831,Z1831⟩,(R u63 Z2801 63),(R (R Z3990 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1117,(R Z5269 u103 103),Z1117,Z1117⟩,⟨Z1863,Z6833,Z1863,Z1863⟩,Z2850⟩,⟨⟨(R u65 Z226 65),Z4402,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,Z5781,Z1345,Z1345⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7403 u80 80),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z531,(R (R Z4774 u8 8) u72 72),Z531,Z531⟩,⟨(R (R Z1464 u84 84) u124 124),Z6280,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2459 u64 64),(R Z7567 u88 88),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3531⟩,⟨⟨Z796,(R (R (R Z4878 u8 8) u72 72) u103 103),Z796,Z796⟩,⟨Z1645,(R Z6568 u64 64),Z1645,Z1645⟩,⟨(R u60 Z2645 60),Z7808,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z5471,Z1167,Z1167⟩,⟨Z1954,Z6879,Z1954,Z1954⟩,Z2877⟩,⟨⟨Z314,Z4494,Z314,Z314⟩,⟨Z1380,Z6008,Z1380,Z1380⟩,⟨Z2235,(R Z7438 u80 80),Z2235,Z2235⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z561,(R (R Z4809 u8 8) u72 72),Z561,Z561⟩,⟨(R u93 Z1492 93),(R Z6356 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R Z7637 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩,⟨⟨(R Z931 u84 84),(R Z4929 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1731,Z6664,Z1731,Z1731⟩,Z2742,Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4115,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1208 20),(R Z5560 u103 103),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1996,Z7091,Z1996,Z1996⟩,Z2979⟩,⟨⟨(R u1 Z408 1),Z4606,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,Z6084,Z1408,Z1408⟩,⟨(R u45 Z2302 45),(R Z7477 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3353⟩,⟨⟨Z594,(R (R (R Z4830 u8 8) u72 72) u103 103),Z594,Z594⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6428,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2527 49),(R Z7678 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3665⟩,⟨⟨(R u20 Z992 20),Z4980,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1813 u103 103),Z6753,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2776,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4248,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5666,Z1307,Z1307⟩,⟨Z2067,Z7285,Z2067,Z2067⟩,(R Z3049 u124 124)⟩,⟨⟨(R u106 Z495 106),(R (R Z4737 u8 8) u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1425,Z6180,Z1425,Z1425⟩,⟨(R u45 Z2384 45),(R Z7508 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3439⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R Z4853 u8 8) u72 72),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1580 93),Z6496,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2586 49),(R Z7732 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3722⟩,⟨⟨(R u20 Z1008 20),Z5208,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u108 Z1846 108),(R Z6791 u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u63 Z2807 63),(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4028 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,Z5305,Z1138,Z1138⟩,⟨Z1894,Z6840,Z1894,Z1894⟩,Z2859⟩,⟨⟨Z247,Z4426,Z247,Z247⟩,⟨Z1353,(R Z5828 u103 103),Z1353,Z1353⟩,⟨Z2203,(R (R Z7411 u80 80) u88 88),Z2203,Z2203⟩,(R Z3207 u110 110)⟩,⟨⟨Z543,(R (R Z4779 u8 8) u72 72),Z543,Z543⟩,⟨(R u29 Z1470 29),(R (R Z6304 u80 80) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2467 108),(R Z7575 u88 88),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4890 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6588,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2675 u124 124),Z7833,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1192,Z5512,Z1192,Z1192⟩,⟨Z1963,Z6951,Z1963,Z1963⟩,Z2887⟩,⟨⟨Z320,(R Z4523 u103 103),Z320,Z320⟩,⟨Z1384,Z6024,Z1384,Z1384⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z7447 u80 80),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3317⟩,⟨⟨Z566,(R (R Z4815 u8 8) u72 72),Z566,Z566⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6372,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2513 113),(R Z7641 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3632⟩,⟨⟨Z936,Z4957,Z936,Z936⟩,⟨(R Z1736 u42 42),Z6680,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2750,Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4200,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1216,Z5577,Z1216,Z1216⟩,⟨Z2032,(R (R Z7117 u64 64) u88 88),Z2032,Z2032⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z446 65),(R Z4628 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z6100 u64 64),Z1412,Z1412⟩,⟨(R u109 Z2318 109),(R (R Z7485 u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3373⟩,⟨⟨(R u108 Z601 108),(R (R Z4836 u8 8) u72 72),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6444,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2549 113),(R (R Z7687 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3680⟩,⟨⟨(R u20 Z996 20),Z4991,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1818,(R Z6778 u64 64),Z1818,Z1818⟩,Z2782,Z3885⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4328,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1323,(R Z5685 u103 103),Z1323,Z1323⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7320 u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u106 Z501 106),(R (R Z4741 u8 8) u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u60 Z1429 60),Z6212,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z7516,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3464⟩,⟨⟨Z729,(R (R Z4859 u8 8) u72 72),Z729,Z729⟩,⟨(R u93 Z1591 93),Z6516,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),Z7742,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3758⟩,⟨⟨(R u29 Z1044 29),Z5224,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,(R Z6806 u88 88),Z1850,Z1850⟩,(R (R Z2834 u103 103) u127 127),(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4032 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),Z5429,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,(R Z2865 u64 64)⟩,⟨⟨(R u78 Z281 78),Z4447,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1357,Z5968,Z1357,Z1357⟩,⟨(R Z2211 u44 44),(R Z7421 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z551,(R (R Z4800 u8 8) u72 72),Z551,Z551⟩,⟨(R u29 Z1477 29),(R Z6320 u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),(R Z7587 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4899 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6608,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7851 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R Z5534 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1972 u110 110),(R Z7069 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z2892 u88 88)⟩,⟨⟨Z340,Z4546,Z340,Z340⟩,⟨Z1391,(R Z6044 u80 80),Z1391,Z1391⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z7455 u80 80),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3325⟩,⟨⟨Z573,(R (R Z4820 u8 8) u72 72),Z573,Z573⟩,⟨(R u29 Z1505 29),Z6392,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R Z7661 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3641⟩,⟨⟨Z980,Z4968,Z980,Z980⟩,⟨Z1761,Z6693,Z1761,Z1761⟩,Z2757,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4208,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1260 29),Z5619,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2038,(R Z7187 u64 64),Z2038,Z2038⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z473,(R Z4644 u103 103),Z473,Z473⟩,⟨(R u60 Z1417 60),Z6132,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2323 109),Z7490,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3384⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1556 29),(R Z6460 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2554 113),Z7697,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3690⟩,⟨⟨(R u20 Z1000 20),(R Z5004 u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1824,(R Z6782 u80 80),Z1824,Z1824⟩,(R u63 Z2789 63),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4356,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1330,(R Z5717 u103 103),Z1330,Z1330⟩,⟨(R Z2107 u42 42),(R (R Z7342 u64 64) u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u106 Z505 106),(R (R Z4746 u8 8) u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6236 u80 80),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7540,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3498⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z4864 u8 8) u72 72),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1623,(R Z6532 u64 64),Z1623,Z1623⟩,⟨(R u113 Z2605 113),Z7770,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3762⟩,⟨⟨(R u93 Z1083 93),Z5233,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z6817 u64 64),Z1854,Z1854⟩,(R (R Z2838 u103 103) u127 127),(R (R Z4008 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24936 ok24936)
