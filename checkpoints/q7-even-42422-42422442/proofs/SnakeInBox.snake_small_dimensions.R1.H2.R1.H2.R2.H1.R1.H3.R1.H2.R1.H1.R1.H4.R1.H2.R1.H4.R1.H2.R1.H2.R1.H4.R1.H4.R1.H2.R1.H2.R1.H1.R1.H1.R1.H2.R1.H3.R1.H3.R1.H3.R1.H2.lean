import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s25827 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 107213927350316) (lf 90119) (lf 90119)) (node (lf 61026049777679) (lf 105563719991326) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007239381) (lf 85222083428364) (lf 134705007239381) (lf 134705007239381)) (node (lf 2056435) (lf 9003083046053221351444) (lf 2056435) (lf 2056435))) (node (node (lf 10134659219) (lf 7516831811) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 139649252048936) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056403) (lf 1130512369127571492) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 7969876236634862157862) (lf 3522845) (lf 3522845))) (node (node (lf 5972893719) (lf 95667712540696) (lf 5972893719) (lf 5972893719)) (node (lf 4094074909) (lf 95665028399150) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 1130538760896692312) (lf 15906709733) (lf 15906709733)) (node (lf 3359067) (lf 9003083072441500418116) (lf 3359067) (lf 3359067))) (node (node (lf 8412526040113556504708) (lf 864776895462899740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 12885524544) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554371768492) (lf 1108015258624950284) (lf 138554371768492) (lf 138554371768492)) (lf 878288799225069596))) (node (node (node (lf 7158066364012550996100) (lf 107214061568046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834153) (lf 117658348077086) (lf 7583834153) (lf 7583834153)) (node (lf 65426781003799) (lf 140754333728780) (lf 65426781003799) (lf 65426781003799)) (node (lf 115457138711704186634747998) (lf 8560262110191096102934) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 99516071190675) (lf 1144031961552699459) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 9297969755648862617644) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832803997) (lf 1130522264866586662) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 9076861025044543668262) (lf 3227943) (lf 3227943))) (node (node (lf 253979) (lf 1134990677303214104) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 11677859886) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 1130538762238869612) (lf 7986798663) (lf 7986798663)) (node (lf 3285391) (lf 9076870049835984470086) (lf 3285391) (lf 3285391))) (node (node (lf 2751782949) (lf 963856089681149980) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 138551351017536) (lf 1663051) (lf 1663051)) (node (lf 7584211053) (lf 1044942872669356046) (lf 7584211053) (lf 7584211053)) (lf 89620667564060))) (node (node (node (lf 2617368583) (lf 963870386754863158) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 783718698971414568) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164759) (lf 138004682096654) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249067261) (lf 9445480653445977653284) (lf 17249067261) (lf 17249067261))) (node (node (lf 7822230220957683957892) (lf 6420169582758764707864) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288703145) (lf 11543347244) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810649) (lf 1071957876786708536) (lf 1810649) (lf 1810649)) (node (lf 3391803) (lf 8707836081472738623544) (lf 3391803) (lf 3391803))) (node (node (lf 86441664369572064459407374) (lf 711654508266242076) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 12080234548) (lf 17114325151) (lf 17114325151)) (node (lf 108807456308923179341512744) (lf 882795691481792524) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473789) (lf 9445804950002544263272) (lf 3473789) (lf 3473789))) (node (node (lf 128105521160357) (lf 9297915704756752678942) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322920488879339945998) (lf 14227767372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798484) (lf 1071986461069115406) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 86866250981406))) (node (node (node (lf 1384601) (lf 1135012667535679552) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759972) (lf 9298023796645367906344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368537) (lf 1153059503249293332) (lf 14564368537) (lf 14564368537)) (node (lf 3195149) (lf 9445705833427346587684) (lf 3195149) (lf 3195149))) (node (node (lf 118209782161559) (lf 9297870665461944008728) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 98967723868206) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 972886381565771846) (lf 1990891) (lf 1990891)) (node (lf 3457357) (lf 9076689904751377694788) (lf 3457357) (lf 3457357))) (node (node (lf 417827) (lf 774704902915325980) (lf 417827) (lf 417827)) (node (lf 581699) (lf 100063074910262) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 1071964470836232204) (lf 1941613) (lf 1941613)) (lf 878296495538143256)) (node (node (lf 7315234829) (lf 9371729702649489375262) (lf 7315234829) (lf 7315234829)) (node (lf 64327135158293) (lf 14227996756) (lf 64327135158293) (lf 64327135158293)) (node (lf 13798700558169410289718) (lf 8707745989688981749780) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 878307491728326696)))) (node (node (node (node (lf 1138821) (lf 1135001675037114412) (lf 1138821) (lf 1138821)) (node (lf 130853629149350) (lf 86868935409694) (lf 130853629149350) (lf 130853629149350)) (node (lf 134704738771093) (lf 138001057775628) (lf 134704738771093) (lf 134704738771093)) (node (lf 114852675792889672658288700) (lf 8781397859094644441110) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161207443) (lf 1597518) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 7084333445201925619756) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956932425629850) (lf 1130531060825522212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 9002893904764476096550) (lf 3522847) (lf 3522847))) (node (node (lf 48932092846101) (lf 98966247473176) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107741) (lf 95665028431918) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 1071984265065775208) (lf 16443613413) (lf 16443613413)) (node (lf 3490139) (lf 8707836089169320017990) (lf 3490139) (lf 3490139))) (node (node (lf 88859811084653856798556166) (lf 864776897878818844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 105560633098304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856700463) (lf 1071939182068416526) (lf 62129856700463) (lf 62129856700463)) (lf 878296495806578716))) (node (node (node (lf 4630618117) (lf 1144009973803499566) (lf 4630618117) (lf 4630618117)) (node (lf 1369155863667114024) (lf 138549069316126) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 103367511432038939215151126) (lf 101165472088078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304358953199) (lf 8781695096670051434518) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99516339658901) (lf 1597552) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638497305) (lf 864785691690139692) (lf 31339638497305) (lf 31339638497305)) (node (lf 6376054815) (lf 1071947981182058534) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 7969876246530466807864) (lf 3326251) (lf 3326251))) (node (node (lf 1269907) (lf 117657945423896) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 139649654702126) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 1153052355081388059) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 9003056061838852423768) (lf 3482023) (lf 3482023))) (node (node (lf 7046766631) (lf 1144000075715706908) (lf 7046766631) (lf 7046766631)) (node (lf 128656485138570) (lf 138546787221576) (lf 128656485138570) (lf 128656485138570)) (node (lf 8657969261) (lf 972886377069330446) (lf 8657969261) (lf 8657969261)) (lf 13087506460))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (node (lf 93091568007182266614972436) (lf 9371729708147047514152) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8191327264458147414166) (lf 747682760227078164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304291885248) (lf 8707691955289546227748) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 47830836387863) (lf 702645109585575960) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845495992472) (lf 1135001672419491884) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 843877) (lf 972885282054144068) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 8781695115361749106744) (lf 3178821) (lf 3178821))) (node (node (lf 122058542669978) (lf 86871887822876) (lf 122058542669978) (lf 122058542669978)) (node (lf 8657575993) (lf 12080513076) (lf 8657575993) (lf 8657575993)) (node (lf 128108541542568) (lf 1153011673150554124) (lf 128108541542568) (lf 128108541542568)) (node (lf 3383707) (lf 9445804952201567518828) (lf 3383707) (lf 3383707))) (node (node (lf 1400875) (lf 774706002426953758) (lf 1400875) (lf 1400875)) (node (lf 7718215763) (lf 139646433361996) (lf 7718215763) (lf 7718215763)) (node (lf 139104664461493) (lf 1153052355081388046) (lf 139104664461493) (lf 139104664461493)) (lf 963857187447791646))) (node (node (node (lf 111062084173963) (lf 589891) (lf 111062084173963) (lf 111062084173963)) (node (lf 9002857885867424645268) (lf 11274911784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 882790749182656534) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 9445777891021384646692) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 756688307798474776) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 7896026214343152943150) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 1062958374113345606) (lf 1990819) (lf 1990819)) (node (lf 3408207) (lf 8781623064364780814404) (lf 3408207) (lf 3408207))) (node (node (lf 1466531) (lf 783712102304301084) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 954863184077553718) (lf 1630403) (lf 1630403)) (node (lf 68727060930605) (lf 1062958370958917644) (lf 68727060930605) (lf 68727060930605)) (lf 878307490654584856)) (node (node (lf 103365704237220) (lf 9297969747952281223198) (lf 103365704237220) (lf 103365704237220)) (node (lf 64327135043605) (lf 139652204838996) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 8707754996888236507156) (lf 140204310192311) (lf 140204310192311)) (lf 11275624488)))) (node (node (node (node (lf 1138823) (lf 878307492130979886) (lf 1138823) (lf 1138823)) (node (lf 4362461229) (lf 963857187447881758) (lf 4362461229) (lf 4362461229)) (node (lf 9003002018649834406036) (lf 138001997414412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141304224653533) (lf 7305793441184017317910) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 29138736029715) (lf 14228414548) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925142) (lf 7895990184446622285868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1153059504323035172) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 8560262118987189125158) (lf 3178789) (lf 3178789))) (node (node (lf 14563877015) (lf 864774696171208728) (lf 14563877015) (lf 14563877015)) (node (lf 16980123837) (lf 95665028448302) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 1153049058358591592) (lf 16443547813) (lf 16443547813)) (node (lf 3342691) (lf 8707908146763358076998) (lf 3342691) (lf 3342691))) (node (node (lf 100617059360903) (lf 85769423781916) (lf 100617059360903) (lf 100617059360903)) (node (lf 126457193447558) (lf 954868681635692608) (lf 126457193447558) (lf 126457193447558)) (node (lf 110621361574202983892762670) (lf 972868784883023886) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 864780749122306076))) (node (node (node (lf 1220741) (lf 954870335466537012) (lf 1220741) (lf 1220741)) (node (lf 12148170899) (lf 7084324435803647606824) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 108862053597198) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445881521099733975230) (lf 9076861016248450646038) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117110136316053) (lf 16913031292) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511056563710617518104) (lf 105564659515436) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1827031) (lf 1153059504457252902) (lf 1827031) (lf 1827031)) (node (lf 3391797) (lf 9002893914660080746552) (lf 3391797) (lf 3391797))) (node (node (lf 85837127663780156267462668) (lf 138548666662936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 7822284277342989189172) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 1153059509691744372) (lf 16040911047) (lf 16040911047)) (node (lf 3277175) (lf 9076861052532334362712) (lf 3277175) (lf 3277175))) (node (node (lf 57728185999397) (lf 6420223629252828135454) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124504285601153092) (lf 14362001480) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16577896691) (lf 1044953867785797646) (lf 16577896691) (lf 16577896691)) (lf 756694358199435294))) (node (node (node (lf 11208417415) (lf 105558217089088) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 7896026211044618059816) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1130512368053829652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 8560172045895129923620) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 6198817661073102192664) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499763) (lf 963864885774172204) (lf 499763) (lf 499763)) (node (lf 1925349) (lf 1062957274601717828) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 9445795916415010439224) (lf 3162439) (lf 3162439))) (node (node (lf 4362313753) (lf 7084306414808068325404) (lf 4362313753) (lf 4362313753)) (node (lf 106115624304824) (lf 139650057355316) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925227) (lf 891813885987192844) (lf 1925227) (lf 1925227)) (lf 3506559)) (node (node (lf 11611234443) (lf 9297933719155262193694) (lf 11611234443) (lf 11611234443)) (node (lf 14295916691) (lf 117655261069390) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980596) (lf 9002758786880050085908) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 10603749406))) (node (node (node (lf 9887652997285959254020) (lf 116553870311491) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 30239992635415) (lf 1134999473396236328) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810635) (lf 1044920335768289302) (lf 1810635) (lf 1810635)) (node (lf 3293455) (lf 9445804912619148918820) (lf 3293455) (lf 3293455))) (node (node (lf 7896026202252887867526) (lf 774702703623634968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 864786791067549742) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 1130538759688732742) (lf 7852597349) (lf 7852597349)) (node (lf 3391829) (lf 8707908145663846449220) (lf 3391829) (lf 3391829))) (node (node (lf 88255274378863047984037892) (lf 95667980976156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 12214730806) (lf 46734412161093) (lf 46734412161093)) (node (lf 110016382146554406048989228) (lf 1062968266563715084) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 89620399128600)) (node (node (lf 1062952877763674276) (lf 100066161770526) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974708232082422267924) (lf 138552827412566) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1144050111280234678) (lf 8707908119275567382548) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 878307491996762156)))) (node (node (node (node (lf 1204363) (lf 107214061289518) (lf 1204363) (lf 1204363)) (node (lf 7583834159) (lf 1144001175227056158) (lf 7583834159) (lf 7583834159)) (node (lf 1761367) (lf 138004279394316) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 9076680872263355498518) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 46732801187861) (lf 14362632278) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 810742496027377708) (lf 1515577) (lf 1515577)) (node (lf 1810645) (lf 1130511269750145062) (lf 1810645) (lf 1810645)) (node (lf 3309861) (lf 8781695105466144456742) (lf 3309861) (lf 3309861))) (node (node (lf 14564139161) (lf 10201137176) (lf 14564139161) (lf 14564139161)) (node (lf 12684992669) (lf 963865985285799982) (lf 12684992669) (lf 12684992669)) (node (lf 7047274567) (lf 1130534364192292972) (lf 7047274567) (lf 7047274567)) (node (lf 3260777) (lf 9445777909713082318918) (lf 3260777) (lf 3260777))) (node (node (lf 8486285992611741450374) (lf 10469621788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 9371909865326282195008) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017663150) (lf 1062950674377408526) (lf 139654017663150) (lf 139654017663150)) (lf 85767007789084))) (node (node (node (lf 13221666949) (lf 1135006073083625524) (lf 13221666949) (lf 13221666949)) (node (lf 16308920467) (lf 9297933724652820332584) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 127553751547918) (lf 119311441649815) (lf 119311441649815)) (node (lf 70927023841393) (lf 7305658340891777351716) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6641530511650192507012) (lf 1144052852273938499) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 11543314476) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038111) (lf 1130512370469748792) (lf 14967038111) (lf 14967038111)) (node (lf 3506487) (lf 8707755016679445807160) (lf 3506487) (lf 3506487))) (node (node (lf 120958896808090) (lf 6420178592157042720796) (lf 120958896808090) (lf 120958896808090)) (node (lf 12819292319) (lf 98963563315252) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 140746078404620) (lf 15503777959) (lf 15503777959)) (node (lf 3375485) (lf 9076861061328427384936) (lf 3375485) (lf 3375485))) (node (node (lf 12416524455) (lf 7822176178857304195102) (lf 12416524455) (lf 12416524455)) (node (lf 12249124504285601103884) (lf 16912449608) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16309182643) (lf 1071984262045827086) (lf 16309182643) (lf 16309182643)) (lf 810734798842003486))) (node (node (node (lf 1384583) (lf 105560633008192) (lf 1384583) (lf 1384583)) (node (lf 103915996881045) (lf 7822284270745919422504) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106505241) (lf 1062934734143586324) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 8560181053094384680996) (lf 3449251) (lf 3449251))) (node (node (lf 87421443301511) (lf 711652309242986520) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 1135001672419770412) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 1107993270875504708) (lf 1925351) (lf 1925351)) (node (lf 3375433) (lf 8560181070686570725444) (lf 3375433) (lf 3375433))) (node (node (lf 158333969596440) (lf 92369446043676) (lf 158333969596440) (lf 158333969596440)) (node (lf 140750441922744) (lf 7822284278442500816950) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726059) (lf 891820483057057804) (lf 15906726059) (lf 15906726059)) (lf 878287699444989976)) (node (node (lf 15771984011) (lf 783713201815928862) (lf 15771984011) (lf 15771984011)) (node (lf 8929188018558074372242) (lf 139646433361998) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041811574325428) (lf 9002839851673342902292) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 878296496611885096))) (node (node (node (lf 9961448981879698046982) (lf 138546787221571) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407855638) (lf 11275206696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827019) (lf 747687708499165220) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 8707691956389057855526) (lf 3211543) (lf 3211543))) (node (node (lf 1677910037) (lf 9371720692151699734552) (lf 1677910037) (lf 1677910037)) (node (lf 4362575925) (lf 105564793733166) (lf 4362575925) (lf 4362575925)) (node (lf 7315693605) (lf 1130531064315183192) (lf 7315693605) (lf 7315693605)) (node (lf 3408215) (lf 9445777908613570691140) (lf 3408215) (lf 3408215))) (node (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 116561454579844) (lf 12885491776) (lf 116561454579844) (lf 116561454579844)) (node (lf 1135037413930598572) (lf 1108013059601661964) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 1134990677303123992)) (node (node (lf 3154436111) (lf 864777995108745246) (lf 3154436111) (lf 3154436111)) (node (lf 134704738771155) (lf 1144052852273938544) (lf 134704738771155) (lf 134704738771155)) (node (lf 1024123) (lf 9445777882225291624468) (lf 1024123) (lf 1024123)) (lf 94568939372588))))) (node (node (node (node (node (lf 155659) (lf 11544059948) (lf 155659) (lf 155659)) (node (lf 131403384971431) (lf 86868935376926) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510599237781) (lf 85222217662476) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056427) (lf 9445804903823055896596) (lf 2056427) (lf 2056427))) (node (node (lf 12013707411) (lf 13087146062) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 9372080988917983051816) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 972867689868099620) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 8560172046994641551398) (lf 3408159) (lf 3408159))) (node (node (lf 48932092846103) (lf 9297942723055982067736) (lf 48932092846103) (lf 48932092846103)) (node (lf 8389107765) (lf 11677532206) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 1153059507812696152) (lf 16443580645) (lf 16443580645)) (node (lf 3391835) (lf 9445804930211334963268) (lf 3391835) (lf 3391835))) (node (node (lf 1368103) (lf 864776895597117468) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1144019866924712000) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 1153051255569743884) (lf 1957999) (lf 1957999)) (lf 756694358065217564))) (node (node (node (lf 1089541) (lf 11678277678) (lf 1089541) (lf 1089541)) (node (lf 1369129474180087848) (lf 10604118046) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 65426780905495) (lf 90170355646478) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457138711704186634616894) (lf 8707836062781040951318) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 117108257235091) (lf 917539) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772715033) (lf 7084369473998944649260) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353181) (lf 1044926383417786406) (lf 16980353181) (lf 16980353181)) (node (lf 3260711) (lf 9445795906519405789222) (lf 3260711) (lf 3260711))) (node (node (lf 221195) (lf 7896161310237346398232) (lf 221195) (lf 221195)) (node (lf 8523358271) (lf 1135002771931398190) (lf 8523358271) (lf 8523358271)) (node (lf 7986798631) (lf 1153059509154873452) (lf 7986798631) (lf 7986798631)) (node (lf 3309935) (lf 9445804931310846591046) (lf 3309935) (lf 3309935))) (node (node (lf 31338833174565) (lf 117658213859356) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302231115) (lf 139650862661696) (lf 5302231115) (lf 5302231115)) (node (lf 7584211049) (lf 1062957271447273486) (lf 7584211049) (lf 7584211049)) (lf 107212853608476))) (node (node (node (lf 4764852231) (lf 100066497790006) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864341) (lf 783718699374067752) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 138005219033102) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304359002305) (lf 7231952429390097743908) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7822230220957885309060) (lf 6641530511643681980440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703129) (lf 1144008871808434220) (lf 106115288703129) (lf 106115288703129)) (node (lf 2105565) (lf 1153059505665212472) (lf 2105565) (lf 2105565)) (node (lf 3522875) (lf 8781623057767711047736) (lf 3522875) (lf 3522875))) (node (node (lf 104464276209814) (lf 7822131141761518780444) (lf 104464276209814) (lf 104464276209814)) (node (lf 9371810785588483047582) (lf 7896161325630509187124) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13282128667113555558440) (lf 891802890870751244) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506557) (lf 9445831971600308535400) (lf 3506557) (lf 3506557))) (node (node (lf 15637749925) (lf 6420241643651337650206) (lf 15637749925) (lf 15637749925)) (node (lf 12322920488879339913230) (lf 117655261069388) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664576213) (lf 1108015258624950286) (lf 139104664576213) (lf 139104664576213)) (lf 86866519154718))) (node (node (node (lf 92369178378372) (lf 1144019869408149568) (lf 92369178378372) (lf 92369178378372)) (node (lf 9002857885867424759956) (lf 9371810772940340330536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374647448) (lf 738675561106538518) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244301) (lf 8707908128071660404772) (lf 3244301) (lf 3244301))) (node (node (lf 118208171532435) (lf 6346436649659320827928) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564843) (lf 7084369475098456277038) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 1130522267014070342) (lf 1925315) (lf 1925315)) (node (lf 3490125) (lf 9445624786226239815748) (lf 3490125) (lf 3490125))) (node (node (lf 1351843) (lf 774704905331245084) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 100063074943030) (lf 614467) (lf 614467)) (node (lf 62129722712141) (lf 1107993268392067084) (lf 62129722712141) (lf 62129722712141)) (lf 878297595049787416)) (node (node (lf 59926403915789) (lf 810734799580200990) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610181) (lf 1135023662652325972) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310421687) (lf 8781532965983954173972) (lf 140204310421687) (lf 140204310421687)) (lf 92369916067880)))) (node (node (node (node (lf 1204357) (lf 1135014320024813612) (lf 1204357) (lf 1204357)) (node (lf 130854635823274) (lf 10603823134) (lf 130854635823274) (lf 130854635823274)) (node (lf 134704470204565) (lf 107762541953036) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672121417788) (lf 7969822184643240591382) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 138546787237955) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 783720898263105580) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1062939682415673380) (lf 1810525) (lf 1810525)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785))) (node (node (lf 5973155865) (lf 7084369463003828371480) (lf 5973155865) (lf 5973155865)) (node (lf 12953559221) (lf 11677564974) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 1130534363923857512) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 8781623065464292442182) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 105563585773596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 12885540928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324303) (lf 882795691481792526) (lf 69826438324303) (lf 69826438324303)) (lf 783715955829489692))) (node (node (node (lf 2483200005) (lf 1144009971319988270) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 139648580960286) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 138001057775630) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953151) (lf 9003056025554968707094) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 117108525703317) (lf 139648916504688) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953443865) (lf 7822284272944942678060) (lf 35737953443865) (lf 35737953443865)) (node (lf 8523604047) (lf 1130534359494672422) (lf 8523604047) (lf 8523604047)) (node (lf 3178801) (lf 8560172056890246201400) (lf 3178801) (lf 3178801))) (node (node (lf 1269899) (lf 9298122867041077215256) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 9372080992216517935150) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 1153059509289091182) (lf 15638257863) (lf 15638257863)) (node (lf 3277173) (lf 9076843038133824847960) (lf 3277173) (lf 3277173))) (node (node (lf 57728185999399) (lf 138548935098396) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 7516831816) (lf 42336231399437) (lf 42336231399437)) (node (lf 8657969257) (lf 1044943972181000206) (lf 8657969257) (lf 8657969257)) (lf 1134992876326379548))) (node (node (node (lf 1237127) (lf 1135007172595253302) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593222676) (lf 7084360464600666636328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 882790749048438804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 9445561718239270469668) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 702645109988229144) (lf 47832447000599) (lf 47832447000599)) (node (lf 833265998702641304) (lf 954857686519414828) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827459) (lf 1130522266879852612) (lf 827459) (lf 827459)) (node (lf 3195205) (lf 9445777902016500924472) (lf 3195205) (lf 3195205))) (node (node (lf 2080612377) (lf 9297870667660967264284) (lf 2080612377) (lf 2080612377)) (node (lf 1056833) (lf 1135006070466281524) (lf 1056833) (lf 1056833)) (node (lf 128108541542568) (lf 1098969576328445964) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408255) (lf 9076897092324469669996) (lf 3408255) (lf 3408255))) (node (node (lf 3154485291) (lf 7895981169550786134046) (lf 3154485291) (lf 3154485291)) (node (lf 5704933395) (lf 16912449612) (lf 5704933395) (lf 5704933395)) (node (lf 139104664330421) (lf 7969669061156398088212) (lf 139104664330421) (lf 139104664330421)) (lf 963877533244899358))) (node (node (node (lf 42333143932939) (lf 1597512) (lf 42333143932939) (lf 42333143932939)) (node (lf 1499191) (lf 1134999473396219944) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 1130511268676403222) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211535) (lf 8781713118765142343716) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 92369177608216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466523) (lf 819750797209681966) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 1130533262130511942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457359) (lf 9002983993249698086980) (lf 3457359) (lf 3457359))) (node (node (lf 1351717) (lf 7822203199355556839452) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 116560447045686) (lf 1663171) (lf 1663171)) (node (lf 62129722466349) (lf 1098987168514752524) (lf 62129722466349) (lf 62129722466349)) (lf 83567716098072)) (node (node (lf 1062952877763674276) (lf 9371756724247253647390) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400632900) (lf 14362214486) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805189939383) (lf 8560262109091584475156) (lf 135805189939383) (lf 135805189939383)) (lf 783720904101576748)))) (node (node (node (node (lf 1204359) (lf 107214061240366) (lf 1204359) (lf 1204359)) (node (lf 7583686701) (lf 86868935426078) (lf 7583686701) (lf 7583686701)) (node (lf 9002984002601856041108) (lf 118757658394636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445872513900345131228) (lf 7969876227838769135638) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 29139004497941) (lf 14227767363) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 783720900679024684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369933) (lf 828753601303609382) (lf 8389369933) (lf 8389369933)) (node (lf 3195173) (lf 8707836071577133973542) (lf 3195173) (lf 3195173))) (node (node (lf 12416393365) (lf 864774696573861912) (lf 12416393365) (lf 12416393365)) (node (lf 12685058221) (lf 11677581358) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 1153059508886437992) (lf 15369543845) (lf 15369543845)) (node (lf 3178857) (lf 8781695123058330501190) (lf 3178857) (lf 3178857))) (node (node (lf 127005875364007) (lf 10469605404) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 116561118134336) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017663206) (lf 1153012772662198286) (lf 139654017663206) (lf 139654017663206)) (lf 864776894858919964))) (node (node (node (lf 1351813) (lf 963869287243235380) (lf 1351813) (lf 1351813)) (node (lf 16308936883) (lf 774711499985092648) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881991) (lf 138001997414414) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445881521099197104318) (lf 9445795897723312766998) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516339626117) (lf 17046986878) (lf 99516339626117) (lf 99516339626117)) (node (lf 11511056563710483300376) (lf 9371810775139363586092) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2089183) (lf 882806692436803640) (lf 2089183) (lf 2089183)) (node (lf 3424565) (lf 9445615772429915291704) (lf 3424565) (lf 3424565))) (node (node (lf 103364630364308) (lf 139648178307096) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953575583) (lf 105565196386356) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 1153059509825962102) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 9445795934007196483672) (lf 3449251) (lf 3449251))) (node (node (lf 7046897705) (lf 7084306415907579953182) (lf 7046897705) (lf 7046897705)) (node (lf 12249052438445024641036) (lf 917576) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662547) (lf 1062968266563715086) (lf 16443662547) (lf 16443662547)) (lf 878294296917508126))) (node (node (node (lf 13355901063) (lf 105558351306816) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 100066832859176) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 972862741596012564) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 8707745998485074772004) (lf 3260675) (lf 3260675))) (node (node (lf 87421443301523) (lf 6346391613663047041048) (lf 87421443301523) (lf 87421443301523)) (node (lf 516123) (lf 117659287601196) (lf 516123) (lf 516123)) (node (lf 1990885) (lf 1062957272454234180) (lf 1990885) (lf 1990885)) (node (lf 3227975) (lf 9445804923614265196600) (lf 3227975) (lf 3227975))) (node (node (lf 1297071879068287000) (lf 756690504405811228) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1153027620231151800) (lf 864791188845625398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449976939) (lf 1044936275599491084) (lf 7449976939) (lf 7449976939)) (lf 3539327)) (node (node (lf 15772000427) (lf 6715398556030482104350) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 14362001486) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513849524) (lf 7231952420594004721684) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 13087522846))) (node (node (node (lf 9887797112474035109892) (lf 7516815427) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424633159703) (lf 1144006672785195048) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056413) (lf 1130531059885998102) (lf 2056413) (lf 2056413)) (node (lf 3178773) (lf 7231952430489609371686) (lf 3178773) (lf 3178773))) (node (node (lf 7896026205551489900678) (lf 774702703892070424) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056347) (lf 7822284274044454305838) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 1153030366660919366) (lf 7047258181) (lf 7047258181)) (node (lf 3424597) (lf 8781695121958818873412) (lf 3424597) (lf 3424597))) (node (node (lf 88255274414891845003001860) (lf 7084360458003596869660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1135007169977909302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127639725) (lf 1071975465952673804) (lf 139104127639725) (lf 139104127639725)) (lf 10939990040)) (node (node (lf 129754989961380) (lf 9297978755151535980574) (lf 129754989961380) (lf 129754989961380)) (node (lf 102762974726246480931749908) (lf 139652339056726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1112522164304265398) (lf 8781695095570539806740) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 107213927022636)))) (node (node (node (node (lf 1335435) (lf 954870335063883822) (lf 1335435) (lf 1335435)) (node (lf 4362444841) (lf 954849989938020382) (lf 4362444841) (lf 4362444841)) (node (lf 65426915254343) (lf 129752774836236) (lf 65426915254343) (lf 65426915254343)) (node (lf 9335178535360133824700) (lf 7969885235038023893014) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 83418980732527781374738436) (lf 14362001475) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953558581) (lf 7822230229749414133804) (lf 35737953558581) (lf 35737953558581)) (node (lf 2072797) (lf 891803996086911014) (lf 2072797) (lf 2072797)) (node (lf 3326245) (lf 9076843010646034153510) (lf 3326245) (lf 3326245))) (node (node (lf 972878684850667668) (lf 10201169944) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091053) (lf 117659421818926) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 1108015258624950299) (lf 7047274535) (lf 7047274535)) (node (lf 3342697) (lf 8781713137456840015942) (lf 3342697) (lf 3342697))) (node (node (lf 8486322021408760414342) (lf 7896161312436369653788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745223) (lf 12885819456) (lf 57730333745223) (lf 57730333745223)) (node (lf 139654017630382) (lf 1153022668266995726) (lf 139654017630382) (lf 139654017630382)) (lf 85767142006812))) (node (node (node (lf 13221798021) (lf 1135006070465912884) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 9371720700947792756776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415255) (lf 138004279394318) (lf 135804250415255) (lf 135804250415255)) (node (lf 70927023841345) (lf 7969741127546529169444) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 7822122132367603810436) (lf 5829873772398985314328) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719529) (lf 94563235102764) (lf 106115288719529) (lf 106115288719529)) (node (lf 17114587295) (lf 1130522266074546232) (lf 17114587295) (lf 17114587295)) (node (lf 3178809) (lf 8781541992974418231352) (lf 3178809) (lf 3178809))) (node (node (lf 1302559) (lf 7084261378811794538524) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 12080218164) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266164902) (lf 1062930883167813644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391869) (lf 9445795942803289505896) (lf 3391869) (lf 3391869))) (node (node (lf 128105521160359) (lf 7895963155152276619294) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197523471) (lf 17046683720) (lf 61028197523471) (lf 61028197523471)) (node (lf 9224480056519836713138) (lf 1099005860212703246) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 819741998096760862))) (node (node (node (lf 1253509) (lf 12886237248) (lf 1253509) (lf 1253509)) (node (lf 134702859460757) (lf 7896071247040891846696) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972287513) (lf 1071941933398343700) (lf 48933972287513) (lf 48933972287513)) (node (lf 3482023) (lf 8707755005684329529380) (lf 3482023) (lf 3482023))) (node (node (lf 100615985504407) (lf 7895918115857467949080) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548459) (lf 1144008871808729132) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 1130538759554515012) (lf 1990887) (lf 1990887)) (node (lf 3375437) (lf 8707755023276515573828) (lf 3375437) (lf 3375437))) (node (node (lf 303139) (lf 9297915703657241051164) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 7896071254737473241142) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040943819) (lf 972885277557686284) (lf 16040943819) (lf 16040943819)) (lf 734173610880778264)) (node (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 16912449614) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 7305793440084505690132) (lf 2023543) (lf 2023543)) (lf 783718705078321192))) (node (node (node (lf 9961593105863866925062) (lf 139646433067075) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505339063) (lf 1134999473396514856) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056415) (lf 1130494776941264932) (lf 2056415) (lf 2056415)) (node (lf 3277079) (lf 8781478932684030279718) (lf 3277079) (lf 3277079))) (node (node (lf 31337759301653) (lf 783709903281045528) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 9371810776238875213870) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 1130533263338471512) (lf 7852564549) (lf 7852564549)) (node (lf 3424599) (lf 8781713136357328388164) (lf 3424599) (lf 3424599))) (node (node (lf 6641602578041397330052) (lf 819740901605031964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125357547602052) (lf 105558351380544) (lf 125357547602052) (lf 125357547602052)) (node (lf 130307833233580) (lf 1153049056546455564) (lf 130307833233580) (lf 130307833233580)) (lf 1143997876692082712)) (node (node (lf 7449468967) (lf 7822284265248361283614) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 139654889193596) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040507) (lf 8781713109969049321492) (lf 1040507) (lf 1040507)) (lf 107213927071788))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 11543273516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 104465350082726) (lf 10603790366) (lf 104465350082726) (lf 104465350082726)) (node (lf 134704738771141) (lf 90170355646476) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 8560027923010472411158) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 1335374) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 6641611587432091074604) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056395) (lf 1130522264732368932) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 8707745999584586399782) (lf 3473695) (lf 3473695))) (node (node (lf 3825410069) (lf 9371729699350954491928) (lf 3825410069) (lf 3825410069)) (node (lf 4094009373) (lf 95662746730542) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 1062977065811017832) (lf 15638241477) (lf 15638241477)) (node (lf 3440987) (lf 9445831951809099235396) (lf 3440987) (lf 3440987))) (node (node (lf 30239724216359) (lf 7822284264148849655836) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435608825863) (lf 954868679756595264) (lf 43435608825863) (lf 43435608825863)) (node (lf 69826572574799) (lf 1153052355081388044) (lf 69826572574799) (lf 69826572574799)) (lf 878294296783290396))) (node (node (node (lf 1409392645) (lf 11677491246) (lf 1409392645) (lf 1409392645)) (node (lf 1369155862459154472) (lf 1134993975838375966) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 103367511432038939215151174) (lf 91269867290638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 115457138711704186097745982) (lf 8781623039076013375510) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 117108525670547) (lf 1335408) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542185) (lf 7896026213243641315372) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054863) (lf 1130531060959739942) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 9445804913718660546598) (lf 3309863) (lf 3309863))) (node (node (lf 1286299) (lf 116558433779736) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 1144009971320356910) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 1108016358136594459) (lf 6912794663) (lf 6912794663)) (node (lf 3375473) (lf 8707908156658962727000) (lf 3375473) (lf 3375473))) (node (node (lf 57727112241189) (lf 10469900316) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167996939) (lf 7516815432) (lf 5167996939) (lf 5167996939)) (node (lf 8657969263) (lf 1071964470836232206) (lf 8657969263) (lf 8657969263)) (lf 10940022812))) (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 783718701655769128) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 140754333728782) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067201) (lf 7305739405685070168100) (lf 17249067201) (lf 17249067201))) (node (node (lf 1237015) (lf 6715317487938654404632) (lf 1237015) (lf 1237015)) (node (lf 106115288604825) (lf 94565516820524) (lf 106115288604825) (lf 106115288604825)) (node (lf 2105561) (lf 891820488761327684) (lf 2105561) (lf 2105561)) (node (lf 3350935) (lf 9076770962947600744504) (lf 3350935) (lf 3350935))) (node (node (lf 122056462254230) (lf 7895918118056491204636) (lf 122056462254230) (lf 122056462254230)) (node (lf 1581121) (lf 116560312827956) (lf 1581121) (lf 1581121)) (node (lf 15638249700) (lf 972867685371379724) (lf 15638249700) (lf 15638249700)) (node (lf 3539325) (lf 9445840978799563292776) (lf 3539325) (lf 3539325))) (node (node (lf 15637881001) (lf 6641602572536254922782) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 917580) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 1153051255569743886) (lf 139104664576181) (lf 139104664576181)) (lf 86866519416862))) (node (node (node (lf 1006739467) (lf 5100863555) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 963862685005971496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761939) (lf 747682760361295894) (lf 761939) (lf 761939)) (node (lf 3260685) (lf 8781695104366632828964) (lf 3260685) (lf 3260685))) (node (node (lf 118209782145171) (lf 6420223625954293252120) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564827) (lf 819750794793762862) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 1044943975603830854) (lf 1925283) (lf 1925283)) (node (lf 3539277) (lf 8560262135479863541828) (lf 3539277) (lf 3539277))) (node (node (lf 1368227) (lf 94568469331996) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 12214435894) (lf 680003) (lf 680003)) (node (lf 62129722662989) (lf 972886377069330444) (lf 62129722662989) (lf 62129722662989)) (lf 810737553325326360)) (node (node (lf 130303739125925) (lf 7822230222052832739358) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972254741) (lf 1144030862041284692) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805995245751) (lf 7969885233938512265236) (lf 135805995245751) (lf 135805995245751)) (lf 107213658587176)))) (node (node (node (node (lf 1335429) (lf 1144008874291871788) (lf 1335429) (lf 1335429)) (node (lf 130854635823270) (lf 1134993975838081054) (lf 130854635823270) (lf 130854635823270)) (node (lf 9003002018649834406084) (lf 138001863180300) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 114852565098911132447113276) (lf 8560117995003019984918) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7748434236364146507923) (lf 139648916504654) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 783720898397323308) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820749) (lf 1071946881670430756) (lf 6241820749) (lf 6241820749)) (node (lf 3244321) (lf 8560181054193896308774) (lf 3244321) (lf 3244321))) (node (node (lf 10268893333) (lf 819738702581776408) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 1144009971320061998) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 1099005862830047336) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 9002983994349209714758) (lf 3514795) (lf 3514795))) (node (node (lf 100617059377319) (lf 85769423749148) (lf 100617059377319) (lf 100617059377319)) (node (lf 126458200121538) (lf 1144019866924728384) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826438291535) (lf 972867685371379726) (lf 69826438291535) (lf 69826438291535)) (lf 878297595318222876))) (node (node (node (lf 4630683653) (lf 819754099167117364) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 9372080983420424912926) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 107762541953038) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310388927) (lf 9076843001849941131286) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516071190661) (lf 16912769148) (lf 99516071190661) (lf 99516071190661)) (node (lf 11511056563710617616424) (lf 7896071249239915102252) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6375989279) (lf 1130537658029604902) (lf 6375989279) (lf 6375989279)) (node (lf 3211569) (lf 8707746009480191049784) (lf 3211569) (lf 3211569))) (node (node (lf 1286173) (lf 10201464856) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 100067638165556) (lf 8523341855) (lf 8523341855)) (node (lf 15638257831) (lf 1130538762775740532) (lf 15638257831) (lf 15638257831)) (node (lf 3162487) (lf 9445777919608686968920) (lf 3162487) (lf 3162487))) (node (node (lf 3825541157) (lf 139648446742556) (lf 3825541157) (lf 3825541157)) (node (lf 59928551710733) (lf 639048) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 1062958370958917646) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 1144003926019784732))) (node (node (node (lf 1368199) (lf 1144014371850010678) (lf 1368199) (lf 1368199)) (node (lf 101716973740197) (lf 7822230227550390878248) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1130511268542185492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 7305793448880598712356) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 7895909108658213191704) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495894168) (lf 116559775957036) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 106994141370981130044981282) (lf 1044942876092203076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 8781713129760258621496) (lf 3227973) (lf 3227973))) (node (node (lf 4362330141) (lf 6346436651858344083484) (lf 4362330141) (lf 4362330141)) (node (lf 141300197744825) (lf 1144013269855240244) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638249640) (lf 1153012772662198284) (lf 15638249640) (lf 15638249640)) (node (lf 3441023) (lf 9445840980998586548332) (lf 3441023) (lf 3441023))) (node (node (lf 90068884478223274941366282) (lf 774706004842872862) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430150867) (lf 17046683724) (lf 14430150867) (lf 14430150867)) (node (lf 134705544077493) (lf 8559964871516177481748) (lf 134705544077493) (lf 134705544077493)) (lf 89620801781790))) (node (node (node (lf 42333143932933) (lf 139646433034307) (lf 42333143932933) (lf 42333143932933)) (node (lf 31339772698647) (lf 1144006672785178664) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 891797948437413910) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 9076861023945032040484) (lf 3244303) (lf 3244303))) (node (node (lf 7895918115861830975622) (lf 6420241640352802766872) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056371) (lf 100067235512366) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1071965573368102982) (lf 1876069) (lf 1876069)) (node (lf 3539279) (lf 9076770969544670511172) (lf 3539279) (lf 3539279))) (node (node (lf 29140078370853) (lf 7895990175650529263644) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 963870383332311094) (lf 1728707) (lf 1728707)) (node (lf 68726792429645) (lf 1153030364848504844) (lf 68726792429645) (lf 68726792429645)) (lf 83567984533528)) (node (node (lf 129753983303844) (lf 7084369466302363254814) (lf 129753983303844) (lf 129753983303844)) (node (lf 102762089264516544363790356) (lf 1135024762163953750) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050111280365782) (lf 8707836061681529323540) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 878297596391964716)))) (node (node (node (node (lf 1335431) (lf 107214061273134) (lf 1335431) (lf 1335431)) (node (lf 4362461225) (lf 10603839518) (lf 4362461225) (lf 4362461225)) (node (lf 9003002017000365523092) (lf 138003205521420) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345131196) (lf 8560172038198548529174) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 46731190542357) (lf 14228676692) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 95669054717996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241755165) (lf 1130504672680280102) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 8781623047872106397734) (lf 3227941) (lf 3227941))) (node (node (lf 14563877013) (lf 7822284261949826400280) (lf 14563877013) (lf 14563877013)) (node (lf 12685058205) (lf 954858786031042606) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 1071986461069115419) (lf 1892455) (lf 1892455)) (node (lf 3211625) (lf 9003056051943247773766) (lf 3211625) (lf 3211625))) (node (node (lf 6715398561535624495238) (lf 1134992876326453276) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575395639430) (lf 963875880890449984) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1144045712696983726) (lf 882806686598234126) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 878307490923020316))) (node (node (node (lf 1613957) (lf 12080930868) (lf 1613957) (lf 1613957)) (node (lf 12282388627) (lf 774711500119310376) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 118757658394638) (lf 122610110881943) (lf 122610110881943)) (node (lf 9408965512754617893054) (lf 6789149506826970382372) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 94563100852268) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826975) (lf 1130511270958104632) (lf 1826975) (lf 1826975)) (node (lf 3408183) (lf 7969885253729721565240) (lf 3408183) (lf 3408183))) (node (node (lf 120956816408724) (lf 9372080980121890029592) (lf 120956816408724) (lf 120956816408724)) (node (lf 17114341567) (lf 98963563282484) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 127550328258572) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 9445804941206451241048) (lf 3187075) (lf 3187075))) (node (node (lf 11342766245) (lf 756691603917439006) (lf 11342766245) (lf 11342766245)) (node (lf 12249124496039062568972) (lf 138546787516488) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577880275) (lf 1071975465952673806) (lf 16577880275) (lf 16577880275)) (lf 878296495940796446))) (node (node (node (lf 13356032135) (lf 963877535526600768) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 864783492532666408) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106603593) (lf 1044920335634071572) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 8781532974780047196196) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 6420178589958019465240) (lf 100615582834835) (lf 100615582834835)) (node (lf 94905178124558540946620442) (lf 9298122878036193493036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1876163) (lf 1071964473856475204) (lf 1876163) (lf 1876163)) (node (lf 3260743) (lf 9445840952411284226104) (lf 3260743) (lf 3260743))) (node (node (lf 158331687895064) (lf 7822176177757792567324) (lf 158331687895064) (lf 158331687895064)) (node (lf 1153027620231151800) (lf 864791189114060854) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 1062950674377408524) (lf 16040960235) (lf 16040960235)) (lf 107212852977692)) (node (node (lf 11745452171) (lf 7084333437505344225310) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 917582) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 7305739396888977145876) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 1144001175226966046))) (node (node (node (lf 9887797121270128132100) (lf 622659) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93694038668630720082395158) (lf 116559507521576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810587) (lf 1062934734277804054) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 7969822193439333613606) (lf 3277077) (lf 3277077))) (node (node (lf 7896026205551422750854) (lf 94568200896536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 7896071250339426730030) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 1153059506604736582) (lf 7047258149) (lf 7047258149)) (node (lf 3473749) (lf 9003056050843736145988) (lf 3473749) (lf 3473749))) (node (node (lf 88255274414894044026257412) (lf 7896017197248293535772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 1144014369366868022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590573) (lf 1062977062656868364) (lf 139104127590573) (lf 139104127590573)) (lf 10201096216)) (node (node (lf 1433647) (lf 864777994706092062) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 16912449648) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050110474928310) (lf 9003056024455457079316) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 94568939356204)))) (node (node (node (node (lf 1335443) (lf 963865983540813870) (lf 1335443) (lf 1335443)) (node (lf 7583670313) (lf 116558836432926) (lf 7583670313) (lf 7583670313)) (node (lf 48934106488855) (lf 130852286480396) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 8560181045397803286550) (lf 2089087) (lf 2089087))) (node (node (lf 83418980840614172431630340) (lf 14362894422) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 810742498443296812) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810589) (lf 1130512369261789222) (lf 1810589) (lf 1810589)) (node (lf 3162407) (lf 9445777892120896274470) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 83570400542744) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 9298122879135705120814) (lf 16980091037) (lf 16980091037)) (node (lf 7449927751) (lf 1108015261108060268) (lf 7449927751) (lf 7449927751)) (node (lf 3244397) (lf 9076861042636729712710) (lf 3244397) (lf 3244397))) (node (node (lf 8486322024707295297670) (lf 954848890426392604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 1135012667536048192) (lf 57730333745221) (lf 57730333745221)) (node (lf 1144045712696983726) (lf 891820483057057806) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 107212853329948))) (node (node (node (lf 1105927) (lf 864791194952532022) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 6715398561528040243240) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 129752774836238) (lf 135804116164807) (lf 135804116164807)) (node (lf 70927023743041) (lf 8560036937906308562980) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 7822230220957885309074) (lf 6198808653873847435288) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719513) (lf 954857684640301100) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827033) (lf 1044936279022436408) (lf 1827033) (lf 1827033)) (node (lf 3277113) (lf 9445624779629170049080) (lf 3277113) (lf 3277113))) (node (node (lf 2080563215) (lf 711654507863588892) (lf 2080563215) (lf 2080563215)) (node (lf 12819226783) (lf 1135006070465986612) (lf 12819226783) (lf 12819226783)) (node (lf 62129453998121) (lf 972859988789870604) (lf 62129453998121) (lf 62129453998121)) (node (lf 3416479) (lf 9003083092232709718120) (lf 3416479) (lf 3416479))) (node (node (lf 15637749927) (lf 756691606333358110) (lf 15637749927) (lf 15637749927)) (node (lf 12322920488879339946054) (lf 7516831820) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2007157) (lf 1108013059601661966) (lf 2007157) (lf 2007157)) (lf 864780749256523806))) (node (node (node (lf 1384581) (lf 12885450816) (lf 1384581) (lf 1384581)) (node (lf 134702322458773) (lf 864783494948585512) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384981) (lf 1098963531162615828) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 8560262117887677497380) (lf 3514795) (lf 3514795))) (node (node (lf 118208171548823) (lf 711652311524687896) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548443) (lf 138550008840236) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 1153029267149291588) (lf 1892547) (lf 1892547)) (node (lf 3391821) (lf 8781541999571487998020) (lf 3391821) (lf 3391821))) (node (node (lf 319523) (lf 9371702679952213475356) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 105565330604086) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 1044942872669356044) (lf 15772246187) (lf 15772246187)) (lf 878288798956634136)) (node (node (lf 3020201997) (lf 783713204097630238) (lf 3020201997) (lf 3020201997)) (node (lf 64327135158341) (lf 17046683726) (lf 64327135158341) (lf 64327135158341)) (node (lf 69826975031351) (lf 7969876226739257507860) (lf 69826975031351) (lf 69826975031351)) (lf 878297596123529256))) (node (node (node (lf 1204243) (lf 117653516173379) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1144006672785473576) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 882795697320525860) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 9445561719338782097446) (lf 3473693) (lf 3473693))) (node (node (lf 48929945346069) (lf 7895990173451506008088) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389140541) (lf 95662612480046) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 1071975465952673819) (lf 7852564517) (lf 7852564517)) (node (lf 3473751) (lf 9076861041537218084932) (lf 3473751) (lf 3473751))) (node (node (lf 8412490009117514285188) (lf 100066027552796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 954868679756578880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554371817644) (lf 1071986461069115404) (lf 138554371817644) (lf 138554371817644)) (lf 734173611149213724)) (node (node (lf 7449468943) (lf 7896071241543333707806) (lf 7449468943) (lf 7449468943)) (node (lf 134704470319301) (lf 129752774959212) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072827) (lf 9076861015148939018260) (lf 2072827) (lf 2072827)) (lf 963864889196724268))))) (node (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260774) (lf 86866653708318) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307415701) (lf 91269867290636) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926889558125) (lf 8560036930209727168534) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12013723795) (lf 639043) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 6715398563727063498796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 1044925283906158628) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 8781532975879558823974) (lf 3490079) (lf 3490079))) (node (node (lf 5972893717) (lf 7084360455804573614104) (lf 5972893717) (lf 5972893717)) (node (lf 8389107757) (lf 963865983540887598) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 1130533264412213352) (lf 15638241445) (lf 15638241445)) (node (lf 3473755) (lf 8560262136579375169606) (lf 3473755) (lf 3473755))) (node (node (lf 88859811120685952419553314) (lf 7896071240443822080028) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217785703672605851654) (lf 963875879145553984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574767) (lf 747680004065902606) (lf 69826572574767) (lf 69826572574767)) (lf 774704902311346204))) (node (node (node (lf 2483134469) (lf 1135002771931029550) (lf 2483134469) (lf 2483134469)) (node (lf 1369155863667130408) (lf 1144001175227334686) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 103366625961301253300994070) (lf 137999849668622) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 115457101795695841518534718) (lf 8707908120375079010326) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 117110136283283) (lf 917571) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953542169) (lf 864785691555921964) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523604055) (lf 1062940781927301158) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 7305793459875714990136) (lf 3326247) (lf 3326247))) (node (node (lf 1302683) (lf 963853890657894424) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 138550143057966) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 1130538762373087342) (lf 16040927463) (lf 16040927463)) (node (lf 3457393) (lf 8781695132953935151192) (lf 3457393) (lf 3457393))) (node (node (lf 3825541159) (lf 1134992876326748188) (lf 3825541159) (lf 3825541159)) (node (lf 15772246155) (lf 622664) (lf 15772246155) (lf 15772246155)) (node (lf 7584194665) (lf 1098986069003108366) (lf 7584194665) (lf 7584194665)) (lf 10469531676))) (node (node (node (lf 4764917767) (lf 12214362166) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 95668786282536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 738675560972320788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249050817) (lf 8560118002699601379364) (lf 17249050817) (lf 17249050817))) (node (node (lf 30238650343447) (lf 7084252369413516525592) (lf 30238650343447) (lf 30238650343447)) (node (lf 864792845495992488) (lf 11543363628) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 140752388325592) (lf 1130512371275055172) (lf 140752388325592) (lf 140752388325592)) (node (lf 3547567) (lf 8707908139066776682552) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 711654510547943452) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 532537) (lf 117659824472116) (lf 532537) (lf 532537)) (node (lf 128108541542568) (lf 1098968476816801804) (lf 128108541542568) (lf 128108541542568)) (node (lf 3359103) (lf 9076870070726705397868) (lf 3359103) (lf 3359103))) (node (node (lf 1044936279962468516) (lf 7084324430306089467934) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5839167571) (lf 138546787516492) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 1108016358136594446) (lf 139104664461525) (lf 139104664461525)) (lf 86866653634590))) (node (node (node (lf 13624500363) (lf 1335368) (lf 13624500363) (lf 13624500363)) (node (lf 9002857884217955877012) (lf 11274879016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 828747553654112278) (lf 761931) (lf 761931)) (node (lf 3293453) (lf 9076843009546522525732) (lf 3293453) (lf 3293453))) (node (node (lf 118208171532423) (lf 7084306412609045069848) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 819750794927980590) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 1130531063107223622) (lf 1990851) (lf 1990851)) (node (lf 3359055) (lf 8707836088069808390212) (lf 3359055) (lf 3359055))) (node (node (lf 1400995) (lf 7084333436405832597532) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 100063074959414) (lf 1614019) (lf 1614019)) (node (lf 68727060930637) (lf 1044943972181000204) (lf 68727060930637) (lf 68727060930637)) (lf 864780748853870616)) (node (node (lf 130304812884133) (lf 98966650126366) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610133) (lf 138552693194836) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323383) (lf 8560181044298291658772) (lf 140204310323383) (lf 140204310323383)) (lf 92369916395560)))) (node (node (node (node (lf 1597573) (lf 864786796906020910) (lf 1597573) (lf 1597573)) (node (lf 3154485289) (lf 1144001175227039774) (lf 3154485289) (lf 3154485289)) (node (lf 8117540287063797563540) (lf 108862053597196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224719085) (lf 8781478923887937257494) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1220629) (lf 139646433083459) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7822203208151649861676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369941) (lf 1130538757407031332) (lf 8389369941) (lf 8389369941)) (node (lf 3277089) (lf 8707755006783841157158) (lf 3277089) (lf 3277089))) (node (node (lf 12416393367) (lf 100065759117336) (lf 12416393367) (lf 12416393367)) (node (lf 12953559197) (lf 963865983540903982) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 1130538761970434152) (lf 16443547845) (lf 16443547845)) (node (lf 3309923) (lf 9445705852119044259910) (lf 3309923) (lf 3309923))) (node (node (lf 127005338443943) (lf 10469572636) (lf 127005338443943) (lf 127005338443943)) (node (lf 117661100425350) (lf 7896161332227578953792) (lf 117661100425350) (lf 117661100425350)) (node (lf 69826438094895) (lf 1153011673150554126) (lf 69826438094895) (lf 69826438094895)) (lf 810737553593761820))) (node (node (node (lf 4630814725) (lf 98966985883700) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 6420241649148895789096) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415315) (lf 138001863180302) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445881521099734106334) (lf 9445777883324803252246) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117108257235077) (lf 16912449603) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511025036863824265240) (lf 864785693971841068) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523603999) (lf 1130538757541249062) (lf 8523603999) (lf 8523603999)) (node (lf 3244337) (lf 8781532985775163473976) (lf 3244337) (lf 3244337))) (node (node (lf 1946329101) (lf 1143997876692451352) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 864790089602433076) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 1153055655428358260) (lf 16577847527) (lf 16577847527)) (node (lf 3252619) (lf 8781713147352444665944) (lf 3252619) (lf 3252619))) (node (node (lf 7046766629) (lf 6346436652957855711262) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 14227767368) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 1098987168514752526) (lf 7986913395) (lf 7986913395)) (lf 1144000075715338268))) (node (node (node (lf 1630343) (lf 1144014369366499382) (lf 1630343) (lf 1630343)) (node (lf 99517816152213) (lf 98967321215016) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 891797948303196180) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 7969876235535350530084) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 85772107743256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 864792845361676440) (lf 9298113870836938735660) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 9076861034940148318264) (lf 3293509) (lf 3293509))) (node (node (lf 4362330137) (lf 6420223628153316507676) (lf 4362330137) (lf 4362330137)) (node (lf 141300197728441) (lf 138550545711156) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638233256) (lf 882806686598234124) (lf 15638233256) (lf 15638233256)) (node (lf 3473791) (lf 9445840982098098176110) (lf 3473791) (lf 3473791))) (node (node (lf 11745468587) (lf 94568603549726) (lf 11745468587) (lf 11745468587)) (node (lf 16309199059) (lf 14227767374) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980628) (lf 8707601874500905631764) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 10940039198))) (node (node (node (lf 42334217805837) (lf 5235114051) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508519) (lf 11274928168) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 1130512368188047382) (lf 1810643) (lf 1810643)) (node (lf 3260687) (lf 9445795905419894161444) (lf 3260687) (lf 3260687))) (node (node (lf 7896026205551489900690) (lf 6641602569237720039448) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1400987) (lf 864786790799114286) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 1130534361642156102) (lf 7315726437) (lf 7315726437)) (node (lf 3375445) (lf 9445705851019532632132) (lf 3375445) (lf 3375445))) (node (node (lf 88255274414894044227608610) (lf 783712104586002460) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 68726792233005) (lf 1044953867785797644) (lf 68726792233005) (lf 68726792233005)) (lf 963877532842246168)) (node (node (lf 129754989961386) (lf 819742001116659742) (lf 129754989961386) (lf 129754989961386)) (node (lf 102762974726248130400632852) (lf 1144031961552912470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280365750) (lf 8781623037976501747732) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 864785697394393132)))) (node (node (node (node (lf 1597575) (lf 95662746656814) (lf 1597575) (lf 1597575)) (node (lf 7583686697) (lf 1134993975838097438) (lf 7583686697) (lf 7583686697)) (node (lf 9003002018649834291348) (lf 127553751547916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445872513900345000124) (lf 8707745990788493377558) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 46732801155093) (lf 1135023662652096579) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 9297942734051098345516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369885) (lf 882796796832153638) (lf 8389369885) (lf 8389369885)) (node (lf 3260709) (lf 8707908129171172032550) (lf 3260709) (lf 3260709))) (node (node (lf 119309428007061) (lf 105563317338136) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091061) (lf 116559910174766) (lf 16980091061) (lf 16980091061)) (node (lf 7986815079) (lf 1071986464089030764) (lf 7986815079) (lf 7986815079)) (node (lf 3228009) (lf 9076843028238220197958) (lf 3228009) (lf 3228009))) (node (node (lf 8486322024707362447522) (lf 85769423798300) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166964805) (lf 117660629778496) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407344877742) (lf 1044936275599491086) (lf 131407344877742) (lf 131407344877742)) (lf 85766739353628))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (node (lf 16308953267) (lf 774711502401011752) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 138003205521422) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105473) (lf 7231871364596804927524) (lf 2105473) (lf 2105473))) (node (node (lf 117110136348821) (lf 17047249022) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974313) (lf 94565516771372) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114587351) (lf 891813891691561016) (lf 17114587351) (lf 17114587351)) (node (lf 3424567) (lf 8560181064089500958776) (lf 3424567) (lf 3424567))) (node (node (lf 990895282651873428) (lf 6198817663272125448220) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 12080185396) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 134148203331596) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 8781713156148537688168) (lf 3219847) (lf 3219847))) (node (node (lf 128104447402149) (lf 756691604051656734) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601153036) (lf 139646433361992) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880243) (lf 1062977062656868366) (lf 16577880243) (lf 16577880243)) (lf 810737553727979550))) (node (node (node (lf 1253511) (lf 105564055928896) (lf 1253511) (lf 1253511)) (node (lf 134702591025301) (lf 864783492666884136) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 1130531059751780372) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 7969885242734605287460) (lf 3350935) (lf 3350935))) (node (node (lf 118207768879251) (lf 711652308840333336) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 11543642156) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 1130534361507938372) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 7969885260326791331908) (lf 3293511) (lf 3293511))) (node (node (lf 158333969612824) (lf 756690506821730332) (lf 158333969612824) (lf 158333969612824)) (node (lf 140750441922748) (lf 864791189248278582) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906726091) (lf 1153022668266995724) (lf 15906726091) (lf 15906726091)) (lf 734172511369134104)) (node (node (lf 15772016811) (lf 783713201681711134) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 138546787516494) (lf 16309182611) (lf 16309182611)) (node (lf 9298262528114529304756) (lf 8560117993903508357140) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 774711505823563816))) (node (node (node (lf 43433863667727) (lf 1597516) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855654) (lf 117659019165736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827027) (lf 1153059503383511062) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 8560118003799113007142) (lf 3162391) (lf 3162391))) (node (node (lf 1253401) (lf 9297933715856727310360) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 864786793483468846) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 1044953871208480856) (lf 7315693637) (lf 7315693637)) (node (lf 3359063) (lf 9076843027138708570180) (lf 3359063) (lf 3359063))) (node (node (lf 99517413531813) (lf 810733702350274588) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 138550679928886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 138554371817700) (lf 1071984262045827084) (lf 138554371817700) (lf 138554371817700)) (lf 13087473688)) (node (node (lf 3154468903) (lf 864777994974527518) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 17046683760) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372058511608756486326) (lf 9076843000750429503508) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 107213927055404)))) (node (node (node (node (lf 1597587) (lf 95668451278894) (lf 1597587) (lf 1597587)) (node (lf 7583834157) (lf 963857189192777758) (lf 7583834157) (lf 7583834157)) (node (lf 65426915254295) (lf 134150821412876) (lf 65426915254295) (lf 65426915254295)) (node (lf 70927023792239) (lf 8707754997987748134934) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 86321931657363) (lf 1135024762163740739) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558569) (lf 98967589650476) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353237) (lf 972868789379727398) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 8781713119864653971494) (lf 3211559) (lf 3211559))) (node (node (lf 237595) (lf 10201186328) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 1108015258960576620) (lf 7449927719) (lf 7449927719)) (node (lf 3342701) (lf 9445795924111591833670) (lf 3342701) (lf 3342701))) (node (node (lf 1384489) (lf 116558702215196) (lf 1384489) (lf 1384489)) (node (lf 1477229061188665412) (lf 1144019866925006912) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 62129856946281) (lf 972885277557686286) (lf 62129856946281) (lf 62129856946281)) (lf 963856087936163868))) (node (node (node (lf 1543626759) (lf 100060390514742) (lf 1543626759) (lf 1543626759)) (node (lf 31339638464533) (lf 7084333443002902364200) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 130852286480398) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889525313) (lf 8781397866791225835556) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 7822230218758660702340) (lf 6346382606463792283672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107875993) (lf 963864884029259820) (lf 101717107875993) (lf 101717107875993)) (node (lf 2105567) (lf 1130531062167699512) (lf 2105567) (lf 2105567)) (node (lf 3359035) (lf 8560262128882793775160) (lf 3359035) (lf 3359035))) (node (node (lf 6375596047) (lf 711654508132024348) (lf 6375596047) (lf 6375596047)) (node (lf 17114325167) (lf 98963563331636) (lf 17114325167) (lf 17114325167)) (node (lf 13282160193960349040680) (lf 828752495148040204) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3441021) (lf 9076870068527682142312) (lf 3441021) (lf 3441021))) (node (node (lf 12416524453) (lf 92369580261406) (lf 12416524453) (lf 12416524453)) (node (lf 12322848423038629232654) (lf 116555749425228) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727329169461) (lf 1153049056546455566) (lf 68727329169461) (lf 68727329169461)) (lf 878307491057238046))) (node (node (node (lf 11342651525) (lf 13087801408) (lf 11342651525) (lf 11342651525)) (node (lf 6936804533563976614036) (lf 105564391079976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384921) (lf 1130537656821645332) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 8707836070477622345764) (lf 3178765) (lf 3178765))) (node (node (lf 100615582834823) (lf 86871619387416) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 139649520484396) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 1153059506470518852) (lf 1892515) (lf 1892515)) (node (lf 3440973) (lf 9002902928456405270596) (lf 3440973) (lf 3440973))) (node (node (lf 352291) (lf 6420241642551826022428) (lf 352291) (lf 352291)) (node (lf 565315) (lf 963870381587365942) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 1062957271447273484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 878294296514854936)) (node (node (lf 7315234853) (lf 95668115193886) (lf 7315234853) (lf 7315234853)) (node (lf 46734814781461) (lf 117661971955796) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086116386390102) (lf 8560172037099036901396) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 864783498371137576))) (node (node (node (lf 1543675923) (lf 10939662414) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 138549740404776) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 891802896575283236) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 7305793449980110340134) (lf 3490077) (lf 3490077))) (node (node (lf 3825410071) (lf 783709905562746904) (lf 3825410071) (lf 3825410071)) (node (lf 4094074925) (lf 963865983540854830) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 1130534362850115672) (lf 6778560549) (lf 6778560549)) (node (lf 3490135) (lf 9445795923012080205892) (lf 3490135) (lf 3490135))) (node (node (lf 8412526037914533249156) (lf 864776895194464284) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 963875879145537600) (lf 1630279) (lf 1630279)) (node (lf 1135037413930598572) (lf 1099008059235991564) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 711654507528044572)) (node (node (lf 61026049810447) (lf 864777997390446622) (lf 61026049810447) (lf 61026049810447)) (node (lf 117112149942421) (lf 10401988620) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089211) (lf 9445795896623801139220) (lf 2089211) (lf 2089211)) (lf 94568939651116))))))
set_option maxRecDepth 524288 in
private def p25827 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40ce0ae90328dff09f437f50498a6e41227ffc5551ffd41062ab84888887044c820443d888610f234dc0530d3541de1fd8488a0eb14ac1c8c369009e0e42334c7350cd1414e0f084f7075e414a839cfe7044941660ae9058a0e30454820c03100c51aee2829040819f1a7439a86bb2089000e00180cea08b03fc822506f868e089a836c3490c0e2e82820c40720811afe3a486bf05a909a60808268a0d701fc07e83e5005a0272834c5b10bd9419e280904aa0cb13842cb506384da40fa830c1650dfd19b62098bae882f04340314413882611bc20b409b805201fc1f2812f013509a60218361083a04f41c482690da6000c397866d00f10df61b3837ca0bf128409a505d89a2165a82dc5290a8d41660c482271fcf3f9c34e505785b6081233bc7350ced4156136818a9ff305747fc50538aa615c234dc52b0d35414626e84df004140b61b08273205a40fc81cd0390dad10f621e8488a09f16245fb419b82ca066a396c7350e594136282854a9ff3148c7fc504b8aaa15ea824c27f0335411e2aa8596a08b0d1c158504186ce410227dc4fb0aed410e2d8860f0b9d410601c837ca07f0574292818a837714b40dd503d86c2148420d83888dab0d0425d81468d4f1b54353503b8be217cc29783b8a0731c2c3524435886a10c424450378a8640d64bf8712a06707ec0c444fb89c2173a227c35f09f60f8c1ba444d889a11dc227503180aa3eb2817c3cd08953d8e1f28374880b143c2028fe08e370d9c7b146d58d8a1c6c29f426986c20e2406882690da940b62908423071140ae08883938096018a14ac535009e0e4a149c29305c20a527e9c15b1fa540a60ae81f9031201e4813c6a1204b1cbc33650238016001c075467b800e03b21c6c369071909a6390867a84cb09a416c82648dff015437f40f38a0a1512077c0f3002603ba152c2a5204324241558b328bb3020405c45d38b7e267a2c0c5d909a6174a2bec58109a215f280fc5190a8540761458281038d406e2aa8594a03316c480bc50f0ba1052616e82d7096a05220cec339067a067280ac3370519404e04080ec82e3056c01381e302e140467c385d48beb16c42ea45f18be2136c2fa4f73824e3dcc244500f82ca14dc0ce500d86623e9a805c2db05c60d5a804c7530d870b5436386c2a00f09e43a686b78e661ada802c52f0c5217ba801c5ef0bda0a2c22450018502112209cc12502713ffe31485929ffb059c0e880209ff73d5c16280b89ff309bc0c54ff786620d427fac1f50b2d3fce00a84ea870f0d841c34ff186c201241c4472b8e421caa7f7c22f05e93fb60b2853309d53fae044843107b11abe39786ae9fd315040c4859b0e253f9e39a86aa9fcb073c1024fe38e7e1bce39986f29fc30d9c01a837c9fbf149c2a3437386be0dca4bfc7350da124f60ad8170919325fc49e814f11913f7610285969fb7149c2a24fd58c023f527ecc6630d293f5e0e782f49fab16cc2444fd3847e13d401581729fa313cc1ce85429f9f172c30b4fcd810202ea7e5c4bb068218ca06dc33901b53f262ff84b70bd218c27e3c3070ade182a0a3c127028d18662ff833509661914318852f0622126c30c855501850ee62598fc6876b0ed423383b89f8f17fc32283350c65030e2fe86170c3216c428484ea817b02f400580c286b7058c019851104aa06fc0bf435986b60b5c1ac464f80720de2326c0050c9e1932222c55b07510e560298369088a14d41ca4fc58a0e06dc2a441bb82ca09f40dd819a9f8713d40b8469b86d21a6a7e0c5030a8d08de11b82f49f7f1cd438946358bfe18d235ec7210d790e3e1b4838e9f7b073c0f44c3f988230fc2444fbb8a2600ec1bd46cf8e161b3a349c7370d250e3e21c838e9f7314ac7d9469b88720e4a32bc6570d353ede0108069825601a27dac369071d3ece1b483909f6314c429c82069f5b0da47d64f5f85b6082a1dfc3bf0d0b196c34246eb9ebe1baa7d7c5550b253eb629c83909f5714dc0cd4fa982ca067233fc08101d502d624e867e814b02d40528020815f028c05780209f4f073c1054137894204da7d2c36907293e8e1b4853907293e8618783568cc71cbc3314f9f86220d5a7cec933058a2a027cac1251f291b9e3a486e68ceb1c8433a471d8e5e1c727cdc5b10b9d3e6624d83171f2f17f430c46cb8e6e1b2a37fc53903351bde3a486f68cb7196c37546fb8e1a1bfa32cc6590df53e360928f8c9f2b0c3c09c4f938d9e1c2c34c4f91861a3de27c6c4a31f193e3e36587370e293e3618e81389f171acc399873e9f1314a42a2454f899e17ba2a6c54d099e153a7c3c4db09c2164a7c2c4cf09a2164a7c1c52f0bdd1c9e32d87269edf0c147b74f818e8e1ce2310c5fb095616143104f7f861a0d427bec2c31ea93dee0b3816905e93de60e781ee9eef0b6c1034f678bf23d9a7bac177062607a27b9c089028d1ac639e86b09ee30dac1b6848888530f1c2144f6f892e15a43054f6d845e3dae0e7831305e902a618a80a91ea13da609c8135062a02fa7b3c4970c11036e09380db028d3d9628185449ec7143c1be4f618d22166e39a869c8b33166426c859a9ebf1ca43a74f5d824e05227adc3cd08211cee39e873a9eb31d44343c70d0d0d1d1e3a487469eaf0b047aac30b06a13d4e18981ea8cff0c6409c465d8cba19fa09bc125015604da7a8c125026d) (q (ReplayFast.packedGroup 6 0x40c7368f310cda01840df81c31d9e3ce4085839b123123c61988f568cdb3c740818e6d00663cc40bd817d0a26141c2888efd1e960e5c1f1867704a619b233bcf39210a3b3a265c6930e2a1502081cdc3099638c402590d51b02009c0ee81031e3a3ee479c90c10e121a4434a859b0d5e40b41148ea1068e19da081cd8103ba009c08184cb1c62435479888f121363ce2478c4f50e120e6c346c6930e2a407a33bc1f31d9d132e0628dc302d63cc46c081ed03ba040409e81531bfa132c03081131d9e06b41a389af20d228c2265c71b11a5054e09e806503ba009c01f815b00fe04bc038865f0cca199c334864b0d1e1a6403c84cb02a6085449e410382b63cc477e90d71c62040c0cf81af034206b479c8ea11d9e01342968dc31b02110c7e0803f00ca37f47a5824520d5000e01f86690cee000c03c41039dfa3cc4346805720ee3bf479881031bfa0f940178f9303ba3602081c68d0226040a346d0d71c623bf40b58f311b0207b40ee810111c6016486d88f08207435c7188efd005e13fc7988ecf0206370c6c0813d03ba0d1c49e86950d1a055a86bcefd21ae360286cc1c500c5435e86a90d9009600bc27f8f3103ba24f434a86990cc61b3c86d90d706ea37f41ed810d1f9a04b403880651b85436e83b8f30a1b305ac798803100ba016c6fe8d8103da077408388e2a1af0f941ba50d5835e06840d68f391d4206ec76750d39f723ce2868c04103f2146c82c50c18b464302867d0311e393e4e27f893d1f260dd283bc39d072e41dc79c50cd8a5a141c7b6c19b033205fc7b6817ca197144c0bf50c9861a0d44863c2e303dd4316289817ca18700cc0bd50c1886e3d1a835c02d06be01fc002906aa17f41d478e50779f723c72528c299052609b45284403880641da83cc04720f142f615e8350a17708bc12f50b98a6e066285bc1d709d5284609e8423142142d6347866ea16713642bb50b1834e1c2a857c33506ad42b619983569f9f14bc7e750ab88ee103a7efcf851fbd42a624d8612a14f142c2bb50a585b604e234ec0450d39428e24c840ea06f14641c384f3206d42861a084bb1eb9029e053808ca13f0194397509d83f2062284dc0350a0a0dea39bc1f90e6d42660a18339067a065284bc30f1ea141a619981429c8f39740d48e3a95cf2c3c0668ae69c6b14a483447358e6a391c0d48e34a123051423b90908e3712d40a2440b88161c6a84ac04f1f69424e0278732a123050c0a282e105c611e47dbc08d1f6d420e63f8c810911418e32a86a4a0a714042a4502d808207e428d8188a05340e47f550278a021512801c50b06f53fa60d98e589f9f3e1c2f64fc79f0a3f6a7e1c74b0e761b1a7b7c3391ed312d47ae41598a4e3eba039c065025e009403981590d1e19923a4c49d062a04e239ec10b123104d624e81348e6f01ec81381888e6b06cc0d38e3c8ceb14cc0cc40058cea0012399c52b1f491cc629b90028e5f01048144729824a3da2390c51b1fd11c4609390828137041c04d470f8b42414a386c04920591c2e0249062854b0d14152470982b63f0a383c5f91f8d1b8e2fe8fce8c3318641dc460d8bf218320b7c15b02dd05d60ad817482e7056c0b94131823e04c21bbc35f06ed0506090814087130d841c4418982ba06220c3c15d030d189e2fd86268c4717ec31146c78bf23dba304c5f90c110e2e1b0838a8c1717e430546258bf61892344c6c70d111a0636386808d531c3435446c58e1a1b8a0e6c6c50399195638586548daf1c2c36b46718e1619c2333c70b0ccd1b8639486e08d671ccc35946538e7a194a16ac73d05a91b7639e86dc8d831d2436047058e421cc2347c7210d1d1a36397868c8cc31cdc330464b8e6a192a266c71109991c0e38784cc88d71c1423547018e0e11aa360c70108d51aa6384846a8ca71c0c23542d58d820b520e6c6a90399001632980048ca31944002464b8c96001232ac6550009417e092905ea07f14c41c64feb809240fa0cec165033905c627c81709fa70db47f5444586d611120d8c1b11fa5193e1b3864ea11f0cc47bf438f80a60e3a7e2c52d1f8902d609280b4811b04a404645bb8c0216ea317c5ff0c5d18c62ff86308c6717fc319419982ca06620cbc165032d0ea61b583a8826704940994135824a04d20c0c163030105fe0b1817e82fb058c0be419582ca06521bcc36706f1157e301855e8c2f17f430b46158bfa1852309c5fd0c2508ee0b4823a87b30db41ec417b82c605ea0a2c1270289050e09381428c3717f430d4f6786123d9a1bdc36706f53eae0288faa837701440dd4fc986763f227e5c5ff1f953eee1b38fbaa11b0ba4171828e9ec70f3422340d381a6008237fc39d1ec507ce0dc86fe83db07b416d81f29fd306a47f4508b809e10de2988fb2852b0da421b82949f7f15542bb418b8a32062c7df901e9edb0cdc7b6505583b601c2368c04d0372412234ec1ab20a9062e0ae83610d3a1b440c5838904d61064078507b8a5e41ea7f4c15d03f6168c7f45089806a40aa7b1c02d1fa23e3c7b14fab82ca0a2c7d550878b4e2972842c1b314cd420e0b2819d028541260b290488de31cf43784f6386be13cc7b14bb188362ec283cc36120f1420602a8fa2a0ff0214244437586be0dd283ec15d031541560ae851b20a941ee31485eca087142482146ff82ca1bfa83cc41d0711) (ReplayFast.packedGroup 6 0x14d41c846c58d8a1d0a474c95711d2052c4de50e19b6204f471050d3865e3da47aa90d5057a0aec8698b49144616f486e8bd5095a04845e283a30c6e191432384c3097e2fdc5fa85fb065a124c18186090e721d1c3608625078a160c2c78b2104160bbc17881d503ae437e1d48488a1ab0d641a886370c8e0c341878bc517aa2fd456b89a50746124c2b7870700de1d0437083b6a1a70cbc7b48f5521a6437432390d5178a2fd45a48a7915ae15f42b7816d2186397a86ec32f06ae0c3c86dc9a521af288c0a5892ca1ab18dc32384c3178a2ecc5ea8bf5125a2b5c22d84590746124c2b7870717c22fac3a083cd0dc210341b783b0a1a70cbc7b4830d06ae130c51181391e95433e0f481d30aed4336208840d0072400a860c12f1bb942fe28485d1211313842bb4f55865e0ad47aa507d8ade2fd283bc9cd00de251a837c18d040940de2b784930e0e1d0437083b7076201bc1b8899ca0672f5c03b8b229e9b12747ca4f4b925a052c4d24f47893a04e279cc32f057a0d5278ec4ff07dd3bf608690129d9f141c750c03302f939b62cb84d10a8938c629281889bfb08644804dc383b6088a6c0c4b30c61348627085d49a3f0c3c1a84d1d89b6419268dc1f90445193601b864c9483001c0bf4003827a000a4bfc51306f523be028827d03351cf601b851104ba05fa39bc6f908491c6627a83ee86fb144c1be443389c213442ea437d80760df2216c433085a1222380c4070c9d102e01c840a8d771b84380469b89fa0fba336c51f206519360e08507074b094c0bf405380a63ee2121c539033106c6296854682070134031402d8206067c0168ecf03723a840d88e31008a071479c851b037e39b46c0802703ba1c24348859b213a370a081c1b11c6236046e18065027a040c027804d1e3a3a84292872f0352153479c4103820600b476781191b8606c47188d810886018c6fe803301f2054c73641b19b02040c0d890891dfa00a4025802d1d9e110c8158dfd006639b486a81dd09fe0fbc34a86631b8601940978070836300b4767819f037e07140dc8e6d1e723a8427a83ef0d22166c8168dc2808f01041d2402d808e3a840d88f39005a149485f402d848600b21f7c02703ba24f2121c103048639b427e84ff07dd090e0d88f39008e3a840d382990206070c3468e31052609b4529402d83623ce40238ea1034e0a643368e31052609b4235869f0d2600b473681c314a500b60d88f39008e3a840d38103005a3bf420286bb1e9637f4121864c805b011c750826d034e040c0168dfd022a03fc487466d83623ce40238ea1034e040c088869b1e3a01246e1909d0d3e1a4c3368efd0d1a39b4016802f1bfa05cc0188081047a090405f84091e9500b6016823f02e51a3601981c3205519b60d88f39008e3a840d38103080a1aec8448f4b1bfa070c1218e6d0c9b00ac0b9446b808a09b483e43ef9dfa10147a541b1808e06c475043a580ca1cda0d8c103034e370c1a390d10b5613147a640478d1a3ce40d9866d0206114c68d8d1f0e3206d4736815b09ea06c4120823f1e9637f42028031022a102477e80bf005e01f40408e31219e0d7c28c8399008e407c81b87150e261b2c326897f06e60dd41d28389091a0f1c25283ef0de611aa0d8c68d1e721c640da8e6d09ea01340d8873d1bf906c638c81b51cda1a3479c81b30cda06c434b86bd148239b46c081ed03ba041447747198d1a3ce40d9866d009a040c8388dfd149e090c11f8f4b1cda00cc364c51102fd1a36336804d0206348468e81bd20ee14b48388e6d1f8237f40d68f4b048a293a336c6c90cda3ce40de852d1f8119b608186c9080a3bf411e804d053206cc279868d1cda00cc0da866d1e3a0e6480f87190d7a018c520c0f7068e0aca346c4f3009a1a3452046c9847a013414c8f4b0d9239b413284fd0e7b1cf4520cfad1e391cf602681031cda06b439e81bd1e7200c43468efd080e0de2346c02f07321a340b9473da0e2040a364c1b500660134364819b21820652364c103053206d4019804d045e1b240cc84cf02fa0c4c83882628d9308bc019829902060cdc81582908cef1abc837466d836a00cc026853920c240ac0cc822f066e0a42134c46d0895040e3368269009e040c73680330cee05fc2678fb28cef09a402786c91e7219b40818e6d0066018c33b873d1f6614e42988ea11e8e07ec52090c19e62133c0be4f3186263de239ec1b303523b3c75082b920c11b2683a82688cef09a402790d304d2013c33681031cda00cc03183691e620e7477e851306fa05fc0be80b1062642540f783cd05d23ff406bc0d7011919b6134804f020639b40cf81b5037e070c7508ecf1e7243046e1834721a109a60818e6d1e623c741348f39073619b403081bf0e7a3b3a336c66d020639b40198d810cee05fc18990cc8cef3cc478e82691e720e6c28c81031cda00cc28985111dfa3d2c33b8029089e1b244bf9079210a38c2866c66d1ef207bc7988f1d04d23ce41cd81031cda00cc86b8ea1219a370a86bc2e305d201340ca806303320ae414884dd01aa3ff2866c1a903f22902134cf1d020639b47988269072e3eec77e42699b863c7468e8d21020639b483b8ea10a4a19b40e180330a0e05fc1898f3103f23de45208269034e38c476790858096043c0315077838600cc02690cc9f27141c0be466d9e3a))) (q (ReplayFast.packedGroup 6 0x734869824887bb01dc5904249895e04e487483db03d207bc2b0850d07ba09241d083a3178e2b6c30b84b104aa3f542ea42498bf60f04374824917890f76819835b0c2d09260b582990d621b7432983b106e20f7c1ee8bb50c2e095459a822d0491091e0e68131061a0f8424584c30932126c85690ff06ae2f8c5eb8bc7176a2fe4512861f05c612ac1d1837120660f0437486dd0b1a0ec20e6c131061a0f8486981cd0916130c24c849d21fe0d641ab859905320b8c2b6858b169a26a45ba8be5045a0c0c2df8099048e1acc39f860d0b1b15840f7458b8c0a16045a489a517aa2ecc5e28be1164216fc04c83710b1e38043278f008adb04c40e684c306b20c34856849d2011073609890d311d2371c31b84c5097e0c341f08139039a41f451144cd8b1e18920e6c13b02422fdc19684af039a2dc45e290f50c461d2c3a68659134a2f545d98beb074643e45e18be0839b2dc45e28bd520ca076c1d190db1692269445188a7176624b411681cd17c22f0c1e6874b0c4a188c2c1858f0bb62c842238331211e073c10382c520c1073618183a30bf216fc1b88f670e721d043a386bf0d821b8431283c907620ecc2c5858f0b1a15b403581cd0999371e098830d02720f8486990ff215a371c5fb43bf895a03341c083bf0281371e1868357063e0f8486d910715b6371c4f78a031426277450f8381074612ac2c785dd174b2e941de51078962131c22f892c9b8f16642f88b711b8e43d62ee8bea9b8f2f54590858f00ee371a86ed0dd0781436e4d2814b144541de26c8544a0cb124c24b899099b33e2c12348e982620c3409c88e919b137ee83b899691d3434c5b890d302622f1431b84c5097e4194186813907c22f541d18be117ee2694255832711d237ec1618f7d211e0ccc5908a230b1e01dc86ac6250dd60f02474c309061a0f845fb84ab17660dc41d1849311d21b6c37087470e821894305858f0ac23de459048e9861a23a41d983b1218215840f681ef04a60b8c86a50af83de019c2ae83a8a0cb2f54186813907c20e8c8328bf7134a12ac1938bc30e96188c31285db0bba160c2c78beb16420f342238331039e081c7ab9060a0cb0e8c249830d027217e41f08b7512f612ac08f9065215e104420983c50d7623a2857c0b1121a41f40a589eea0fb0ccc7b45065823e124c2fc830d0b7a3d9c39c87410d821b841e288e9081e02c412b890d06a2052c19989eea06f0d4417181ea91d30dbc474856107612f0e39d84930bf2047c1848f670ca6182c2de83c50ac21034474cfbb03d91866098830d07c2434c87f90ad21ce2b6a1f0c3350c8a0d5a098c13107c218dc32384c317ea2f1418584930c3202dc56b87070e821b845ea856f09260e8c87a461982722f5430c87410dc2124c1d18ad70ade40dc1db806f13191866249870715ad0f86098830b21a643fc1f0849921ce42b405b88e90772186456d4bbd87822e96375862695b72f245b18ba5177a2c245e18a09064a12ac2c783810bba01dc31386eb078523a624c90e70b320cd42598631207614bc83240b7816e3d4230cc131061642b41dc8131061643fc30c8adb164a0d6416182c1041e23a230cc3e1093204c418586e321fe15f430c50778b1e25ba1f0c13106160f8424e8cd9a15a40241ac461999b22f5430c8b20a0130b0c86d4dfb925a2ecc22d8be09a2b15bc4d346198b1e37046be807720ed0f868698131061643fc30c83e1215e2fda1f0cbc507c2336683e8ad687c32ecc30e85990bf615f456b8bf517aa2c845f08307092612ac1d1858f06e20ec468a8efb0db61b8432786c10e8237ec1f0860c8c3f2f5c2c78b228c330c2c2fe86171f2e17142e485bd0ac215ec7f084e309ca13642ab85550c3217bc80484b1098e114c22f910517662f545f08bc5074612341b883b10dbe1bcc1f583c50912336466a861f19b944165db8bd917922f9449783a3091a0dc41d886df0de60fd404780951ea226a2804c38d17ee2dc48048bb28ea31aa43a8500997aa2fac2ee838122063b845848371162904c6869813116e12ade1c08edc826304c424d86470622185c7cb85090af6138c272861917ee04c432383110936185c7cb85090af6138455b85d49a4b0dc422a8eec956f04c4323849b21ce04c418886470936185c7cb85090af613641c68beb21a604c418886470936185c7cb85090af6136427084e309ca18642f783270bf643fc2aa84a70bba2f548828b35156e2c045d582ff045a072c69290090c4d441659091038b1e44061c08f2097572eac2c78b00a1ff0cc41ab50fd8662082a87dc3f9091104c60988bc4a1f312ac1c085dd08aa0f1c21250f7893a425a098c13117e919f62ee862282632f5456b8b49060e15bc24983a31e9a19f4098860d0e821b8487ac3b700de2692098c3a30b7a2694183856f092601bc1db86e50dc21a043a081310e0e024c31b8be1125a126423084c708ee0ed2874c11f0242251a873c4b121cd0ed6206841106de023c87483b48cfb123417f867d0ade16fc30687410e861b8432e83b121e60dc44c6467d891a2ed44d3837100de43cc33e83b2a1e70bfc246806f21e3026409850ef88c2126426350ed858a0d62875c645066a3e82874c67d0261439e22e84c6a1bb1a140a050d3865e3da486984c506b20af486e467d8dc219f2872c03300c51bee37d8750a1c7) (q (ReplayFast.packedGroup 6 0x3ecc67483730d3e1a4c38c85451a090dce292804906e5047616e82ef03de132c6538c1b0b060d9c1b48cd119d200a42928049023a322c0ee84ff034224f41c38690823b13540be811d038634121c3c59b06e7427461e411d833e329c1b48ce9009214941b38cd100522ff4177811d024a0b941cc84f31a421b3c36b837506e60e1c1c4848d07560f1c25286530dd20f040fc82050f1a01bc3f64d218d4a40b461e44cb825204ac0b2802109aa132c60d8dfb1a42322a6fdc4d50a6607743f98d051b8e067c2a44dc783ba06f43ec47f386d233a41b38cd107321fca265c36706d206dc0ef84f90fee371c6058c0f005e37ec60b85a70a320e640d784cb0e1137ee23a81df0fee14cc16e8dfa9b8f077c1b3853305ba11d401383af1b8e33346fdc8010ace202c7b2861a9b8f077c1b48367198a13e42d38519035e1c2434987150a7d06de26a83671b8e07843fb83af18fa05f40db8ccd0b4e20026e3cc051a4306d40be4cd9825204ac3f687eb00412fe60ef8c048dc7127c18b86e297db142c284840c97cb180c2ad848897c7059c0b2820481c7038c073802097b3075410545c98b8a172427540e9867212e4074814697af136c26785d497a312e406e81448dfb196c37e4bc9897203740a34bc788fe11e42254baf8bf218fc5d74bc38aae0ea25dec31d0c2d2c962518b24860b128c182424b9f16092a106c4b70c61082610682e304112ede055905e976b3f541ec4baf8d52182a5a6c5e916992eb61d78eb29573192426340a9893a02a2182c31d1ea109e6182827916f22ecc10f8ab8975718d43244ba7866a19145d34b6989362da2182c30517652ea618886471e712d86188864706ad2326257832d0bba2d821aac49d061e3d4419a8645096623241aa4ba786160b0c1aa4ba59c4e04f46db4b738b0e18925a6c0e10521189619684af0c492cd625984c6876f14340be4305969a281413c8f4d060a0c4432390ff1606084c55c43b58652162425683a300ee4372182cab9131e2ee4182806f174d0c165d38569092e17e4182812116e62cdc3a28baf08c212645d684ad07460edc36d86e10d821d041e28b350b7a0ed25b9cb7316eb0cc47be4745860a43cc2df86810e8a2cd25b1c6470c2e3e5c2848d210af52d36502827917662d8c1878ab921d62d345d38bbb16ea2ee418384930c72182c39c874714062eb25bac64721fe2dce1098b0296d3191c7cb4b4d893a0c3c2b4856b169a191c5d44b678926182a5b1ca051232052c4c74b61819a189c7ac8140969b15842b4856b1f2e2ea259fc49921cd2cd62b784930c192c9618e8f968e0f124c3834b238b7e228a58cc3a3076d2c26284904a8323064480a4b018aaa14242bb46b389561aca56dc32f2179182618185bf0c1109e613c8a0494cf0aec1a846b989360c6c259864106763e5c31886330ae61ae250fc1cf067e082a501c4ad065a1aca4fac17704bd27be296854492f7161c31246a98d521d0a488c6c5076123a61d183b091af12cc32084c69193045c26348a38606336430446ed8a1e0dea35cc52f018509e613c86ed16f20c6435c46ed84f21bb45bc473f87a20232376cf470d7305344c746b38b0a189213cc30d07c209e2358c4ad00ee0502344c1e90d0f14340bf427984f22eea342c17704c1186618690fe88430f34224427982620c3413c842106b20b1453390ff042e2c0a2c6c4b108be131a210cf4d0841162e1d183c08843263c3238bb9092e0c245d98637095e0cb45d685850c4a1d2c39d860b0ace2e9a13bc4d3211107de0fb827684f3246407b814b04f21082233c1bf21c910862108139131d108624e898e87bb1a141e04279861a0c64464827902a2053446b42799222052c4fa40db896a036a124c31121fd091e19e8f6883ff14d41c641cd80ee12b42fd858f07821ba4376865b0ca61a243a781410842189a098d0d302620c341f081cd048e04e40ff8b6116ce2d8c5b98b7512f60e8c3238f970bf612ac08f849521fe42b41ab856115d627bc18f80770b1e0f0437486ed0cb61b7432986890e9e0ec40a0862706e210845b490e716d907fe098830d048e04e40e681ff0492191c5e38495134d0926098830d048e04e40ff824908ce0f8487f90ad06ae0c7c30c90e7092a265c1ee8946849309244c88491177d09262468495133907fe1248be102620c340e68247027209242c590ff215a0d5c18f858d06b20a6487483e10dc6186487386b117b2265c5098b11167e2f442fd90f5095e0c0411680cd04f21ad435c86b705aa1a1c3a6814103fe189a358c3a307ba289c50189dd143e43d4255858f07022e9230fc6eb07790f761ee84ad0d62187c58083bf16311ac65db83bf17dd187e87a858f177916365eb8bc7176a2f8c5918a250746439c03b83bf17d90926098830d039a09241ab858b8c8e2fd2124c3db048e0734098830d07c20c7c198833304922f245fc8bb717b2289c59283a30c8e185c7cb80770b7a15841df8bef0962131c229845f220909261998331063e073412486370c8e2f5c5e38a250c3e40cc2b6c4ab07bf0e8c86a424986660cc4098830d048e04e40e683df0492288a1efc30d1756187c6fd86171f2e16f42b08bd50b1e2c241d1837107621b6c36f86f70de643e458c84b1098e114c22f83f5012a23fa124cbd502620d6418683e106620ccc17282e3048e) (ReplayFast.packedGroup 6 0x58c2728718890f142c0ddc03506f505d63af854d05de0b740ba816302ca07a41b987d70fda06ec0ee8165180e0b945f18bff03f21f6a0ddc4df02c63ecc3c687e282eb1d7c24382ef05ba049423e84750906049c38f8033006207a40dd87890fda1c746028c47025e24dc02d8c2304f204f41cc839d18c6420c0ba8c828e3b1c7c16e82ef006607a40dd878900621c740ee8c008e3b06ec16e82ef0e3e00cc0f481250e3a302c3af82ef05ca049c02d8bff04f20e641ce8c0f182610dc0ba8c1d0416300c0fe80f911c91e260928127135e25340a5805b11c51c760ee871c83771c7c019875f0a9a06ec1b98fad0f451c7e3af812b0252008438f84d506d215343c447f587c622523f2cc0b196604bc1298c4a8f1306a40d98091024e018c13c87a302fe1f941cc8c970f1232ca3f2cc9b0f1232da3d1c1af0fee1e361cc8c7e8f130ae40cd471f89aa049417281270f0a1ecc38f817f00c63df40a687e08e3f0da43af82ef05ba07a438f87ed0fea0e643f2475f8f121fcc3af47898a9a305c17782dd02c600340b281e9190e0dcc0ee871e8ebf153460b802305de04a416e812502561fec61c875f10161e340f48c87102a077462a8789006200823c6c2ef02520494172812b0a1a00cc0bf809100421e8c10b82210f1a1e541028f55033520561b98c870a6606b40a98cbd11de31c2405c129025604bc62a803100420da46728031199a018c093811504f2201e1cb8cf68ebf153460b8c3900460bbc09482e50256049c403812f18aa00c40488021208e1ecc102813d0296066c638875f01c23bf2403c54d182e0bbc09482dd024a04ac3c28021006607a464381dd12991fee2a68c1700461fec2a68d0905de0b941058c3903fa15346848c1705de0b7412181991872339404883bb006607a464381dd15191fee6848ccd05de04a41728475090604ac651820703f61fec1b981a70a1a00cc0bf8cbd00420d6c1298d0d082a31541f4881a8ff704a4092812b129e1f740108031025e31523fbcccd035e31f23f6c7ed18151fd6243847d08ea120c60781dd21051fce094812b06ce00d401047ed83ba31f23dac1630066008238fc12902561f5c3ec80208e3b04bc4a6471983d215ea387c1dd158d1c2682d844a838307042a646cf8a0241dc2bd46999fb201d2333c14d0445195e285904a8b3f01243904553868e04bc4a845438a5e3ffa2a0c1af0e3113e62aa8fec887313642bd4389827a22ea0bac129024e10e4076415b8a2e150a08ec17903d10246094812b20a1017e2cf853e8047047416e82ef03de017c60d803519a200cc3f88389187a33a40198c8b09fe056c0188c5906be008c0928065008604bc038805b0cbe199c45f864b0d3202440ba4389886e017c08e803319161fc401a8cd11836345c1c48f1d0d2a1abc7dc8d050b4615c461e415381f2054a1c4c2ef05ca067c0d081af194e3414296820b033106ee0938278836f019403a405f85ba0bbc0f7811d00be0e240f08125006a00c427c81b7189604bc02e805b129a22fc0d081ad035e03e464b8cb3199a06ec63444f983c2154a1c4c023006a00cc0188c0b0fe230142a08c1709f230046028c0b05ba11d41758483183e099c20a83888a8313dc2d381af0e121a4c38a8437181e0e6428c85408aa70ebc56044f98a063f6a02fc2ef05ca082c02f438987d2091454d43878d261ab20dbc035006631f202fc2dd05de07bc08e838700be1fc40db8c0509f2067c0d781a1182e0e2460344f989f21684011893d0d2a1abc2b88bfe836f047401a82dd05de07bc1c3805f0b421fc40db855302e21a5438e86af0e1e30b42b8c1fd0449154e01a8c7d075e017451941b7806a067c2a98c7d075e2a2c0fd81b718f1154e0cf8035035e06842a983af199a0e2464b4553834213e40cf80310b42154c011812512c215c438f865700b606dc0ba88f30126312202fc7f1183a323402f803519aa0ebc51981af03421ed202fc4f9183a067c0b886990d9e00d460e8023024a33541d7896106ee00c402f8c5b012a23ca3dacca91a120e262968198870f00cc08e41b7951611f417281990a6e18d4561858f1575047616e82ef03de04a4172812b023a0e1c0b1816b071200843da87ed03c206dc60e8c07040e16840fd88208fdb0bbc09282e51836345c0da8207194e07ec40a806f0f191ed616e82ef03de0e1c095812902c6008426a81810712049417281270f6a1fb43c44387823a0b7417781ef02520b9409587f1070e081c0b2880700410e1e3f88129025633643fa83871a2e322c0fd8ca702ca008426e87f3033234140cf8dc6870f3364094812b099605940108367070d1fd666c8c1d03fa2ffa3f8c7f117f2306a3f8c1dd03c2322a265c4cb03fa07e465444cb890e11f423a8483184a0f060fd8c3e871304a409583c0823b047416e82ef03de132c094812b0712077c0f08c0502c6008427184dd05de0b947ee43c182fa058c26a802087130b7417781ef023a0f041c447ed9eae05343f843c182520b7423a812b0fda008426e84e31002164c2b383c110151fb616e847509be13943ff85930ace20241e0c6411f2d0e26094812b0fea1fdc0104387824e1fec3fb87b500ee30b41d78bfe86e70dcc0d781a918f10dce64381a11945047616e82ef03de132c094812b1836329c08e802102c6135c26f8c8b0342)))) (q (q (ReplayFast.packedGroup 6 0x138426c85f2987f18a461f4c4784be30c40be46278bba189a61fc203051d308e611820880a330f40288204987b082c1028c398a66066a61ac3d5091130c612f851104c52aee130850d157530b60e3804d1f5130a601880ba984b14d42f74c238a6e17ba60fcc1721720a42605c5271815307625590d48323013410240df81be064260dc4dd09c6164a08ec3130239305e117828c9827163c7a74c0f809603aa605c5290c69301e17481e8980b14a42f74c0387b21222127c24f05e903c602580f09803082c102853317ff01340cd4bfd838e0134807442988ae10a25fcc0c5028d039e073814497c70ba41334bbd8bd218d25b4c0b104c92d9e15c81aa969b3dc406144cd8956133206cc60303a60bd2069c0d901a52bae267905c95370ba416d82ef15352b9e17482db04c12b0e050802095770984131803702f9179e11880208bc7179c2f14a9b9ef642dc17a4a8d89a6133c2f94a8b85ea3dec0e984ea949b006407845b58b6a13aa4bdc04d032925a63f680fd1f95093612682f4897712ec1a086348bc7178c27543cf879e103205bc315016d0efe2b38b66864b0c941df446b8a4a11aa4a7c1a921a125362878fe092470cac4bd44fd89e2056a048c4fd0121244e19d8b4c8d0b0c4c34248f380824272311c4af0c4519f6193867c91cb01247184609891e1822471c04b1df9236e18c8138816f128405b48d78936235a410c1a92059206e01d90c490330c445b4481589462ef2409c1c31d9d202e25a8461098d1fee7dd81e88c470cb431147f7831a405233ec4a70cf91fce60a8c1309110016032802500091fc619b906e8fdb12ec1a086308fc73d7413c47b585d20b640bb81ea8f1b14340f3817c8ecf012c040810d01e111ae83c903908d51c6606480cb13e113ee2aa84cb8a62164a0e0c50909f502461228172807b0fa41228a4c8047008c02781c10fd9008e3c68091007a008c24381750ece012c02684cb1936303c636851b0e311d9e093876704f1132e025804d0a32049c13c83990996325c38c8c688f1b024401e8ce502ea305c026804b194630e463885250e33019409e872e8e131494024859b1fea0622048c09100b215321b9c02f09fe24f2048c1c100461404048854485d7005c7f941b18aaa14c42cb403d807a008a0d5c0e1023500f60ba805702ea013c02682e5007a0b741a887b50fc60bac3c681b106e60eec65481ab1a1106c60d88cbc85d705d4027847d0f6a0b94177804d040a00f41758719051a067c241812720a614a4228870918ce30a46498cb70f463302384c47d0e3205d40278483033e414c2948451024e09e4172803d05ba0d443f1804d0e12069c61247b585ca00f416e83510fc61554172812702ea0bbc0268205009e1c6423e84830b2e03f4293845104f205d4026878d090e013c01e8709197a32dc1cc8cb28e1305d4027804d0e32049c1b98709070204f407f88da8e33012c0ba4709834e31921b9c1a7193506c60d981a9192500f60cf847d0906049c01e8119021e1fc41b9816520921fcc22581b11f461c620d8c50103610dce01e810f0232067c23e84830fee0dcc280870921250dce3f887f706d21ed41b947f78fe200f40cf87f700b6024482947f7807a04640938279090e15c23f8c05700791f961dd8a108f4708041dd8ae713b100f60cf803d02ea01340258c65035215346384389829625a201ec03d0383001c0ba40fd8a5e165a01ec19f02ea013407e850d02fe094c01e40fd833e15341b9403d82ea013c02684870532067c23a84830a1a0d6c0bf8415007a03f462481a90382315207ec0c5033e049423e8483024e118c228905b04f203e426587a3025e0e2201ec2e505de08140ba803d018a049423e848308921fdc0ae80fd18a630d460981f9025e03e446040fd847a03f46188cc5189e303c032906a81fb049c07e8c4b072e09e207ec41d024a03f43f887e511991fde2418475081e11f40628449193e326c64b8c490fe310741f280fd1245008e61e80230fe2012c63a47f18fe2016401147f18ff6329c3fb8cd10046001c17782dd05ca049c10281ef03f2431409e87f11385201e09e89b08ff7013401147f7824e09e4011800705de0b74026804f009630f46538ce90a4a0e6468287f7038607bc7c947f798ea329c60d8c8b027a01940d0872e8f6b04a409587b48fdb02447d947e3824a049c3eb89831282053c46547d78fae27e40a589128faf05440a688d88f7b125c184860a8f4705d461c8767890e013c61683991861090e3b3814b0f79015602a82428f1b30e40d48c248f1315041c382248ebf07ec575471f83f641cc336409d851a069c1368a3c800b001404e471d83c2169c11244cb9816305c1cc8c0e82eb008c265848700ba05d238cc2790ae31c642b88399073a338238cccc5199a0e6c6644571900e3392265c1290256132c26a84d70041132e011848702ea0bbc09482dd02561c7401084e30996070c38c44cb825604a438e802109c6008c2bd812b02521c7401083690122008c2438175033e0bbc16e82e503b607a40da871f0996331464b875f040e33540fd857118591c7e17782e50e3e0da46728ca305de0b941038d0903f630e42b8c3bb1031132e1b482ef05ca1e2410384cb10260e6464d8c3119da40b42d18fe70ae11e26048875f85de0b9438fc205208d1c7601182ef05ba) (q (ReplayFast.packedGroup 6 0x19dc7dd80cf197232746378cc70d3a13cc2cd87130a7e16ac2628cf4819f0e64067467788f61204228900905da0b9c1468c150cee338c65c8c9d18de33c4136841f16dd1c2e0fd8ae8819f31ac64c8cb50d3a09b40674513809e10dc0da82ed05ce06fc1c7828d0dae067c0308fb30a2a0b7c17383510bfa17fc32485130e1624b45b882a11735144e2fe85ff05be0b9c1a8864908e604e464a8c2b18121c2c7a5909e871f144c1c7902d0a260e5402586d7037e06d47dd890b073a10dc3af490b85da0b9c1478ca1197634041378b710b46422c67f475f85e20b9c10382ed051e336c64c8cb519ae09bc2d1875e8e2f07ec5764513836a00cc0df902d0dae067c289897f00960b7c17382ed182a044421d8aa3051e0d4433f890b073232e464e8cf10e2e3142485c2df05ce0d44176828f19b6326465a8c4d0e2f09bc485451385ce0bb4289828f0e2e04440778aa388f60b9c7ae471785da0b9c147900905e20b7c60a867719723274678826f090e0d4467581ef18220d1c0f08aa28cef0e6c6508cbb1a0233ec0248ff909de169c35345138cee305438b8512982b30541cc839b19953056671839d198d1c5e17882e70a5e081c38b82f105ce081c16f83990736328465d8cff199607ec2438cfb06a207bc60a834703c22a2238bcc9d19de168c0fd8b208cef40242ff87171972327480f852f19de168c0fd85f104d6061c33b86a08e2f18042ff83990bda14bc262870b1f76326465a8c2f09e30d1c4a74225844a1aac357859b0e2e239429f84f119591c2e2d585a31a551b5e81681bf036a070c0cf85ff197e329481c8ce700921494385904504d609bc68790410a5e342c33686a50dae17c420c838b077630ea820c6010bfe144c82085f6a08b32fc16f82e7208a0d441a38b5ca08b329467382f105ce0bb414790450a5e081c68581fb197e0b7c1738351068e2be2822c6010bfe144c2f69041999e10ec1cb8cf88e17070c0da8ca52072339c0df8cbf033e31cc385826d0d461af48228cbea073070c0da8ca5037e410481c8ca5197e31cc13682ed05ce0a341789048a083070c0da8ca5037e32fc17882e705da0e54687828f04de4104824c205197e0b7c1738351068e2b8a820c1c3036a329481cc1f9187511ae23d82e708d540ce1a38aeea05b11ec17387e28b3b14c42ce490b868e0414485501f8c0217fc2f65015899e17b2807c52f0b39144e301860102c60d9c28984eaa013146428d8c9ca00f121c66b4cfb890e33ea7ffc525034223cc7b083729dfb0c4477e4ff59fea0e641cd8d5a9feb35641ce8d649fe700441d44d4583be35127f8c38704513f9e2878bec9fbb13cc1cc901e88d7051c13c41a3834611aa06cc3131ed603642cb4417809600c420b4fdb91e606dc33186a09fb301fc0024fad8a4a3fc27d1cebd072e3aca7c9c24103be05ba7c5d03104093d6e12385969c87390c1cb8e44977f11fc238840c95972b2c2b78bbe9eb312c42104f51809a0662629c01318a53d3e2b58a389dfb191c30b4bed893211747ad4a4197da15dc301904090170c3456d44cd865a05020cbc197032a133c520432b865613321ebc499101502460158090847308e41eb4ecf85de008c2b082dd03dd062e024818a96c7126c5b14baf85fa2eba0e6c32d039929460628a509b6b02242234d9199ca36440fd8db481af028406b4ec588fe11c42084e95862e186a73ac2e105ae0982718c085017537ee0b18dfa9c17128c30d40a787a2029a700c5ef088d37ee0b381ea9b8f158401140d787aa035a6a9cfbb1fc2193c28782649a4317745cb42319c163b141398e7481eb08c407a4d17862e172430d4d0d84de294a053c231014d34262868ea081af08c406b4d059f76341212ac25304a93416207825d0819100620090fa95170c4c5454cf78a163f82561c0311586018a66cc03104cd33565008cd5137d33466688cd8956b0ebc55a425182ea1222126c251049933b617482db04cd33a611880a1011909567dd82550825179e7bd85e705e933960fe81f91d29338626d84cf0b9d33664d989d5041e271a66ac29f13e1334666889b1042226ba668c2150436270a526c0111499333625088da9993139c26a85d4998b354c0978dd6961320545848b248d0f07bc01b86869983248c7c083be8c173e0430545b7845a072a142c2850b6d16d67b885b5091116de04385b7047532f6180849121e132de24f840c8baf14242eb43df895616141ef4c71819a31c2313c3270c4d32ce07d8e3299530bf430542ff87aa023417684888397072c17f82d48c1b0c0c306453b8b3214ea653cf851f7d328e18d82f4993f02242444c9b83d2325e2aa850d0aed1b163628b188b7716e41ea823a87af0f5c2dd4c93864e189c2ee80cb200d323626f84e50b25228e2df848f012e228a533c32f14cd189e253862699170c0c1df4c8782c605940e34c83846a0a4263fc33318fb0c341ab4c7986c231e25dec33b177930fe0c687f104120ba461f4c798092418c4724c7585760d62638c3270bba401c33e4c6d83d231a6286803302fd319e28381ec9647125c04c8b2298cb00c405c4c63864e1aca62dc03b2195316628185d08d7f072435f4c5586461aca629c00701752aee18b8abb0c35172e18b85cb093e186a623cc470066097a627c30b1fed312e283850304c9204e40982649893) (ReplayFast.packedGroup 6 0x1e147728e81035205ea3c2c00f002e0d9c333864d000a135426e83690ae23db4031817f015208f407b835d07323a446b78db102ba01242928785034e3afc087835b04a638847948deb07d23f623c2cdb100ca1e14397812f0f6743840868dea8ccf003c3268005002e135426e836706d215c47b6806302fe02a47838e8b0352146c3c28d651b5204bc0328de50e5e0434337464d89ba13541b4864d0cce152c783466786d2193472b83671dae00bc007801700c603dc26e8d651b5207742a080650d221a542cd8663104201c4745812f033606646f2826b03ea04340018e1a8c9b137426a854b001e005c03180f709ba0da41b3864d0cce0e647fa8e4f1b3e009c03281dd0a821a4434a859b0cc620840388e812182066c0cc810d04d607d40018e128ccf137400b83671dca39746b78db1005e01940ee8f1d1ffe1a5474886630d5e066c0cc807101b607d433387b28c9b003c00b836700c613744d88e5d1ade06840d68e911d7e066408781f50c99276e1b4836713a60e647fa81e11dcd274e72e81df1e4926ee0ee8d7093630e640d78e4e929f137426a854a92170d9c1b68cb690630fa4122883090370dac1b684bf09861222403c1dd1ffd1fee26e84d50a891c7e189817717c63dd20b0c22f062627d20afc15f02c20b5238ec49712221ef236bc7270b591a8618583568ccb17fc2598f708ab3168c38f44398aaa156410542b3899e10e2158c26f03f6061a0cbc04d088505ee28c80330ff6356c6cf86a11d020ac47548347032e34240bd817d1dce133c0f08bff1eaa28c2158c04d1b3e0dfc84286d11c264264776844d027a1b5a0cbc1db006601340318d9f00ca0a641a381971c26426409e89b3061a423c56d897a832f0d1c019804d00c603dc20b8ddd2182009403886650cc21af435682b30562088c11e826b03ea065a350c065006607e4410872f0d4204f43578e130e3a42147738ea9076e0d1c6e147fb837e3aa40da8e810066367c1a381f91042253c35086a30b4616ac2d386af0d7a3ba47778ee7044614342a181db1dda060413782ad847a0ab2264c30f21fd0abe25a84c6821304241574045829a0544468400183ba009c35686ab0cc21a4c2cd83ef099206240c38001008a09ac0388e15025e19fc6ef46cd83c21a721bbc6630d9a0dda3f9ca2108aa28723afc68f137d1c5e20786ed08211b5e21189ba8d1f14f4511466f9c3604f46d4464d81ee36c403290e11c4200fc03c866f0d1e05540ab812f068e37ac0898ebe86eb00bc1ba459d89363bf22a9c1f50b39113e2278f8f1fa1101e2b3856915810e96026827d84fa09c661e897a819f18042ff853704fe17ba002c47b05ce00143f1409d806640aa01dc0370749001600280330ebd0016173800508f6012c0a3804d1216033c17882df0aa6193404e8399007609c43fd881a84e30b9c1788205193230bc0fc81a9100d00ee067803b18d502764858005009a012c2a980cf002e02742a68c72813b1934173847b028e180c300848102c602746528c270a0e13ac294852708a232bc3f28caa813b193417382f1040a180c300847b05da12040b1809d1876141c27585290a4e0a5c2288c43080e310204ec13d03f2193417382f1040a11ec0a388d5019e0b9c23d8147136211cc16f81391272069c1388c19013a04bc1298c5684e317fc173847b028e2784301860105da12040b1850709d614a414b845113a6276c3d182711925193623982df02720b9c178820508f6051c0678c33193a31bc60881f9027a24e446a89b1025e03fc0d48c5119721934673455380ae001204ecc73194a0b9c176809d197d0016019890b019e018c002836709aa13740bf80a90aa630542a48cf919ce0e5c667455380c60b9c26e8f7d05be0bb4815907102321b5c2628fc10e2e1fcc1cc8cb9182231440d985528fe711ec1738f5d06ce30bc65a8c6b027a0d1c3df471788f60b9c7ae8d1318ae32fc6398c1918760d2409e812f12750016178848500d2033c019806301ee242c30182f1090a180416f847b05ce11cc176848102c6008403e87170ebe08f4561808d021e03546238c31187a07bc275897b090e30540028ce319f21fcc6658c37197632842938ce5005201940d38aa382ba31e2002caa3193a30446198cc718a20574020835f07ca0012551c397181a30bc64c8c4d196a00944bfc06502ba07e40d38c789217033c019804f00c60da4178848502c601a4010875f01ae42523afc0cf05e20b7c0bd817f0a1a07ba38bd02b20e2023201dc03b10351c2e67f8c371942168c0d480410e3d1b5e838811904c517de30085ff0a6e0a2c2fb45138c0217fc612403b80760bc416f85128b3b180c2ff859c8d3b168438f4513a00607ba279c6010bfe17b42f7841904d640a47d644ef887617b2265c6030bfe132a02fc4ef00bd101e13984230e150e3e16f82e70bfa17fc1a8864886fb18042ff8c04819f067c0da81bf205a1b5c1c780cf21c60df417682e7051a11ec2ff8481089217c21bec29509e60df414a84f3080e101417682e7051a17fc5f685f089e70bb4173828d09e60e646358c99196a09b464c82f10c020b9c2ff8f83040e1c5c66b44f3a0120bb4173828d197232746378cc70d3a13cc2cd87130a2614fa33bc4090b9d144e30085ab0b4633d48028cee819f0e3c36b902d037e06d40cf85132012))) (q (q (ReplayFast.packedGroup 6 0x22dc2ee889c86d712f400fc01f06d51e063d4814d0fa51dde15e908e8d0b19dc12f436d9cd206a472040ab86ce0db405586848c17182c312476f898a00023b4c0231ee11d8e60d87618002005c26081750cc9138e2d48d1086e70dcc458411789c6045c3c04643866a190c7cf475d87020ef23acc0051ed902fe66680bf02651d5618e85d08d370b041ac4685894210522b8c30b0ae119e61a08bc88ce7127c20744a38bfa04942518f708c9b1ed43424571845e0ad41314549845e0ad4197828c822f138c3df81510eb9007e00f8f7106ce33741b48cf3024e137426a827907321514688401f85da0b7c0028549003e15c408b800519220d9c66f836d18c210544184117800a324408b8cc3048220da2b8c267022e098200fc64d07b6007c007836719be0fa463085710175193644a8367000a0b7c176836d082a1934130866790d60da467a836719be005c007839921b2344a326c01f001e02e42b8c2df027115261b38cdf06da10343fa8d0286d70dac1b68d2f1a621222271c4e30ed2052c3ca44e3829e05343ac43738c7e217a0c0c49b0bfa0dac1b6818086bb0abc13c4223824a12743324181824e1dba0b5cf5b1f95034631c88b6813706bc0d08e90804b12c4224400190d6005c007836702d6009404d8397073606040688063033e41f40ba87fb199e36846ae835d037e06e47288e8303ba07e4000822281a3137426a8545030205ac04d839b072e13541b4800f06ce15c4667881b00c20d646d08d5d021e044c1618e151bbe05fc0a98e5081371fec1b38369013605ac012857101a10d7640d83588303009442f40d186ce0da476c8cc709ba135400b800f1b3a35640688063030239340bf8f6d1cfe06a40fc87e116ea1f720c0c36706d2137400b81af0a8207743f086910fb2166c186882115b6066c73f40d186d20d9c6ac8ed909c613740cf80d11c9a15040ee86950d5e08a411185a303ea165c76e40d180c206fc0688372813700940b584d506d2005c007839d0136018c0cf8dab1ace0d7474681f9070e39640df8eb702161da43b1908f189e06021c3c1dd070e3c721aec3691ace06e40da8eb71cb2042c0ee87690ec20c341a882e303d1026e1b4816b073a339c1b3857109ba135400b800f01363adc1ae819f035a069c72c8f6d1d190d761b4816b073a339c1b38571004a137426a8017001e0d7472c80611b561f840bf8f6d16ea3a340fc87dc88870cc47f2435d86d205ac1ce809b004a0d7474684dd06d2005c0308d670fc206640ee908f0fb1026e0b5839d06d2018404d8daa86bb05ac1ce802506d20d7434a86af1ace36ac0ee8d1a86bb05ac1ce83691e3a359a068c10b0eed00961a3801702ea05ac333839b06ba19341b3802501a21e14667881a81a3067c26e836906ce0dcc6a78d95038606f47b28e431ce63ac429288f31ec21a6a012c16b09ba1354012854906e50096007801700c603dc0b5866707360d7426a83670f0a42142218da11aba38546ef804300ca107409e807f025e054c01280d11ca219e40be866120a9199e1ae84d506d2005c00783670cce018c1a38d591b3a3a9c84284431c22376c09781531c9a05fc05487a88ccf0d9c1ae83690cce3b640cf83471d4e06fc0dc8e4d1cfe146c6ce89b11ab1199e1ae836906ce1e141a38ea686bb0d1c0b5839d072e0da433387851ace36ac01480650136067c0df81b91cb23a340ee8f1d008207e434886950cd2198c03c814d00e1026e1b48d6700ca00a426a835d002e003c0319085088638746f3809b007e01fc09781530ce63964325817f01521d523c2c1c5129d199e1ce839709ba13541b485451d6d19360b5864d129e199a326c16b0c9a0714333c34b06ce199a326c16b06960d1c32646678cce0e5c1cd8ef88ccf0da41b38ee3073a3c62326c36906ce3e8a1b9c36706e60e5c1cd8eaa86e70da41b38eb7073a3a9a0b5c7fb02d505ee0ef8ffe82d70d9c0b586670c9a067c1b983991dce05ec2d389db03da20021b9c16b0cce36c479283731e4e0eec2d0888286e705ac7928db106ce3b94333864d033e138c26e859703ea35bc1b9802903c20ebc74885251fb50dce0cf81b9036a3afc72e89d306e61a54357834704451dbe25a848882d70d9c326866702d6138c26a85770af63e3418d876f03d2363472781cf07321e1472e8e61201606f41a5881103f238ea3b7c64d00c2199c0cf801f001e0d9c0df81c302ee02e43b7839902f51dbe75f8d6f1bd604bc082875882d7138c26a857b0aee0c6c0b581e905c6158401184e309aa15dc7c6864d00c217f4333836b06da1e148058f6909361224258876f07021f5c3ce476f8ede21540a787ca8f0b158401184e309aa15dc2fe881a8ccf19340cf84e309aa0da400f800f06ce3b5c3338e8b037206d40de8eb51cae3c1c01787850d2a198c03089f51b5235942d585a700ca07747878f0900e204b409785771bca183c48580ba8f0b0da43c249f59aca0d1c0ee8ff10a8126c633788f28f0b15046b24387870e088a333c3690cce1fec783466786d2199c72b8da91aca2084337cf610a81199e1b4864d033e138c26e801f002e06fc0e18eb51e0e146c03086671b5235942d185ab00ca3c2c787872f027619bc2c9859701d60cec61f466789e236a2326c4dd09aa152c3268005001e005c26e84d506d20d9c2b88f6d0cce) (ReplayFast.packedGroup 6 0x167a01ec02f19ea00ac681860108f617fc240803d19621cc40178cf50056340c1cd847b0902014e6998447176100f61cd8005192213d40d28049007a34cc0ad9035207900f60028c91034a0e6c12f402b805e33d428c8005192213d407986010bfe00f401580cf1962014c1cc8cdf090e348c2d3805f1f0609ac3538fea80bf00146488d2303be0bc416f81eb19620b9c695820703f62a4a029c0f30056033c658803d000a324427a802f19ea13cc297859f1a5500ae699803d01e60bc4173811900a6012c01581b904f900ae0178cf519620124079803d000a324427a860305e20b7c02f87211a5600ac66f8c2103d207c478e869105661c22015c04b0232001464884f5080a34c427e818b0e2a0204349802b18c1017e658803d005e33d428c800519220e6466f8405090e348c61081e30b4e31140fc822480a734cc0178cf5000a324417882df08f60b9c176848118ee1144211805319620a5c38682730732337c24381eb1a46077c5524053805e33d407981b9009a29940318399006a337a01ec005035e3242017c005192200bc01e8d13034a042201ec02f044631840cf800519220b7c23982ed090214ac7e08d3104ce09148268cdf082a0fa45a2402f81e600f40178d130a560714826402f807a001464884f5005e318401586930e2a438c69984cb1a56145c30185fd00be429c691402f807a00bc3808d0280570014648802b0c0217f40b98091047a405c698403d800a324401e8d13211634ac61083910a7232c42d181fb01a100f62958cdf005e340c079800519220b7c23982ed0902013c0e290711f8231841338d31082a00f2017d0e31a6611ec17382ed0902114c0b88cdf005e31dc225841f210232c414b827316be0e748498d12805f05c48718d33005e014c689402f800a324466f84ff005e03cc30085fd0a2e0e7422786ff1fa234c4630871504ae1b2c1ba83db0bae07c20b8c171099e06ea0b8d0e31a6605c4689851708a603cc23d8481009e10dc2438fa51a56348c622844b00be07cc3898cb10b360804020818882e3180c300850505d63eca084d031196103ce661800519220bc423d82e705da12040d680f3009a013c0258c45040a32c467a8c77051a07e4136823f1a6611442118ae881e7330c0798109030e05c40028c91035a0b7c176818304c2068c0de8a4e8347180417385ff05da0a3c146852909dd060e002860105be17f41768182830f001464886010bfa08f41208c591a6105c608480f3000a324466181ad05be18042fe82ed02e2060e281868518b105c61be8d331986001416f82ed04c2293c0de8cb104de2cb2084cd1301e605c414a8cf50a32042466141719a6600146488cc3035a0b9c17681711962071c1478d0c82e3344c6998517198640c467a8109800a324427a81ad02121a4c38a853f1fba169c66f84871a4504260028c910a823082079c0f3196240c4300847b0bfe12040848731088d04266818cf5021211ac2fb8bb11a65042600081650c0618041cd83971a26337c296850509d503ce68180051922330c0d680f318ee042467a90b103461a7c349817082130b9c1768183051a144c63b81831a0600146488cc3035a11ec2408d330896107c39981c714a103ce0c180051922330c0d682df05ce0d4c17681870d461c1407983951a660a3c291826f0212071c52941098002180c30087330a5610642f085af1a62140c2758347107903ce6618d03030e1a8c35e869f0d26060c0028c91035a0b7c173835305e233d408480f31a56081c0fd903302e30014648839719be121c61081711a4508fe00286010bfe28f46028bfc8213060c6818cc3000a324423d82e705da1204699828f088e09bc3b38c61047e0422079c005192206b429784f30a5e0e6c1cb8d1301e6337a0c3c005192206b430185ff030e33d402488e50cda3fe40fa8d2b201e34ca0c3c005192206b41ca8d330a4609bc15881870aa634aa12fc52f09e5088e0028c91044606b46614223833e001464881a1032e32c20f8ccdf1a46001464882f105be30840f881e3156906061e6845d0819045e17482db04bd03460d781dd0f1102ae4758a4f054e297a054c8d111ce053445e401f8002143427c400f801619ea000c11709ba139c00781250156000422f8223093a02a466485ed003e036c25a81810f0a3dc41b58d2c803f007c0078223116d007e00780ab112a09e4000811708be1d8c1b48367113a22a443b888906e2161455b400f8f3a1d8400780d10cca1ea2007c79d0f02000408b84e708c2003c26a84b50302173c324801e8ccb05340c087d2826f1bcc36f40ab816e045c26a84e7026e1d5405544a385ba371c7cb4373896618ba08bc001001e0dcc0c08117097a128a1b9c00f0cca0dcc454466589aa1dbc00084e70cca118c2e784b10002007e260801e8ccb000400784990f7e199432484bd0f7e126426a84e7003e3dc42e8867705da0b7c002866704bd1efe0078127024a045a3dac33b0c651e76007885e8b1716242c547358e6a06b40d781a11ced1da608c810f08990dae45888370b7e225200bc1b906a1003e00084c50002130400788190ac217f400084bd0ed1003e3b183b901a2000425e801f09aa139c2e8836b002e003c3cac69b00c50dae3b183b90002135427384610b9e0dac068c8a901a222c233bc00109aa139c33b47859092)) (q (ReplayFast.packedGroup 6 0x19e418f42af8f4a05343e782af09d6137c27480db0be61332275c77302a21e9226ec151029a1d6a266c4e509be3d6c25d43c39b8e37ea199c16502ce05046468206855f1e94157833302a21dca199c0db063f05343e742af91660c7c15788990cfa2112157c31f0f4a053415787ce863f18ec45642af8e961cec3d28151068a22b418f84990ee61184157431f8f4a091c1a28f670786058c0b387bd0ac23d4c0a042af8c920aba13ac22d114509860628426848b05940b3833d0409083e320881482b722b431f88a4828305043f5880f043e207a0a0c1410fde08643ff41418422084c42b40c7848a031c198815b058205020adc2450662056c0a041cb8f9e1dcc0a587a482b7031c0ad824505ae05a40b184dd04c1031e12280c70662050641187e9041e200a063c245065e2114122833110460ccc27584af099a17e4122831f106a200c11681210396018434186b50ee6031c14e827503f2050227ac63912450cce1998244899b0914266833386661f3a266c4cd09d7091419a83311052203410988aa899b09142668331104513362758683099913ae2fd8121048a0cbc18f84f509d613a426b859d0c8e175459f88450bf6048411681cb0ff213cc3fe44f589ae13a441c882d0b3a191c2ea8b3f105e20cc279c58f09df01dc46444eb901216dc42544cd848a0cbc27284d709d61334425857b103113362578773018e133403b888489d7200c456864721da1fa410e813089cf07f40fd8d92848b091416f8357048a18dc015415b8582321a067c16502c6056c0678c8889bb137c7b24245848a059c0b4831105ea008c2b08818848b091440144d582c60594265c73508a3067c26f84d70a8d091612288ad0ad222921f4c1e103be351a1e1c3e91069091626f84d7078609140e2854a848b0914228446b9ba206a46fa44518fd2219c09884e509ae14f42bc844e86db05940b1836c889f05940b18e6303423a5a122c0231ef60c2c18783c3001a00740308ffb048a1e3c3b2814b20fa1eda122c4d709ca058c40182450ee61e94049857f1b9d091627284d7089e09140ee857f1a75113e26b84e90ba2077427284d70af235fa20ace4903ba35521e1c16502c6105464383c2882b137c26b854487d316fc44843c38e6a1fa21e0c16702d20c346fd8dc705e90e9619983111ef50dd627284df0c620dd431743958ace2e921c7c4e509ae0c641bec5771bf50dd619f859686d7139400d84bd21bd0da618d857a86cf04942fe831d1ef50d4e442858511490626105818904090bb61998b6085d706d45ff40d38022001c06942b1845e0ae413142958bf2123c3294281894a0e041e1427d867a050a069c4b501a60512138c5031f35007e0e7801e84df073c7d3801f840a3de400f81e884db12cc32283350c61097e1b883b0847f12cc24d863103d618ca11ec49d166908960f281e705e9088e11186390c7a2982111ca830c7e298a0f9c4b30b3107c67ae813985ae04e20f5c52f1f2e155406141e3865a18e435941b789623d8a000c001151506960008d16834700042f340d38002034a0cac0011535062e00085e28313000427c40e38002038a057c001015d061e00085c8814b0004052418380021ae20b9c001212105c60008ffc821300047f640c38002030a068c00109d500860008020812300d41bc405fa1720a440ca40559f02188a029c5812032103a01ec03d00a62a642b38a9c80a715bc2b48b38807b2cf4550856b169500ae015803d071d011e29681bd17fd00f6015802f007a011c673800519120bc416f847b05ce17f42ff8c3b008630640f481dd0fc6131467c857d072e341c66780d1194a0814067869d0b32342a023c03d005e30ec2658d0b000a322417882e72062081c0678091194a147c479869f0d261984020800519120bc416f85fd183207a40138065008e07740db86cd1e3a0e8c038871d152d00f601e902d0056132c02a84c500a501562fe85ff0211014e2d185a719fe34641ce9006807b00ac816805f00aa056c002817100a60e6c0c3803d195e323c69381830092156201ec02b02e240b402a805f00a60e6c0c385ff031217c401e843b02e61c2a01ec47b090200f20c4c02b02e240b402a805f00a60e6c0c384c505e20b9c103839b02b632840b98cff03f6062451741878c0211ec2ff8481098a34047c1900120f5014e300847b0bfe120467881871f06014c83d4187830e327417882e70315062623d82e705020aec15f8147151223b40a789c282e300ac816805f02e206220c5c20719de07ec54a4189830e131460a848715ae169c6754187800a32042fe81df0afa33aa0b8c02b073605c42628173800a32140ef817282e3017c0b8418383be13140b9ccfb182905c62ed847b090205c42238ad307022b1a0b8c4c50055056e00281af035231ea02ac05500550426098864881e70e8c38e40558372034430182f105ce17fc079810900aa40b42628c148213082c0c9859281e7013417882e704e1034600081b9032e01340b282f1090a0b9c1768481006a0e947db409183fa024461340cf835e06846524091890a11ec239848103f20f0202fc00505e20b7c0f44053850200f62628448805f07142a6402b8056344c2a6802b1a260714079402b805e33d423d84810056340c1cd805301e6033c658802f19ea00f4695802b1a060e6c0028c9109ea) (ReplayFast.packedGroup 6 0x22bc1e083c301a60c1445a40d3916a0c742fe849d024a0d7c1b0820f0c8207ac26e894d164a3b8c0d883730a6a16c42f980d308790f0e45a83c10c6e12cc5928561102a16f41e1849d06be0d941b1848d07621b7c37983eb08a6131a1e1c305112504de1d8813707d50f061e0838f87861f441c7845106821ebc191863d08ca1e6a1a0c6411f961fb42978f5b0aaa0d02228cf8d07850e3e3e884e5092a047c1238451071e19047e587ed0a5e03f48238340871f091c10c838e89d31ba41de44e78bf60d941b184e688a313942288219104d139685084e486833f2c2ad84e106821b542ff87ed096a049c24d88d717ca184c7b9843b07f20f62273c4a70ea219f21c7c36506c620ac40b85fb064612ac1c744e58c7a22d226fc583143d137619f80dc878722bc17ec2fd092618fc1e144d78b7a0faa232c6b30dd611921e1c35f06c60f0a26ac22f0572244a266c4ab110d132e0c586f9084d128e37883ec88cb12ac1b083630b0a0ef2228c35f06c60cca227c35f06c6222c447886f110218e42b38f4d0e3a1e6a225c31d01b910ae257836106c6280c2c2861e87eb1aec1d943f186ca0d842ee842a87870efc2b38910878305343d343a58bd211321c7c7510d650df625684af111d0d9e24b84930f310cd62b387bc8667159c38e42a58c8a131a10dc4a9029e1bc4090835f06ca062c2fc889710c20fb40a5808f21ee1eaa0f5c33b01b9072e2de859c836b0fc423283f48137026c72341a5854a02aa0c5c36306ca194a0c3c187053a0a84599418792120a6c48b41858936186a0c1d0a500d105ce24d8cf71f2e184c16b83170a1e17d46c0416783aa01a20b2c6d70e81040e0da810281a714242ab801a801b00340694163801a07aa06ec00d01b9056e00681a4828300342da40e3801a062a068c00d0669033e00680e2815f003405740c7801a061a052c00d0149030e0068182804300340b9401d801a030a00dc00d01a10056010800d82ca00540b184cb0036216c00a819f09be031c18680cf001a0d3400e401b802a086c00d400d82b600340a0415b8396056c0a0c01508a2061200ac0150666059c0b1824306fa05940a0833f04090cce00a837d06ce3d1c16b833286fb0d9c063401586fa0e3c00a80c710b50e3e1be885b0397031c18681ca86fb1e943f4815100c21dca0d1c34303450dd618b85d486db0b9423e863282d701940b5436b867e13e2143c3cd08ba112a141c28705060bd201fc07f007e192a1b4c60f03810c16182820f0812235a137c31d1c15050e15e85f0827305140a1846d0271040e01981028153297c4ac814d137d0116054826f126e01144d9426f8296053c4a84237863617f419b81cf1d9e08dc1374367802a0e3a112c005044906de22e81b6830312640c043538c7a31520cbc1b9032d06561718194866b17f45a6424d86222d8a0e6c121039908fe002824c832b0bc40ca416987a2103a06ec641047d006e00d8802802b0c6c1e180148037006c06e8dfb03961584011801481bb058c0b382430636037200ac16702d20054122401b861a006c0e5431f89ce37240fc8ea4848b17f46514243863207a206ec0dd10b5072e27284d706f9056e0ad885a82d7009c34c893c802b3e3400a801b04860b5c00d816702c605ac12281ca82d7006c030816a84e708b463842438fbe1f9c3c18219029a1f6c12287b0802b003426f84d7033e00542a3818582ca0db40d081af1d3900567c6801482d705ac18f877d029e1d5a0b5c2430f21005619a864109aa067c16b801b09be135c2748547002a091419c81850bde0b341a9816a802b059426f819f09ae151c19a864109aa0b5c00d84e5002a0ae419b8595030a05ac0d78e9909d6137426640158036137c0cf84d70a8e005427481630bde0b341b381a10352399c08781191c0a39741398fb3083e1134420436782c6059426f801506a638f408c82791c760e6c7d98e3886a7137c0b2801502d2058c0d78e9b0226043c08c82671c0e026c3078fb3083e37ec227844d03be1ff219ac4d5033e0b5c00d816702c60b1c19b81cb83d205020c2c4e509be16540b181a10352399427581fb0442207a0b5c4e509be16540b281631c7e38f427585a3042a207a00dc647003500761e080c680370c441ab801d0036092427284df066a1654197800d02ca05ac414884d030a3a942c4888c82d70cd419784e509be165442281651046161c0c28ea4803b1fa41d28f8d21da072a00dc24909ca137c19a8595065e3e341d287cd103e1e844558843003606143f390ed02961dc200dc00d02ca3a942c7887e801b05ac006885b074a1f3a006c6370bfa139426b801b09360d9c00684b311ae0dd41b583a9085e007430b83690c2500361b3849b0c6e05ac26b800d002a13a41a984b1167e131c22f885b0b3a1e542ea4367893618dc251435382d618dc2fe885b1166221444c831104920d4c7bd8823065e01dc464884482d7229431e86370bfa137c274849b116612cc46b837502d61f3c1b382e506760dac21785f286cf0d9c0a687a482d7139426f816a89f312cc31944eb90ae203c2c38862803b007427484c70802300a1d2c1270bfa0e92266c78b0f42161c3d642af821e046422540cf9bf6414c06740dd89d61334157845f09620d1426f84e909f2036c06e85ef089611bc55c44f9863e1e92266c7a5055e))))) (q (q (q (ReplayFast.packedGroup 6 0xd84153451397aa2c842c78bf689cb1394226420d861a402c0f440fd8b3203f410644ff9f2e185424f8bd689fb18442b990de847f08fc0f444f98b0a23ea1d2c0e1074913d61e6867289d71404633408d85d202340b844b7896e2ef2274c2cb06a1139e269854e89cb0f4c2f744cd82ee045c7ba44cb83a201a2205d0030816186a254c60f006d128601a8031081d122e025804f084111960f783f30aed113e81890e3052510ae26790b287e3120c1f84425a19e07b21f9c1ef0a1a07a21f8c4810b760bd21f6cae1162e02644b8434385120d0a1b2c36514510fae0e181ec878704a461a42a783a607ba01bc1ef03da00dc0b84187854e061c5ae42a7830e243c1538b2c87832ccc5d085bf172509a62378268849f001412743b39716163c57c439f82e201a21c7cc5b0d9210321bec47100d10db600c83d521bd0d9e1d484e109b217ba1b2ca1d053b16fc4f3426f865201dc1374275853a09d21b1c1771eea07b43078ae685db0bb435243618aea15cc00d42079f9e081a1afcbef21ea2db201dc1cf061a3e440f4850d0076316c20941e39f02078a195c32b17a50d761b883b285fb0bb417e408f8ace15a455f403f811e00fa1aac08f0ca10c16047864a85fb023c38142ed811e1952169c093012a2d0a15ac48f0b7e183214ac64f026909be2c7856c84370cbc15d8d1e83970ad462740d18bfe18cc1b682d701a212242ab8f96836b107c77041b18a061404137418b9fc60fca069c4b9094207c2066c2e300d1023e1e180d307b60b4c04780cd036222843cf81b5031506c6066808f078606c47a687ae836306c422783c2836b0d5423141b1819a023c17680d308a6062c22a886d047a1e5a0c5c0cd011e0bb416988a1047a1e7a066c18b019a0b4c04788a110fa12b485087c88317033416983c3011e2284321889f0772160c08f80d306ca0d841b182950dd20ef443e40cd811e062c25481b1036a072c06680c90ef503361e1808f031606c40da84a903960334427832f018a034c248811f05da0af479c8ba905b222e423282908397034c248811f07860d7c1b28361084e0e3c37c85f90de222e40e583ea836b12a40698491023e0f0c1ed835f06ca0d84321826d0bb6109417e86f90bf21bc410d877907da2e9c04c883a8363034c22a8868831721a4069808f078611540c5907d0785062e3ea83b904da160c2ed842b0f8d023e1e180d306be0d942fd81b1094e06d408f8491060a1bbc1ae818b08aa0f0417e83ed07d603142ee808f013216f483487bb0ae21ee20c5c4a70bf6062c37c83c301a61f0483480c507820fc422b883f01b61daa1aec13b04f206d40d880d30922047c18286d906be0d8422a839e836b06d41e1835d06ce0df47a6879886fb06d40d884a707860df4090848b0db61bdc7a683c301a60d941b087970efe1154130906889170bb41e1835f06c60ec42b78f4d0f0e31fc3bf437d836a06c417683c306be0d8c18286db076215842b78f4d0f0e0c348638c7c86cf0f0c7a687aa86bb06c417680d309360d9c229845506b90d9e1e1859d0b7a20642b084a701a60d7c1b2836106c60fac37786f50dee0c14370842702420ec406290690f8906d644380d3091a06c4253836106c606d437786e7077a161443941b5836206d4069848d08aa21920dac0d3091e122c1e1835f115e16742de81b5011e425c3d341b185a606c41be879e836317ec17683c301a60b4c1b08363023e12440d8818b0dd221f41de85830b1e20741988f5f21fd06c616981b085db0b4c44d837d0f4e0d9c25385fb0786191c31b80d3023e124427383050316211c39c874b115e229c17684f50d8e20943bb880486cf0d9c1e144658bf2176c17e430586ca0d8c2fd84a70d81034e069885d060a224c45a8645093212cc263845305a6226c227c26d0bb60ee42c1888708570d941b08363094a0ef437e842485fb0d941b082fc86cf191445a4305889e11941e183050c3a0b4c1b0836311360d9c3e88887114e10ac2c28639077a22bc32d8ba90e9e189c4234465860a0f0c169906901b60314449889b108e0f5c25383f10c6e19643a6867c860b0f0c176c11f0bf60b4c434889b0eea0c14253814b0fa241a417680c5115e125c1c743c18bf6129c1c742d385a6117444983c305a61194834843b04da113c1e0849508be114c1af83650eea02541f686ef116a047c1b283630bf61334360446585a6117c3ba87d10296113a1e0c44f023e0f0c169845f08ba114c1af836506c621c43b68491012a0fb437784650f8a41a421d886f04da21ec2fd83c088cb113c169845f02961db2227c37d0f4d101667b84050c250b4e169837d9e9a0f0a1b3c37d0fa10b4e069885d05a6113c45a84b106ce190c45788750f4e047c1af836506c617e42b383b10db6221c36084ad21421f42227c13101a62162169c0d310ba04c425880d305a6214c30e84b1089e114624d8647098d0b4e1b38451023e0b4c31b8639098e126c3d5436789160d9c26342d385a61192228c585095617ec1b08363031613a21b3c0d306ce191c3c9849510a10d9e1b387ab092a21e21e1c0d310b90f0625586c0871f0d941b084ca8643302c2a2428789620a1a069c0d310e90c76015848881a7034c4534305913611643ba42fd83161cda0f5c2d70c6506c6255887c81a70e3c069863d0642119444340d385fa) (q (ReplayFast.packedGroup 6 0x36e21d6c3971d6d0ad61d682b5173618e45d143ad97ea2fec31e8ba087572b2c2b4856715790ad631f863b17ed062e24785bf07560eb40c582b482f315a42b38aa682570c4c15c812b0b6a08bc85d80df02f10a4e29682928d7717844d146b985960d622fac5fb0bf22fea251c3c70c1a0dc425186e8819f17442c780ce8487090c5d1458f8126025c4c2432580ee0c92205c58f0816277224fc5230be910461178c308073127c20880390819156e0f680610ab50c965c28b7d16b22e3c1d183248d6b0d1c75946b192e226642a989ac867b08644ef41898bfe0cfc19e85610aea06240118f6a8b6b0ae42da425f891a097a125c3010495090e20c827c847f08fc121423b811608ea27ec5fd09f90db6094836c81a3034431741738c8205ca353c21912e11a964ac821d1349102e2c7840a8d471a8c0f08d448d4726ec72f469b843a26fa2caca2b0b2a288234ccb9306e22de22bfc56f0afd1a1e2df8bca8d0b087c511423581aa08d22dbc64b0b6d0a5e19d82968d071d7c5024631818204a483f45f7853625f22f0c5f713590cae5f886090e721d1c19545378bc218c2047cad1011e2b520cdd0610a6e066a2dac22f01be0284095c12b0b6919ee0c880628a6f14dc226467997fe082233bc3a9193d19ce7a28f19084638ba336c03319b119962d381af146d065610482050a4e065232ac6550b42168c79246559e5e169c79346519dda108c70944e589ca1122124c05b0491163e328858f0b12289a328ca190b0e284a325c64b043208444e6464b93fe084c4e34539857203842f582930a721132318c95f043e25ba154c2a91675189e2ee8b2c847716e411d4307860e2a7a30acab104262e6a291c58f0a4517de2ee897c8beb16245c645e3a09e2f722f0c21112c9175e01885d886530ca4358424b8c1216fc04c824a8b9f0354641442988521bec313458b891213f48574579827212222adc05b02fd154e19686148a9701846344429894e10a227cc58f046504262ad810889df14c47d94235846a028c39f44af8142098a119c6270dd618320c4c2e105d208cc0c44051839e0142202c5fb078e1d44313433d86363de2028c0db067a0184028424d868e3b42124c0570029072e03b858a814302840568014826718642be401f925a178483e891b095e072c2f08249049a19b405a813306620c3430e801f2019092630e84b1093609242ce864708a213e42cc8b3f080a09e4480892506e23c0c2d582171de623ac7b2869b17ad0936126854b0cda24c47a6849309de0efc39c87410e8e1b842bc864a849b1874258849b04922064323845109f216641598b3f080a093481382790d36178c2eb8ef289df0c2418388be895f072c2f085cf125a246c25789330c8a43ac1f08b3f0616194449844af8492190c31888f8839717842fa865520fa072a168cf031e6a0e747a041cb925a13bc05a84af211e0a6448d88df0cda02d40e5892b119a0c242a941cb8cda02d4498855305a20c243328c71039623122a9c5670926182c2c2891e895f19b448d81338266238445d88d911aa0c2425582fe826713e4257832d0c4a1d2c39d81330bee154a277c24916c20cbc277892711ba247447f84f3121913be27c89291202243c48f84ef11bd19b631c89308ccb0c0c18488c28cab199412386548ccb17d42f0891b1e9a199449688f511be233c48f89310a960c1c24a85850c72182a333c4930c15193e24a864e8ccb092432ac92d11ea084c480465191ea233c4928745121117d62f085cf0bc2246c7a685f50c0a124c4968929126623d4467891f0a960ee40378b190b061b6c373860d123117d62fa892f11f224d41248631842624120bcc1790029187e7b48149218d1786496861f0c62091c2f04631922e02d431888de8c9f01bc58c464b91a622ec0378b1911b118c60a688ce8c3f187c496435d891a0e8c1ae461f922e087c47a46158b0e17de1d185f68c230c5c06e460d894a0e8c3ae45f780ee30722fac64312610a7e14f890e871b14c41c640e381c618d22f4c3711bc50926323824887a7112422683d3200a308a2f3c31b0aea140c30d45e38a7a23aa2f0cdfd122d1576167855d0599175e1b889248ba3231c48a8099120d14c62989031041106960d2891689f3161c27c45cf861a0f8449945c983c6322a0e9c49303a516ee5ab838116a5032e06580c913d910a606585dd085116de4ee821f13850b4e1698975012e266a2dac1d50ab916c63b3814484fb34845ae405180a209f22cfc3711309165633e89f08aff15ac5ce45799406247a2b8c9cd0ade28922b6cac90ace2b122aec3371fdd15661b888e885532d3c3838a9e815702ac15490208487073c1214555937e05b44e743c3878600522a9c91d1242232c18482fe861f15ac68a4243861e090c34390f68a9f1734209453f8a7e0ea22a5c5670ad623da2a3c5670ad6274229fc55d05e914ae4cb896f0b1e26a2205c9d90b0a278217fc639198100e601c840a84b304a417f41d38c7e074a127c259049d06961a281a48a53073c3f8423fa11e073c1988ecf061a08fa1bec06900290c5618b80c70c2d074e2b38ca8827307440e983a882672304481833511fd033e04a8b30816712e4059813906fa033a059c315016604ca291c58717110df67ae82e306fa07c200fcf87003d147e29584468a2f0c3453342a78036) (ReplayFast.packedGroup 6 0x154c51f438580a20f021b3c9f717062bc45bf8b7b09e62d521aec75f19aa1fcc75f435397360bf629e80a8834703540d142fb83a201a41d384648503073c7bc81e909460a0217cc05700b60e7c12442eb878e04da126c34b04990a9622c8e1a8503082421582ea84eb09d413ec14f1445025e5a48097133909d64d28247164202d41088ad684c312cc15242438962117c2284195837a06520afcf1b0b4e3c4a0aac5870bc502ce85080b301a5048e13e82431731036e2a68ebe816741f400680b31746127c5c580db20fa2d745c0823317a22e5a069d07d16f202ce10c800c80db1a8435c406b88820d9c244400da0fa048c03590a100da091c594800d003e091c1a9874f0cb61d3432c84ab0b0a2c6c581845907020ef423482610e3501b61238af9001a01b400f824702a202cc4b5821f016a2a3a059c24701a625c2036c00d048e2404036806b048e0552036c06b00da42840af80e9048e02d40598f8d056a09d410f8a8684eb0a0413a821f15090a0610f8a9682bf091c140896d016a057a140c247001a054447e415582a225c2036c06d0247091c589406d878e01ac0068247094a42842cc8123091a0e8c00f845700da17ec2c2863d06a61d2c3298cfd098a34a2091c4a5078e1064035800d048e12d400f8b0d15fa115c2c28353050210a43a68ae50cb20ce45fc842680d7091c57c400da14201b435b8247001a036c576400d848e2c4c006907d05f100361d184ab0b0a0c9c006848d01ee04ec31e8353043e0f7c3a7865b17a20ef4021806b080a047c0918155216a01e2035c00d048e2a4405a896d00d62bfa17cc585048e0be45e88af485f308cc577400d848e0be458b90a1001a036c12383d717a218dc2f885991f6a2c4c5948b1b15da0c9c37442f9848e2c0a140c24702760a041c08b0682bf087c548406d848e2ca2035c2fb068a091c1b883a306661254096811f21421c6c0628151003e2f4402882f90db61bbc1ae88e900da01ac2b085630aca135c2fd86b30b0a12ac3a5874f0ca6057c32d83c907960ef41c1838505f9135e5958b1f09363a541e3845509ad0be63a386f706a60be458f46b7848e2c2a1d5c3ab159d03ee6fc8e2f01f63b2a358cdff19663b42353ca231452159c505468592c215a44ca45478a8e27242b48a0c8ae315c4504467d92c60c3c4c844e38b4e138a32eceab034e3a0a306c2d9180d066602b8061033104de1d1848d06e204da301c1311735180679390e1081517de31b836b056902fe0038013017d17764c4814f128d156e7968eef07323c3a27cc9ab0c7e269226fc14b1401129e5d0814f02a2252a251c1cf19363de2248c1711ee910562808fbe881b091c4b4432b8c02180c00d4323867e360217fc2d7218d0be625283c708aa0e0421342d5882a077c0f08d3e853726844bb89a7132e26444c6899d06e20e042df84551dae25347864281960a091c50341f780c231b20c5ca2914161d1450e405180a2062c1238211043e2c820c5c05103160534342418b843e2692028c05113460534510824716360864140405180a20a040c582472142128a0c5c49100a20a0416a829b092201440fb828105aa1bac36b84b30c7e125c2fc811f029a285450584a50ace0e8c0c5871d00462ebc230849906de0f14520840d03da14442ad42d592ca26b44d5821912e226644c9898f03a61ce437384df0c190a0602889a50c4e42845fb41f792f20b545a4405189221874028863d0c920c8c0fb89a3029a288412383d716360cac5ef41f789220144191828103ee0a6c06d824709f107de30e86490bba129c17c863d01b6091c1eb81f715da0bfc5b245dd894e0be431e861d0bba17dc0a689cf0cba1ce43a38595044214a44df465d9916282a2fbc14d13bd177617f814d14150a064b28281048e1a9a140c22112b218f44a482810bee14a44b84281929218f40fa828104f10c8e028897905ab05344f3824704322b82028c49100a22b5a0c5c497023e28745058099078e182439c87430d8219740c58cbc8537053451441f7823e0be419185fb053608b42ee867d16461d2c3a68b1705aa1adc0fb44f997962ddc5938bdb09f22ee2028c61d0c920ad44d280510c4f053451140518c3a036c02885f116e22c842cc8bd521ea304a248c6d50922189c5a888d708c21b62313c49112f2189c0a689e68c4f2d245a3861d001a036c0288fb50be2189c5708599166e2d042c3910089231ac4248846111ae2fdc4d686eb00a2128e10c8b2889231b645f489ad0132124425186eb829a28aa251cbf300a22ca45dd8bdd0bc611542518bcc8db30c6c26e831b093619047cb86170ae62f5c00e904706e51ac636c86f10dd618f437986b1029a08dc2fbc97d0bee09ca358c63d0c3a1ac2379c63d0646285450585850d661d3c32d860d14091bc6510814d13451ac60a686b113250a064b8899916e6161c03b874f0cb60a02375ca230dbf05344d246d9801a036c02886d917d6086458d46d99f6a18742f886df0c7a1b6236fc61d0b3217c45d98b7116422f5487a91028db318742cc83230db21b7c374821916251ba62c286b307021d3c790865b0bba18345b246df84322c0a36ccbc517662dc459084f917a91b5e0a689ce8dab1b541238ad704322a5236ac9cf029a25921d2c4b721160e92366c56b13ed1b2e78a8ef5072e3ca231dce29027a))) (q (q (ReplayFast.packedGroup 6 0x2de031800b204619b467085b31f6613941ec406b81de03ac0358db480ab015404ac30d06622d8401d828080ab02540ea81d705e20bbc24c806d097e0ea424483d10492126404a82ef00da12fc17881d703aa0ea424483cd071a00ec1988b610afa131409882db06a2191431b8247003e03bc10d854d059602dc12a818b00aa33b41fe8279092e03e4083812f1a7901561e6819704f2052c10485830ebe059402a8a208437126404a82ef00da12fc17881d703aa0ea424483d1031f016402e8014812b01b43228331048e00ec0c784c50436007c600819100ba0254102820b037a06e47c2837b056e09e210dc03b06620184600419397ee43d45b8418f8662064424c83310076064c0c742078d46042c16a418f82ea3d34036864500760cc4102820b187a063c47884bf00ba164c05c808517c9064e0308c3c80db0d64198835700da0b6c162803b180101b601d833100da0d5c16d83590372081204acfb11f65024e0498095029627920c6c0350cf5062e2f886bb12ca00b4099c30f0d0901565068a2d142e08cc4f9403b8662015431b835705b600ec099835880ab0cc401d80550c8a0f841ac82db026709fc10240558076015412385db026204cc0c5414189a64052099c18d02822b6c0998054828300ec19882db05ba0b7c103819304fe0d642f684e109a6130c25f8fcf02822f641d440559e9a26947a6805506622d844d5803b0bb6091c1158948831b3d3402a833116c200ec2ed8131043606344d5822b935a0c0c311874b0e760efc4c9418d843604c41988b610076176c1158bfb0c461d2c36e823f1016063211fc33116c22b745e5856b00de125458c8bda8457086c098803b0bb608ac3a58623029624cc3bb82bd15b6038416c87f7080d08ae39d814b0d8e0cd400f87771581086e0988f4d048e00ec2ed8949031728ac0c5833116c2091c51486a70f79062e12387390e8e188450a405586622d84123803b0bb63d540c5822b169225e44f3821b047e43ac1548055080d08ae0c583311eaa18dc7d089788317091c7aa89e703160af47aa814b1211062e1988b61048e00ec2ed8f55211e0d6431b86451692062c54f8b511692176c3118fc3169d062e4f489c513d61b1c39c87470c42278a01dc33116c200ec0c58bf4831b052c498418b80760cc45b08247031a0af415d8a291262062c53f823f043a2b720c5c14b1355059622182090a8e160c0b241338296007a01dcf55031a0aec0c5833116c208ac099857d217e00ea099c22b06622d8426281328457063415d82bd0796007c12381311f22052c17b41e3829628aa0c5c22b03c63d5430283cb048e1864125814b0316273a115c18d057a007a0f1c18d079609b4123834f0c6e0af47aa82bb05320cdc86b81e3143a052c49241e3848e18142c0812d017a08ac46f8933121218240f1891e845708ac125c14b13cd08ae04a85bf04962c8c62f8c5d029608ac7eb8554880f2a0410e8ade860f0c0c183403d8c0a2d0401e8b3b0b0a199a1e5c3cb0c6e09b41238f5502623d344d68979129226642e489928797063415d84c90c321a944b24311801e018a0c6c18d1fee0b6c87e42f78d36273a0c6c3591eaa0cdc7fb82d9051e0c340c690c306220bdc31b85830afa19141e584071fbe163a203cff706220c34098840715ba15ac5e543cb866e0a3c0c683cb088311042b78f4f14d515be2b48567146511065e28a370ade29ea1e5c247066e0a3c0c683cb178a29f453d866713790f2e1238337051e063468f844112ca28e451d83cb135d11061238337051e063468f85dd0bc6270449b89b5088226da2f1c6250e961b7439d85e30f7a0efc4a945e394d6256c3278a708bbb25745368a83088229ca2c7c58f035a06cc731458f9d8e06bc72445798bfa15e2067c0cf0b1e25ca04bcb490126025a24bc4971bb6379c1ce8de4892f125c6f583971bbd125e1cd84968b1335bc6ad83991ac90ade15b8105020e3aa475f83991d690ade15b8de51bd6125e1cc8ddc856f042c6ea839b1bad058615b81608883125c037844082cb05943de4587816a262a1a1c62b06851476205851d1486161c539451d80ee161452445198a3a14647a045798bfe0ad401545658c7a26b2155c2ab0bba158c2c48939029e259a155c2ab029605443eb858913a911964fd8151128511462288565127d0ed60a7814b08ca261c4b3898301920ed22b2c15113ed158e4a0814f13050f7607c8e2887670f741d98b9e8aa7148c205814f07ba1192291c523021603fc71245239d86040470744f99c1a03e46eb42a18542297a279c267045e0b3226bc0190751038e19d80e2894b106c20e8e2c893f126c2f34353808a0d4c13c448d89be262a234c14f02a225221a9c68f029e0d4a232c2ab1311115e2ee82ab82a2052c4ff42a385560a8c5ae4451829e1142150c2ab0542294a228c14b130111062b386c5066910a62878184884f2c4c2c28b2885d710142138429029a2e4c5c082eb171510a64cf899905d6264a213ca1d14160bac50a440593462e5c0a68a2087bf297c5cd821715f10cf627c814d067a288a1eec3b3093e2bea0e6c9ff17122f141d18989092a2e5457b81cd173d0f5e5c5855317450e7e1cf8a5486532e7c57b8b8913fe148c25583a300ee0f7419443cb892e182a1e4c12f130d0e9e1778578873f298c52b8a5d1366) (ReplayFast.packedGroup 6 0xbf432e400f87960c6c140837d01a602d424d800f1f2e185c263847708f2011c03082f9010e043c06a808d039e079408b897b00a2153407740f595e627ec1928b8481df125c39a8a5912a20264525408d808e126c00784c708f20be418d861708ee021c06a810f00c212d446b828106fa034c05a81e904be125c0eb82fd0be209e4045834702463bdc1cb8f1681170eb4755408780ae016c08d808d06c9011e24d800f098e12d418d8f9711ae0df405a801f010e022c0778047005e0aec0ac820881df022c043801f0936003c26384770636185c140837d01a60adc1b282cd00ba0164046408b810e007c24d800f098e12d418d83cb11ae0a041be80d3016a08dc0f982bb005e125c07a816104fa0bf41124087803e126c00784c7096a0c6c30b83cb11ae0a041be80d3016a03c40778263010e058404582e301ea07140de8e35051d03d624b82d3019e11641a5855a8117058411b831b07960a041be80d3016a07a40e182a9092d003e46b831b05023b3c06980b5097e022c0078f6905c60bfc19c81e904be125c0eb80b301e2293404484fc801f012c25f8ecf09360c6c2fe80f501e2003c00c808901260bda07ac04b097e126c18d85fd00b6024c0f7860f01e9098e025831081eb012c02d810f012607dc15880f504c5024e1d3808902e1022e31b83cb11ae0c6c140837d01a602d438d808b003e01842a6809303da07a430781cf19da16640288267876607341cf82fd042e18ec4ea409381a601842a6849702361c6c31b88d709360d6c30d85610a960ac40eb80930b060bf436585ad0e4a1d1c13342798be21624795812f0d75099e151859507ce43820ebc5f101a626940c9812f0b12358c1ce8d78812717c417e86cb01260f9c15140939e4e38847838db10fca3caa045c71b11ae0df405a831b011606147bc81ed06b60aea045c0f701260cd40098019016a0f2c1be871b11ae12fc18d82811d9e034c30784fd0e3e022c0eb8fbd0b320aec01781b904f2125a0ebc25f08ce075a049c0b507960df438d88d704fa03dc25f831b05023b3c06985fd079e183c04982e105c607a412f849703ae06fc2ae82fd0b320896083860083af034c13181d681270f2c25f83cf01ee1c6c46b8ecf06fa02d424d831b0bfa08941d384fd03d200440498467057508961e584bf079e183c2ba80b506fa235c18d82811d9e034c1ec84db1f0e16e42a28fa7044a125c13382a8879f3b3c24d831b0bfa06140f78139176a0e9a1e5c8d706360a041be80b509360f2c209840f02d213d425f860f08fe0be47bc82ff03da007c0788599028e0d6c2a94281806a0a02078c04b01e23dbc07643cb9f2e131c24390aa871b11645cb41378fae052c09b8464870310047ea8fd286fb0c6c2ce82c516c20b8c1b2c35b03d10d4611080a8866b002c0098062861f08641d943079d9e153412f805d00b207a40b8813906da100423142f789fa07ba178c0bd1c620e9c7ba42a19d9e126c18d85fd00320f442c541e3a1b60a8426f863d03c509f613e8b9a82ab144c0aa84268597170c1e742c58c8e0d6215dc5990aa50aa604b80cf04320fb2152ca010c7a28aa151ca7504422e4a150c5650b0d0a7e4ff80c917290a6e4d2815117350a06801842906f509fe23f83d509960052002c0b50c6e00cc027909502ca1314002831302ee018c5e880d7002a0bec3208647015209fc590822115f109fe10a8b9b17020f5c50040058722133c019817f037e136426d9095009e10dc0b290e32062130c7dd8005096210dc21582ff21922eaa002c6470c820c6c01980b5000a183c2ea81ef050e13d40408170800b0c6c258803301a6001430d818106da07940fb80bb003e09e413f8b21084e2c5c2f48b0a84ff364422d8b9302a2267a13cc3ed020e364212fc1c30a99092e02e805906f908fe1c080d2819f03dc067423997d216fc5a842338456350c0ef8d68845707740f08e5a8437086c151829f122d086e15088ea841f0dc406940cb81a62b8c5ad85bb01de0e3406582a484170f3452040d18c822c94107850908960cec24d84b30af60acc58480d10c5e10bc62440d384f2034c5d941d7817a007c84a82b683ab11e426341cb93fa052c4c3419586f63f9c1bc40f38d120bfa01ec19520fa0d945a48b4f01e643ac05a8b51060e18e401e40f3832a41f41b28b49168a2d3c4bc8b4116762cdc25683a30ace0dc412f80f30db618dc373806d03962b820cacb49169e2d1424783c11676159c0e987410dc22d042ac8b3683172d245fa85bf17c1062619f81890626128c7d34109837a0822073c06705e902de25c80e680d70e443b4401780da13147a68055016e02f400f809506622d840368645048e00ec035838d04f2062c0848016831715f40c5829a802f02dc0ca80550076091c7a680bd00d609e41988b6100da16043228016832b00ec198819100b20b6c27440178662024c00b80148213017401a854d05960ada049c1d517b201a41028f851f0e042200bc38d0be2007c198800b04720de403180931f0a082c10482db002d024e0ca8093092d01ae036863700561914123803b0962130c0b283d3181e012c00c812900d505962988390816f01b42628b75061623c41988b6100da0154322803b0c6e091c26184bf180200ac17482ef03ae07541d48489016e004c025804f009a0f4c1048f8707b1)) (q (ReplayFast.packedGroup 6 0x38da0ebc14d0a6d07460b88a0102e206fc0e841d588e207520e8c3511445028e25880a30841073e3288ed6837f044c09a4171821e1c6a079c2e305ae03ca0b0d0e3055d034e29e80d282b70e74069415988b2034a09cc45501a504de1cd80d2823b0e64069411b872e034a045c38301a5020e0458082817f0c6405f40cf819e174208bc49b157502ae07b80aa81fb0d1402840f589360c52077c49b02b5032e24d8e9480030cac00040c5893a04d401887288173003c2bd40a7866a3192051c499050e0f345f68535081e3ecc00386ec8143192c2db89d4813b088410f8219145d025e22d80d281272d243268aae811b3e5c1ba86128117129471084231e5502160e7830d06620bd2041ce1d1e0e107c78b405f8a7e1222022c5470ae100de7dd8d5316d20ff42e684a106f5003e18d85fd093602d41be800f212a013c0b28391096213641b6803711ae131c00281ed0c1a07a430782e303a20e9c0b88f69031e092421f866d059e0aec00f4037801e0e4426784db212a013c767849b063617f4262842d08be117430b81390baa04747ba8062804f38346cb8ecb198a04f41a5893a801f003c18d849b098a185c01b846108be009c2de8f970ac2114c1be80d3016a0baa01bc31b0936003c2628617097a02d42fe80370812314c04640378636126c00784c50c2e12f42fe803707f20e9c1b286e308ba007c013837d016a011426e8237030e017c2464045801e00dc22e801f004e0df405a845108ae0ed44ef8219140100de2fe831b0936003c25e84c50c2e3e5c2b98307004e1584229837d016a00dc18a85c508c6020c049808b003e0214022409389360c6c00784c51f2e15cc25e85fd06da185c18380271d9e3f4c607843b074e030c141853a808b0db400f85bd01a613e41b282e303a20e9c07e818f078a114422b82ab008a04dc31d82211275022e25e846306da007c05a808b06ca07440c78352811713341a9408389360c6c00784c51f2e15cc25e85fd006e118c1b68617060e007c013837d016a073c11b83651eea303c10d835309f100de2fe831b0936003c25e84c50c2e3e5c2b983070aea00dc0e784dd03d2040c8088208806f003c041801f004e13141be80b50db200da042c10501fe3732041c31b0936131430b84bd06fa17f41b282cf03a204e4231804780ba01641e140378b32011c01b8599055604146f940478b32011c1558457020a16ac701404788ae0aac2d58ed2804f126c18d800f098a3e5c2b98617097a0a04767837d01a602d42fe824721423da40a2859905c60ce408881e906ca007c346809d1eea175c013845d030e00dc01c8ebb07323aba01cc5a30766054429540379bae3b2476585a5012d009e0788a4d0ced003e0078047004e12d47b483390b61009e023800f0062235c18d828106fa034c05a88e3004e00dc00f80390026016402680b90a9a172c04181e904aa0aec11b821b06a6022c75f40838a9a073c0f2859906a601141558e990342399201cc31b001e009c01b804711c600c40318039014e124201cc31b001e009c01b801f09360a04165804711c6235c767837d01a602d42fe8c6500320f4401c85c7054e13641d48489097e020c0e781f3012600bc15581e305a1020e01380b50636003c01b8c6507a23b3c2fe849b00320a0416580390b8e0a9c26c83a9091212fc00f804711c6235c1be80d303d20d94081809303ea08dc2f8818700be0e3411880ca80bf17c41a5814f02a23b542f08944806f00c402b80b1014600dc0b881f6804f003c02388e311ae0c6c140837d01a602d424d808508f212fc2658f970c2e0314030805702260be4050873d00fa020c0fb805105c6073c1d9805f03e60a341b380f506e23abc6b08da51d0e3b7472a802712fd031618d849b010a12fc30b800f008e238c46b837d016a007c05e825704ba3ef4049c1f30aa502160078031016a126c26380850176126c2638047001e18dc471837d016a01840898093018a08dc07740c58a9a034c1ae80b78152088436f40938a9a235c18d828106fa034c05a8b93012608dc2cc8266812717c40918b971a4a2e02042cecf09360c6c2fe8019010a162a046c0310125011e0078031016a126c2fe84b1008e0234629809385e2018a046c03100ae043413f8448808f126c25884c706360a042458181054212a2007c8d706360a041be80d3016a0f2c0078047003e023404980b7022e16641d98d731dd237bc228812f0b3d024e22d8b92811b0f2c062808d048e2f8410c8b16811b031424d800f09620f2c18d80b50bfa045c049808d00ba01640df827f074e07a208bc0470936003c25884c711ae0c6c2fe8116818b011c00f849b001e12c426388d706360a042fe80b7018a045e11b8f7907a6303c2b9836c816f034c05b8f6905c607a4233825f056d031646b8599008e007c069845b06360a041be80b5055611441b88ee88127011c00f849b001e12c426388d71d9e0df405a85fd0576012c062805d06c609fc0498447050a0d0c12240c5808e007c18d828101a6153415b40478936003c25884c70c6e0f2c46b831b05020df406980b50bfa01845e8805b00ae153413f83a7088e11240f785431f5603140878209008e03be054821504422c82046c08d12aa05344dc408d842a088458a4047873e021c1948047042e2bca043cbc5042e2bc2023c32906e2) (ReplayFast.packedGroup 6 0x3a8c6e28f491e3e1e8c7194245938e1b344ff40e781ce122204fc09f0269090e10c8ef0847b024405780b6847301140a68132819f033c05e83c11bb108c611f8a56845b13441d441338cfa04cc4b24221974205e455785690afe2f12000c4c10001039650e814b029e2612000c499012200047aa849b044218dc0724221893a08b400f8f55093603a42538451093208c426184571f923cb477785670b4604747998f3509f63c3a0b8c7d70ac503967e482b4800308b424c849d093608bc23a846d08de05c483a80e5088e088461482890bd617941388c4b0002204a11bcded020a3b0211ac451046208d41078a1d0296053c0fb42359c2603fc754423188d20262116c45f01c205c2112c0b10a9d0886236846f2002111a10cc15b02363c4210ac42f151907ee16b905683ef2614107898083e707cc6cf8da9023a36c20f9c1ef1b3a056c6d541ef823604dc6d041e383c6356c08e8d6483c704dc0ad8d5883b336bc6dd811d1b4d030e06185811f360c4c20841d7847e2e2a0c5c18b1709074612780c08393297452b858514c5062e1078b7a82e7003c215416180c215320a1c9df12e2052c4804121824207f40fc8e088243361c0fd8d88821f0cec14b829103720b3a07ac20f1df10346510814b1345028e17f8fa68133025c5c940538936190425984c70c8602641a0805314022524068810f067e05443088113003d014e25980990c82126c263864300a62f540518b8a80a712cc04c8641001e126c263864302422e6c558898b1702014c24a806f0ad6133c268814b163203d400f86e51666118434090f31725048604c86df09660264320849b0146131a089c45f01f9043e3218af913be028c59040d1801e190c30a83410c4e12cc1a08641001e126c26380a30426273a051c00f029e053400f896508be03f4109831709ba25c204cc00f0c82034411e40538c86003c558812102761904259849b1316131c5c08b8b029612541d1821300de15ac256801f15f2118422f836b172605cc34c840520960f1c66983f4807b01ac2a681430316074406982430586044c08c810f00a616040eb90f7007a072405189ad04722fa404c8df4807b16045a2803d1e5237d41f280911de9028e08c810f03ae090c2fa82c30226014c2c090f720d20af40e483030c72028c4a4899f12fa174c090832d0c1208b47a181610e720d341a786bf07e107260e489aa80a712645f683cd00a60a1a0e4c58117ce02646f58df507c6377c02d83788147090c16182bd021e046408980a30b0207245b580990b7e37d20e4c1130232043c31c80a30602047c0eb82430bea0b0c15e8299064e08b4591816108de16341a6834f07e20724361875318c62f3a0b0c119021e12c40b0844883a3062c08c810f00d6050c0eb824309620b0c08990f7057a0a6407b8f9d149e25645298a7f0c7208b40e88b2321c640bc53a41d787720984845846f004907462588421004a074453a418b80d6050c12184b10a9a0b0c08990f7057a043c08c8299169226945b88bf5045a062c8718421004a2f840e8c46f164618dc2c6418ba1ee269453c82c31692090c25882bd205e11342c0818b17c2418404c846a828701ac2a682c3022643dc0879069057a046407b814304da075c84a808303a228844d18e2d1bee04f40978d3483af09b4834868303ae04c414c80d31f3a293c52985ab04e5075e5f580d314ed050e15e814320760ee4322806d1a3907461af8a77042e087458d809515a506fe2c6817188de09a4871802482db43046ad40b7806a0de404dc4990e2d01ae08c810f037e05c402d809b00d603f405b816d022615340cd82b50c923cb46fc8e2f212a3c646bd841d079105b6007854d0336430c84a8405010605047e7837b019a0744054816d166507465578ab31552161411f8f12819b397472c811b1ca102de08c81bf013601ac07e805b02260b1c05b837906f608d428782491d8a033205bc1bf02e20464035819b005e026c163909511ae03f408980b7093208d4207824908fe03360b383de816f0e142c08ef51e52046c78a406b8136046403583a5058d01ae05b81130962015c0b8810f02323ee4871903109de2f1c134825905f201ac66840b78962026c0b881bf021e0464224844d08fe0f5417c854d0492059c03482c703b20e942f58597016e334431d81d7076502de0be819503a2255c10a896e8137015c0878119013602dc06b824903c612cc21b90e3178e033431a41e3816e035c1248119013612cc0b881bf021e112423f82f902ce33440eb83de833706540e889a4816f046408790950136235c15c8171037e02dc0cd862717350746313817c833706542a680a90442087410b819b138e06244ea419b9742066c2be818915f1066e5d281790ace0c4c7bc8af0816f15344d280b718922a342bb81950152088449d8ba1072a260205bc54d0152034c0418221130d026e15c8171037e043c0e8809b005e02dc2f8812302fa36f409e8e2c832b034c054417d8152034c5cd409b81ae092408c80570572043c0cd811300b6065425881d102e206fc017806b21c6139c22484e508de11fc13f852f0b1a059c0be863703ae0e7c1d9809b0c76056c09b8edc80d7046408782490226016c0ca805702e206fc5e3844d04d201ac17c8167086e1634267817d0c6e075c1cf83b3013618ec0ad81af0352)))) (q (q (ReplayFast.packedGroup 6 0x964fb856713fd00562a6804913dd000622f80e100020a1c8718f5880030054261845f096218dc015806901c20304000805b089e06ac012847f07aa18c406bc1830491032e7758f0d023a3ca2063c0ad05261512060c2bf007902b62a680491f1101ae0f18d6e80d3117c25880e102ee005403485810c8e117c25880690b02126c00a84330c6e00ac1b6806100b601ac7c680c1035501a622f80150c6e00ac0638b66802b117c07081be800300042c680e101ae117c25882b9089e112423f8481035602b400a844d0bca14e426a8061045e3d442a4864901960d8408b4015857208bc06f87f7025601a400a40c781c2117c25882b9089e112423f844d037e14e426a825b208616d415c85990332305c2a482e30c92157c063415d861218e41df87410e4e1b8439c86e70ace12541d18585095623a42d6811d0779039e0ae854d00920cfc7c480e70c5d05de7ac90e3205d057619081538092153209dcecb1d66047475e4133847e3c1a073c5271cd90326262809280bf039c02f40bf86160b047ab81771cea070481b40a78a4e01de053854c8083010403b8527014f01242a240778a9a0106020908b012601dc05380bf1b6e04746d640bfa11602fc088804b0192119c0998d751e22201c7314133823a20846b4866f1cb50326088801f211602fc02581f9019235d47888ec70052019429281a7020a1cbc5518df1027601f4838867f202610ec84681b7018a1fc40a140c9a116047475c84f10b56131478f40bf9d2e047474740a7812604440258da31abe3a1477888210d3e1a4c2a08e5308ce3ab405f84f080ef010484580930222012c299810300fe163c03b80a71abe394c756854103ba0d1c34a86af045202fe2d584c51dfd029e081853300fe163c025908b023a36b46b48e5b04563ae401480650a820d1c34a8697070e198c35e801f03ea01c40828675185a04b46f4805d04d60ab42ec407783da3bc46ba8db71cc6131479d834b00ee02860ce8f6880ff06e4477407783ba0d642c789c7155201dc1c34041a116010402685330e22024c050807f1b6e389c05380f700c200f40cc84c517fe09340fa826b0005029e6db8d750206398c00f815301fe37c40cb8ec680ff047403f40a1809a1c446d18d5f1c2e04f405081031ca607b40a981dd1bc2234c0cb80ff1d59028607b8061007a06645ff80a11d5901fe6d68e1f027a01fc07b8061007a06645ff8eb9014307d41358347000501fe6b4810303da396c11581af11a626bc07f81b91d7101060648093008201fc053811d1b5a35a47478e1f00ca146c05040a7822a35d46db8f11174a3a5c03285250e5e069c0cf81a11d8e41c47318253218602fc0534041808204740218db6808336b40208e8e80ff03240998d751b6e3a5c7138df1005201940fc815d00fe0d548128ba500f104ce08e8dad1ad237a47478e1f104200a4032815d00fe0bb2064cda31abe3b6c70b8e851de2019429280a1827a06a439740058722133c84a804f00663a840bf8063000a035c22f81d505f1024e0498219048604dc76d40939dce3c9408e8f08811f16847918ea51ce23c0c0bd8dc88117168479a8f2302363c0a024c04909d6018413e81c50a02140c04582c505023d34099801e81170124275805900c209f42678391037a071428385050a02140c27684c50502007c103808b036206144b281fb02960282045cac1003e1314045808f1d523bac7408347012605e45d0408f812e056414883aa8117011400f83af041e0eac0c08413011e404c0ac80c91a7901260e2835909d609f42678391037a141c28285010a0613b40cf90a9009209e4144828f052e022c7208d491b1e14940b7c3af03c200a47ed408b8482077c0b78ac10ada1a441d7808b0b3635344798d38852f39f4725817b1b350a3e30385a917422b641a482d4851308cc56083af1aa241b46b64279a1520d6413c81df03c2350213ccac115ae159c2d486b5174101261f48ac105123c1476f8eb10b520d2474480490d3a09e47804289875e352c69b8d6b02f6351a13ec4cf07220a2413e428d9e5e3c6c08d8efa851306f40e285070a0a140403083590512007c262820702160a3a13ec5030a02141c0e281bd051a06c48548261093e131413e80610502007c050820702962592146c5030a02141428381c5037a133c1c8819f00c213ac00f8289051a1314103828f012e0564566829183022b4a147cee71cbe3c246d98fff1d250a36268828f056a0d2c146840d1736084c2468af903f63d1a147cea31b8a360c73781f9068e0e1c77f428d86962ac2144ce791d723ab47248d9905aa3ffa142c34b1735026604c814f012e2872141cb9317ce18fc5f04281a0fa42840a481850c9109f67e38649030a0b5c7bb42798a4a012482c81f515d504ce099814b008909ce1ab857884e318dc261831c84db159c2534269898a089a133c15104e9098e5c8814f1435098632090a8844f0dcc1918aea8127067c1a38093044e1ab435586930b3623947c98e4c812707e46c581df048204c4049425d88ae24b210fc49d1f2a2e5c10f8bea84b32fac12c821f893a236c10f8ad284b343ac5cb41cb8396053c0a8894484af11442b5896502a2052c122425589e60b3a0abcf8d0af905360a687bd1741000e09e80030d16055a034c2b9045e01a40b382e305b6311c0868c1e849f) (q (ReplayFast.packedGroup 6 0x2f7a022c045029e088206ac0af1bd5027e04f8ebf02363aaa04fc37f023a027a05bc15f0b46168478840b382b6168c77d40b19d2e36dc1008f36815f02bc08d815b1bcd02be6ef81371bb502a66e9811b1ba9027e75481371d4d027608e811b1e5900f6258803c80df12c403b80ad0a3d01461e690a2807b12641054037801e08240c48ca6804b117c000c057000212c47da84b5096611e4236847700c200f402d84bf06b201bc0b0809f006e059c124823d03e601444c489ff17122e5409e823f013a043405780251c21027604d8b91004a04e40b64051813a014406a8ce8813f027c06b403782c201bc030803d000212fc1ac805709623ed425a84b308da0734028803706960d1c09d409d8be2064c1a583471da9021e1a58347175a355a037c0610a9a018401e8001097e0d6402d8057096212d4259847d08f611e423b806f01be3ebc04e80a91ea2021c7508c690f1a079417c84cb034633a2043c735010e003c05a842504460c4c07e839e8153037c33c833708723e9c2bd409d81be3ebc030803d06b214340a0809d02ce19e412483370b9d02767a887350152297c05a809c80df018401e8001097e0d6402d805709623ed425a84b308f211b423b800501223eec1bd8037016e08f45db81ed1f0a03f4086816719a219541d9863b026e057a002c0930b52169c78c8f2d02363be2000c061007a015c000803b1f7240c41c884ef000a037c39a81ed00de021e04e8a31042628fa037c1ed14ba29141088a368077018401e83590c6e19142a6800100ae40c4277800520fa1cd45238a8114d229bc13789be8003018402b800102ea021c24c90ef00de04c432286470a9a00ec32a857d148211fc0b4406f8002018401e80ef02c202c41a3806e8163036c75f84870b4e3b02037c16100b6021c09f800100c201bc2438fbb03da1a8c070406f82c203bc059808721de18dc02d813f176e015c0ba800100c201ac03780e1001e2e8407980b102ed03ce52a8a57136625442b38493074612b408f809280df087452a806f12a103865548aad01c228c2077c05b010e04fc5db849900020184079816101dd03ce030803d01b6121c7dd803705aa07b407e8aae81df0d1c5c48a5d172a03860d98132810f0004030803d0122036c070800f058a3e342a6806b068e021c5e28aaf00de2622043c061007a000404880db01c215341a3806b03e63e3446b82c5001e02cc0ca8ee503ee04bc0438deb1e4e04347c290e12096091479240e180c200f4000809101b6038409883590c8a153401d80ef0ca9036e75a8ea9023a036a070c091000201840b0834701c23b940d98a5e81c302440b08347000201ac03081f301ee009405980e101e6295403989f703661eca079c20f075e29640498c9702ed00960128b9081c300040b080a301220d1c03581f301661954043857d025e02d40fb40a39e4e047478540878b463c1c6f583bb021a43844fc405581c20d1c051820f178a2954043821d04122a9c7e281ec804b083c5e24001804a045c030803d00aa03cc1ac805700c200f4048854d03de0d1c00040f380aa02440308025023604dc08b803d00ae0d1c2a681ef000204c4322864700763bcc2d0809301df03cc2be403b80c200f402b85991fee00ec61c81fa8003046c09b8b8b047e0eec7798b9714be000461c865c80ab016c012811721de04fc31b8bb700c200f41a380ef029a04c402a86450c8e085c0ae823f162505764b68b0f163a2c7c0ae8b06829b046c0eb8b87130e2e545bf821d07462ab4199800f174103be077823114b504fe7ac83cd021a026a077c1370262015483e86450c8e15342cc80ef090e43242208db70a3a3cda077c599023604dc0f7851d1de5009608b805b00c2015c0ba8161068e009406f848703e605e40778bb721de04fc098805520fa1914823851d1e26056c76e413fa1de18dc06f806112a2297452a8a5701660e8c24a89b3027e047c46b8faf039205f4789411f823e12642b08a41174205341e285f90d5103be02b806100b6045c0ba8161004a037c2438179068e00f407780b501e605ca0bcc1b3034e05dc746850d0eb103ce007805b00c200f402b83591efe0c341b480f305c20bec257417380c2297405980a881df037c1db857d02ee0b1446b8a5514b23ebc0e480c1841e3b72012c11702c20d1c030803d02e607cc04980c1004a03bc119817702f20d6451840efa1863a8426784d10a2203bc22081b31db2359c78a81e107c60eaa012c34700c200f400780b521920bfc5d08f69004a04f40bf8e1d021a05ea0bfc1b3210d05ee76c8d671bce04bc0fb40c182c20d1c0b9805b00c243bc0bd81ed016302c436480c1177e05a61e882f8816312640588d0502d211fc17c417b82f2430c1128ea082f3024c11981771462191c2204177835a06cc066417380c20dbc0488fbb176e43bc0f6823312ca05cc0d68fe882e718dc51b8a33146a28c41d18647066628e2051ca591722087410b8aab01462bca08bc061007a045c095c12b1d4e121c84d8fbb1d723adc72282d503da1992095c15b0a9a3ada08bc061007a04dc08d81170a9a3aaa08bc1370122121c84d8fbb176e0b546cb81ed12ca3314086871b1eb2383409e841d1395038682980df82e60aca060c499071d02ae240847308f60bcc242806904e2131a034c2e7098a09ca024c0ab0349) (ReplayFast.packedGroup 6 0x1e00386030016099c00f4007800e01145e28603004213140208087000e008402581190076007a025c2472142166201dc007008a00842628041026202bc22b800f16110086003804b0076091c010403b800e1664850803b000d012e8458006808b001c01980df208e3ebc123833f06460114833857d0cae126c0b182db00963e2c046404b800e037c7d79047067e01142be861100662c2412386030262012a022c00701be411c7d7833f048e180c098800f016a062420a8fbf0a160114046804b82260972022d0311fc900ee8458021814e0232003c0cd004200ec06a81310722002c00f8007008a2e6c0a881311736091c7dd848701ad011606a803b0722002c00f8fbb0262115c05a813500a23e347a382950e02029405782d717b20114557814f1399011611986a3040e04dc0cb80b11e6e02fc6db40078016007c098800706f201141ff813508ae012c38d4045808a001c1bc849900220dec116850f2006002c00f8131010a01a425f80831e763c7c09b8f32808b001c1bc801106f608b4044400b800201fc22f8fe106f2134c268800b07b20022010c03b01aa04c45e2839101a21314022801f00fe045402d811100ae01845f08135004203ba022c0d500760e4406884c50262028422b80b500a23e340228f3b1e3e047477f40a180760e4406884c5097a1304098824717361c6c0f88151009625bc050831e81a300ec06a81310002007c0f9808d048e2e6c850871b02923da40a8834700963d1c171853712de14ac05081e903f2119c73d408d8002007c09880e100a2115a01dc03b0982133c06f80e3098a136c04680e9026212f406880d5178a03ac00f8115022201845f08135028a03be0cd80f481d7131425e84c1026203ac1238b9b0c3e07c40a8853681d704c45e28263015e083c77f40e98262037c01d84c1098a038c25e84db099e136404680eb056a17dc206833d1735038e098803b097a131406f84d908c2117400f80e307520064078871b01d2115c075cf8d1e8e07ac15a40e98262115c09680b51f1a011413a829f1c65038e01d808988c2007c25e84c1026202241fd8135053500ee01d903101be133c06a80e303760386000801f0262038404940e38076000400f80df0262091c5cd810302a2035e0a481ed1e8e14da01dc13101ae000400f8d91012e0564080812101c605245cd8f470075038e025801f0262115c13181351f1a087c33f8b3f096e1922070c4571f1a02ba06dc4d9099e12ec071867e81af082459040d580ee037c06a8001003e097c01781ed040e2b5a06ac0770a5a082406f8131097a13142a68061003e2c8418f80b9164a3e6427f814908ad002625e84c10012001c1d4817500d1034626c84cf1fc20dec1fb8009000e15e41d48250819b04c414240c19e6e3c6c08e8efa817f0eec58840b981ce0ad2057c045016a114413684568147138405c8276813f131c2418481029205141c08616812b007c072804d08a20aac060406984e2122426382df00d10226098857909120216093812508ad020e09884b5097e115c30980b5008901fe230800080bb091c7e5830f001901360e5823f02e1011e0888489086a00f604480f0807705444d2403991c61d9c19c8f5c80671314019403780320312019c033006e191c2158390806700dc323842b00ee15f418682770c8a121c2b084bf0066145c01185ef007604c404a80b5003e41f482382fb031e03bc22680d1010603cc0ac85a3014500de2b08023090e037c06d8001003e12fc01b83910afa00f47c688d7007209c40198faf0aae0ea42bd801909a61434023871b1ed203c419c8e00808f03842248447203a303a01ec4c50afa0acc3078181098643341e883911f1a15f432384c511ae0acc36784bf00023ebc00f80f1028a038201cc0db090611fc01984c5007a0acc2be88d70c8e3ebc02880390e363da407782e3049500e6000801f08fe114404c80e101ca0f54107818f1dca3ba40b38038807b037c2628483006612fc31b802b006e19143238517017e08ec042901b007602d402e8059003e41f40f9827f1f52035c6728142806f00cc26184c5097e18dc01580db01be02d40078649000242841c8801f006e14340f385771f7e0bec2ab804701c100de01b84c50002007c06f83910066016402e800f0c9242842b08023016a036c25f81c7009a411c07084b704fe00f4164844906d23f3438f404d83f63ef201bc0db090e131406f83910002007c019805900ba003c32490a10ac2008c05a84c3097e06e401b82351eb22904070847f07a2411c101824a806f131425f80ef01da03ac145827f088d00ce2a684c501be00041c8801f066a00cc01884170e36018c026805118ca30a40698f59006e235c3238faf01c100de38d801f01be15f413b8037208e03847aa903b01060342028c0b502ad00ce262854d090e037c1c881f300020cd400f84bf026a02bc1c980f1006601441b4806b01a6091c850907d029203a4823803904aa086c04f812b1d8501ae06a80cd020e04140358f071dca3afc0ee8fff00fe3a42069c3530d0604c40a580d312b102be2a681f3028a02bc08380f91c36384c08e8e20815f153406a80af0d0604f46e540f3839e03cc20d841d1c3103ce0da8e1081df12fc00c8089178609c2070c17108ae072c0ac823f1e0e168c78540db81be01da06bc09702b2))) (q (q (ReplayFast.packedGroup 6 0x41401885a10a4600ac6f7403181fe042c11b8e23005700c404080c51f99004e00380031fc2001400985a90b423614781802f03c20ebc1ac8ed3068e01541f58aa68027001c00980031fc2001401585a51e3e3bfc0178dc506b209341dd818a8057004c0018fe1000a3c6c77d8d7d005e37041ac8ecd00aa06f40e18e9f100e39aa00cc01900561694146402b9e3e3bfc08d8f32803316a40454013a0ea0016003803b00b6001400984c52116015a009c00500b600ec003908b00ae195431b84bf098600ac1c8909509b20db4012801f018a30a400485a1020e37c2004c1071be5001602d80031fc2001c00480930002007c002800f8026012c00b80af001e3e3412b40178c8a005c2cc400980b600ec00384c500ae131425e84c100063f8402d803b000e010402584e30b5235ec77c8f191b7e07841d7802900ca010c03a865f00ba01a45f284450012006403380371c5e04f43e189c9007e02d40f682ff03a237e202ec4c51af636fc03280750cbe19a4003847f007a38bc09e87c3139201e418284cb042e01f40c789b4806f006426281110726303c00f803718ea114201ec111086200f202dc0df072215840118003008a00ec7f0800700b616941a58f131de6046c79384c1097a017400782770aee155c0348fd30c761c6c50e820f141a27dc31c83b9141d0176003805b0b4a00ec00180451e263f84779811b1e4e12f4260834b0ac2008c019857b0afa13842ab8069013e3f4c31d8a1d041e27dc4e4806d0426275a02dc0031fc21584011804501be00cc01d8f411af63be478c809d0a3236fc26084bd00ca0eec0fe804300f619ac33890250cc21c8c369838b0832016c2bd855109c2155c2c880690c3a3f4c2f6867280b700ec0198d7b1b7e019425e84c100063f8477c802900a2158401181db001e01c42bb812f0aae37e40348115006238c201dc0031fc2001c00e803301be01142d583910b4600ea022cfbf001e412a00ec01d0082169c003401d800e169c003800b098a02cc32a400b8b56168c7a44003800e000c7c2801d02a6002c01380570b56011202bc0211e76169479b40278a1a14242ce820d0af9002e00380031f0a00740a980210016133c27680270b56169402b8f371aee3cfc0cf8cf70a1a14247798e651e7a07741f785af0d221a5c396872b07223c4c290834b031608fc6dc85df02d618e410785c080af009c00380031f0a00740a98021099e169479b8d7719ee3bcc1c88f1300a2046c1a58f2703ee04bc6f98115066a30a2013c00700063e1400e81530042002c26780451e823d1479d805d19ee0e4477c8f1900a202740138dbf003e0eec22f8111142238ba022c0070b46001c0018f85003a054c01084cf1e9233dc1c8803b9e06047479140218b4e16a42d08f40803b000c7c284cf000e13140198391012201dc009c0130ca9002e0018f85099e001c0a9800b098a00cc32a83910122004e06485a10b4e02dc08d8ef28017008400184cf09a602440228003099e134c2f684d3099e000c0a9800b0026131c02b82df05ba0b5c268842f08760db427380690012051c1d487290022018c63a801f00063e140038027054a053c0a5898a80270b5c0018f85099e001c237849b093a130400980010a1a15f400f830d06263d740f98fa7012a02f401384490b5601aa005c15300063e14003800b00b6008400e849d09820004009801f19ee14342be81e905c63d741ab803a80b7000c26784d3008b12c42f6401d812200740058f4706ae3da426984cf0006054c263804500af117c2f6404580063e1400f803b856a009e003845101ca083c78185a31df1007626884cf05ca0b9c00e81ff1f663fcc21e401d80160b8c1f9857d05ce054c00184d1000e004c7a3814109ce10bc22f843b06da0cbc13d8009003e02ec15a80fb0b4e1ac2005c4d1099e0072001c4d1099e12cc001800b044e18cc16b8027003b126c00e40278966000c267800b0c660b5c003822702a60b8c1f9857d0042004c7a387b506d63f2c1dc84d1151a085422f8009003e0de415580af01810086267839080270244002400b800e13140198641072201dc32a8001003e025c5e08be70ace0244049400380061314320800a8007000c575802100261304005d08b0015004e575800300221114113802100260cfc25985ff09a6009c005819105d20b6c177805f085e0f62013d031207e0814177843c80430cfc06e82db0321000e02980a715d610dc00584c500da09a4048824703ea133c2698007004203dc22f80610232045408885f3026a09ac0ca803b004e000c286804105063be46bd8df9027636fc1a383af00e500ee0058269099e134c22f85f304d6045409a8111023201840538aeb098a01b4048824703ea001c0ca8027000614341238061000e045409a84c500da065405380410076044c0c48238807701b40038ba1044216a42b38f311e861a1c5974027826a029c58080c3004e01041a38220800703dc13280fd070a07640018e2a80432bac21b800b098a01b413484c102ea024419f8247096617fc268801f08c60db47e4842f018a122461483a10752019c10281030da2039400f8aeb048e001c05784a708a20104249820f0a120ec413286e1030e1d040e980ce801702445758247014e000400f8017013202bc04985090afa01440658189094e03941e0814f0539) (ReplayFast.packedGroup 4 0x4e006802f098a000400f84bf000636440858107020202a40908039079a01ba006c0030932001c00980210036002c00c84bd005e01dc1ac852d004605240068f9701720c7a011c003000e002c01783590af21534084805900ee136425e80e708c2008c59f8499004e03b426b8046804f02b401680770a5a133c063824f0696048a00dc0df00ee004c0118003167e126403f801b096a05247b48339028a131c0558a4d1786011a00dc007004200a4001807f003e014406f801300462cfc02683b900da009c051832b0036155c0158031023a168c78140319e8236fc20583bb03fa0e22015c4990b561694779811b1e4e12f420180691be600f41ee4029805216ac2d18f2280533c4c2d28f188043004c0118003167e010402580df008a3ebc028904709a6140428680270bfe089c19f807f0be6007c029857d0c1a036429482cf009201340698eb68027001c00985a90041004e05380128043158400183db003a35ec6df8ef900ca07841d7802909ee0ddc03a4013800e008403b825f0a5a16a4047400b80ae00840054005893212f41fb806880070014053800301be01dc0024003800a41d400984c5000a000c7f080070002007c0178031006e16840158eb8806f3c2c0858eba806300ac01885a11d82046c75640319d86046c757402b8216)) (q (ReplayFast.packedGroup 3 0x34002816702520bbc0c7818c801b00d41bd822d0022019c3f880628013000484d84871f7607b400384c5001a195400480b7026e3cdc6db8e631aea0eec3874009801a0004243909b000e02dc0018001213601fc00f8007090e1314006865502163eec0f68137001e35dc6dc80091d9207840cb82091d3207e454a400f8b42001a006c003000200d41bd8f850c5206dc243850f04c201fc00b804b097e131400f80af001a04d47a3874904b200e416c8159021e1c64711400d839601340ac8f088003001c00684c50066000400f8013001e024a009c015014e003401784c50002007c01982090026097c0f682071529) (ReplayFast.packedGroup 2 0x18499000240c483a8391009e42540b2908b21c6009428a84cf01be12c422e83cd205e128404d80db07260dec0cf801d02aa35dc7798db91d3205bc79b4001800612640038001213600d4243807f06f6134c2678009167e002c7c28aeb0966089c31684c70be6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25827 : (runProg 6 (evenMask 217) (s25827,get4 s25827 0) p25827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h68 h72 h80 h88 h100 h102 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u72 (R u68 Z386 68) 72) 104)
  have u70 := (R u104 (R u72 (R u68 Z392 68) 72) 104)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u112 := (R (R u104 (R (R (R Z2077 u100 100) u102 102) u103 103) 104) u120 120)
  have u45 := Z2295
  have u109 := Z2296
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25827 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4356 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1167,(R (R Z5265 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2174,(R Z6034 u70 70),Z2174,Z2174⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7287,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4635 u103 103) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R (R Z5416 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2323 109),Z6368,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,Z7590,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4976 u60 60) u124 124),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1506 29),(R (R Z5547 u100 100) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),Z6648,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3733,Z7763,Z3733,Z3733⟩⟩,⟨⟨Z934,(R Z5139 u102 102),Z934,Z934⟩,⟨Z1770,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1770,Z1770⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z7029 u70 70),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4408 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1219 24),(R (R Z5300 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2205,(R Z6100 u70 70),Z2205,Z2205⟩,⟨Z3232,Z7377,Z3232,Z3232⟩⟩,⟨⟨Z488,Z4691,Z488,Z488⟩,⟨Z1419,Z5441,Z1419,Z1419⟩,⟨(R u109 Z2362 109),Z6424,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,Z7625,Z3501,Z3501⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5034 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),Z6684,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3823,Z7792,Z3823,Z3823⟩⟩,⟨⟨(R u24 Z990 24),(R Z5179 u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1871,(R (R Z5750 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u24 Z2844 24),(R Z7131 u71 71),(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4490,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,(R Z5330 u100 100),Z1322,Z1322⟩,⟨Z2231,(R Z6156 u71 71),Z2231,Z2231⟩,⟨(R u112 Z3293 112),Z7500,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z510,Z4907,Z510,Z510⟩,⟨Z1450,(R (R (R Z5478 u60 60) u102 102) u124 124),Z1450,Z1450⟩,⟨(R u112 (R u104 Z2472 104) 112),Z6518,(R u112 (R u104 Z2472 104) 112),(R u112 (R u104 Z2472 104) 112)⟩,⟨Z3591,Z7713,Z3591,Z3591⟩⟩,⟨⟨Z750,(R Z5065 u103 103),Z750,Z750⟩,⟨(R u93 Z1595 93),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2651,(R Z6949 u70 70),Z2651,Z2651⟩,⟨Z3877,Z7839,Z3877,Z3877⟩⟩,⟨⟨Z1030,Z5206,Z1030,Z1030⟩,⟨(R Z2001 u40 40),(R (R (R Z5799 u60 60) u102 102) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2967 u60 60),(R Z7163 u71 71),(R Z2967 u60 60),(R Z2967 u60 60)⟩,(R Z4215 u100 100)⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4547,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1355,Z5371,Z1355,Z1355⟩,⟨(R u112 Z2281 112),Z6232,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3373,Z7551,Z3373,Z3373⟩⟩,⟨⟨Z548,Z4935,Z548,Z548⟩,⟨(R u93 Z1489 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z6574,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3675,Z7739,Z3675,Z3675⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5093 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5668 u100 100) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2734,(R Z6997 u70 70),Z2734,Z2734⟩,Z4064⟩,⟨⟨(R u24 Z1111 24),Z5234,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2146,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2146,Z2146⟩,⟨(R Z3023 u60 60),Z7252,(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4362,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1197 u71 71) u88 88),(R (R Z5281 u102 102) u120 120),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2178,(R Z6060 u70 70),Z2178,Z2178⟩,⟨Z3181,Z7328,Z3181,Z3181⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1405,Z5420,Z1405,Z1405⟩,⟨(R u109 Z2328 109),Z6380,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,Z7594,Z3467,Z3467⟩⟩,⟨⟨Z581,(R (R Z4988 u60 60) u124 124),Z581,Z581⟩,⟨(R u29 Z1510 29),(R (R Z5555 u102 102) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),Z6658,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3739,Z7777,Z3739,Z3739⟩⟩,⟨⟨Z959,(R Z5144 u120 120),Z959,Z959⟩,⟨Z1789,(R (R Z5728 u103 103) u120 120),Z1789,Z1789⟩,⟨Z2797,(R Z7064 u71 71),Z2797,Z2797⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4418,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z5310 u60 60) u124 124),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2212,(R Z6126 u71 71),Z2212,Z2212⟩,⟨Z3242,Z7384,Z3242,Z3242⟩⟩,⟨⟨Z497,(R (R (R Z4712 u60 60) u120 120) u124 124),Z497,Z497⟩,⟨Z1427,(R Z5456 u103 103),Z1427,Z1427⟩,⟨(R u45 Z2395 45),Z6434,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3525,Z7690,Z3525,Z3525⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5044 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),Z6697,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3830,Z7820,Z3830,Z3830⟩⟩,⟨⟨(R u24 Z996 24),(R Z5189 u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5759 u100 100) u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u24 Z2855 24),(R Z7138 u71 71),(R u24 Z2855 24),(R u24 Z2855 24)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4504 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1331,Z5339,Z1331,Z1331⟩,⟨Z2237,Z6182,Z2237,Z2237⟩,⟨(R (R Z3312 u120 120) u124 124),Z7517,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨Z519,(R Z4911 u100 100),Z519,Z519⟩,⟨(R Z1462 u124 124),(R Z5486 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2490 49),Z6542,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3632,Z7719,Z3632,Z3632⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R Z5070 u60 60) u124 124),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u24 Z1624 24),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6958 u70 70),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3881,Z7845,Z3881,Z3881⟩⟩,⟨⟨Z1042,(R Z5213 u102 102),Z1042,Z1042⟩,⟨(R u45 Z2089 45),(R (R Z5813 u102 102) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2990,(R Z7169 u71 71),Z2990,Z2990⟩,Z4231⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R (R Z4579 u60 60) u100 100) u124 124),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1359,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1359,Z1359⟩,⟨(R u45 Z2306 45),Z6254,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,Z7556,Z3382,Z3382⟩⟩,⟨⟨Z557,(R Z4948 u120 120),Z557,Z557⟩,⟨(R u93 Z1493 93),Z5526,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),Z6582,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3682,Z7750,Z3682,Z3682⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5107 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5689 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2749,(R Z7004 u70 70),Z2749,Z2749⟩,Z4080⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5245,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2156,(R (R Z5851 u60 60) u124 124),Z2156,Z2156⟩,⟨Z3044,Z7260,Z3044,Z3044⟩,(R (R Z4302 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1203 24),(R Z5286 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2185,(R Z6068 u70 70),Z2185,Z2185⟩,⟨Z3198,Z7353,Z3198,Z3198⟩⟩,⟨⟨Z462,(R (R Z4662 u60 60) u124 124),Z462,Z462⟩,⟨Z1409,Z5425,Z1409,Z1409⟩,⟨(R u45 Z2336 45),Z6400,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,Z7612,Z3488,Z3488⟩⟩,⟨⟨(R u68 Z600 68),(R Z5002 u100 100),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u93 Z1530 93),(R (R Z5562 u103 103) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),Z6670,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3774,Z7782,Z3774,Z3774⟩⟩,⟨⟨Z979,(R (R Z5161 u102 102) u120 120),Z979,Z979⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5734 u120 120),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2813,(R Z7100 u71 71),Z2813,Z2813⟩,Z4146⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4444,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u93 Z1286 93),Z5316,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,(R Z6134 u71 71),Z2219,Z2219⟩,⟨Z3260,Z7390,Z3260,Z3260⟩⟩,⟨⟨Z501,(R (R Z4724 u60 60) u124 124),Z501,Z501⟩,⟨(R Z1438 u60 60),(R (R Z5461 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u112 (R u109 Z2409 109) 112),Z6448,(R u112 (R u109 Z2409 109) 112),(R u112 (R u109 Z2409 109) 112)⟩,⟨Z3564,Z7694,Z3564,Z3564⟩⟩,⟨⟨Z696,(R (R Z5054 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1581 93),Z5601,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),Z6708,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3855,Z7825,Z3855,Z3855⟩⟩,⟨⟨Z1004,Z5194,Z1004,Z1004⟩,⟨(R Z1945 u40 40),(R (R (R Z5776 u60 60) u100 100) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2921 113),(R Z7152 u71 71),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4519 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,Z5357,Z1344,Z1344⟩,⟨Z2241,Z6200,Z2241,Z2241⟩,⟨Z3321,Z7525,Z3321,Z3321⟩⟩,⟨⟨Z534,Z4921,Z534,Z534⟩,⟨(R u29 Z1469 29),(R Z5495 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2507 113),Z6550,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3642,Z7726,Z3642,Z3642⟩⟩,⟨⟨(R u16 Z789 16),Z5077,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5651 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2681,(R Z6983 u70 70),Z2681,Z2681⟩,Z3885⟩,⟨⟨(R u93 Z1076 93),Z5220,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2116 109),(R (R Z5824 u103 103) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2994 u124 124),Z7224,(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4595 u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1374,(R Z5395 u103 103),Z1374,Z1374⟩,⟨(R u109 Z2315 109),Z6270,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3388,Z7563,Z3388,Z3388⟩⟩,⟨⟨Z562,(R Z4956 u100 100),Z562,Z562⟩,⟨(R u93 Z1497 93),(R Z5533 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),Z6596,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3708,Z7754,Z3708,Z3708⟩⟩,⟨⟨Z906,(R (R Z5112 u60 60) u124 124),Z906,Z906⟩,⟨Z1723,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1723,Z1723⟩,⟨Z2757,(R Z7017 u70 70),Z2757,Z2757⟩,(R Z4106 u120 120)⟩,⟨⟨(R Z1146 u70 70),(R (R Z5255 u60 60) u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2160,(R (R Z5860 u60 60) u124 124),Z2160,Z2160⟩,⟨(R Z3048 u124 124),Z7278,(R Z3048 u124 124),(R Z3048 u124 124)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4392 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1210 24),(R Z5291 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2189,(R Z6080 u70 70),Z2189,Z2189⟩,⟨Z3208,Z7360,Z3208,Z3208⟩⟩,⟨⟨Z478,(R (R Z4682 u60 60) u124 124),Z478,Z478⟩,⟨Z1413,(R Z5434 u102 102),Z1413,Z1413⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6412,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3495,Z7619,Z3495,Z3495⟩⟩,⟨⟨(R u68 Z611 68),(R (R (R Z5018 u60 60) u100 100) u124 124),(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u93 Z1534 93),(R Z5573 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2578 49),Z6676,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3797,Z7786,Z3797,Z3797⟩⟩,⟨⟨Z985,(R (R (R Z5169 u60 60) u103 103) u124 124),Z985,Z985⟩,⟨Z1821,Z5742,Z1821,Z1821⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7123 u71 71),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1299 93),Z5325,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2224,(R Z6146 u71 71),Z2224,Z2224⟩,⟨Z3266,Z7492,Z3266,Z3266⟩⟩,⟨⟨Z506,Z4731,Z506,Z506⟩,⟨Z1442,(R (R (R Z5470 u60 60) u100 100) u124 124),Z1442,Z1442⟩,⟨(R u109 Z2421 109),Z6500,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3578,Z7700,Z3578,Z3578⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5059,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5621 u102 102) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),(R (R Z6900 u70 70) u71 71),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3873,Z7835,Z3873,Z3873⟩⟩,⟨⟨(R u68 Z1023 68),Z5201,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1950 u40 40),(R (R (R Z5786 u60 60) u100 100) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2939 113),(R Z7159 u71 71),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4203⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),(R Z4539 u120 120),(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨Z1350,Z5366,Z1350,Z1350⟩,⟨Z2251,Z6214,Z2251,Z2251⟩,⟨Z3333,Z7533,Z3333,Z3333⟩⟩,⟨⟨Z543,(R Z4929 u103 103),Z543,Z543⟩,⟨(R u93 Z1485 93),(R Z5504 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z6562,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3652,Z7735,Z3652,Z3652⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R Z5085 u60 60) u124 124),(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5656,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2714 113),(R Z6992 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4052⟩,⟨⟨(R u93 Z1088 93),(R Z5227 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2133,(R (R Z5834 u103 103) u120 120),Z2133,Z2133⟩,⟨(R Z2998 u124 124),Z7245,(R Z2998 u124 124),(R Z2998 u124 124)⟩,Z4256⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4615 u102 102),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1383,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2319 109),Z6350,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,Z7583,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z566 16),Z4965,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1501 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2529 49),Z6632,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3718,Z7758,Z3718,Z3718⟩⟩,⟨⟨Z926,(R (R Z5124 u60 60) u124 124),Z926,Z926⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5714 u60 60) u100 100) u124 124),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2782 u120 120),(R Z7025 u70 70),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4115⟩,⟨⟨(R u24 Z1154 24),(R Z5260 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2165,(R Z5871 u120 120),Z2165,Z2165⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7282,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4338 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4358 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1187,(R (R Z5273 u100 100) u120 120),Z1187,Z1187⟩,⟨Z2175,(R Z6038 u70 70),Z2175,Z2175⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7289,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4636 u103 103) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,Z5417,Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z6374,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,Z7591,Z3462,Z3462⟩⟩,⟨⟨Z575,Z4977,Z575,Z575⟩,⟨(R u29 Z1507 29),(R (R (R Z5548 u60 60) u100 100) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),Z6652,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3735,Z7765,Z3735,Z3735⟩⟩,⟨⟨Z936,(R Z5140 u103 103),Z936,Z936⟩,⟨Z1771,(R Z5724 u102 102),Z1771,Z1771⟩,⟨Z2787,(R Z7030 u70 70),Z2787,Z2787⟩,Z4126⟩⟩,⟨⟨⟨Z35,(R (R Z4410 u60 60) u124 124),Z35,Z35⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2209,(R Z6114 u71 71),Z2209,Z2209⟩,⟨Z3234,Z7378,Z3234,Z3234⟩⟩,⟨⟨Z489,(R (R (R Z4709 u60 60) u120 120) u124 124),Z489,Z489⟩,⟨Z1421,Z5443,Z1421,Z1421⟩,⟨(R u109 Z2365 109),Z6426,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3503,Z7626,Z3503,Z3503⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5036,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1557 29),(R Z5582 u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2590 49),Z6688,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3824,Z7793,Z3824,Z3824⟩⟩,⟨⟨Z991,(R (R Z5180 u60 60) u124 124),Z991,Z991⟩,⟨(R u45 Z1873 45),(R (R Z5751 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u24 Z2847 24),(R Z7132 u71 71),(R u24 Z2847 24),(R u24 Z2847 24)⟩,(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4498 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1323,(R Z5332 u103 103),Z1323,Z1323⟩,⟨Z2232,(R Z6164 u71 71),Z2232,Z2232⟩,⟨Z3294,Z7512,Z3294,Z3294⟩⟩,⟨⟨Z511,Z4908,Z511,Z511⟩,⟨Z1451,(R Z5480 u102 102),Z1451,Z1451⟩,⟨(R u112 (R u104 Z2475 104) 112),Z6532,(R u112 (R u104 Z2475 104) 112),(R u112 (R u104 Z2475 104) 112)⟩,⟨Z3596,Z7714,Z3596,Z3596⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5066,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1604,Z5632,Z1604,Z1604⟩,⟨(R Z2652 u60 60),(R Z6950 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3878,Z7841,Z3878,Z3878⟩⟩,⟨⟨(R u68 Z1031 68),Z5208,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R Z2002 u40 40),(R (R Z5803 u102 102) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,(R Z7165 u71 71),Z2978,Z2978⟩,(R Z4217 u102 102)⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z4550,(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨Z1356,Z5372,Z1356,Z1356⟩,⟨(R (R Z2292 u100 100) u124 124),Z6238,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩,⟨⟨Z551,Z4937,Z551,Z551⟩,⟨(R u93 Z1490 93),Z5521,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z6576,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3677,Z7740,Z3677,Z3677⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5098 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5676 u102 102) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2737,(R Z6999 u70 70),Z2737,Z2737⟩,Z4068⟩,⟨⟨Z1114,(R Z5239 u103 103),Z1114,Z1114⟩,⟨Z2150,(R Z5848 u120 120),Z2150,Z2150⟩,⟨Z3038,Z7253,Z3038,Z3038⟩,(R Z4274 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1198 u71 71) u88 88),(R (R (R Z5282 u60 60) u102 102) u124 124),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2182,(R Z6062 u70 70),Z2182,Z2182⟩,⟨Z3182,Z7346,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z452 65),(R Z4643 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R Z5422 u102 102),Z1406,Z1406⟩,⟨Z2329,Z6382,Z2329,Z2329⟩,⟨Z3469,Z7598,Z3469,Z3469⟩⟩,⟨⟨(R u16 Z584 16),Z4991,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1527 93),(R (R (R Z5556 u60 60) u102 102) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),Z6660,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3756,Z7778,Z3756,Z3756⟩⟩,⟨⟨Z960,(R (R Z5145 u60 60) u124 124),Z960,Z960⟩,⟨Z1791,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1791,Z1791⟩,⟨Z2801,(R Z7085 u71 71),Z2801,Z2801⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4419,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1254,(R (R Z5311 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2215,(R Z6128 u71 71),Z2215,Z2215⟩,⟨Z3244,Z7385,Z3244,Z3244⟩⟩,⟨⟨Z498,(R Z4718 u120 120),Z498,Z498⟩,⟨Z1430,Z5457,Z1430,Z1430⟩,⟨(R u45 Z2396 45),Z6436,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3545,Z7691,Z3545,Z3545⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5045,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),Z5586,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2604 113),Z6700,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3847,Z7821,Z3847,Z3847⟩⟩,⟨⟨Z998,(R (R Z5190 u60 60) u124 124),Z998,Z998⟩,⟨Z1931,(R (R (R Z5764 u100 100) u103 103) u120 120),Z1931,Z1931⟩,⟨(R u24 Z2858 24),(R Z7139 u71 71),(R u24 Z2858 24),(R u24 Z2858 24)⟩,Z4183⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4506,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1333,Z5341,Z1333,Z1333⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨Z3317,Z7521,Z3317,Z3317⟩⟩,⟨⟨Z522,(R Z4913 u103 103),Z522,Z522⟩,⟨(R Z1463 u124 124),(R Z5490 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2493 49),Z6544,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3633,Z7722,Z3633,Z3633⟩⟩,⟨⟨(R u16 Z778 16),Z5071,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R Z5648 u120 120),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6968 u70 70),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,⟨Z3882,Z7846,Z3882,Z3882⟩⟩,⟨⟨(R u29 Z1044 29),Z5216,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z2090 45),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2991,Z7181,Z2991,Z2991⟩,Z4232⟩⟩,⟨⟨⟨Z256,(R (R (R Z4580 u60 60) u100 100) u124 124),Z256,Z256⟩,⟨Z1360,(R Z5388 u102 102),Z1360,Z1360⟩,⟨(R u45 Z2312 45),Z6256,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3384,Z7557,Z3384,Z3384⟩⟩,⟨⟨Z559,(R (R Z4949 u60 60) u124 124),Z559,Z559⟩,⟨(R u93 Z1494 93),(R Z5528 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z6584,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3684,Z7751,Z3684,Z3684⟩⟩,⟨⟨Z883,Z5108,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5690 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2750,(R Z7006 u70 70),Z2750,Z2750⟩,(R Z4083 u100 100)⟩,⟨⟨(R Z1143 u88 88),Z5246,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2157,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2157,Z2157⟩,⟨Z3045,Z7272,Z3045,Z3045⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4384 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1205 24),(R (R Z5288 u103 103) u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2186,(R Z6074 u70 70),Z2186,Z2186⟩,⟨Z3205,Z7355,Z3205,Z3205⟩⟩,⟨⟨Z471,(R (R Z4663 u60 60) u124 124),Z471,Z471⟩,⟨Z1410,(R Z5427 u120 120),Z1410,Z1410⟩,⟨(R u45 Z2337 45),Z6406,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3489,Z7613,Z3489,Z3489⟩⟩,⟨⟨(R u68 Z605 68),(R Z5004 u103 103),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1531 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),Z6672,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3793,Z7783,Z3793,Z3793⟩⟩,⟨⟨Z980,(R (R (R Z5162 u60 60) u102 102) u124 124),Z980,Z980⟩,⟨(R Z1815 u100 100),(R (R Z5735 u60 60) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7106 u71 71),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z4147⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4446,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1287 93),(R Z5318 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2220,(R Z6136 u71 71),Z2220,Z2220⟩,⟨Z3261,Z7391,Z3261,Z3261⟩⟩,⟨⟨Z502,(R (R Z4726 u60 60) u124 124),Z502,Z502⟩,⟨(R Z1439 u60 60),Z5463,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u112 (R u109 Z2411 109) 112),Z6494,(R u112 (R u109 Z2411 109) 112),(R u112 (R u109 Z2411 109) 112)⟩,⟨Z3566,Z7696,Z3566,Z3566⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z5055 u60 60) u124 124),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),Z6712,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3861,Z7826,Z3861,Z3861⟩⟩,⟨⟨(R u24 Z1007 24),Z5197,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1946 u40 40),(R (R (R (R Z5783 u60 60) u100 100) u120 120) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2927 113),(R Z7153 u71 71),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4523 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,(R (R Z5360 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2242,Z6206,Z2242,Z2242⟩,⟨Z3323,Z7526,Z3323,Z3323⟩⟩,⟨⟨Z539,Z4922,Z539,Z539⟩,⟨(R u29 Z1475 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2508 113),Z6551,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3645,Z7729,Z3645,Z3645⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z5079 u102 102),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1654 u88 88),(R Z5653 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2682 49),(R Z6986 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3886⟩,⟨⟨(R u93 Z1077 93),Z5223,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2995 u124 124),Z7238,(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4607 u102 102) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1380,(R Z5396 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2316 109),Z6272,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3412,Z7578,Z3412,Z3412⟩⟩,⟨⟨Z563,(R Z4957 u102 102),Z563,Z563⟩,⟨(R u93 Z1498 93),Z5535,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),Z6598,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3710,Z7755,Z3710,Z3710⟩⟩,⟨⟨Z907,Z5116,Z907,Z907⟩,⟨Z1735,(R Z5703 u120 120),Z1735,Z1735⟩,⟨Z2769,(R Z7018 u70 70),Z2769,Z2769⟩,(R (R Z4110 u60 60) u124 124)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5256,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2161,(R (R Z5861 u60 60) u124 124),Z2161,Z2161⟩,⟨(R Z3049 u124 124),Z7279,(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4396,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1212 24),(R Z5294 u120 120),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2197,(R Z6082 u70 70),Z2197,Z2197⟩,⟨Z3209,Z7363,Z3209,Z3209⟩⟩,⟨⟨Z481,(R (R Z4683 u60 60) u124 124),Z481,Z481⟩,⟨Z1414,Z5436,Z1414,Z1414⟩,⟨(R u112 (R u109 Z2358 109) 112),Z6414,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3496,Z7621,Z3496,Z3496⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5026 u60 60) u102 102) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),Z6681,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3800,Z7787,Z3800,Z3800⟩⟩,⟨⟨Z986,Z5172,Z986,Z986⟩,⟨Z1826,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1826,Z1826⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7127 u71 71),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,Z5326,Z1304,Z1304⟩,⟨Z2225,(R Z6148 u71 71),Z2225,Z2225⟩,⟨Z3268,Z7494,Z3268,Z3268⟩⟩,⟨⟨Z507,Z4904,Z507,Z507⟩,⟨Z1444,(R (R Z5473 u102 102) u103 103),Z1444,Z1444⟩,⟨(R u109 Z2424 109),Z6508,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3581,Z7701,Z3581,Z3581⟩⟩,⟨⟨Z724,Z5062,Z724,Z724⟩,⟨(R u93 Z1592 93),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2626,(R Z6912 u70 70),Z2626,Z2626⟩,⟨Z3874,Z7836,Z3874,Z3874⟩⟩,⟨⟨Z1024,Z5202,Z1024,Z1024⟩,⟨Z1996,(R (R (R Z5787 u60 60) u100 100) u124 124),Z1996,Z1996⟩,⟨Z2942,(R Z7160 u71 71),Z2942,Z2942⟩,Z4207⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),(R (R Z4542 u60 60) u124 124),(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨Z1352,Z5367,Z1352,Z1352⟩,⟨Z2257,Z6218,Z2257,Z2257⟩,⟨Z3335,Z7534,Z3335,Z3335⟩⟩,⟨⟨Z544,Z4931,Z544,Z544⟩,⟨(R u93 Z1486 93),(R Z5505 u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z6564,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3671,Z7736,Z3671,Z3671⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5086,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5657,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2719 113),(R Z6994 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4054⟩,⟨⟨Z1095,Z5229,Z1095,Z1095⟩,⟨Z2136,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2136,Z2136⟩,⟨Z2999,Z7248,Z2999,Z2999⟩,Z4258⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4619 u102 102),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1393,(R Z5413 u120 120),Z1393,Z1393⟩,⟨(R u109 Z2320 109),Z6352,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3427,Z7584,Z3427,Z3427⟩⟩,⟨⟨Z568,(R Z4971 u103 103),Z568,Z568⟩,⟨(R u29 Z1503 29),Z5541,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2530 49),Z6636,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3719,Z7759,Z3719,Z3719⟩⟩,⟨⟨Z930,(R Z5134 u120 120),Z930,Z930⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5717 u102 102) u103 103),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7026 u70 70),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z4119⟩,⟨⟨(R u24 Z1155 24),Z5261,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2166,(R (R Z5872 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7283,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4340 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4359 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1195 u71 71) u88 88),(R (R (R Z5274 u60 60) u100 100) u124 124),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2176,(R Z6046 u70 70),Z2176,Z2176⟩,⟨Z3158,Z7314,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z5418,Z1402,Z1402⟩,⟨(R u109 Z2325 109),Z6376,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,Z7592,Z3464,Z3464⟩⟩,⟨⟨(R u16 Z577 16),Z4978,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1508 29),(R (R Z5551 u102 102) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),Z6654,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3737,Z7767,Z3737,Z3737⟩⟩,⟨⟨Z941,Z5141,Z941,Z941⟩,⟨Z1772,(R Z5725 u103 103),Z1772,Z1772⟩,⟨Z2795,(R Z7033 u70 70),Z2795,Z2795⟩,Z4128⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4411 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5308 u120 120),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2210,(R Z6118 u71 71),Z2210,Z2210⟩,⟨Z3235,Z7379,Z3235,Z3235⟩⟩,⟨⟨Z492,(R (R (R Z4710 u60 60) u120 120) u124 124),Z492,Z492⟩,⟨Z1424,Z5448,Z1424,Z1424⟩,⟨(R u45 Z2393 45),Z6428,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3505,Z7629,Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5039 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5583 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),Z6693,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3826,Z7818,Z3826,Z3826⟩⟩,⟨⟨Z993,(R (R (R Z5187 u60 60) u120 120) u124 124),Z993,Z993⟩,⟨(R u45 Z1880 45),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u24 Z2849 24),(R Z7133 u71 71),(R u24 Z2849 24),(R u24 Z2849 24)⟩,(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4502 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,(R Z5336 u120 120),Z1327,Z1327⟩,⟨Z2235,(R Z6168 u71 71),Z2235,Z2235⟩,⟨(R u112 Z3300 112),Z7513,(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨Z512,Z4909,Z512,Z512⟩,⟨Z1456,(R (R Z5484 u103 103) u120 120),Z1456,Z1456⟩,⟨(R u112 (R u104 Z2478 104) 112),Z6534,(R u112 (R u104 Z2478 104) 112),(R u112 (R u104 Z2478 104) 112)⟩,⟨Z3613,Z7716,Z3613,Z3613⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z5067,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1606,(R (R Z5635 u60 60) u124 124),Z1606,Z1606⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6952 u70 70),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨Z3879,Z7842,Z3879,Z3879⟩⟩,⟨⟨(R u68 Z1035 68),Z5209,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2083,(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),Z2083,Z2083⟩,⟨Z2979,(R Z7166 u71 71),Z2979,Z2979⟩,(R Z4219 u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4555 u100 100) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,(R Z5376 u100 100),Z1357,Z1357⟩,⟨(R u45 Z2298 45),Z6242,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3376,Z7553,Z3376,Z3376⟩⟩,⟨⟨Z554,Z4938,Z554,Z554⟩,⟨(R u93 Z1491 93),(R Z5523 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),Z6578,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3679,Z7748,Z3679,Z3679⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5099 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2746,(R Z7002 u70 70),Z2746,Z2746⟩,Z4070⟩,⟨⟨Z1128,Z5240,Z1128,Z1128⟩,⟨Z2151,(R Z5849 u120 120),Z2151,Z2151⟩,⟨Z3041,Z7258,Z3041,Z3041⟩,(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4366,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z5283 u102 102),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2183,(R Z6064 u70 70),Z2183,Z2183⟩,⟨Z3183,Z7347,Z3183,Z3183⟩⟩,⟨⟨Z455,(R Z4646 u103 103),Z455,Z455⟩,⟨Z1407,(R Z5423 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2334 45),Z6386,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3471,Z7599,Z3471,Z3471⟩⟩,⟨⟨(R u68 Z593 68),(R Z4998 u120 120),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1528 93),(R Z5558 u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),Z6662,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3763,Z7779,Z3763,Z3763⟩⟩,⟨⟨Z967,(R (R Z5153 u100 100) u120 120),Z967,Z967⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5731 u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2804,(R Z7088 u71 71),Z2804,Z2804⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),Z5312,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,(R Z6130 u71 71),Z2217,Z2217⟩,⟨Z3255,Z7386,Z3255,Z3255⟩⟩,⟨⟨Z499,(R (R Z4722 u60 60) u124 124),Z499,Z499⟩,⟨(R Z1435 u60 60),Z5458,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2397 45),Z6440,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3546,Z7692,Z3546,Z3546⟩⟩,⟨⟨Z671,(R (R (R Z5051 u60 60) u120 120) u124 124),Z671,Z671⟩,⟨(R u29 Z1569 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2605 113),Z6704,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3850,Z7822,Z3850,Z3850⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z5191 u60 60) u124 124),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1934,(R (R (R (R Z5765 u60 60) u100 100) u103 103) u124 124),Z1934,Z1934⟩,⟨(R Z2861 u40 40),(R Z7140 u71 71),(R Z2861 u40 40),(R Z2861 u40 40)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4510,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1335,Z5345,Z1335,Z1335⟩,⟨Z2239,Z6196,Z2239,Z2239⟩,⟨Z3319,Z7522,Z3319,Z3319⟩⟩,⟨⟨Z531,Z4915,Z531,Z531⟩,⟨(R Z1464 u124 124),(R (R Z5491 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2505 49),Z6546,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,Z7723,Z3635,Z3635⟩⟩,⟨⟨(R u16 Z780 16),Z5073,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1639,(R Z5649 u120 120),Z1639,Z1639⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z6970 u70 70),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,⟨Z3883,Z7848,Z3883,Z3883⟩⟩,⟨⟨Z1065,(R Z5218 u120 120),Z1065,Z1065⟩,⟨(R u109 Z2110 109),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2992,Z7182,Z2992,Z2992⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨Z265,(R Z4587 u100 100),Z265,Z265⟩,⟨Z1368,(R Z5389 u102 102),Z1368,Z1368⟩,⟨(R u109 Z2313 109),Z6258,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,Z7559,Z3385,Z3385⟩⟩,⟨⟨Z560,Z4952,Z560,Z560⟩,⟨(R u93 Z1495 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z6586,Z2522,Z2522⟩,⟨Z3688,Z7752,Z3688,Z3688⟩⟩,⟨⟨Z894,Z5109,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5694 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2751,(R Z7008 u70 70),Z2751,Z2751⟩,(R Z4087 u102 102)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),Z5247,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2158,(R Z5858 u120 120),Z2158,Z2158⟩,⟨(R Z3046 u124 124),Z7273,(R Z3046 u124 124),(R Z3046 u124 124)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4388 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1206 24),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2187,(R Z6076 u70 70),Z2187,Z2187⟩,⟨Z3206,Z7356,Z3206,Z3206⟩⟩,⟨⟨Z472,(R (R Z4664 u60 60) u124 124),Z472,Z472⟩,⟨Z1411,(R (R Z5428 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2338 45),Z6408,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,Z7614,Z3491,Z3491⟩⟩,⟨⟨(R u68 Z606 68),Z5005,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u93 Z1532 93),(R Z5568 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2575,Z6673,Z2575,Z2575⟩,⟨Z3794,Z7784,Z3794,Z3794⟩⟩,⟨⟨Z983,(R Z5163 u102 102),Z983,Z983⟩,⟨(R Z1817 u103 103),(R Z5739 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2835 u120 120),(R Z7118 u71 71),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4148⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4458 u60 60) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1292 93),(R Z5319 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2222,(R Z6142 u71 71),Z2222,Z2222⟩,⟨Z3263,Z7490,Z3263,Z3263⟩⟩,⟨⟨Z503,(R (R Z4727 u60 60) u124 124),Z503,Z503⟩,⟨Z1440,(R (R Z5464 u100 100) u102 102),Z1440,Z1440⟩,⟨(R u112 (R u109 Z2412 109) 112),Z6496,(R u112 (R u109 Z2412 109) 112),(R u112 (R u109 Z2412 109) 112)⟩,⟨Z3574,Z7698,Z3574,Z3574⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z5056,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u93 Z1583 93),(R (R Z5613 u100 100) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),(R (R Z6895 u70 70) u71 71),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3866,Z7829,Z3866,Z3866⟩⟩,⟨⟨(R u68 Z1018 68),(R Z5199 u102 102),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1947 u40 40),(R (R Z5784 u100 100) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2933 113),(R Z7154 u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4532,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,(R Z5364 u102 102),Z1348,Z1348⟩,⟨Z2244,Z6210,Z2244,Z2244⟩,⟨Z3325,Z7527,Z3325,Z3325⟩⟩,⟨⟨Z541,Z4923,Z541,Z541⟩,⟨(R u29 Z1483 29),Z5497,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2509 113),Z6554,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3647,Z7732,Z3647,Z3647⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z5081,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R Z1655 u80 80),(R Z5654 u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2708 113),(R Z6987 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3902⟩,⟨⟨(R u93 Z1082 93),Z5224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2996 u124 124),Z7239,(R Z2996 u124 124),(R Z2996 u124 124)⟩,Z4251⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z4611 u60 60) u102 102) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1381,(R (R Z5400 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u109 Z2317 109),Z6274,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,Z7581,Z3417,Z3417⟩⟩,⟨⟨Z564,(R (R Z4963 u60 60) u124 124),Z564,Z564⟩,⟨(R u93 Z1499 93),Z5536,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),Z6600,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3712,Z7756,Z3712,Z3712⟩⟩,⟨⟨Z908,Z5121,Z908,Z908⟩,⟨Z1736,(R Z5704 u120 120),Z1736,Z1736⟩,⟨Z2778,(R Z7022 u70 70),Z2778,Z2778⟩,(R (R Z4111 u60 60) u124 124)⟩,⟨⟨Z1148,(R Z5258 u100 100),Z1148,Z1148⟩,⟨Z2162,(R (R (R Z5869 u60 60) u120 120) u124 124),Z2162,Z2162⟩,⟨(R Z3050 u124 124),Z7280,(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4399,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1214 24),(R (R Z5295 u60 60) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2198,(R Z6086 u70 70),Z2198,Z2198⟩,⟨Z3211,Z7364,Z3211,Z3211⟩⟩,⟨⟨Z483,(R (R Z4684 u60 60) u124 124),Z483,Z483⟩,⟨Z1416,(R Z5439 u120 120),Z1416,Z1416⟩,⟨(R u112 (R u109 Z2359 109) 112),Z6416,(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3498,Z7622,Z3498,Z3498⟩⟩,⟨⟨Z618,(R (R Z5032 u103 103) u120 120),Z618,Z618⟩,⟨(R u93 Z1536 93),Z5575,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2587 49),Z6682,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3813,Z7789,Z3813,Z3813⟩⟩,⟨⟨Z988,(R Z5174 u120 120),Z988,Z988⟩,⟨Z1832,(R Z5748 u120 120),Z1832,Z1832⟩,⟨(R Z2839 u103 103),(R Z7128 u71 71),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨Z1307,Z5328,Z1307,Z1307⟩,⟨Z2229,(R Z6150 u71 71),Z2229,Z2229⟩,⟨Z3273,Z7495,Z3273,Z3273⟩⟩,⟨⟨Z508,Z4905,Z508,Z508⟩,⟨Z1445,(R Z5474 u102 102),Z1445,Z1445⟩,⟨(R u112 (R u104 Z2466 104) 112),Z6510,(R u112 (R u104 Z2466 104) 112),(R u112 (R u104 Z2466 104) 112)⟩,⟨Z3585,Z7704,Z3585,Z3585⟩⟩,⟨⟨(R u16 Z729 16),(R Z5063 u100 100),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1593 93),(R Z5623 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2647,(R Z6925 u70 70),Z2647,Z2647⟩,⟨Z3875,Z7837,Z3875,Z3875⟩⟩,⟨⟨(R u68 Z1025 68),(R Z5204 u120 120),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R Z1998 u40 40),(R (R (R Z5792 u102 102) u103 103) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2946,(R Z7161 u71 71),Z2946,Z2946⟩,Z4210⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),(R (R Z4543 u60 60) u124 124),(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨Z1353,(R Z5369 u120 120),Z1353,Z1353⟩,⟨(R u112 Z2269 112),Z6222,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3337,Z7546,Z3337,Z3337⟩⟩,⟨⟨Z545,(R Z4933 u120 120),Z545,Z545⟩,⟨(R u93 Z1487 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),Z6566,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3672,Z7737,Z3672,Z3672⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5087,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R (R Z5660 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2726 113),(R Z6995 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4056⟩,⟨⟨(R u24 Z1107 24),(R Z5231 u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2144,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2144,Z2144⟩,⟨Z3018,Z7250,Z3018,Z3018⟩,Z4260⟩⟩,⟨⟨⟨Z406,(R Z4627 u103 103),Z406,Z406⟩,⟨Z1394,(R Z5414 u120 120),Z1394,Z1394⟩,⟨(R u109 Z2321 109),Z6362,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,Z7587,Z3455,Z3455⟩⟩,⟨⟨Z569,Z4973,Z569,Z569⟩,⟨(R u29 Z1504 29),(R (R Z5542 u100 100) u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),Z6637,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3721,Z7761,Z3721,Z3721⟩⟩,⟨⟨Z932,(R (R Z5135 u60 60) u124 124),Z932,Z932⟩,⟨(R Z1762 u100 100),(R Z5718 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z7027 u70 70),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z4122⟩,⟨⟨(R u24 Z1158 24),Z5262,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2170,Z5935,Z2170,Z2170⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7285,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4360 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),(R (R Z5277 u102 102) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2177,(R Z6050 u70 70),Z2177,Z2177⟩,⟨Z3169,Z7326,Z3169,Z3169⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5419,Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z6378,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z7593,Z3465,Z3465⟩⟩,⟨⟨(R u16 Z578 16),Z4980,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1509 29),(R Z5553 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),Z6656,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3738,Z7776,Z3738,Z3738⟩⟩,⟨⟨Z958,Z5142,Z958,Z958⟩,⟨Z1788,(R Z5726 u103 103),Z1788,Z1788⟩,⟨Z2796,(R Z7055 u71 71),Z2796,Z2796⟩,Z4131⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4415,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5309 u120 120),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2211,(R Z6120 u71 71),Z2211,Z2211⟩,⟨Z3237,Z7383,Z3237,Z3237⟩⟩,⟨⟨Z495,(R (R (R Z4711 u60 60) u120 120) u124 124),Z495,Z495⟩,⟨Z1425,(R Z5455 u102 102),Z1425,Z1425⟩,⟨(R u45 Z2394 45),Z6430,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3506,Z7688,Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5043 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),Z6696,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3829,Z7819,Z3829,Z3829⟩⟩,⟨⟨(R u24 Z994 24),(R Z5188 u120 120),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u109 Z1917 109),(R (R (R (R Z5758 u60 60) u100 100) u102 102) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u24 Z2853 24),(R Z7134 u71 71),(R u24 Z2853 24),(R u24 Z2853 24)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4503 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1330,(R (R Z5337 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2236,Z6178,Z2236,Z2236⟩,⟨(R u112 Z3306 112),Z7516,(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨Z518,Z4910,Z518,Z518⟩,⟨(R Z1461 u124 124),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u112 (R Z2484 u80 80) 112),Z6536,(R u112 (R Z2484 u80 80) 112),(R u112 (R Z2484 u80 80) 112)⟩,⟨Z3620,Z7718,Z3620,Z3620⟩⟩,⟨⟨(R Z773 u80 80),(R Z5069 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z5640 u60 60) u124 124),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6956 u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3880,Z7844,Z3880,Z3880⟩⟩,⟨⟨(R Z1037 u88 88),Z5211,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z5812 u102 102) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R Z7168 u71 71),Z2989,Z2989⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z4578 u60 60) u100 100) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1358,(R (R (R Z5379 u60 60) u100 100) u124 124),Z1358,Z1358⟩,⟨(R u45 Z2299 45),Z6250,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3378,Z7555,Z3378,Z3378⟩⟩,⟨⟨Z556,Z4941,Z556,Z556⟩,⟨(R u93 Z1492 93),(R Z5524 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),Z6580,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3680,Z7749,Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5104,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5683 u103 103) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2748,(R Z7003 u70 70),Z2748,Z2748⟩,Z4078⟩,⟨⟨Z1139,(R (R Z5244 u60 60) u124 124),Z1139,Z1139⟩,⟨Z2152,(R (R Z5850 u60 60) u124 124),Z2152,Z2152⟩,⟨Z3043,Z7259,Z3043,Z3043⟩,(R Z4298 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1202 24),(R Z5284 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2184,(R Z6066 u70 70),Z2184,Z2184⟩,⟨Z3195,Z7349,Z3195,Z3195⟩⟩,⟨⟨Z459,(R Z4647 u103 103),Z459,Z459⟩,⟨Z1408,Z5424,Z1408,Z1408⟩,⟨(R u45 Z2335 45),Z6396,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3472,Z7600,Z3472,Z3472⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4999 u60 60) u124 124),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1529 93),(R Z5560 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),Z6668,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3773,Z7781,Z3773,Z3773⟩⟩,⟨⟨Z969,(R (R (R Z5154 u60 60) u100 100) u124 124),Z969,Z969⟩,⟨(R (R Z1813 u100 100) u103 103),Z5732,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2807,(R Z7094 u71 71),Z2807,Z2807⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4438 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z5313,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2218,(R Z6132 u71 71),Z2218,Z2218⟩,⟨Z3258,Z7387,Z3258,Z3258⟩⟩,⟨⟨Z500,(R (R Z4723 u60 60) u124 124),Z500,Z500⟩,⟨(R Z1437 u60 60),(R Z5460 u120 120),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2398 45),Z6444,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3547,Z7693,Z3547,Z3547⟩⟩,⟨⟨(R u16 Z682 16),(R Z5053 u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1580 93),(R Z5599 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),Z6706,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3854,Z7823,Z3854,Z3854⟩⟩,⟨⟨(R u24 Z1002 24),Z5193,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1943,(R (R (R Z5771 u60 60) u100 100) u124 124),Z1943,Z1943⟩,⟨(R u49 Z2895 49),(R Z7142 u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4187⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4511,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1341,(R (R Z5349 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2240,Z6198,Z2240,Z2240⟩,⟨Z3320,Z7524,Z3320,Z3320⟩⟩,⟨⟨Z533,(R (R Z4918 u60 60) u124 124),Z533,Z533⟩,⟨(R Z1465 u124 124),Z5492,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3639,Z7725,Z3639,Z3639⟩⟩,⟨⟨(R u16 Z783 16),Z5074,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1645,(R (R Z5650 u60 60) u124 124),Z1645,Z1645⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z6982 u70 70),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,⟨Z3884,Z7851,Z3884,Z3884⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2115 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2993 u124 124),Z7210,(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z4591 u102 102) u103 103),Z267,Z267⟩,⟨Z1369,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z6260,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3386,Z7560,Z3386,Z3386⟩⟩,⟨⟨Z561,Z4953,Z561,Z561⟩,⟨(R u93 Z1496 93),(R Z5532 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),Z6588,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3707,Z7753,Z3707,Z3707⟩⟩,⟨⟨Z905,(R Z5111 u120 120),Z905,Z905⟩,⟨Z1712,(R (R Z5695 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2754,(R Z7016 u70 70),Z2754,Z2754⟩,Z4100⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z5254 u120 120),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2159,(R Z5859 u120 120),Z2159,Z2159⟩,⟨(R Z3047 u124 124),Z7274,(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4391 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1208 24),(R Z5290 u103 103),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2188,(R Z6078 u70 70),Z2188,Z2188⟩,⟨Z3207,Z7357,Z3207,Z3207⟩⟩,⟨⟨Z475,Z4667,Z475,Z475⟩,⟨Z1412,Z5429,Z1412,Z1412⟩,⟨(R u45 Z2339 45),Z6410,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3493,Z7618,Z3493,Z3493⟩⟩,⟨⟨Z607,(R (R Z5009 u60 60) u124 124),Z607,Z607⟩,⟨(R u93 Z1533 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2577 49),Z6674,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3795,Z7785,Z3795,Z3795⟩⟩,⟨⟨Z984,(R (R Z5168 u103 103) u120 120),Z984,Z984⟩,⟨Z1820,(R (R Z5740 u60 60) u124 124),Z1820,Z1820⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7122 u71 71),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4151 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4460 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1293 93),(R Z5323 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,(R Z6144 u71 71),Z2223,Z2223⟩,⟨Z3264,Z7491,Z3264,Z3264⟩⟩,⟨⟨Z504,(R (R Z4728 u60 60) u124 124),Z504,Z504⟩,⟨Z1441,(R (R Z5469 u100 100) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2420 109),Z6498,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3575,Z7699,Z3575,Z3575⟩⟩,⟨⟨(R Z720 u80 80),Z5057,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z5614 u60 60) u100 100) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),(R (R Z6898 u70 70) u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3868,Z7833,Z3868,Z3868⟩⟩,⟨⟨Z1019,(R Z5200 u103 103),Z1019,Z1019⟩,⟨(R Z1948 u40 40),(R (R Z5785 u100 100) u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2934 113),(R Z7158 u71 71),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4202⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R Z4538 u120 120),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1349,(R Z5365 u103 103),Z1349,Z1349⟩,⟨Z2246,Z6212,Z2246,Z2246⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩,⟨⟨Z542,(R Z4927 u100 100),Z542,Z542⟩,⟨(R u93 Z1484 93),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),Z6556,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3649,Z7734,Z3649,Z3649⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R Z5084 u120 120),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5655 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2713 113),(R Z6991 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4050⟩,⟨⟨(R u93 Z1083 93),(R Z5226 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2997,Z7242,Z2997,Z2997⟩,Z4254⟩⟩,⟨⟨⟨Z320,(R (R (R Z4612 u60 60) u102 102) u124 124),Z320,Z320⟩,⟨Z1382,(R (R Z5405 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u109 Z2318 109),Z6292,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z7582,Z3422,Z3422⟩⟩,⟨⟨Z565,Z4964,Z565,Z565⟩,⟨Z1500,(R Z5538 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2528 49),Z6630,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3716,Z7757,Z3716,Z3716⟩⟩,⟨⟨Z920,(R Z5123 u120 120),Z920,Z920⟩,⟨Z1737,(R (R Z5705 u60 60) u124 124),Z1737,Z1737⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z7023 u70 70),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,(R (R Z4112 u60 60) u124 124)⟩,⟨⟨(R u24 Z1149 24),(R Z5259 u102 102),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2164,(R (R (R Z5870 u60 60) u120 120) u124 124),Z2164,Z2164⟩,⟨Z3051,Z7281,Z3051,Z3051⟩,(R Z4336 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4406 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1216 24),(R Z5299 u120 120),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2199,(R Z6090 u70 70),Z2199,Z2199⟩,⟨Z3216,Z7365,Z3216,Z3216⟩⟩,⟨⟨Z486,Z4687,Z486,Z486⟩,⟨Z1418,(R (R Z5440 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2361 109),Z6422,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,Z7623,Z3500,Z3500⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨(R u49 Z2588 49),Z6683,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3817,Z7790,Z3817,Z3817⟩⟩,⟨⟨Z989,(R (R Z5175 u60 60) u124 124),Z989,Z989⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z5749 u120 120),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2841,(R Z7130 u71 71),Z2841,Z2841⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4475 u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1321,Z5329,Z1321,Z1321⟩,⟨Z2230,(R Z6154 u71 71),Z2230,Z2230⟩,⟨Z3279,Z7497,Z3279,Z3279⟩⟩,⟨⟨Z509,Z4906,Z509,Z509⟩,⟨Z1447,(R Z5475 u102 102),Z1447,Z1447⟩,⟨(R u112 (R u104 Z2469 104) 112),Z6512,(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3589,Z7712,Z3589,Z3589⟩⟩,⟨⟨(R u16 Z733 16),(R Z5064 u102 102),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u93 Z1594 93),(R (R Z5628 u103 103) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2650 u60 60),(R Z6948 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3876,Z7838,Z3876,Z3876⟩⟩,⟨⟨(R u68 Z1029 68),(R (R Z5205 u60 60) u124 124),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z1999 u40 40),(R (R Z5798 u102 102) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2965,(R Z7162 u71 71),Z2965,Z2965⟩,Z4212⟩⟩,⟨⟨⟨(R u68 Z181 68),(R (R Z4544 u60 60) u124 124),(R u68 Z181 68),(R u68 Z181 68)⟩,⟨Z1354,(R (R Z5370 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u112 Z2275 112),Z6224,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3372,Z7547,Z3372,Z3372⟩⟩,⟨⟨Z546,(R (R Z4934 u60 60) u124 124),Z546,Z546⟩,⟨(R u93 Z1488 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z6568,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3674,Z7738,Z3674,Z3674⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5088,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5666 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2731,(R Z6996 u70 70),Z2731,Z2731⟩,Z4060⟩,⟨⟨(R u24 Z1108 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2145,(R (R Z5840 u60 60) u124 124),Z2145,Z2145⟩,⟨(R Z3020 u60 60),Z7251,(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4270⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z4634 u103 103) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,(R (R Z5415 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2322 109),Z6366,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7588,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z571 16),(R Z4975 u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1505 29),(R Z5545 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),Z6640,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3722,Z7762,Z3722,Z3722⟩⟩,⟨⟨Z933,(R Z5138 u100 100),Z933,Z933⟩,⟨Z1765,(R Z5719 u102 102),Z1765,Z1765⟩,⟨(R Z2785 u102 102),(R Z7028 u70 70),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z4123⟩,⟨⟨Z1164,(R Z5264 u120 120),Z1164,Z1164⟩,⟨Z2171,(R (R Z6030 u70 70) u71 71),Z2171,Z2171⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7286,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4354 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25827 ok25827)
