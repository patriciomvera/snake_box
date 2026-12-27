import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 1062977062656868432) (lf 57349)) (node (lf 127005875314855) (lf 954868679756505152) (lf 127005875314855) (lf 127005875314855)) (node (lf 614467) (lf 8265060178308352278580) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1130538762775740532) (lf 1990885) (lf 1990885))) (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 94569274638376) (lf 130303739125925) (lf 130303739125925)) (node (lf 12175328511995280900106) (lf 137998105182220) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943787) (lf 6051207674188580175886) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722761) (lf 3506559) (lf 9597722761) (lf 9597722761)) (node (lf 134702322458773) (lf 117661435084876) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 137999715713060) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 140747555258390) (lf 16443416757) (lf 16443416757))) (node (node (lf 10478164998020038606868) (lf 1144021518205829148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 7084360464600666636328) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1130531062973005892) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 972868784883367974) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1138823) (lf 3260709) (lf 9076897092324469669996) (lf 1138823)) (node (lf 3825541159) (lf 954875284275494988) (lf 3825541159) (lf 3825541159)) (node (lf 125907840344261) (lf 9372081014206750490710) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 882780298453483528) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449468943) (lf 109962706092076) (lf 7449468943) (lf 7449468943)) (node (lf 130306960629957) (lf 1130504671069667342) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 140747018387470) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 29139004465157) (lf 11678277678) (lf 29139004465157) (lf 29139004465157)) (node (lf 93694038668630720082395158) (lf 8264852999531353325596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 140748495478820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 828752496087728164) (lf 17114783975) (lf 17114783975))) (node (node (lf 8191210140077751713934) (lf 1135014319085289502) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 7896107275837910876200) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 129752774836294) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 140749837041720) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 1135024762163740739) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 85221278531592) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1153051256106614792) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 3457381) (lf 11610988677) (lf 11610988677)) (node (lf 368681) (lf 139649654702126) (lf 368681) (lf 368681)) (node (lf 53331750395977) (lf 137998641971220) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983726) (lf 6789140490831622602772) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087519248516) (lf 13423370312) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651826838) (lf 7527172387765978988572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054346977364) (lf 1130537658029604902) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17249001657) (lf 1062939679261245476) (lf 17249001657) (lf 17249001657))) (node (node (lf 1466531) (lf 1008898686447255592) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 138004547862608) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 1098986069003206724) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 123155772080156) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 140754333794312) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 1153022669072302092) (lf 16577847527) (lf 16577847527))) (node (node (lf 1215997190170861578) (lf 3309943) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 64324987412501) (lf 138550679928886) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 85222218055702) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 9003056024455457079316) (lf 2007157) (lf 2007157))) (node (node (lf 819742003734659206) (lf 16912769148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639145) (lf 6641602578033813061672) (lf 12416639145) (lf 12416639145)) (node (lf 778315) (lf 1130534360702631992) (lf 778315) (lf 778315)) (node (lf 1153056760913395896) (lf 9003056033251550101540) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 6641602578041397330052) (lf 963865983540813870) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 7379517380278345973806) (lf 12819292319) (lf 12819292319)) (node (lf 17248821469) (lf 1071984265065775208) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 134148203872326) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3440925) (lf 1099008059235991632) (lf 90119)) (node (lf 127005338427527) (lf 1144019866924638272) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 9371909859828724056118) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 666607516339306504) (lf 1990887) (lf 1990887))) (node (node (lf 9740205152082650513412) (lf 3473749) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1062952877763674276) (lf 105564391079976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1925323) (lf 1130531059214909452) (lf 1925323) (lf 1925323)) (node (lf 8389501029) (lf 738668408912248846) (lf 8389501029) (lf 8389501029))) (node (node (lf 9530605704) (lf 13087506460) (lf 9530605704) (lf 9530605704)) (node (lf 9002839869819446395028) (lf 117661971955796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 137999715794980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 9076861016248450646038) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12684861589) (lf 783713201077731358) (lf 12684861589) (lf 12684861589)) (node (lf 1466539) (lf 8264952085320225423400) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 1130537660042870852) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131196) (lf 9076861025044543668262) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 1135019264605519939) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840311429) (lf 698136016694919176) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 1153029265873731592) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932933) (lf 3318163) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971431) (lf 123156845821996) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062962225558880396) (lf 1062934733740933134) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135037413527748780) (lf 9002983963562884136974) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10182981059645083369476) (lf 12080930868) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 7379454319987958022172) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 882796796832153638) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 9076626836764408348708) (lf 16577781943) (lf 16577781943))) (node (node (lf 1843359) (lf 783718705078321192) (lf 1843359) (lf 1843359)) (node (lf 8389107757) (lf 7822338313941447966760) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 134150821412934) (lf 14832738461) (lf 14832738461)) (node (lf 9408965512754617893054) (lf 9076861034940148318264) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 1144052856904466556) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852103) (lf 972862740790706184) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 666609716033650700) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758734477) (lf 3309929) (lf 13758734477) (lf 13758734477)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1130531059751780372) (lf 5839167571) (lf 5839167571)) (node (lf 909393) (lf 8707601874500905631764) (lf 909393) (lf 909393))) (node (node (lf 47830836371463) (lf 13691805772) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772813353) (lf 9298122869240100470812) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509781) (lf 140754334040102) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248985321) (lf 972867685371740196) (lf 17248985321) (lf 17248985321))) (node (node (lf 88253503491431971867082756) (lf 819749701120606252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 7527136367765052981292) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 17181139024) (lf 2089183) (lf 2089183)) (node (lf 3285391) (lf 9002983993249698086980) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 94568603549726) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 698140415009931276) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282128667113555558440) (lf 972854491232124940) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171595) (lf 3219847) (lf 1171595) (lf 1171595)) (node (lf 64324987297813) (lf 116561118134336) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1130533258909286422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781667380) (lf 6125057705276382412822) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 963870386419851398) (lf 17046986878) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526441) (lf 7822194198753371848744) (lf 12953526441) (lf 12953526441)) (node (lf 1810643) (lf 1130538758749208632) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 1153051257985663012) (lf 2056315) (lf 2056315))) (node (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 9371810776238875213870) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 1108013062084804712) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 140751984590918) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3359007) (lf 140753998102608) (lf 548875)) (node (lf 8486285992611741450374) (lf 954873085252239432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412128261) (lf 9298059838636526469184) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 738665111048454152) (lf 1925315) (lf 1925315))) (node (node (lf 13490004103) (lf 3424599) (lf 13490004103) (lf 13490004103)) (node (lf 1062952877763625100) (lf 117659019165736) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 1130534357749841932) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 9002749776382260445198) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 11274616867) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508531) (lf 123159664394326) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106587159) (lf 1044925281758674980) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975260727) (lf 747687702794911780) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8117414155484147122316) (lf 878307491057238046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 7896026211044618059816) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 140750642700356) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 8560172056890246201400) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 1144026468625399884) (lf 7046766629) (lf 7046766629)) (node (lf 8412670170696942895236) (lf 738675560167014408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 140746615734280) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 3473761) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071961176664260774) (lf 100067235512366) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16040681615) (lf 1130485979774369812) (lf 16040681615) (lf 16040681615)) (node (lf 8523735087) (lf 1153052356020912142) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339626117) (lf 12214362166) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 9371702679952213475356) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 91269867634726) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310192311) (lf 7969876235535350530084) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 123158188507292) (lf 810740296400142376) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559197) (lf 9298113868637915480104) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 17181139014) (lf 6510338135) (lf 6510338135)) (node (lf 17249067233) (lf 1153055657374416952) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 95667980976156) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 1062934733338279944) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 7231862344203410636812) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 3178869) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1130537656821645332) (lf 16309215443) (lf 16309215443)) (node (lf 860241) (lf 9076545763175022510100) (lf 860241) (lf 860241))) (node (node (lf 10256777044239291965446) (lf 14362001443) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1405154423445291048) (lf 7379481342685233922078) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14564384969) (lf 138001057890360) (lf 14564384969) (lf 14564384969)) (node (lf 16443580601) (lf 1098968476817162276) (lf 16443580601) (lf 16443580601))) (node (node (lf 88255274414894044026257412) (lf 954857684640227372) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 7822320301741961707564) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 1062968269717995608) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3350935) (lf 9076843027138708570180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 4764917767) (lf 4764917767)) (node (lf 3020251173) (lf 105563719991326) (lf 3020251173) (lf 3020251173)) (node (lf 127557845983428) (lf 747682759690207244) (lf 127557845983428) (lf 127557845983428)) (node (lf 15638241449) (lf 140746884251660) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745353871) (lf 3441021) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740181) (lf 139650862661696) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 140747555692566) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 738672807629848598) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286299) (lf 756694358065217564) (lf 1286299) (lf 1286299)) (node (lf 1007679) (lf 6641611585233067819048) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 138001863196740) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 1153022670817132582) (lf 2089211) (lf 2089211))) (node (node (lf 88858040197222780681601030) (lf 963869282075697204) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575609) (lf 9298167915131978907694) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 1099008061853302892) (lf 843843) (lf 843843)) (node (lf 3244301) (lf 1108015258624950342) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1153055659521900632) (lf 1138821)) (node (lf 2751782949) (lf 1135017065582231619) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 9298113881832055013440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 8560036922513145774088) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812293645844612) (lf 3211609) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468971) (lf 95669054717996) (lf 7449468971) (lf 7449468971)) (node (lf 100344827939109294114947140) (lf 1130485979371716622) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 1153012773601722382) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 139653010145376) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 1071946881670430756) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798700558169410289718) (lf 9002758795676143108132) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10671546511) (lf 954870333990141982) (lf 10671546511) (lf 10671546511)) (node (lf 4362575925) (lf 7379562412976084877352) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 118757658394694) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 1044936275599605816) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 3825541129) (lf 1144030862041055299) (lf 3825541129) (lf 3825541129)) (node (lf 12027736542807803314182) (lf 828747552714588168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 8560262102494514708488) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988683) (lf 3162467) (lf 11610988683) (lf 11610988683)) (node (lf 4362461229) (lf 116559910174766) (lf 4362461229) (lf 4362461229)) (node (lf 15973564558) (lf 828747553519894548) (lf 15973564558) (lf 15973564558)) (node (lf 17114718439) (lf 6789077440436839301140) (lf 17114718439) (lf 17114718439))) (node (node (lf 954848892909928580) (lf 12885450816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1062940781927301158) (lf 1777753) (lf 1777753)) (node (lf 16577896665) (lf 1153029267752779812) (lf 16577896665) (lf 16577896665))) (node (node (lf 417827) (lf 918826688060915747) (lf 417827) (lf 417827)) (node (lf 16980091061) (lf 8264925065921484406828) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 138003205521488) (lf 6376054815) (lf 6376054815)) (node (lf 17248821441) (lf 140750642266180) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 109961632350236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 1098963530357309448) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118569510) (lf 8560027917512914272268) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 25840603750407) (lf 3309941) (lf 25840603750407) (lf 25840603750407)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1130493676490096662) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 882786895523250196) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 15033172003) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974313) (lf 7896071241543333707806) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272265) (lf 1130531062167699512) (lf 15101272265) (lf 15101272265)) (node (lf 17248755897) (lf 9076770951952484466724) (lf 17248755897) (lf 17248755897))) (node (node (lf 99517145063557) (lf 1144021519279570988) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 9371954890327439704108) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401323098192) (lf 140751985139800) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3482023) (lf 1153052359644790852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 117658348077086) (lf 7315234853) (lf 7315234853)) (node (lf 127557845983368) (lf 882790748511567884) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040960235) (lf 9076861010750892507148) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 3359103) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 123158724870216) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 828752501791981604) (lf 134704738771093) (lf 134704738771093)) (node (lf 16980549845) (lf 9076536757075279380502) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 900827138327379996) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 8264925063722461151272) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 972885282054144068) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 1153029267886997542) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100617059377319) (lf 954863182198366262) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248559289) (lf 7527136372163099492404) (lf 17248559289) (lf 17248559289)) (node (lf 548899) (lf 140754334613612) (lf 548899) (lf 548899)) (node (lf 3211535) (lf 1062968266563715152) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3293463) (lf 1071984262045827152) (lf 90117)) (node (lf 127004935774343) (lf 963875879145463872) (lf 127004935774343) (lf 127004935774343)) (node (lf 680003) (lf 9371954894725486215220) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 140754334679156) (lf 1876163) (lf 1876163))) (node (node (lf 1188972292462395396) (lf 3490125) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884133) (lf 95668786282536) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679563) (lf 972862741059141644) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 6125057700878335901710) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171597) (lf 3539327) (lf 1171597) (lf 1171597)) (node (lf 6936804533563976614036) (lf 123158993305676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 90165322481691) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 140747555340310) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606860) (lf 756694358199435294) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 7379508369780556333096) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1062957274601717828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653501) (lf 140748629082150) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1204359) (lf 3309861) (lf 1153055660864077932) (lf 1204359)) (node (lf 2751782921) (lf 963882476215304259) (lf 2751782921) (lf 2751782921)) (node (lf 112713432342661) (lf 17181925403) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 882780299124572168) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 112161729380396) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 85221681184782) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598572) (lf 1044913185855504398) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46731190509573) (lf 11677491246) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407855654) (lf 9371657643955939688476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 140754334023716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783959) (lf 828752496758816804) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302685) (lf 1144001175226966046) (lf 1302685) (lf 1302685)) (node (lf 4094074909) (lf 8265042157312772997160) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 138004547862598) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106302) (lf 8560262128882793775160) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 1144031961552699459) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 137997836664840) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 1153055654153191432) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758472325) (lf 3424615) (lf 13758472325) (lf 13758472325)) (node (lf 532525) (lf 100067638165556) (lf 532525) (lf 532525)) (node (lf 5436448841) (lf 137998642053140) (lf 5436448841) (lf 5436448841)) (node (lf 7449976913) (lf 738671707447132180) (lf 7449976913) (lf 7449976913))) (node (node (lf 1237015) (lf 13690830883) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7822338307344378200092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205854937160) (lf 1107976778201088038) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577798361) (lf 1098968476817080356) (lf 16577798361) (lf 16577798361))) (node (node (lf 1351717) (lf 1134999476013858856) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 7896026213243641315372) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 138004682096720) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 1107993268392165444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 138548935098396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 1130481581190922252) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 882782498147827724) (lf 16040911015) (lf 16040911015))) (node (node (lf 1215997190170861574) (lf 3342711) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 31339638464533) (lf 139650191573046) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 137998776270870) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415221) (lf 1153049057888632852) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 963857191810515078) (lf 16912449603) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288703145) (lf 6715389554328785485864) (lf 106115288703145) (lf 106115288703145)) (node (lf 680011) (lf 1098979474550980664) (lf 680011) (lf 680011)) (node (lf 1108019664322756792) (lf 9076843009546522525732) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 8412526040113757855906) (lf 1135002771931029550) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325175) (lf 7896026214343152943150) (lf 17114325175) (lf 17114325175)) (node (lf 17248821465) (lf 1130534363923857512) (lf 17248821465) (lf 17248821465)) (node (lf 3211529) (lf 135247849717830) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 1108015258624950352) (lf 155655)) (node (lf 127005875298439) (lf 1144021520621748288) (lf 127005875298439) (lf 127005875298439)) (node (lf 1613893) (lf 9371954895824997842998) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 666607517010395144) (lf 1892547) (lf 1892547))) (node (node (lf 1188989886728839174) (lf 3539285) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1062944631225090188) (lf 109962437656616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663115) (lf 1062934733606715404) (lf 1663115) (lf 1663115)) (node (lf 8389501005) (lf 738668409583337486) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 123159530176596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 1130522264732368932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298262528114529304756) (lf 1153052356557783062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345237) (lf 878297595452440606) (lf 14832345237) (lf 14832345237)) (node (lf 1466523) (lf 9297969753449839362088) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 1130538759554515012) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345000124) (lf 1153052357631524902) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 1135019269370642508) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 698139315229851656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 74772159971336) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217805837) (lf 3375457) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 138550008840236) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464460) (lf 1130538755930636302) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 9003056021156922195982) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 12080144436) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 7527028272577902870556) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 1130511269750145062) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 1153022670682914852) (lf 16577650871) (lf 16577650871))) (node (node (lf 1581213) (lf 878297596123529256) (lf 1581213) (lf 1581213)) (node (lf 8389107741) (lf 8265060171711282511912) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 138005084799046) (lf 16980353181) (lf 16980353181)) (node (lf 17249067261) (lf 1153051259327840312) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 86871887822876) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 1130522262853320712) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 6051207673089068548108) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 116560312827956) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1062934734143586324) (lf 14430150867) (lf 14430150867)) (node (lf 7315726417) (lf 9076536755975767752724) (lf 7315726417) (lf 7315726417))) (node (node (lf 47832447049751) (lf 14228414548) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558569) (lf 9297915704756752678942) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764553) (lf 882806692436803640) (lf 119311441764553) (lf 119311441764553)) (node (lf 17248985305) (lf 1044925280483409956) (lf 17248985305) (lf 17248985305))) (node (node (lf 88255274414894044227608610) (lf 918828892922937388) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 7822284272944942678060) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 17181925456) (lf 1826975) (lf 1826975)) (node (lf 3293443) (lf 9076770969544670511172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 95668115193886) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 1130485979237498892) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257865) (lf 1044912086343794700) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480967) (lf 3375485) (lf 10671480967) (lf 10671480967)) (node (lf 93089501971846011145191444) (lf 117660629778496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 1071941933532561430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724904574675183108148) (lf 6789140491931134230550) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 7895981175048344272936) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 140749837656120) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 8560118003799113007142) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 900818892459933748) (lf 1368103) (lf 1368103)) (node (lf 9371810785588483047582) (lf 9298059828740921819182) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 827459) (lf 1130538761970434152) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 1062977062656868422) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548883) (lf 3408159) (lf 9003074076237361938520) (lf 548883)) (node (lf 8486322021408760414342) (lf 963880277192015907) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55530505150469) (lf 7822338327135587500096) (lf 55530505150469) (lf 55530505150469)) (node (lf 1925283) (lf 8560027915313891016712) (lf 1925283) (lf 1925283))) (node (node (lf 11342520453) (lf 3490135) (lf 11342520453) (lf 11342520453)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1130537656284774412) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 9076536752677232869390) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 11275624488) (lf 14161191059) (lf 14161191059)) (node (lf 65425170178103) (lf 138552827412566) (lf 65425170178103) (lf 65425170178103)) (node (lf 65426915254343) (lf 1130531060825522212) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 747687703466000420) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 900827138461597726) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 8264961092519480180776) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 140754334285892) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529118) (lf 1153029269094957112) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 872488965) (lf 3195179) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 963886881576763476) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 1130493675550572552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 972852292208951304) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121271134789642) (lf 3490145) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1071952929991475342) (lf 105564793733166) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040845455) (lf 1130493676355878932) (lf 16040845455) (lf 16040845455)) (node (lf 17114718443) (lf 1153055654555844622) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108525670533) (lf 13087719478) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968418967) (lf 7379472334386467536924) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108004270019068054) (lf 137999850012710) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9372058511608756486326) (lf 8560172045895129923620) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 819747502097350696) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 9298167911833444024360) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 17180876870) (lf 8523620447) (lf 8523620447)) (node (lf 17249067201) (lf 107757508804676) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 98966515908636) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 1130533257969762312) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 738667309400621068) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 3195253) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 139650057355316) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1130538756333289492) (lf 14430134419) (lf 14430134419)) (node (lf 1657385143260479568) (lf 8707691946493453205524) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 100615985488019) (lf 14362632278) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405158271937331240) (lf 8264925058224903012382) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 123709622493385) (lf 138001057972280) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443449529) (lf 1107975676206120996) (lf 16443449529) (lf 16443449529))) (node (node (lf 99517413531813) (lf 963864884029186092) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 7896107278036934131756) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 1130533263338471512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375365) (lf 1153049061109858372) (lf 3375365) (lf 3375365)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 109961766567966) (lf 3020251149) (lf 3020251149)) (node (lf 118760746287240) (lf 1130494775330652172) (lf 118760746287240) (lf 118760746287240)) (node (lf 15638012073) (lf 9002983962463372509196) (lf 15638012073) (lf 15638012073))) (node (node (lf 1302671) (lf 3473789) (lf 1302671) (lf 1302671)) (node (lf 99517816152213) (lf 112163608428616) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319253) (lf 140754333909014) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662517) (lf 7969732112650693017622) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302683) (lf 774708756574732316) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 6715398561528040243240) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 107762542051396) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 882796791798988838) (lf 2056435) (lf 2056435))) (node (node (lf 88859811084653856798556166) (lf 900819991971561526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248559295) (lf 9371954891426951331886) (lf 17248559295) (lf 17248559295)) (node (lf 843811) (lf 1130537662727225452) (lf 843811) (lf 843811)) (node (lf 3293453) (lf 140753326932038) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 8781713156148537688168) (lf 1204357)) (node (lf 31338833174565) (lf 1135017070347386952) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 9298122889031309770816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 1153012773199069192) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3277145) (lf 1006739467) (lf 1006739467)) (node (lf 3154436111) (lf 98967589650476) (lf 3154436111) (lf 3154436111)) (node (lf 100344827885064449117683724) (lf 738675560569667598) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 1153022669206519822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 139654889193596) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 1130537657895387172) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783987) (lf 9076545771971115532324) (lf 17114783987) (lf 17114783987))) (node (node (lf 12819095703) (lf 963857187447791646) (lf 12819095703) (lf 12819095703)) (node (lf 4362575917) (lf 8265006128515753967656) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 138003205521478) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 140749836959800) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 7046897705) (lf 1144030866671910996) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 1130504670667014152) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 1153040260990173192) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758472331) (lf 3195235) (lf 13758472331) (lf 13758472331)) (node (lf 385069) (lf 117659421818926) (lf 385069) (lf 385069)) (node (lf 130856783528078) (lf 1130504671472320532) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203773452463) (lf 9002686729286012026900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519248530) (lf 13087801408) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925158) (lf 9297978754052024352796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 1130533259983028262) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896633) (lf 90165322760228) (lf 16577896633) (lf 16577896633))) (node (node (lf 1351843) (lf 918841537642201128) (lf 1351843) (lf 1351843)) (node (lf 12684992669) (lf 7084360466799689891884) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 127553751547984) (lf 8523603999) (lf 8523603999)) (node (lf 1157564759124213952) (lf 972885277557784644) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 112160655638556) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745221) (lf 1130537656016338952) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 8707601870102859120652) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879698046982) (lf 3211639) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638579221) (lf 116560447045686) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158293) (lf 1130494776001740822) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 882786896194338836) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 15033720928) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639157) (lf 9298023791147809767454) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905638600) (lf 1062950677531951160) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 15638143161) (lf 1153040262869221412) (lf 15638143161) (lf 15638143161))) (node (node (lf 125906229469349) (lf 819750800632234030) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 7379508373079091216430) (lf 12953575583) (lf 12953575583)) (node (lf 15101321433) (lf 140754334449752) (lf 15101321433) (lf 15101321433)) (node (lf 3514795) (lf 1153055658179723332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 4094009357) (lf 123155906297886) (lf 4094009357) (lf 4094009357)) (node (lf 1044953874296242312) (lf 1130511268005314572) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726091) (lf 1153055654421626892) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 138551887888456) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 1130504672546062372) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549813) (lf 1153011674626949142) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537050976269) (lf 918841536836894748) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548459) (lf 9297942731852075089960) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 1130522266879852612) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675216444) (lf 972868784883286054) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 96218610196615) (lf 963870381587324982) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620231151800) (lf 7527172400960118521908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1108016360619688046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244303) (lf 1098997064119550032) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 140753058463824) (lf 155653)) (node (lf 100617059360903) (lf 1008911876090257472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 9298023804341949300790) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 140754334695542) (lf 1876131) (lf 1876131))) (node (node (lf 1188989884648439812) (lf 3391829) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 130303739076749) (lf 98967321215016) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 1130522263121756172) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 6789140487533087719438) (lf 1941613) (lf 1941613))) (node (node (lf 1171593) (lf 10940022812) (lf 1171593) (lf 1171593)) (node (lf 9002857885867424759972) (lf 138552156323916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 90170356006948) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 1153040261929697302) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85837127663780156267462668) (lf 878294296917508126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 7527082322370501181480) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1130533261996294212) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527069) (lf 1153040263003439142) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335431) (lf 3326245) (lf 1153056760375722092) (lf 1335431)) (node (lf 7046766631) (lf 963882483530252364) (lf 7046766631) (lf 7046766631)) (node (lf 125908377247941) (lf 698134917183275016) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 7969876220142187741192) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 3490139) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049810471) (lf 116559775957036) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472097464516) (lf 1044920335231418382) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 1062927584633421838) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46732801187861) (lf 13087653934) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 6346436651858344083484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 828753601303609382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 7969822192339821985828) (lf 17114783927) (lf 17114783927))) (node (node (lf 12953313437) (lf 1144021518340046878) (lf 12953313437) (lf 12953313437)) (node (lf 8389107765) (lf 9298059825442386935848) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 130852286480454) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 1153040264211398712) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 1144031966183538774) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 85221278613512) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 6051171644292049518604) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11611119757) (lf 3178857) (lf 11611119757) (lf 11611119757)) (node (lf 532521) (lf 105565196386356) (lf 532521) (lf 532521)) (node (lf 6510223437) (lf 1130522263658627092) (lf 6510223437) (lf 6510223437)) (node (lf 909421) (lf 738671708118220820) (lf 909421) (lf 909421))) (node (node (lf 30238650327059) (lf 13691543628) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515577) (lf 9298077833243826683932) (lf 1515577) (lf 1515577)) (node (lf 1549291054346977352) (lf 1130538757541249062) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577798329) (lf 1107975676206039076) (lf 16577798329) (lf 16577798329))) (node (node (lf 29140078370853) (lf 1144006675268616232) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 8264961094718503436332) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 138005084799056) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 140750642348100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 139648446742556) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 698139315498287116) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7969876222341210996748) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 3449251) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864357) (lf 109964048269376) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 1044920335768289302) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 9003074038853966594068) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419851410) (lf 16913031292) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953526453) (lf 7379472340983537303592) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608356753915930) (lf 1130537659237564472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153056760108089528) (lf 1153049058962374692) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 8412490009117514285188) (lf 1135014320159031342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 8264961095818015064110) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 1099005862830047336) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227913) (lf 17180524614) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3490077) (lf 140753326932048) (lf 548871)) (node (lf 6715398561535624495238) (lf 918844280247222307) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 7527172407557188288576) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515))) (node (node (lf 1188989886728839172) (lf 3359063) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1062952877763674252) (lf 112161460944936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 1130533258238197772) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 7969732108252646506510) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 10603749406) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 138552693194836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1044925280483049499) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 6789149506826970382372) (lf 2023543) (lf 2023543))) (node (node (lf 103914386137229) (lf 819744752982736926) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056371) (lf 9371756729744811786280) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 140750642249755) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 882806687403638840) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597587) (lf 3260711) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 1144026466477916236) (lf 3825541157) (lf 3825541157)) (node (lf 7822338331541218279556) (lf 1130484879457419272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 972852292208869384) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652997285959254020) (lf 3408225) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 139649520484396) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 140754333843470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735147) (lf 1153049057485979662) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525670547) (lf 12214255651) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 8264898035527627112476) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568621101266) (lf 91269867552806) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310421687) (lf 882795691616272420) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843357) (lf 810740295393411107) (lf 1843357) (lf 1843357)) (node (lf 12953559221) (lf 9298077839840896450600) (lf 12953559221) (lf 12953559221)) (node (lf 9298167940976408625308) (lf 135250333057094) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304359002337) (lf 1153052358839484472) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 92369446043676) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 1044920334828765192) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 6125057699778824273932) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3457393) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1130533258775068692) (lf 16309199059) (lf 16309199059)) (node (lf 893033) (lf 6789149498030877360148) (lf 893033) (lf 893033))) (node (node (lf 10256632915856606773254) (lf 14227767363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953542185) (lf 7379472335485979164702) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564384981) (lf 1130511270958104632) (lf 14564384981) (lf 14564384981)) (node (lf 17248985273) (lf 1062939679261327396) (lf 17248985273) (lf 17248985273))) (node (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 8265006130714777223212) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1044953871208480856) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 1153040265016705092) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 98966650126366) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 738675560435449868) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257833) (lf 140746884169740) (lf 15638257833) (lf 15638257833))) (node (node (lf 11745222791) (lf 3391869) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 123158187999296) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1130537656955863062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101521842143284) (lf 7231862349700968775702) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 237595) (lf 17047249022) (lf 237595) (lf 237595)) (node (lf 1007677) (lf 8264916056523206393896) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 140754334187576) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 9002839861568947552294) (lf 1040507) (lf 1040507))) (node (node (lf 30239724216359) (lf 918833285130903604) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 9298077843139431333934) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 140754334580840) (lf 827427) (lf 827427)) (node (lf 3178765) (lf 1108013059601662022) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 9076861052532334362712) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 963880282359513160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 9298077853035035983936) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851))) (node (node (lf 13490004101) (lf 3539287) (lf 13490004101) (lf 13490004101)) (node (lf 3154468903) (lf 138549740404776) (lf 3154468903) (lf 3154468903)) (node (lf 59928820162573) (lf 140754333827084) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 1153011674090078222) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 139652339056726) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1062939682415673380) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390102) (lf 7969741127546529169444) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10551960982613777399830) (lf 918823944785068062) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 9297978760649094119464) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 10402529350) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529086) (lf 101160439038008) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 1008922871206674499) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504451858498) (lf 747682759421771784) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 1044909887320621064) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121271134789636) (lf 3514795) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1071961176664260750) (lf 109962840309806) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15973728458) (lf 747682760227078164) (lf 15973728458) (lf 15973728458)) (node (lf 140203773485231) (lf 6051207677487115059220) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136348821) (lf 12885426211) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 8264925057125391384604) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621101206) (lf 1044926383417786406) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 17249001717) (lf 9002893903664964468772) (lf 17249001717) (lf 17249001717))) (node (node (lf 319523) (lf 900812295390167080) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 9372080988917983051816) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 17181925446) (lf 6510338079) (lf 6510338079)) (node (lf 17249050849) (lf 972885277557702724) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 100066027552796) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852101) (lf 1071941932593037320) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 738667310071709708) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3228021) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 105565330604086) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 140754333892628) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 9076626827968315326484) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 14362001475) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405158271937314856) (lf 8264952079822667284510) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 15101272277) (lf 1130522266074546232) (lf 15101272277) (lf 15101272277)) (node (lf 17248887001) (lf 140748494864420) (lf 17248887001) (lf 17248887001))) (node (node (lf 95119098552453) (lf 1135001675037114412) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341855) (lf 8265105209906579554348) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 1071975468972752984) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3416479) (lf 9076861041537218084932) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 7315234859) (lf 112160789856286) (lf 7315234859) (lf 7315234859)) (node (lf 127556839309448) (lf 828747552983023628) (lf 127556839309448) (lf 127556839309448)) (node (lf 1049465172316979368) (lf 1153040261258608652) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1433743) (lf 3506557) (lf 1433743) (lf 1433743)) (node (lf 134702322573477) (lf 116561655005256) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 747687708499165220) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 8560027923010472411158) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 878297595318222876) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 7084333443002902364200) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056415) (lf 138001863278660) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 7969876236634862157862) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120682653817520134) (lf 900827140072210486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559225) (lf 7379517383576880857140) (lf 12953559225) (lf 12953559225)) (node (lf 876611) (lf 1108015261108060268) (lf 876611) (lf 876611)) (node (lf 3326221) (lf 140753863868486) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 9076861061328427384936) (lf 1335429)) (node (lf 22542605918217) (lf 1144024269602144328) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 7896161336625625464904) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 8560117987306438590472) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3293529) (lf 5033271307) (lf 5033271307)) (node (lf 7449468967) (lf 100067101294636) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114897932) (lf 1130493675953225742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 972855590743752718) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465171) (lf 13087637548) (lf 29139004465171) (lf 29139004465171)) (node (lf 65425170161703) (lf 6198817663272125448220) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907527) (lf 1107975678689460260) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577880279) (lf 1153012775078117412) (lf 16577880279) (lf 16577880279))) (node (node (lf 14966579351) (lf 963877533244899358) (lf 14966579351) (lf 14966579351)) (node (lf 4362575901) (lf 7527172394363048755240) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 127553751547974) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953199) (lf 972878680488017976) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 2483134469) (lf 2483134469)) (node (lf 7046766601) (lf 1008923970718318659) (lf 7046766601) (lf 7046766601)) (node (lf 12027736550504384708614) (lf 882790748243132424) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 1153049057083326472) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 3228003) (lf 95118293049483) (lf 95118293049483)) (node (lf 385065) (lf 123156980039726) (lf 385065) (lf 385065)) (node (lf 15973728398) (lf 1130511268542185492) (lf 15973728398) (lf 15973728398)) (node (lf 16040911023) (lf 9076473705580984451092) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087049461892) (lf 13423108168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 7379562406379015110684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1071947981182058534) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249001705) (lf 972867685371658276) (lf 17249001705) (lf 17249001705))) (node (node (lf 1368227) (lf 954870334661230632) (lf 1368227) (lf 1368227)) (node (lf 16980091053) (lf 7379508371979579588652) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 138004279394384) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 1044942872669454404) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 116558702215196) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 1130538755527983112) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 9076536751577721241612) (lf 16577798375) (lf 16577798375))) (node (node (lf 1215988393071165446) (lf 3252619) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 64325255864371) (lf 117659958689846) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133264076869) (lf 828747553654112278) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880243) (lf 81369229738004) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782210711) (lf 15033172035) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719529) (lf 9371909846634584522782) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 1130533261190987832) (lf 778333) (lf 778333)) (node (lf 1153056760913527000) (lf 8707908128071660404772) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 99517413499013) (lf 900827139535339566) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 8264952088618760306734) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 1062977065811017832) (lf 17248821471) (lf 17248821471)) (node (lf 3547567) (lf 118753162035270) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3375437) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 138549069316126) (lf 7315234829) (lf 7315234829)) (node (lf 1663051) (lf 85221546967052) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 6051198666989325418510) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 3408255) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460773) (lf 139651399532616) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206549) (lf 1130511269615927332) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547861) (lf 6789149499130388987926) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478020865789331144716) (lf 954870333855924252) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548443) (lf 9371729708147047514152) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 1044942872669356059) (lf 1728667) (lf 1728667)) (node (lf 14020088513050138345532) (lf 1044926379994955814) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005338443943) (lf 1144021519950659638) (lf 127005338443943) (lf 127005338443943)) (node (lf 565315) (lf 7896107282434980642868) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1130538762373087342) (lf 1892581) (lf 1892581)) (node (lf 3195157) (lf 1108004263508508752) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548869) (lf 3391773) (lf 1071986461069115472) (lf 548869)) (node (lf 127005875364007) (lf 1135012667535679552) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 7896107283534492270646) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 7231790284410349322248) (lf 1925351) (lf 1925351))) (node (node (lf 9740205152082650513412) (lf 3424597) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 100066832859176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 1044920335097200652) (lf 13758980235) (lf 13758980235)) (node (lf 8389501035) (lf 7231862345302922264590) (lf 8389501035) (lf 8389501035))) (node (node (lf 1155209) (lf 10469531676) (lf 1155209) (lf 1155209)) (node (lf 9002857885867424759956) (lf 139651667968076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 90168208523300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 1153049058022850582) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10537312397) (lf 878296495940796446) (lf 10537312397) (lf 10537312397)) (node (lf 2056383) (lf 7822230227550390878248) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1071964473856475204) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131228) (lf 1153049059096592422) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 1008918473160097859) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 1130480481410842632) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 8560172030501967134728) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888517) (lf 3539291) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026049777679) (lf 117659287601196) (lf 61026049777679) (lf 61026049777679)) (node (lf 990904631520952460) (lf 1130531059349127182) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135037413930401964) (lf 8707836058382994440206) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182836931262867980292) (lf 12080021539) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 6641584557038233780252) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1130504672680280102) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 8560118002699601379364) (lf 16577781975) (lf 16577781975))) (node (node (lf 1581215) (lf 774711505823563816) (lf 1581215) (lf 1581215)) (node (lf 4094009373) (lf 9371846801737359360040) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 138004682096710) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 1153049060304551992) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 78582687194285503361908741) (lf 3326265) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 128105521160359) (lf 1144037459110920259) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 137997836746760) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455))) (node (node (lf 13758603405) (lf 3211625) (lf 13758603405) (lf 13758603405)) (node (lf 1369129474180087848) (lf 109963242962996) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6510223433) (lf 1044920335634071572) (lf 6510223433) (lf 6510223433)) (node (lf 909417) (lf 8560027921910960783380) (lf 909417) (lf 909417))) (node (node (lf 47830836371475) (lf 13690830915) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558581) (lf 9371900838335818137628) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346960968) (lf 140748629696550) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16577667257) (lf 140748494782500) (lf 16577667257) (lf 16577667257))) (node (node (lf 55528894275589) (lf 810742501865848876) (lf 55528894275589) (lf 55528894275589)) (node (lf 4362592287) (lf 7379562415175108132908) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 138005219033168) (lf 14967038111) (lf 14967038111)) (node (lf 3260675) (lf 8560262135479863541828) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 92369580261406) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 1130484879725854732) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 1153029266142167052) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 3187075) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864341) (lf 112163071557696) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1130531059885998102) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798452) (lf 9076861015148939018260) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 963870385950048390) (lf 17046683683) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416622761) (lf 7527046293573482151976) (lf 12416622761) (lf 12416622761)) (node (lf 1827037) (lf 1107986673805738040) (lf 1827037) (lf 1827037)) (node (lf 1153055660596461752) (lf 9076861023945032040484) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 8412526037914533249156) (lf 1144021519413788718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 8265006131814288850990) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 1044953867785797702) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 140753863868496) (lf 155659)) (node (lf 8486322024707362447522) (lf 918844288233209928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 55531042086981) (lf 7822320312737077985344) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 6789140484234552836104) (lf 1990891) (lf 1990891))) (node (node (lf 11342520455) (lf 3408215) (lf 11342520455) (lf 11342520455)) (node (lf 8707709974640019669132) (lf 116559507521576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 1071941932861472780) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 8560027918612425900046) (lf 7315497005) (lf 7315497005))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 139652204838996) (lf 1499191) (lf 1499191)) (node (lf 65426915254355) (lf 1044925283906158628) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975260759) (lf 7231871364596804927524) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 121506572181645) (lf 864777994370547742) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 7379517376979811090472) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 140750642962500) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 7969876246530466807864) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 1144026463994478659) (lf 2751766537) (lf 2751766537)) (node (lf 8412634141899923931268) (lf 698140414741495816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304034852) (lf 1044909887320539144) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 9887797112474035109892) (lf 3440993) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 98967723868206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097415308) (lf 698140415546802196) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523735143) (lf 9076861011850404134926) (lf 8523735143) (lf 8523735143))) (node (node (lf 117110136283283) (lf 12215148598) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 9297915703657241051164) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917878962176150) (lf 137999849930790) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204310323383) (lf 882795692287361060) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1843393) (lf 810740302842593320) (lf 1843393) (lf 1843393)) (node (lf 12953559213) (lf 9371864816135868874792) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 138005219033158) (lf 1826911) (lf 1826911)) (node (lf 141304359002305) (lf 9076897063737167347768) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 94568469331996) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 1130531058946473992) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 6789140486433576091660) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 123157382692916) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 1130534358286712852) (lf 14295916691) (lf 14295916691)) (node (lf 893009) (lf 9002758786880050085908) (lf 893009) (lf 893009))) (node (node (lf 10256777044238822162438) (lf 14228676692) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511056563710617616424) (lf 8264916051025648255006) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101272279) (lf 101165472202808) (lf 15101272279) (lf 15101272279)) (node (lf 16443580633) (lf 1071946878650286116) (lf 16443580633) (lf 16443580633))) (node (node (lf 88255274414891845003001860) (lf 954857689941966892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1130531064315183192) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 9003056050843736145988) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3227975) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 100066161770526) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1130493675819008012) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 1098955282677628940) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171591) (lf 3416479) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593337364) (lf 138551351017536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 1130538756467507222) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980549875) (lf 738672806958759958) (lf 16980549875) (lf 16980549875))) (node (node (lf 253979) (lf 878288799225069596) (lf 253979) (lf 253979)) (node (lf 516123) (lf 9371720700947792756776) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 107762541969476) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 9076626837863919976486) (lf 2072827) (lf 2072827))) (node (node (lf 56628003282983) (lf 954862082686738484) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441187619047702584) (lf 8265105211006091182126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 1130534364192292972) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 140753058463814) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1153051261475323992) (lf 1106053)) (node (lf 1384489) (lf 963880284506996808) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 7896161332227578953792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819))) (node (node (lf 13490266249) (lf 3178841) (lf 13490266249) (lf 13490266249)) (node (lf 3154468879) (lf 139649252048936) (lf 3154468879) (lf 3154468879)) (node (lf 59928551661581) (lf 1130484879860072462) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 9002758783581515202574) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161207443) (lf 11543085091) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 138553498501216) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1130533259848810532) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390070) (lf 8560036937906308562980) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10551960982613777399822) (lf 918841536971112478) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 9371765736944066543656) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 16844980294) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902398014) (lf 972878680487936056) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 1135023662652096579) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664485213765386246) (lf 1130494775062216712) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 140746615816200) (lf 15638241445) (lf 15638241445))) (node (node (lf 10537246859) (lf 3539297) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664227982) (lf 112161863598126) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14899822734) (lf 1130494775867523092) (lf 14899822734) (lf 14899822734)) (node (lf 16040943791) (lf 6124994653782087483412) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733704834072708) (lf 12886237248) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 9371729701549977747484) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1130531060959739942) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896681) (lf 9076680879959936892964) (lf 16577896681) (lf 16577896681))) (node (node (lf 352291) (lf 900827139132686376) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 7379481350381815316524) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 118757658394704) (lf 8523604055) (lf 8523604055)) (node (lf 17249050817) (lf 1044942872669372484) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 105563585773596) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 1130534357481406472) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 7969732107153134878732) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750411) (lf 3277173) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 109963377180726) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 738675561106538518) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1153022669609173012) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 14362894422) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 9371765731446508404766) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564368585) (lf 1044936279022436408) (lf 14564368585) (lf 14564368585)) (node (lf 17248886969) (lf 8560262117887677497380) (lf 17248886969) (lf 17248886969))) (node (node (lf 125905692598437) (lf 1144008871808360492) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 9298167914032467279916) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 1130537661385048152) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3449251) (lf 1153051260133146692) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 10134560903) (lf 10134560903)) (node (lf 3020201997) (lf 116558836432926) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296242312) (lf 1130504670935449612) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315742795) (lf 9076842996352382992396) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911371) (lf 3539325) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 117661166649416) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 1130494776941264932) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980549861) (lf 9002749780780306956310) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269899) (lf 900805692213190684) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 7379481348182792060968) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 972885277557686299) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 9002893904764476096550) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952352403462) (lf 918834384642531382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559293) (lf 7379562419573154644020) (lf 17248559293) (lf 17248559293)) (node (lf 942147) (lf 1130538762238869612) (lf 942147) (lf 942147)) (node (lf 3162383) (lf 1044953867785797712) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 9076870070726705397868) (lf 1597573)) (node (lf 57727112241189) (lf 954875276826345539) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 9298122893429356281928) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1153022668803866632) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3342681) (lf 9597722763) (lf 9597722763)) (node (lf 4228243471) (lf 105564659515436) (lf 4228243471) (lf 4228243471)) (node (lf 130305886871749) (lf 1130494775464869902) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1044913185855422478) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190509587) (lf 11677319203) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633159703) (lf 6641539521041959993372) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1130538757407031332) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880247) (lf 7231952429390097743908) (lf 16577880247) (lf 16577880247))) (node (node (lf 122606218043535) (lf 1134996726899245086) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140541) (lf 7822320299542938452008) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 138004279394374) (lf 15101304989) (lf 15101304989)) (node (lf 141304358887615) (lf 1044936275599687736) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 1008923977362178134) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 1130511267736879112) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 9076861008551869251592) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3309923) (lf 112711552835723) (lf 112711552835723)) (node (lf 532527) (lf 138550143057966) (lf 532527) (lf 532527)) (node (lf 130856783528078) (lf 85222083837972) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718383) (lf 6125057704176870785044) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822230220957683957892) (lf 13422362691) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 9298023790048298139676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1130534359494672422) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001689) (lf 1044925280483328036) (lf 17249001689) (lf 17249001689))) (node (node (lf 1400995) (lf 963877533915988008) (lf 1400995) (lf 1400995)) (node (lf 16980091037) (lf 9297969755648862617644) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 129752774836304) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 1062957271447371844) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 117658213859356) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 140747891343368) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1153011673955860492) (lf 15638257831) (lf 15638257831))) (node (node (lf 1215997189164187654) (lf 3277175) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64324987412517) (lf 123157516910646) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133264076821) (lf 1130504671606538262) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 140747421040660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 15033983072) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526455) (lf 9372080983420424912926) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1071957876786708536) (lf 761931) (lf 761931)) (node (lf 1153056760913526968) (lf 8781695104366632828964) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 125906229502117) (lf 918841538044854318) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 7084369475098456277038) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 1130533264412213352) (lf 15101305049) (lf 15101305049)) (node (lf 3383707) (lf 127550328799302) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 139648580960286) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 85221547048972) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 6789068429939049660430) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745353871) (lf 3441023) (lf 11745353871) (lf 11745353871)) (node (lf 134702859460757) (lf 116561923440716) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 90170355925028) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 1153022669743390742) (lf 16443547829) (lf 16443547829))) (node (node (lf 10478164980977407000588) (lf 1135014318951071772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056381) (lf 6715425583125804515368) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 1044942876092203076) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 140748629000230) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100616656707719) (lf 918839882200670272) (lf 100616656707719) (lf 100616656707719)) (node (lf 581699) (lf 9371846808334429126708) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 140754334629998) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 140751984590928) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p32160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe52880d10110c104fe0c6813ea33700e48b3518b9e963cec8c5919b1e95465e02c9196a33b06d432b81f4a17f197c85f519ba3321d0c7a98653223546660188039006a3b1479784f7080a18d48cbc469086144260da83152212022a8cac29b03e5464e439917b03e54646045918f8fd6463642888752229462e79d80671e92022c3f5885110ea46148c4d1831ea5461e0c3805121b146161ff86530a2610ea8c1c73d1ea9460600b80270c7e13d4218425984b22a2a8bfc4f7027145f63a08f54a2f722a441751798eb23d528bbc573094945d6752885e8c1f183c360461d8c3a19a28b9d16d0cd145c6334916fa22645b687688c4a2d70cb47a95169853a07ca8b3c3fd0c52138420d51658fd6214443a91128a6b0624354443787fe10da299c5330ae214d28b1c4cb0a61458636b863f0c31457e271841aa2bb18fc27a90f0a077101481d5147863e451a8adc037006639528acc51515ed455e329851f087545560ce912ca2a744ec03388c901121fa645487e8868301dc04c433f867e0e041a050e1836643828a3c1b5228d45460da829b03e6036c8a7c82b0ff723743fd514d8036005c0b0514b8c2a180489086df0862045c8a4c01702c5451e326806f03e945160da810d062a07d48a1c14f105a0c36465880086130c341bc8308a28305bc3b685b307aa1e5c8178194a0f3170c2964bbf87ce41e20b4c39f07320e6c5df416582d2008c0b2513f8376014c0f0513d890612da354c10f026d1a9e35485ff0d4d44ee3258668a2731cd47aa51378c8607a289ac4f10b0544ce33c86c0a26329c4536834714dd44be1ef8338a25b043c0b1512b8c764182752c8e704ff21ac88941cd836600f413f81cc9d473a943668ea291db0dd447688eaa25306f4893c665042944961ec9080909f0dd442e884ea2470c9447f883f91ca20fa890c4cd0dbd447e43688d391d2234a178c2f1026d44760df8267005d1e763ce86c0a237019c87e5119862e07d288bc0250c31445632b911387fe10e2888c3ff00e610ea887c82111af232c46b510d85960e52885c1bd0cc61862884c1f5220f216c3f051058b7e12da881c087103b2074880c8e90fc543fe42d88c4a1fb0ffc21c90fb810e43e643588e70fc143de232844b188543d613282aea1e735941718cd091e30ebc41d488789d223c44728886a1e31014235804f086123b647d884883a306cc83581d08fab23b43ea88ad0ba510661fe8418a1df0ffc21a50ed91ce21aa875c56f0b02129a874c317171d439e0d981cc8ef31dac3bc46d98ee61b62872c3fd0c42115c20c50e38fe2207a36cc6d90b05438617186230082073a86fc62108b619a286ec351104e239c42050db8e0e1e2a86cc10f0271435e2e683e90f4d43562d0841f094d434e1ee87710e361ecc3d2455f87521a443be449d916622d442c449b8936157c24e50d18ede168c37c878ea19f0f743d345258a4a1f5c40a50cd82da174c27281808f1b169c3c650cb89121dd42e486b30f4e0e0c34141418ede1e2c3c686d70c72186209dc13b00360502125c1bb009a190417c824b03cd1f0e00a87c30f8143263b8871b0f4a15c436f50c78baa1e64862d02d1155430e1f387a8a18318dc1218674a17f06f41948247042542f631181cca13f0034000909ea1770b4c1ca50b98b4212aa85bc7010ec542d6165833aa167016409e50b1a142210a857c8e711891f263e4889b0a85224e0b88892a15b043c0b347a98ee21ea2422c8cb108942ae20281bb00b600ba854c63b094210ca46cc5a10b0520ee13282868017002c000883a8ffb23a43fe47cd8f9a2362853d0a1118d4296321805b085d428e4548866907704a441d8542a14323a440e482582220e523e8c7d1104902860bb80a0a13f1884334906308354276465889a9127160c1bf81909023224c408509b8b3641f217ac2f50c821b6c3855089a112204284cc6ab05691f7e40887df1156175284bc63d0d4942563b882150cc619943d450938cca084a848c1bd0429423e0878160a11b1afc845c0ff0569422647d88aaa10f04cc096802ea10b0754143508381fe420613282b4a0ff1684281507d8906129a83dd06d0ba941e63b885c90d7e1e9a83bc8630fe323743f847ff91961ffa41dc83b0ff941d63b7878ca0e723a443050719156223647d888ca0df201c456506da06a22b2449c8fb11d5224645a88928faf1f5c448506b90ce22a441150698b4e12b2833c3af20a920ee4748898901320ec4728808a0cb099482647a38ee21e8a831c86111d2231a830c6790d45417e41d88e511e1417613282b083af099434e81d7051113ce2798582a0b71f6c47a48cd81461a1482a47d98fb22332823c3a7208d416681688eaa0af06fc0e08394a0ab099414650538ede0ef434f878ea07b1dac81e5051a07e0fba827c855100f23bc403504d83a60ed4143483991de20e2825c4070812160a824c4c90a49411e2cb868d0ef94116165904384ca0ed41ca504182da165c0c0503fa06a215281ec5970ef540ee31f84309173206c42dc8e7104d1f763ee885a8f7f1efc45c85faa073043c01750378996141281ac8ef11d940ce429903191f62042817c901102f22d440b502d91f623e2815c0a3051940a61da8288a04f23e447d88528fb71f6c40645d982da162c1ce81808baf05bc2da83c7032915762ec855d0bad) (ReplayFast.packedGroup 6 0x46aa8afc8ad110b23bc442513587fa18848af50a9886642a48e046d987fe480208bc6d90b06045c26b44fb89f644d2909c1510cd2187c89c441b87fa106a908c1b503e947660da864d23b110e618784392339483e8d6913aa32706d48e282a7232545963259164887320c442888750871483603f81bd066e449a905c64b222548160a890df240a3cba904c187026d464601a80889eab46447a8874d1ea9481e07c802ea40b054436386691e9e187c35b91611ea1480628a843aa27344e47a85169836a45a28c4d2012311480e326918ca4031d2c7aa51ff9ea61cfc7aa51fd8c3e44ea8b7c64b22dd46b646288e710d610e28d5c6652355384679d8e1100ce0544229864b07fe46b421c51e18cf6160a8d9d0632275430e35f90c2a35b0544229823d230721ac47387e10115450e41388e70fc2020a863c5a10a093d2e00780de88630164218842f09f647ea285c5b3218d05467a58f3b07fe460c02f850b1c2201dc03c8ef11e26195c0a88f230eb61d143a88f491ea63d4428a831f228505462858e11235a05447a451ada306142c70880791e2601dc77883151e76195c02f83ff1e961d0c3a78f531ea2147c8a1c6d50e32450c46f450ba306017c00b80271e76142c21f8f4b08a2111c7a48f2f0eb61d0c3a78635232e10c47918f531ea23b14184854d05ce46b45668f130a3e01fc7784151a30601e478980771de2005c0138f3b0a1610fc7a584431e5e18d42178431091a05428d6c2e723e5460e79d850b087e3d2c8c1875b23c1460e79d91b30a163d242218f2f1e9610fc2288e111e4612f478980730cae08848c18f530a260c5c046883110a2238c38c86d52359460e8c18f4aa3f7120c2c144bd809e092404c44b9897215cc25e51b3a3663d2a8fcc62909ce1baa8fbc19302c547ce113831721ba02328f0cf4908a2110c7088f2f04a2477e0278098a287232c438843c8fef239c3fb4541863e147c8a1919c82a3088426c8073062a14548a888291062209c41688e910a2239c46587ef113e2104400814f02a2001400781930a820d4c2e783ed0362041c0bc80af1ca9470e0258098a32f18d48cb51b98332058a8d2c5c92095465e27b9196a34723ec4248374a33319c430c519589c6010c094489ba38643c4797450b9e96142c8d1889aa32313942a1518d836a088c8ca515b8b7e179244dcf3b113601e478986571e4601dc77883ff00be456c7a4851523c1456e03c807500ee11bc7898f231de20c547458ad70536477c55a489b9e46384444d8f13044e3cec708805f2321226e79d8e1123323d2403f8ef10a2a3c8c00b8023231a00d48ad8ec5030e04e426c85431136232c11c91a4a31b3cec70891991e9201fc778851500be463404251999e46017c8dc807f1e26466411390faa3733c8c1ff805f1de21d0c3a78f531ea2194c28f831922ae1b548dc51ef8c6219e435251e38bce444a8c6c7eb10a221d421b518b806a43ea8c4cec51e463d4418482e7170f139c5c35151862a4672430c3fd10c123c68a780de8a17462c7088f4b23463cec47891890ce619ac2378f49231a3c4c791810722a23952283c5070ad2142a8a8c10522a23a2a8c6c1bd04260cdc7a982110526041c0828e551d1601b444ec09b23dd218627180430a86226444e88e911522184470841b0bd21c628c4cf3b11e23c8c8c691f31e26478c791918d1e92085c8c491d580e647528f9cf491e7606f4124865f0426026419b804f00963d4c7978ec50a26138c57a8af70996140c2b3852ca31b0ffc3a1874f1ea63d4436a91f30132085c1248f1300e6463404651f38062013c0258f2f1d8a18a417384e708361f3437548f19e463cec1ff8ef100e247dc2378f490a2a23c4789865723c30c548f048f19e763bc48fb846f1e9214543358673037a084c10891f31522041c16282c115d623c455351f79de23c8c79d91f71e260c5456b833f0e861cac8ac8f48a3ef3bc479d81bd0492197c1098099009647d43a78f4923e645628facec51e463d4418482e7158d47ce3958532a2d71434289916b02cd47c62028430a3df47a48c25151844245428f6d17b087547ae88991e981be479e3fd886ea3cb15e42b9852ca3c7088454551518cae01cc0da83ff0536026c0f99151105220c40c988e910a21f0443a843b0a1a44b40b18ec5021600ec00a51e1887621cc454882f044246728efd12f07be0e2415751dd84ca0a2a8d8c86111d201cc8d851db8bda179c8ecc31503e9472e20280552395475e2f585e90bce147c8ab8319237321cc8dc8718a38713dc27c91c31e5d47568c2917b0119474e24184ba811b06d404651d1821a053a8e7c3ff063e455c8ce917ba2f621ca8e6c0670111472e251842ea39306640b251c78b86160a8c6d18d106143ee87d9114a38b193c88951c38c523d428e0c49f0b0546fe0339112a37b1c6c30c433580ce4612198c331066a0e528ddc5e7223546963f3808aa3173d2c8d2918a917723a445d85faa37322a44704867837a084a3e6c7cd10cd46de3f18084a36b440404251a5847246928d9c7551ea946c64369114a31f019c8c78084a35f00a406951ad9ea21d247aa5119836a0194046c6552231022e0458001011946ae1958212a3530ff401c841aa34f1434187816684f709ec1398374a32f10148cb51a59e46468e3ab8f54a343201c409519f84da)) (q (ReplayFast.packedGroup 6 0x73e0d981ce830705b40c1418582da06120bec16d02f905fe0b6817e882b0ff420a441787fa105a20ec3fd083906560b7819483ef06d40fb41f1836a07c221dc3ff087507ce0da81f28f2b1db43ca479b8eda1e6a3cbc76d0f2d1e4e3b6879290bb1dac823477b8ed61dea21ec3ff08791df63b5877c8f331db43cc481990ba2062407c85d101d213645a884c910722d44594851916a220a3e7c8510f9d1fd642887f48fd721443f547cb91521f2a439c8a910e5200e45488028fe722a43f9462f919e18ba440c8cf110119664728658909723bc42547c791de1f1a43fc8ef10fd21de47d8876907b23ec41e487b9196237a419c8dd10651f4e47487d284c723a413147ef91d21fba3dec8e70f79196646186588c5f230431745fb917e17ea43cc8bd0bf51596453856490ef22842b2484d914a1592425c8a30ac9120643d8480906721e424047d390ee12021bac84d06e91f1e425837484c720cc13140478fa6011a00ac7c700291f163e280148f7b1ef400a47cb8f9600523e7c7cf0029384603691c49a1301cc8ce433588a20cd2683c1bb226d34163b99120839b189c0e64d0380e644523c6c76f0f1923e611a90e091c71dc4867489b8cbe430208cc17502311b7e3b986de8f431dc43d047a58ee21e923d3c7710f4d08460de8210841f06f4107419182e206420f4c1bb03d1079e0dd81e683c706ec0f141e583760792106c1bd041910b6202842c8867101421946838eea1a0a3c5c76f0f151e263b787888f0f1dbc3c342d783820b5a26bc40909ad07860dd81e0834305cc0d0478f8ede1e3a435c3ab207910be202842e88571014215484980fe424a423c5c9218520c603f90be904f1dc486b480d880a4292400c5a720a51f0603680731d051c561c48383067502be7088f3b015e01b40828e8a886b192c1ff9173086914d6265852c89fb0bfc29a418b831613f486c42918fee217a10ac45b042907d632681b521fe07d2145c28b06f60a4230ec56b0975151604d80de8873192c21c90af227514a631d91ca89bf0f7c8224313901a0dd445a884c84f7043c13d421385b204f20cec079048a46aa0a8c851106102be10981511e7606747a4844f0c960ffc29480af1de2145421d8873115220bc0a88225228e0c4a057c52902a23cec0ce8f49089e3844057804b0c960ffc03b810f22d610ec43588e7112e150c26c90d9027a0d6c26f45298426054479d819d1e92113c32583ff1e4608a42948ef10a2a47b48ec45299e463cec0ce8f4902a2113c109822923aa3d4c70880af0c9601dc087843911ce23148fe9138887306d41ff882710d607d48d3843a84273844789807902a23cec0ce8f49089e02bc0258439048a46ac7a98513230a21ac47388970a86136429485331c2209145488079037a054416286c715d63d3c1af8663042514a619490d909bf068c84744399e7606747a480af1e4610e477881510c960ffc2278515087621cc45488c9047644ec8eb92131ea510e67918f491e76043c21c8873115223240a8844f0c9608ec86f913b23fa18743638f2f0c363d447a68f4f080a13fc33c90b30de6442a21cce1100f20544227864b07fe10ec8c2850d1ea609ee19b8166833b02bc79d8151033a111479784f71c2243c431d8f4d0d9a05420ced1791e4606740a8864b07fe08ec907419d9c22054430d8621113502be79d819d015e3b1413d8313a2fa3d4a13dc27b02a109fe24184aa833b06747a4427b889e144c8c2886b11ce225c7aa419da2f202be79d819d1e923c8c76281510c9602bc789822904f63bc428a914484f73d2470881510c963b142278f23015e3c4c11482151e5e013c20291d51ea63424682827b11ce225c462866923fa187430d8f511e9a09fc286852b0a52150c26c90a884ff1b5c20281510c960ffc21c8e1100ee0544325816502ce06640158e8b23263d3c33086790c3109ee0a8864b04fd02be0a88f23089e3b1432583ff1c2206f403c80af1ea6199413d8ef10a2a10ec439886b10e222a447388cb1192225c400854323a2138c1878f2f0426449c2028217240909ee7628f23015e3d4c3328e1100f206f40a8844f0c960ffc849920d042e08547978405235a481210ac04321be418c89a40af82a2113c7088513230a21b4439886b11d222a447387c10fde232447088970a86151426c84df09ca138c7a88f2f0c7e10140278433091a38440a8864b07fe085408381051caa3a2c01d823b0136244400a811f015d08560a88d07042e19a42f486c70e321c54189850a833b46247628f231c22054479d84451e5e45747a882e70612199c0ce8f1304520954542419da3fe38440a88f3b088a3cbc791915d0cce1c343af8e1102a23cec2228f2f22ba3d4436a843f009e01e404c85390c96341c68185e3020e04145678e551d16157445588fb11f2212410a8ac3033a0c647784215842e0c3c0fc8351155e211c14f82a110a2238c38b87190b6e1e620cec079020a041c4948ac306220c4c13d8a9b033a153487885fd0c76477410a419d958624a456681650e26066c0ce8ad3212a1afc25c50ffa1fe19a28c4d1891e75424e0de8337212546268fa8f2f2432054479191f51e5e08ec5458557231148660a886210c960ffc10b920ea3eb38448ae846b23e9485e464913aa42b15e429b5201837a0cac332820ea383120c25a51ab837a) (ReplayFast.packedGroup 6 0x433408390e501363d342248f15053623c44524f4d813601a47888315053623c40f84eeb80da3bac7a68ee8a28b1b4477a4f519dd201ac7778ef5044a3d4289cc3151d8d44de79084411e3d44d679d8f27044a3c32893c5e70831448677784411dd91f163fd87c4a22b140c2bc84a6a213392c28a8e56a1ff18ec13f503b89fe40ea872ce530892395a866cef9218211241108f14a07b17340d04ef99e4211247924ef39de611247774e8b890e02823e0ccff1a02160a14fcef508963bba0bdc315062e3be206dc0af00ee0a7c00d8031009e01240bd90cd02c6059c0c9830f1d16036c87087c110923a4c81e8e8d0eaa3a523e0c7c11d063b1c681865710ea054415e81f6a1c301b485e90d71092197c108829301c61fe43fd907310de444c2f386531e6e397486dc4930831435e0368e4d1e1e343404d80dd214b1fe43fd907310de284e8f1841881b73a2c14f801b00ee058c0c98167219a05ec0258049009e00c40578e891ca63cb4761809b092606a406d865f04220a4c509841710be1fdc0704a1389b2138c2ad8f3c81b73a24729809b061e284c78890c100d60a6c19680db1e8a1fec32a90a494273a247298a131e21433e2e5913ca19b05ec14f804f015e3c8c3aa80af1e8e430e2208f38a1833c441108f209eab1d3c2844a13813601ac14d8a1292ef3a242208e8682f702bc8498e8b00ee0a7c00d8167061e058c0c980af009e012417f804b006212e447385cb035244f44bb88490652198c1088293217e3d54036817b01c6192c3fd886f22253d567aa8f20a17f2e8c2628b9c92ef25dc854806d217a39347878f170136109414880dca17b01b4681886f0ff60a6c07150a99e7e0894788497792ee2e747638d0ca14b20ac0fb4e8b81260a7a686ce4d09263c3a17fc2ff1e7e115c796429f80ee0264686829f042e09241288f0d1d0a3c8432b829b00d607cc41587fb01be026c0838e4e9a1b0a7c03b80af0132343474582450da23c9a745c2171d16424e3688e8e9a1b01dc04c8217020e0a7c05790931ea625dc22587c11e2e343472c4f4980d60a6c32681f29d173bc43688f170cae3d247458ec6a1270914823cf2708963c827a9ce8f08963a227a4c06b053607cc8a780e29e6b1b443648f5e9d8f340c8bd8d089a230a6c684882b0ff6151472f4d0d8536026c32b8f4e9427036c8a781f092ef3a24729809b1e220a6c035904701be043c3fd816710560c3c0f844258926439217fc44b08823cca14fc07701320d1403b8425053e092408382ff217e12e432d909521510bfe84a88e712ee043c896915502e6066c0d184b721b21aa4203857f091600bc302905708620bfc2804977a12a239c10b90471ea6284c4bb4c018f823a347a88f1494270d14338873d0e6e0c2428291f11eb62b1c57a82e709c63cd24bbc7c10972196c10b8345015e19c4849842f12ee397479b849315e525de329911310da21d48398151011a3c547268f0f0076138c24984168daf01b47a8451d9e92340a14fc34500ee09540de8c010dae01dc0578425020e12e41a282550cc642544738ef1053e0cdc90681650d7e06a42e587330ab644f439c860121490a7e368817b87fe050c7478d0d1a223d8c72c8ec700da194c04d803b222621bc43a87fb01be037414b829f0326058c08587cf0372284c28e819510261f1c1cb817b032225da7aec63b085d1b5e212834500ee09540578ef10972198c1a280af217a0cdc906816702ca1afc1f282a902ea04540d387330ee61b5c1ca876703521eec3c186d10d9e3d7285ec6d11eae3d8c81ec51315ed10961a28077207a109412490bd217f043c89681670336068c3548743216942f603b8425212a12e432d8249207a0d1408390a9a152176c0d484b702ca058c203848905a200ac857c6710e861d3c36f8618a153425425c865b11ce156c33887430e9e424c852c42f0a1142562b88579096d424e47384b9090644f425585c90b9619e40b281630d820b44829c3df0675411e7448f111d86394c0da829b00d600ec04d80df0ff21fec41581f103e60c3c2f8816702161f0a212c077068a09540de84251803043c8aa84b7080e122c0174425a07a02bc1a29045089611047638f3322ba3d8418482e7084a178c7b2442584aa156c2028d13097202bc26184c70d9e30047b28f5d227a109439f86790b96442c0b282d32295411677880aea07b01dc05788e90972239c791865b080a18d48f8842f090644f42ba85cb02ca058c08382d1005612ac33c86190e3e1bc48a54f5584763cfa7a9c7c11cfa3afc7a8cd030cae0a6c7a44f4f81be453c0f948e991d23cf42258f569e9b340c32b829b04423d2643a815103e53cee11d82211e2d3cbe33182109e473c8c79e84411e613c8e22a84491e59239e2b388e69e2723c40fb4ef18da23cfa762c5bf22793a2e0c98e55861e059247dcec708963b0a477c7ff002923a623084491e7d239e2b584b691cb162c8664117a096045a218c4050861237e229915291bb089c88448cf88d2477a465c06523e515060398540918706f484a427b80fe09ea460c44f23f922fe0309202917b01948c648b580de476a459c40522c122a603991ce914f0ffc8ab48a580e64542178c11105e1228e0d990bc8abf1dac2af48a18ede436a0c0c16d0301065e0b781968eff1dac3bf41cb8366072a0e4c1b30391))) (q (q (ReplayFast.packedGroup 6 0xaa47898f410cf2062477780691dea13847a187491e8d0626318824900f2041c729846d1e5a340467f86671a1a197c108886707be11bc21f80af106221241978395012a3b0c27e810f03121d8409b878309be1a8a761c03f09263b0c271841710c63d1c3f88783016209bc3514eed9e6214547764ef58136124c7a24e5987ae0fea235c5d3109622b2148c0af01b610fc06e8079208a3bd423586d11e6601b479a86631eca025c08382111cb20a4c04d803f0926037c14884190c521d2c7b04ef5a08a01b406e807901b610fc77c8f57012e041c72c809b1e2e3d7c331821110ce0a4c06f87fb10de10dc8c285151ec60cdc77a4f1780da384415091e89e2b0b2c1814f1185a634122a2ceed1ca201a42a244f385520e520c5c26d0c31045e2b885790975038e0c584f3022d0386071800901c13c3e2bb8581096d13fe27f84329de3192c31091709dd701b432991850a2621b4437887120e61fec43d80df0e32000c2f484c508313a0e2e581a09a1b3cfc2378f3c83ef088445240dd81ba02bc06d81f71d1a2266237909283ef037474180af01b63a2421f86d11d1e3a543ab873d1d0a3a4c11091d481bb036c05781f701ba3c542378f1681bb02bc0fb8ef100da036c21f80dd1dd2145421b886d10de1fbc3fd889908da041c6864e4d8e021402686cf0f1c9a343404d803f01620aec06f4899815e07dc78b40dd887e01dc08380dd08da3c5a06ece4d00da3c3c686803f21ae064c8968ebf09c6037420b85f322e907de778806d01b610fc681886f0ff63c44237829b01be026c0fb81071cad07de778806d01b610fc681887502a2195c14d81f710de1fec06f809b0dae088444c831f020e397c72787411cb92266778806d01b610fc681887502a2195c14d886f0ff6037c00188991e2211b443690731dd63bb48b387511ded3c4606d843f1de2340c43787fb00da0a6c36b80df044a026c0838e58913322640714ef19de23c4278bc6d11e2d3c4e312809b007e09f4779c0b120ee1062778c0af01b63bc42368f2d087e3c4c14d806b013600fc24980df0ff241cc3f784190162179c1608ef29cab173c0d84899832639540fb45478086138c2a38899112e41cc87691e3083542a62718416a14b120c252504787c60e527a8d09d10e103761fe809b092603747a84f5390ee20127a8c85f082d3d3e29d8a9081bb1fdc3de80dd021647da78ed0ed1a053c6e33c88b292ef120c86a429f9e3a1cd478d41f18492424a06dc29f03e201e406d824912ed3d1606f8291082d3c867778eed1c9601b404d84931803429406f49778132013c0248a8b015e239c83e8af3098a2be40d788f1858a2b9206dc0db053e02bc8a28ef115ee147c28a88f1015e1b447b1873f1ec923c63688f568a83187c3344425807e10920f8c1f10a823a2474180db1d020a7c4788a8b04423a147448af70a3e1d1474948f1842e09444bb41f18a820a7c06d81f111e23ba457b85151e423c52478c0db053e07c460090bd1a0621d40a88af70cae01b40a588f09e7718a420d4c019a0621bc3fd806d0536037c04d81071c9507c62a080db053e07c454590c10eae3d1a0f8c21704a207c477586d715ee14546008f218eaa3c720f8ceef1e220a6c034821704a23c8418a81f110561fec06f809b1e27041c72945418a823bee7478ef98da202ba688d21122f610ea4bbd1391d09150614f80db0a823d4454590a9226a2bdc28f85151a2225dc78a4d1195ee01a47a78d03217a21d40a5815111e30a6c0fb4541853e036c7a8806904aa085c083854115ee147c28a8c0111e225de3a38f1a91e33b1c0a590bc8a833cfc7888e530c9a433225ec5cb07c20682216c29b03e50a7e057829f085a3a0c03c8977097a3d4a216c29f11e202bc7a9875b085a0a7c05788f11ea625dc8cb8e7d22ba3a44742830905ce0884542442d81b60a7c74080af11e23d4c4bb91971cfa043474482170a821d0c749429f91e2036c0578d1100f20a7c124809923861d3c018804f009244843aa875b061244dc861842c91f7211400a442d80d2394c7618f431e5a026c08682e709ce0ff48a7429f9a2201e447880db015e0bfc14f804f22ba01a404c8245020e3be404d88fb0ab63d1421648fba08e3c4c17f84d909ee23ec184810d00760b9c094892b229534464788f3b0eb602bc4788f3b01b61d540838efb21ca11041ff80691a223c347878e4d22ba18d48cb809b1e3243c475f830909b2043401d82e7229f04a48a5c92711dd344605788f11e76036c3aa81071df643948a58d11226d452e1ff9197036a01a414d8d111c9e3b0404d810d00761f163e280de9a23088468850e58eaa3d1a7a6c04f0c6a10ba688c0db0eaa3bec03483151e8e041c6884f3b91e2036c057829f00d23d347a78f3b208e43940838ef92152026c14d822501be1fec437843d0a3e1d1c7b150e59e9e02bc06d90e5053d3cee7a68f3b053e3d3c872c069020e3be4866c09b1de53d3e32686571e7d3d36788844b1e2d3d162ed913c9e273d842258f429df339642258e529de70a6c7a748f1815e3bcc4788e8d08923a22779cf23009e01e404c824911d123c605780db11e223a47798069020e439404d87451df2112478a8f590cae0a6c28f80df23ce10f277cc74500d23c4414d8ef91e8a0c7c7894ef98caa1d147a248f1815e036c7798ef900d2) (ReplayFast.packedGroup 6 0xbc63219024855702b47c485451c7e08ac01a8eaf00c2450c7a441b58a8a38fc0da8f67006a3abc03082f11ebd06d675780ad1f120a6c2a28e3f0446093431b803500c2020c3f187e110b61fdc21685f10eb640547a587fd0a8a38fc01a80ad1f1206d475780610f86026c73c805303ce0b6417c812909ca4082056c5451c7e3abc03084fd203a02b47d48f5910621d44784902105563b9c1788f67113610fc3ad8085202a1f9c272909d10ca150a178c22f0c560ba485442ab89fa40740568fa9048e20c42a28e3f06a63d9c11782ab05e23f521a9c0571ead0bc68cb90bc855713f480e80ad1f523d642a28e3f1d5e018415588230fd23bcc04342ab89fa40740568fa90ea240843158f5921ce3a4c73c805109fa40740568fa9048e3bbc6fb8df505760b0c5418a8905560aa40c383f505e20e52109c62d042502b60568f671d5e13f4799901c815b151471f823909fa40747578eef0cc601846fb8df51136090c6008fd507fa00e47a287e30fce1fbc4228e8f00fe3bb4433805300ae0c3c73c8ee7013624441a983510f860b0c08e80ac9d1f13f480e82430a8a38fc11c8e8f217930061218df71bea3004234807f217b40547f885331e12145454846db8db60b5a799c5451c7e08e401b806101061f8c8508f411e6504fe028813ea16301fc1948866a153073c41187e90105429e02b86410602079a849c545011638fa83bc6231d254116321805b0865409602d91f0a03f11948054f65891a10627b1c051030e461c35484d905b2394420d4c0180b630027b0c05920753d7e3a890208a8f151471f846308b2151c80a4c0184863002328c65122d13d662a28e3f006200dc01a8f671dce3d5e12686371ea30bdc0f34f4185ca3d027a2c545010638fa7a1c62d08313d0631581ce9e6f111c8894f358c5a436a799d0250e924082797c64f0066446a796c4850d053c86165833c9e2f3c743f04efb810e441c0f94eef9dde407a779c75b08ba4052777c6c920153bb603f8c009dd7151471f8ecb889a402a761d0f901091fb63de87ed01613a562498a8c9d2700f413b90e69d23010c17181ce80df01bc18a92108a8b326c2a28e8f8eaa4092744c045088a073c853913a9d0f0b2c1ef833c9cfb013404c4e45876a41522a2ce451ece40547f88e8f203a113c0838545042e09047438f888a8b3a247228f67009a39e42a281e7076a39f22a2d0151fe23a3c80e844f0c9615147228f67009a190c3208fd5204200fc8b3885f21da03741a08f089cfb3a2482a90151fe23a3c80e844f0a8a39147b3804d1d263e247488e7c9d2701e404c4e91844a0a6c5bb4e8f9fe24054747844920153a3e73e8e451ece093c31b85451fe2041c73c809b1e2e407c746c65b0ce93a267228f67009a402c368901d049e395e31b81e48a8b3fc472b8097012210fc7228f67009a37dc6fa8471180218dc7c481e70a8a3ea41108e878dae39f22a2ce571faa10fc7228f67202a092c17b90211dce18a402185449cfb04147574e5788da326a722ce571e1239140e19015020e39e414582771cfa025c5404e7d9cf209dc0e1828b1cf93a0626591c69caf041c0e190151cf20a2c13b8e7d1cf209dc0e1828b0286395c80a846d012e3fc4299901d0a2a08c45b54e7da0162a842248ff09cbb168413f4e579faa01143169015020a041c757900b1cf2115413b849301363bca729c0450c5a391c1718e5190d21f440e74e4b80e6195c8b44e4789c6106a722c231043208b480e8f8910623ea2686d0b106a9340628a84490875326e27e901c9803197c31b889d90ce08440f384df03c9226632181e690cb14547f848618c8607923e4c7c910e11e0e02681e08db3170c8e94547a32e3f522a2c4e32362106a27ec6d12015084e022841b039e136410944af8c9a08ac0f944a9895215ac25744f38cae01cc14e851c865f010c85442918c4246cc21241f1855a198c8484189855a3cba071cf5121dd037603886d881b71bbc30c400f801e3a240718e8101b63a3428a80af01ba07c425c8a9100f2198c10882a9020e0b041628e95154e2bac1fb828681b7003c06d846f1df5038e0078e89193a326c06e807901b610fc05781891092041c7498e450ca6226474685130522197c23688310422219c743830f07be0cbc01f80950a8a3a444308e7d01c613f427945458daa459c38c887b10c90a4600780dd031221247498e89015e036c44c8e8d0a2601e425c8e8f0cc6219c1948e8504762a420c4c00f01ba07c4057400f81ba0a441248079020e197c108829301b611b4237843f015e062403685470a8a003c72b809b092600fc600400f80f2092432f82110526041c2a2806d10ce0c3c3c191091c9610dc43788710ff60c3406f800f029d1e0e036809b007e037c79087fb0a2a21bc21b454580da3bb42a291e7086d151e0c4806d015e0374148824900f2041c32f8867061e084414980db08da11bc21f88490a8e395c7ac809b0ca647aa2a3c06d0f06151c896819301c243843fd803f10de461472e454780da22747238e5d1dd6151a44ec06d013600fc06f8ef50ff6138c43791851d951e0e0368e51113a3cda071c079037a012c0879155225a05cc0d182b50d520dec1c8826b060a00bc20380e28313037414880db08da3cb41248079020e394c01f80af0926026c3338d0d0cbe0844149843f0972)) (q (ReplayFast.packedGroup 6 0x180c01751d7878e0fba8e7c17502ee272c4e6802ea397472c24a849118f1472e63f84971ae546ce8d98219045e30d28d9ccf5044630c28d8c37d071e0a348d3817502ee34e48d8802f0376345410c91b31b06368432b8c8b0376345413b89a7007a18148e5842f087e446c04b8c50a39716042b784aaa3670df41c7828d0376345464582770b0215bc20584ad235a272a8d8c37d071e0a348d38c8b0b0215bc20284ad1b0646cc8d88d14a36734e46d08657080a360c01f860303ca085c8d98ddd049e3144223911aa3671b446df51a78b0205d42b78177037a00bc2028603095a469c6458d831b4200fc8d98d1503ca085c120824318a237748e3c45f238b192c88d51b3880a360c8d8c277139a46b62498dbea34f15bc2c08405095a469c2b78581080a12b413c89cd235a31e42488c7ea35b10148d651a78c0610148d3827d139a46b624b84951ae5469e63681e504861b34643519d8d8e323a8c9c27918d922862d183b911411f2628987c923094636055818290af18ec31c8500907f0f0c19083ef107e215a33fc7750cfe160a8c5c1bf037a0aba8c4c15502b600ba8bec5b30eda05b42c5884aa28b0c048a2517984d60ad2382c405080e129237ac6f50e0a18628bac0cd032115ce2bc85730a6145ce0cb916ba112174a8b4d02d20620f5486d81970d56035425f51618b86485425f51578996170c2a590790a5e1c340a19140a2ab3ef471a84471fbd454e22c84571c7945467e28e2908ca3f4a8a7c5a50f6a1be48a54f898ed63e228a5c3bf0f1542762d5909ca28b19040f451438b8612fa89cc6bf056544de1f382b78e4617143d242b3856e0e0c15951218e46211a7c4cf890ef944260fc90fd8e2a0ac287dc3e70f4d43e6332820ea1df0ecc83a50e18d62436e1ea85bb0f31435e24580a0a19b18f40f24f3382363cca307c6090c1d430e2c9877ca133035484c50c18b92238a85ec63d03c542a6320863d0f1d42761df90748abf164c2af50938f6a417e37d878aa077122c07480a0a0730814897502587921e5a810c3a50dca1dea805c0c12015407613280f50d7e407280fc265203b0f9c15a50158d621e62805c0b9005d3fc616583069fab129c7d4c63b23e13e2642688f49ecf14142bc84aa9ebf16743c5485190a21262773c3a51dce1dea7aec83f10293d6681687989eaf081407682ae9117203c4454f4b8c7a079a7a4c3ab0b2e3d16342877c9e77074c1824f338dc20c1a784c07d005d3bce064828c9ddf03d48924eed87aa1e5c775d02f032d3b9e82f82ee9d970e241444eaf89961402747c3830511061605581849cf30f6415a480b8e261e5a0c2c40d030a202c24d41858742163405581250309202e440880a91232244480485190a223d271fc28704d21a826fbc0591eb937d602b81e09a23050c386833c993707e41574c0180ca114432b808921f210ea45fc62d1d25151611681b4896308b474943539d22207404541b5808a3d048359166831f01ec81c40ad9802326c0568eef0a8a38fc6fb8df5096612c40c78031006e00e401a8f671faa3b9c31b84fb23e1063e0c78ff10a8a38fc805844d117e06d4043418f9dde02b46008ff10a8a38fc805844d096212cc45f8c9b06a606d46fb8df50fc61f8483990a121da340c8898f890bce06f403e8243048e3d9c7d48e93006e3d0487381cf1cf2408413782e3013e3b9c028903b1faa106424680d3031e412c2c18113005d07ce32b81f29803326c33983529223440c74948bf8a8a38fc0338ff090cb01f40f847e7806e440c83b43539fe23bbc05681891f12195c3f385451c7e0d4c7b3803700ca06d487e47f78b821e923f3ceeb1fe10d4e2a28e3f06a63b2c7f843539fe2151471f83531dce00d477780ad03123e2403281b521f513f62738f3a86a71f9c80e8eef06a602b40c48f8900ae3d5c27e810f0cae151471f8065036a02b40cc91b9211e14341878d108fcf151471f81b50fee21947738057214e0bdc81081e70c3e1f9a432ceef015a06247c485451c7e01940da918a8fef3bbc05681891f12151471f8065036a13f44328353036a02b42a28e3f214e043c810861f11be00e40198fd51cf2027c8554353815a01ec7f885451c7e0d4c80e845309fa3bbc0c48f890fee151471f8453036a019417b8865a3163b9a3fbc5451c7e3fc41a9901d002e06d40f3861b0fcf190c7ea803911bd13f677780ad03123e2478481b522723ea21a9ceef015a06247c48ff100f63c2400b81b50c6e079c16c83531f52229418a90dc86a702b403d81b50eb642f20dac0ad1dde085c0c481b51f11062603e8188836b15141118e3e815b151471f80ad1f1206d41a9821d0fce015c7b3435386a613f22a3c64d21bd0d4e1a98fd50a8a38fc22c900a86a706d40568f890a8a38fc757806100b21f9c2a39015232e40743fb8f67006e0d4c3f0885b117d1fde0568f89036a01643f38547202a13dc757864323e23fc421f86d68fcf06d40568f890a8a38fc10e822704563d9c7d48f572039151e0da87e7203a402c2a384fc8fcf151471f846709fb424c0568f890a8a38fc75787e110b613f445f901c89fb1f8487681b5015a3e2480585471a063fc21a9d01f010d06d677385451c7e06d47d480ad1f12089c01a8eaf00c2020c3f0885b085a02b47c486571fe10aae17181c8836b3b9c0da82ab2039) (q (ReplayFast.packedGroup 6 0x29463e85ed044608bc11c8c7118da2d0463a45ed80ce05d40bb85ed18da42ac8ff8c79103b021c3f19073237610622f6c067001218c41c7837d038600dc14380870fc61f8483990ed1e8631e43648c8f0cf21a8c3288d0318e102960f88a0d001216041c7837d0ade00cc2f681c3045e3cd414380a5094e35bc8f78f2f1b0d029605285ed06fa0e3c0e18287154610141be838f03860a1c00481f1141a18c40ba8177103a00bc0de86130d46226c11780331a5a36c40328781122218ac6d4481d86fa0e3c0e18287045e00cc0b880590846109c5998bd1113632fc092808b103a072244dc22f0066019c8e745ed806607c450680090b020e3c1be85770ade15f42f682870f82019c44d82391d862f3a44dc067006618c479780871a321f8433c91ef21da33fa2f6c03303e228342c081750ade05dc85584a70bda35bc44d8217048609346968d4f00ca021c3f187e120e6216c20c808d0c52377244dca8d02ee05d48558223047234b444d8d4e8bdb00cc0f88a0d00ce17b443a87eb010e085c11182390b0215dc25a84b7031234943ab8d468bdb019c0bb8175215600cc0f88a0d0bda08e404387e320e6284c1218d1c942704242c085771a06444c2f384b50832062469445ed80ce05dc0ba90ab006617b45098bfb1a3b340c88991271a512fee0bb8175168342ac44d4a1380ce46d244dc89b0eb611ca2f6c06702ee05d485580331a9646dc8398a12814b00240f88a0d04ee2d043f090ed014a17b45e7c5810aee15bc2be87c119f2019c5fd8247106246ac66b88a71a3902965a087e121da216c3f1827704de00cc00481f1141a18c411c8bcf014a3cbc2f68d190cf247bc67fc6a321d619445fdcd0319e91946202837d0ade0e2c2be9205221517b6137858102ea15dc2b781772156129c20bd1ef09690296839827704de16040ba81710ade05dc67f90ab094e35bc8f783fd083236942f686290ca236a46969145048632fc59580a5082d2f3e11c81f1141a16040ba856f02ee019c0328d2d19fe42ac12184a715192d060f88a0d1682019c03280631a5a33844188d4f0472022a5a0c033010928362c0817502e215bc0bb8c87189a36ec6ce8033089a0ffc0339215179e09dc68781bb2156129c23a8d7f1682283450780a5005e015c66391b7082f41cc3e1811f082d2f3e6438c4d1b76367490a8067089a00cc2c0817502e215bc0bb92131a1e06ec85584a708ea35fc5a08bcf141e00bc02b81dd198e2fec09280852203440420b521380ce11340199212a42b019c226803302ea05dc2498d7f2156343c909c22f239f46ec4884f3588b23cd48e75211850e1a9a776c5bb1dd9315662286c918a9483e318838b0afa19e430c87510e8a1b7a883c087220e1942902c6ef0dbe1cf43c54f35a0d63cd2901c2391aad47fe019803918f147f6327911aa3ef08bc11c8cf8a3eb438c05851ed86b60c1a8f1c7570ea21e2a197c37d0ade0cba8eec037006631b28e7c22f117d451602b91449947328c223845d1b3a47d46cc4ca39ade35fc2288d790eaa363a0f8c1f1194631142258c40994707c423284531b291f9e3f3845f239d1f9e6228457187907c68d68ea5047a05d40bb803303e242ac3688d951ae6019c155c621010e1fa490b41f19d4a0aac11e86670b0215dc2b7857d0f821f9c363806500c2018c6d28d2d194633840c481f106520972155c033055541de1189076a35b1b4463f4d43a35a198c3308d42a35b37ec3328d3ca327019c21d4ea58da231126f8c679221537766d68db10e6a36a2324c6490cd137460ee82869b07019c11980889ab7089c044432f8e9e0cba4f4c31713d1345632d84b4999719e48578674865f1d543c541e38a263002041c1d1083100260048ea503c63144026837d071e0a340418d831916464c6df856f0b0212b42498aa283c700241be838f051a3a940418d83191600c48ee8d1500ae078c6ee8da108be0aae11e91c483c7360c8ee8d1503c60aac19741e38c6e085c111823903c634e46ad865f06b6219a197cd831996478c3f1907309fa37c43a78ccb1b0637448d6832ea3c7021c0338da0a3bb08bc45f88230fd2022c155c4591b7d020e018805b009e01648c98d1518a2332c1178083006247dc6d04083991608bc3f190a121ce41dc155862b1bba356c3a88df080133a941be838f051a00248ee837d071e0a34752800923c6020a8f5c09b0161478e13e837d071e0a342c0856f0956478c62251dd810616042b7804f095a013c13e91ec810716042b78c25009e0134256919323d900268ee8ea5006247ac313822f1d26208c3f491f7045e189c74988230fd2207c3f8827d0062020c00480b1092a36528fbc067010547d63aa8db0a3e747cc6ca84631b3147ce22684511b6d47ae13e837d071e0a342c081750ade05dc8f590ab095a47b68e58aa2a3d71b3c05751e9a202021a789c4971e25479e2da9172a3c7125455151d98cbe08428e7c4651ae546c62c085770969464e8d89193191546c613b827d1a29469e0ba817723b13a968d8837d071e0a348d385810ade12ac7528217239e31c410c822518da395c64351cf82ea05dc13e91cf239612548558d31043202ba752c17502ee477413e91cf2396125420290ab1a62365401780af0cae01cc30281cd085e206c21f8ea4a3bb1b3c63f51dba20e021a8ecc1e50376) (ReplayFast.packedGroup 6 0x2376316804511b926a606486a0895f01cc25747e5808a1f9246ec4fd05d2394240ec0450c5a439a3f7c17502ee26a44d5802e806300c43cec5810aee1f9a2bec027222d00c60528031001246c401280270c6219e432d86190f3a15dc1c2838b0afa1c6c3d287490dbd1e762c085770f3a1b023f3c103096d1f9620c906b21cd1e7607e84b68103440c040451d81ea0aba257c6570a3902063168e908063020400484af006210fc29487e7006212bc004843f0a5235fc22c8dba86a706ec029802e806300c4257879d1afe00e4107800902e205dc6ce806706a6343c142805301a6123440e435380ce1e746bf87e500a2331c31680670072083c04383530fc6355c83984fd1c8e37943a98dcc8fcb1e746bf862d0072083c0b88177010e31643f1826f20e63d94069479d841e00240ba817102ee101431d8055094614a421980d304de0a1468780370f3a34d40de802f1b3a017c03e807f010e329467287e30fc2428487690e71c22229c3158de11bd2350c3f7479d806e020403280870fc64284873862b1bca13d423c4031895e1f940188039006e1b443ce80088fcb1b446ca820f23891e763ce817102ee034c14280ae8f3b128c6b944af841e0294787807d0f3a1f942578c711a5a3cbc69e44af841e0294787807d0f3a1f9461284af00664672257c0a500be083c04387e110b612bc14e80a500be083c326807d00f636946758a13115223746fd87471abd3096052805f190e34d46f08033220d1e760528f0f00fa1f943ce8d9d190e34d4600c033231d1e7678787e5014a01ec02f8017041e1e7441787e910e6021c8ff8033006a31f46348c651852192c06e8c828f3b083c3f2879d0c96446c01991ac8f3b083c78787e518020024052807b00fa34b467091471b5a19843ce8db09803029403e8293180236743688d949803029402f8c01190e34d401986571df53006052805f0da231fc698803323b612ba3cec6790f391fbe78d8de48fcb1f94229844d1b751f966ce84651b2917ce83d877c841f002410b820f0fca1fbc62f80a5184a01f42f947ef847a08bc68745f38fca16042bb85f3097d1f9610785ed042e07dc6268c5f046230c22f9c679041e085c1c5857d184a198c60090b1047a08bc6ce8ca519ca343c1ff80670c7a317c0528c87004e005c019809b2216079c0f282f705f209bc66386df021a480414980df0ff21fec3f787c310de1f948f585f31e6e02142468d7f087e2032600c23d2405083e2f682170b0215dc61c8c5f014a07dc1078c491801083e3a2820f0bda085c61c8c5f03ee029403f8c01185602942c0857700f612fa107c5810aee345461c821718be029400b863103ce17b40fb8c8b0eae30ac1ad8c35071e0e1403e82b5041d322e10b86311872317c052801703ce009c2f681f703760e3c1c2838b0afa0cf4600807d041e0ad433c86190de61b7a600c2231801317e0298c8a987317b46478c31045a30e43ab8c5e991f08bc8fb87571a411f363e691f8991718f414281e498f304040524c75820e0292004c0091b7d31b6297915898b318b40228c55a206439a628c039231d312603e84b697f708fc04540098b0215dc25b80090206322a004c0a317f632a46248c59001231441118c5498b334e403e80a4989300246248c5098ab0024628806500663154043400997f632a4051800898ab1f848768d031b4131262268da0988b16ec0cb400980ea0022620c057234d284e6d28ceb1a7a284c6ea4c3d8b2e0eac3be4c358446351a617d03307dd30a60ba817122fd3096111823d1a69300611c8d24887b113479741f783ee31443678c4483ef315460080a517f630a403e8c3503ee08846158c3883ef30040528bfb185230ac03d8c2f00fa30d46208c39062a07dc41788730cae017c763843d087e14546128c4898570094013865b241d30963188025004e0e2c2be865b199530067528c4c91df23bc0944bfb81aa3c3a5e7c7230a59284e28a8c00917f01143168a13117d2d065bb82c1176d284e8358418941b062425b489b8f561e2a052c0a50bdb16042bb8417820a12da197c105055d07c61728b60814b02946228d9500ce17b463f81f1141a16042bb84b5096e0cbc8c78d310312226c10b91cf015d0cbe0528d95188a07c45068009071e05d41be817723e6111c1978d7321560a1a052c00903e228342c0838f02ea0df42bb8177014a123420b85ed096a12dc8f782872156328c44d8a13092635bc8c78d28942731f48c78c708bdb05d40bb91dd215647fa20bc0a5091a07c450680090b020e3c0ba837d0aee05dc6128493187a42ac1438416814b00240f88a0d0c6216040ba85770ade05dc0528c25188217b461890ab094e30f401f8441236219e435084b718be1e0462c86290832217c8768d03186a226e12181888ca303d408445ed86fa0e3c0e18287014a00240f88a0d0c6216040ba8171113630ac8d886790cb647bc35190eb0ca201642f690d50271226e2c08577096a0df41c781c3050e309413b800903e22834318858102ea05dc33c865b23de1a8c8758651080a17b486a84690846312401789cf09ca317c3c08c588bdb0df42b7867523c6094a197c631065d029600481f1141a18c41c7817506fa05dc052844d08b247cc6b790ab050e17b46d2832f8cf20cbc35145ed8b0215dc35584b4814b07c4506817502ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1684915431b879e16ec68e831b03293c6e3b98f1aa2df0ad4157866310cd226e1dc86fb1135209e2d58171213a45bc33c8826a47b1bec3d58d42826316a41db8130a477134c2c1523991d61df2688c5bb07aa40c48168d10a46f0c0c3208306a46b1c3429b52338d0a09fa6f2c2cb1bc90dd640b8374a4630c1431e8f3aa45f095412e8079212148b603d8160854b0f2c816883d054a468a915c54d206d48a62e381a0a44f1c9419e503fa07e21aa912c5a10949488e3ed89008eff203c3bf52218af615b4281521fa09e0fba292c4c90b7214928b7c76f190e209c2e6866122dd3a3e74783faa43b10cc8228055050d476e1da81dd23b5486e00f802d0271486633186c08e5f17243d387a50d661cba8a3c70d0286451a90bc239047a088c7b552158d56436a909c3ab2081483e268871d0de63d0a903c48323f145161ea85bb228a436a902c4451c5546f61ea91bca407386c1128e3ca4030b2c19c51ed814647b2632c3ab0b2e31923bfc8f70efd47fe61d823b189d18762b3861ca3f3170c25a51f787120a1a6eac5a51ba931262e48c6918921e9a8f9c5b907aa202c0a59144a3df0bcc1ca51ed8fb631c28f1c2cb0e4a0cea8eec07702cd476e0248286a37b0994157905d01aa1aac8de8c44a39f01e4433502fa05e3662894c25d04aa01e48944f63808a3d8a8e3c04b061146f681790daa3771c9464351b989c23e4a8dbc40b09d546d62db8d98a3630f9482141358b4a04d28d7c593092a1df28d6d0950a5d466e165911709be1dcc8cd4f678b423d9a8d5cadf06962a4a461c5cd07d2230a8d3c2cd021e0c0a8cec39f0ef51e5639887a8854b0a943ca519b8596137c1ef87751b7546360e9828aa2ff1bfc0ed8308a2f71af407e84b88d0709b4341516fa0960502819c0a30305230e46190331d9545663398766a2973a244814ccb87020e2466551479a3a451681781949a2334746888194a24f070479a50ff879243fa84cd0db2132311279bc6bf1e6d446e3ba82690729445e1da81df220f1bfc18251038d56035436c50ff91d623dc875ccff1d11431639290149d4b0344752437383be1bfc18443238b2e1df2152c373054a0c8a07ec0fd240d430e0ba82cd208542b62cb83ab215a060207dc66f0dfe1d8a07bc0fb01ed04c60989174a15b416c43547cd8daa1f32855c5a52095420e0958131005d3bc62d08ef0a0f721842835049876a0e24179828691874834461807d094140f62a88532a0672194461807f034140862d4827ea02b17243d24f659622052c53d4f4d87120dec18240f781ee00ba7a1c2cf0dbd1f363e684fc9e770c14183805703c93cde1f390828d0712243414f35859a00ba799c6ff0ebd37762d0841f1bba1402752c5a903211cbe3978ea49e5f0ac479782b48317415c0c583949e5f01f44334f1b859e0e52784c40709693bee02a8432805300a40b3420d80f20832778c41f09493b2e2e683e90f5104d609a81909d871aec30c4ea58e5a1862748c725108d3a263ee83ee9ca321ac08d86e10a0d391e2dc81969bf70f1c0cb4de981a209fa6f2c3e1072937860a585b9032937762bc84a49bab0ed409a80d10321373634590c29b7f076c12e4421884219126ddc6191b5a081c19d4dad8e3e1ca430c4da983a60972488c22f12213696220916e8a171db42854c258cae30926adc0651ab5360e2288d829b4318b4744429188960a426cec4451de134a63808d289b330f4c80a4ce189063382647c5b1191d365630f86488bdb18ac2f645478452151a6c3c3b51e7534060388d009aff01ec8dc4d798086391a216c06b0859098e0db82629067100441947d388021f4a240c401090134c61d38d309a3b16ec68e480b879e202a6b7c5bf23a5357e2df8cbe98ff0ee463f4c71875631c2634c5c918d1355e2cd827e9a9f01147a141f380e607ca2c7c58f2041352e22e919a89fb010c27e4d4780ee44b2453c071114d33ae2e58cea89ff18fc27f486180b621826a1c5ab229534f62368f4c9a0f016c6834d3987aa40c481685bb1a3a065438681430a6134d62c384c50ba934c62ca918c9a5b04cc0c84d29859604d48f64d218b7623ac818902d032e0a8486d4d1d87aa1e5a68cc3ab0b2e201c81a81811e6621aa68ac1f9225d202e2db880a9a1f17041f187a499ff16ec818902d032a0c643cb4ceb87ca03fc0d04ce58b66174a670d0ff094d332e1668c7c998f0ed40b880c509be15b40c84c858b62162c2e94c83990a320c2c144bd82ba12f265fc59b0bc91496292819491df026c01d88ee995316d43b685d50a1622ac3559031224a03540cb4ca58906169c34f84aa9947174c64dd0c50f2d323e29d904899170f7c64d4c878b9a0fa43d24c7f8df61e2263ec2b1056a027c7844c79876a0d9c0e98ecb1e7531c62cb818298d31ae439087a098cb060c40788f70ef913ee02c84fb1f51313634f878c98931acc30c47df8fbe065a61cc721237912861f4903c893f127c2508582986b18e46f84c318072471a0c6c0370c46237a09fc051031a46bc09f4213a0e6428410944ff80b213fa615c5a109063a02614c0772159309606e917b00dd0d4e0ba817706a517b617481ce88f7107c23d41f78df21e2a018cf0f006217b408181f6942701d463c49ab935636646ca84551add26ae4d58d79089235ca4d5c443088236da3f2c62d0fc9) (ReplayFast.packedGroup 6 0x2b8a949c1bb25254a86061802e968b16242c5858716894a661bb87a89837201c0c14c05980a378460d5293837a094a948c8071a61472e7ee8ff708a638ca004d1cb00114a3e31d842a9df718ec77d472d87c61cb495d5267a11206528b5c5b522d60652823c7710596411a8d0c5b10ba545ce1c4837b061544fe03d807d240142f62c4858718293cd682b8f350729426644185d497bf0f441e68bde97e716d41e387de97e3205c0cb4987932e261c2af89a08a4316d41e39172805316c42904021804200a25f7d02d206209941ef909897cb15a436f4bc5a4e246846f046f18de2499a5a9c483019242e236dc4bb0b06133492243338b464a4214bcc690b920a5c34990ca852f036c94d83770f49083e1078297177e2f14549432582e60ccc0d0420f83562c645308b53075e2f9419281a7052e2fbc3b7820f178a0f6407a8265072a45bc01186db11ce1e2a5f7cbc5162e233453d4be5852e2a4a430c861217a44fc2544bc5857a2af2107c56f2532083a192c29725520ebc1924b53852e0c9654982c115510a5e14b8bbf064a0f741a283fb075e2f92192c325159d0c8e1d58807206a31c419180a325810c960d382970b920f743d28bbf218a1c341ee82b7252a0ebc5a982bb178a0c945a74b359b3241646e6429786d20a5a590c1a714f50a5e59a8bef159e2c641d983fb07b2069c0d58b2114f62f946268abd15be0b243b683b307f60f045308b03074607dc2ca928f0302201481891a3052e31125f7cacf0356069c5f7837706f60ebc5f28b19162e29ec95b88eb14c221745544bef87f60f6458c8b1714f616ec5f78d9915792fbe1d28387070a23f44809035102e2b7c6e6858f1bc24a845854be595522f7615d8abc966b4a4c1eb837906f60ecc1d883af034e2cd428ec1f90a392f5682c877c966b2f5453d8aa905762fcc59a8d1125cd2f565f882bb17ad2d4e5ee8b5317ca4bb45f7432585920c945ea4f659eca2b7a97ac63120c1020601c8080a5e70d741b182d6a2ff0d840fc871519150cce1998394904f0d9c8bf46dd87d205c43b883bf20ae209a199c3330db94bc634d86f70f111b7608a86dd05ad4bbe38692ed85920c961e68324964305b40b78b20a5d7168c28052e9881a3f12891c14b22454b9e475885c9d4b0eec7524d2d8b4a0eec0658d2ca5cb06448538286a4930f3c92442eb90720baa947d28f14c1458e2e39162a5c70f7c93c52e18e56058a954c3d725514aae1d992aaa5bf0b2417752dd876607da96dc057050d4b662e18d38a5af05c461552d5873e1df2969c71d09a214b2190c29506414b4613083a10f8d4b3e2fe863d245d4aae1eb92aaa59b09243b2514787be07e41ea85bb1a2a451c19d52a5a0c219e49524c4d877a3132067c1d5019d4b2e1de86ef0f154b261de8394a58f3d7440952c58c7a1a82177c3a305de49c2951c72325454b0e39287a8a5831a1414552bf875e4a52189c2c90625033e0678286a52b0f743d99294a57b0d1c93648cd87b20ebc46652bb85a60cea8dec1f907be46f2176c2c905d9452e1e4914a907f0b2441f52b992061e6241fc347107d0b563b982d507294ade818902d21314a26355879288f719cc2ab847aa49316dc9245041a08221ac08d9288a56b201c93852b3874a3732958d27120b6163a957c5c72545240e1d588fd12063a267ae8e88a55b06ec0de8254a5571edc954c35f07f507de2d181f6a54f1edc94a42ef824a0bba952c5fd0d814a869508b10a54715348b152a198562c0a94fc2a511d54a7618f8d1c98170f0c1e48c0aa53730e43cac5a70f294a6634290eea52f0f6494ac36907f51e5634c86f70f0d1e361f1879481b7169c3c6878b0d261a6406d529387ae0d741fd52918df21e1a8ddc7ab23754a3e0928b0aa51b19cc12d50fd87be07e41ae928d102e240468e90db0e1a1aac87e528d86ba0f542dd8c45032a03540a19287a50e322a945c7b30f494a26370922aa18b0f8c862528787123452942c3e30e4a1ecc80a4f5d87563d72941c7b3177d448e1e787132246202a940c6ab0e1a1e4a93fc205055d49f61688394a4f7099482a828900a618dc0f34d058de2341293cd031205a34441c49098919b099446688fd1026426293bc6c30ef949d634284a8a4e741fc2bc90d48dfb1bf43b35271874616440928180a4df2154936c3c307dd23361d58597100e40d4466509987aa42626f0c3cd1bc1233663888cd0ef949ae132924187ca4902934c8070301226602d88989ebb201c81a904110130b9c4354325829616e41928f5d03290bbe40482eea4cf1bf430c477f8b2e0eac3bf8c708ddb08c41178e1c8dd3014c02883028bd31bb42f486e8a11b0f948464ec38d6a3b0a932c623039d498e1dc92310f1d498686c924aa4bf0c1c02b8304a4bb012c1294cff879e33fc402525b8b760f540ca4e1b87721c1c2d1878e988b0f5462242298452386a92cc5cd01fe495e24186bf097546ae8d58aeca35b170c8d652558d560354159507f883e41fa929c6390d45452e8a58798a4a306fc0de82b0a49f081481c807b056549367ae83209dd7436c1ea85bb1dd5492e181923703c94926389879aa48f0b2c37f86f31b75467e3ba919ea48b1adc35e8618a42b40b490a876d079a05bc818902d188a0c6c06a91a304be0ad2921c15902a600ba920c0ff19d645bc03f82aea47f)) (q (ReplayFast.packedGroup 6 0x1d1439e8f930e8645da20ecf9508863e321aacfc508863f9209fc13f0c6a18c431b87450e6e1cf41aa8843214210747d58f691fae16dc811441d8e7a1cdc3a2861b0c6e18d4041813f17920d5442190a111e2107479c48f188aa2fda20ecf931fb60b9413c81ca86ab2f2404186350c621cf44788bc903a204fc04186710c6a18dc30d87450e6e197439e933706aa110c0228f9b1fea3d045cc84e110461a2c20e43559f723e4c7ed82e504f2072c40d885b06aa0d4415f830f03e6473c7bc4bf7815e011499d81ce97971bac2f7806e979318c43a1873d1ffe2eee3679016967b3f342208ffe8b6f01147a041d18c6a1d0c39e81d11f9a1cf43a181d11c761cf43a1808303a2111c7f441d1827e020c31a86310c6e186c3a287370e7a07442db8b3d1c86385470f8b99808a1384172933d1e812cf639e8635010616dc7144b29a21e073a0e8c1d11c8211747eb41d183a216de228845d1f710746346868b1c2a390c71484e1103a0114835413f8e7a1d0c09f8ff90b6d04fe2db86350c6e1cf409f822d1e7104fe09f8b290d1a1a2c04186350c6e186c3a287370e7a11540e84b29810618d4318873d11e33f5c2218ff28b6f020c39e87430e8a3e9431a8e8f1f2504fe162813f1a1a2bba09fc0831a1a18d431886370e8a1cdc3a1873d18fe0ccc69487950f0e167416282c117762f2c5e68bc90a7e10347e48f8f05ca3cc2041cd0d0ce218c431b866f0e6e1cf404185b718222e6484e8c7f066634a43c48795167a2fdc6078bc7181a04940e280ab0d1e3b2409f8e5a8b6f020c33886350c6219bc39b87430e7a0b145d283331a521e545cf8b65173a1a3c75740839a1a19c431a86310c6e19bc30d87450e6e1cf499a8ae50b6e23c45c1808306962fd2478c5b70e7a1d1433786370c6218d43388d0d15ca23c45c783471f263eac795868b0d1a1f92478c66f1a1a23c22dbc66f0ce2343457287250b6e0b145d345b78cde19c46868ae50e5616dc1628ba08b6f1cf439b87450cde18dc31886350ce2343499a8ae50e1a16dc1628b828b6f16dc15f82c3058a2ddc5b283bb24f516de1e485b7204a0b144818b28a66b2b9416c861b0e1a020c99a8ad70e561c941658af715fa445c18283c90b6e2a841db87970d1a296447e903518794cd61a58a8a81073e4c7d58f2b0d161a340228082a65b14ec6424ff98c6e3fe28dcd1b91f6142662d99099204945de7d28e8f88aa3e826afc5990a01343639e87370e8a18dc3188d0d1abe3a3c99a82c115553fe61168f5a8ad715e42b585009f7f3fe480484e11f7d3abe99f90229abf1cf43a286370c6234346af8eae883b428c20e4d5f8e7a1d0c99687370cde18dc318863522ee357a64dc5b3193545de346934522ee2a84554853d0a7e2a9c99c8aa4a65b18c431b87450e7a4cb4346868b1d1e2a8a0e8c0af1f8a403c99d804509c2074420e533b815e403c1728fa0a65b343431886370e8a1cf4757cfab045a3da26afcd0d0c6e1d143a1873d1eb608b47d24d0d8ce218d431886370e8a1cdc3a1873d26764d0c6af873d0e861cdc3a2866f0c6e18c431a867126764d0c1f6861b1a1a4d043469349265a0fb49a0868d26923abc747c3af1d1d3abe5b28b690a7a16847578b6aa6932db49a2c0c9051534362468fcd20324d147e686e51f4a3d6c1f680451a1a073a9a3c1ab02714d167ad90191f4a01147a0906ba0d610729a1ca8d0d160fb49a0d0231f563da47eb82e5008a34347a0533fa02e13847eb533da21e17a299dc6710e6e18c439e9335152945de2cd91770bc94ce62d08eaea66f3d1c2218f38a66b0ecc3c450378b32152481b5275814649d28f0c8570d421dd48f04ccb859e491466553338f6e43ba989c6fb26254a6e3d58333190e1a4c94d42978f560a5a96ec7b725b91e8e1f387a2a663155c978c66b08e13cb63498f2c8e071a64381878ea4a30e8c0c051d980fa47628f1c35b23c5063611b818c9b0700dc6c14d29877a4bc2341c3b71a5117b602085ec871f1adc341437d871e00c4342837d051910e6039843899530f546544c7da4a231f27c4c39f1f1145a62dd9168a15f19b485745f38b1217ca90fcae50a7e2ba2690c39d243d0b560ba82d4878b0f146904f598b663d642e9532f95fa14f458a532d8a7e2a2a995c30526533d8418153278916034a992c3a703054c8e1e08394a643285c4fa8a1d23e6264a90fd21f03052d762d985b50b622d7298fc63f086513d627a8306a63b416c2af531b80fe44b298cc80718e2028c1da828d07123462815cd1918e20e2481553178b8614ba933d2670ba93bee2518efaa6034bfc71293011c714c562bc856b0a094c4e1dc878ea13342644804c9b993617527accf5911554c462e990710a454c3e2d99024a61b161c2c28afea60706ec981530b8b561e3a984c3c90a154c1e2ba857f09693cbe1c482cb1e5d04d61db81349bcb05cc6f251ffa3fe08e411e8d58a60b0e740c152ffa5fe3f1c2238fe6a60706fc1445301888a38b297fc45308be3ed297ec6330c6e0c1297dc63523e130662c485851831485e574853b15d53876586853b162538662c4858516192d0e2c585870b0a2d0a510c5870b0a288237ac3b90dea1e3a651c5b31945385e90b8e19044a08ec70b4e19a42e38641108e1ca5f30edc8938307060a06ec8414c59845e316297bc3d5079a) (ReplayFast.packedGroup 6 0x210e3ac8dce8daf313c6c08d371b3e210c62840358e8237b2019cd371b3e019401a8c891b7a113401986d70fc2329c8768bc90a1a472201acd9f00b610140dd8dbd089a1b5c653807b013e00bc0878cc9006a463a158c4170562096a4eec73f1bd90ac633681bb0c6e33bc68687750ee622d430c82b11ae200e44ee89f588b2365a4eec21713ba1cf46da49dd9a5e36bc88c882f0fd2356a158c575070e1dc41c6857b1ac2111c508833b056219cc50e89f5062e1c4c6a48a170eaa14b2158cd45042e0e441c386731a020ac46fe829d13b928466b084470ada15ec39e87370e8619cc2808a111bb613847014d619ac2362c39e8d929ac334ac10b9119105e21cc19a8d7b0eaa364a677ccef1a1a105c627866d116a30fc6b08c5d0e7a31826b0cc43186e085c18b8ec7188611046234d0d9a1a353445a8cef0cda3562686c41704b6105c61d8d51088e349c10b8d0d0cb63582686cd27042e34346b0c4f31ac1343610b8d018eea1dc43608293095d33be20b866704b513d627a82f09853125c20c4c259b26111c6304c11862e0c7c66f4c0f8e2635a46a2831519dd30366068c4b1b36111c6bd4c0d981a30fc2288d70981b110c22e8c4297ef35542278d5097971b1c6e14bbb9776112c22b8d709777365c2228d74967b2cf4222844f1af52cf66cd845b1ae123c6478844f089636e2478cd9b08c2365a20bc57f0aea105a46cc5510a59235e69980731b2d22d63ba87730376101432186188a831b342a08df2914b1b446cb489f8da234ca44bc6d11b71210e6cf8d81088e313a420c4c50d1617ca310c621088a44ea415c65b0cc6095a410c4e10c521baa38cc5130ca61c623f9c64d0cd11f46672849d24d917be358850a8bcf0ea434685f28b6f16d42f940838106197433a44f18772167484944b1900e40d4441843191ca21aa1a7c3dd2515086e24188d8833f09e41178c548333086c612414f80ee470a031c73d0e86021403187430e7a06640a7819f1f09053e1a78449029e09247bf434f9f06067e124814e833316dc0318217087e001409f87450e6e1d0c39e814f009e093c69e91f109b216843f9819f201e02bc99d8fe50c5606643e88f03185630a41878d091052428425881071ce1066680784d90a0a48ac26787d103322104781419f8e7a1d0c3f9814f1a7a04fc21f804f23e21684031824f0b6e085c0028737033e40647f48f5b05ca18ac218881b10b63424452830f1e0a0d3c282922b099e47721a7c34f185110c60e584b104f239d42949016869f1cf43a187372032093c7ad862b000a0b9426c8217086214ac2e385bd1e0a229418a85e710520d3c85083ed096206c40c38e74886313c469e849f1775067e3a1873d029e34f409f843f009e47c42d084d900c6093c2db8217000a1cdc2248ff51e8e0b94315882b1036208442d88d70dd617bc0378f01033e14ac218922a833f112421f8f471fea0b94315882b1036216c0a7804f23e2136441088d70dd617bc0378f01108a16840cf8505099e0d44420c30f23b9067e21f8f4705ca18ac415814f009e47c426c819f086120ae0e584b104f239b42948ff2833f206c410885b11ae1bac2f7806f085a3c04750819f1a8d10c621f814f009e47c427884310fe737246d884491bb11f4618a83511082179c42d88b48bcf210c42088d310b62f2a2dbc7430e7a376c6e584491b6910de01e827723d60d543f985e7104612c21aac42d23d61fc44154199a1ba34220a7c14f06aa06647f4435588a2118c7f2414f9c7638dc2248e30810b053c0424199889a3ffa0a7cb3d08920d52042cfb91fd211541aa4063827e197421f8674800b00143a2873d0e863e947cd84491f4100162db87450e6e1cf47d88743027e001470f804f1a7a11b48f88f9b00c63bfc03b8085042e093c1248f2b1ee218ac0a7810f03323984749881b10b643b46848bc9061e14348ee41999f36040436b8e9a829f16847d88ed7218e48ac2f684cf02ce206c187885b1a11021603b846d23bd018e39e87450b6e001470f8f9b027e1d0c7d287371f6211b432e86750a2a085c12782491e563dc43158657179221b443a90a102a23a4c2168e6102023a6a002c7430e7a1d147d281991dfe3e6c28a80630fa23a6c21b886f10e221d43fd830d0fd602140458003000a085c06f814f17ee0a4c18790f91ee11f4639e87450b6e3e843a18fa503323bfc7cd85150e6e3ec409f8c0d11e21f4444b889f21da1fac5e48d0101163dc4327821703123eb2606c73d0e8a3e843a18fa503323bfc7cd85150ce62fdc7b881890d923eb25fbcbc910ea1fac111808a91e3136427291f100b23b5a0ccc7450e7a3e6c39e874500ce23c40cc8f7091e316dc3a287370e7a3ec4424867304863cac3158037122239842948fa10d9e3eaa0ccc7450e7a3c5c0cc88751a0500ce01988f08333195c0a88199117a3a6a0ccc07b02a2066411180672322342476b830f211d1f4628a85428b6f1cf43a28f930e863e9439b8fb10fa2387c6a588690fd600e42db808500ce3e6a5ccc06511e3088c04347d18b6e1d1439b873d1f623e4c31487431f4a46e432e8fa1020e3984249841510be21a487687d111e22e647cd803f0d923eb45e48f71109201e410881891dfe0a4c74d80711de92f2632b911097333e6c28a8eff1092340c7b848f1842e093c7498f2a8b6f))) (q (q (ReplayFast.packedGroup 6 0x1dd43b9856d0ede15ec2848dc518c6139c406868b1761106615581e702362354019856d0ede15ec20c86410a1215043658dc509ce26fa2a0cdbd1bce12442738ba888330aac31281e7008623541ff87e100661dd43b9876f0ee206ec2a08dbd09222eb44dd89b9175e1064343861910be1b0c323885b1bc61efc88586611a6e37ac3888d088a831b34155c8d50eea1dbc15592c51b8110f63a58dca8557079c08d88d50fc200cc3ba877303760aac910843d0c8215042718b9f137a31422a0c7750ede1a846e9443d83ce046c155922111aa1f8401985411902139c5cf847308e2188446f42ab83ce2354155843d0da21504640862909ce18846ef88df170915060198e94887b1d2c3a78ded052237e40198c5f19290aae46a87e100660aac01987e10aae15542628ba285ef442c98341e791aa1f84019856d0af610f485381e70a02150417b849305550bde2a08033087a429c2bd856d03ce140446a87e1185200cc17b84d90fc21f2462f8c890c96427c61647c99bbe192c3e44c81806637cc62f8c9285ef136401990a7190232c417b8b8518be18a46f94cb18fc200cc2378a8a970b1f8401982f718be2e146294c818fc200cc614c49105551506019843d214e079c26c88d50fc237143148541188e2e16033803923d246a2155c5571739079e21e88d50fc2079c5c28c4700ce00e46148c8119620aac6de4cb18066429c6e287e10eea1dcc0dd86371962370424b880d18c532c631b87750ede1a82406c9bb101930a601990a71b8a1f8462f8dc1184e318c614847298c72e7c2708db918531d546e54c278d9a36f25c2c1e7087a23542a049bf97621a2c5d445418c4200cc85380570fc20e441bf85411b7a395c083828c8a8337046e286290c9615044639073136e041c64049b7807e30a2310c7750ede4b120f3c033087a429c46a87750ede2e14248849303ce18dc31086a111bf18dc3f080330eea1dcc0dd8df311be186432f865b1a7613cc6f748df936e26f423784e11ba5188602b80331cae18dc3f087750ee606ec17b8c5f18a600e48fe8def0cb6186401680c502710bde31b87750ede1a8464641e78926124401987e103ce2e7c207841105ee237c6448c2700ce369431048df8066317c6ef88df18a50bde019814f18c5079e248849305ee015c23a81e7137e4364631c10718d601c4616cd9d191126fe2498033214e015c4df860303ca03140828c8918c601b46ce41e780ae00cc0f3863d020e323217bc03313ba0bdc31e8df5191a031409d4b8591aa00cc54649bf872215fc04892f9016e0414050443d91aa1f840198cc3170a2e744df843d175230b4662847309c2092c6684c2d8eb233524dfccc311aa15b42bd8509244219043a789bf19912e1601984910926333462f8c66937f1dd43b786cb0d4233322a3c6cd199910f646a8cc3137e151c662843d0e96335221eccc30fc200cc3ba877306fe1dbc1c681bb19a20c1c50b81e7003e01340298619185a11d4633843d0cb6333a4dfc03306fe15b43b7838d0af618f43209237199a3344284849117522eb43728b848a8f32ec3f0803306fe1dbc1c681bb0a7248842a386410c6e48dc6688471142d151e29c87750ee615d42bd85470a5a334c28989bf1742314697886188a8f151c28a8c511962195c4248cb68a8f14e491087750ee615d42bd8cef0a5e212465b8d011792332443988c90a8d34063ba87730cba18644de873709c23342677c9bf1742186432e847098a31dcc3b8850d0a2a32c44248cb700e6444c7638873061e232439985470cba33223e4d09f1b39002e289800b0f91312e112823b1a4d303683885d0942f2e945cf86e5170527d66ac870d0aea0e1c1c6857b19ce14dc19e851f06322e424eec0571ea123461139118901b19ac30c47e1887e1f84468880d13ba27d422684471ae927d66238441187d27763f0843f11a2203462189f51ae1234621f88d105e22356019857f0ada2352468c0330afe15b446888d5894e317c25248d191aa23443f0919713ba310c6cb84631b3527764ee8c470892312a4eec44d08a236e246ac8d10fc200cc2b6857b11aa22647aa8c0c91ab0dfc2b6838d0af61c04282875b060d234646887e1142e313a468c7e1049b43dc1268c468fc31f8403a889f8aea15fc25b47e39b3e36042208dbc8fc310fc0198e7c83c311842248d9e816302c40f08d9b088236e20f0c4550886365a058cd711aea11246bd408980660e441bf81e103ce18f4146401191a223543df87f1002202c2019c0330112365a36bc6cd1b81090e57d8af30d222a82019c6d1011200cc1218d9e8113105c0448c470066090c20b80890da2313a044c0330486227c36b82172306022445a8647237d02260198243113e019c6c0803901121f8487687e300ce444c32989dd1bd51f8e033889f0066090c6c0803901121f8487687e320e6373c6a583351bce37ac39a8dec8113085c044489f88a6192c03382172306444a032c7730ee2199419b87328067019444f803280cb019420b88a5006528466238461189522963688c4685631b446ba406580660194232824d88a6365a032c033042e01944529165011500d65088d8080670ac41268d37082e313c0198ce7006a285e6cf86d7889a36f201ac24d042e367c45480351bd500ce1588361049a105c627821700661b5a508c4591b79) (ReplayFast.packedGroup 6 0x3eec0048519020e388c22987551f7914662028821114e12a428c895e914f1a1461e88f5110615744af482180121dfe263895e8c5701cc202874900c63f247e5862b011a20a48508e93020e3992382c009087e009c00f8099001210143bf8705101b1f4c71084491c451f4e22a84431c551c1620287d31c66388c71b8e2b088a1c123e9c7d30882115c71687e19c621d5471747d3880a38a47128e2108961d54713477f801210144af877f115a18842ae8459089a11947dc8fb50eaa3eda310c45d0c411dfe2028807206a22940048405101a125c3108fc51f66114c7dd87058eaa455233bc77f2425189e98e8d308b5b22b42ae4561836e06e43e345198ac2252204ec59710a230f2004c51912be002404e85538bc6176c2ef8dc91b96412a04ec0090cee16b42a98627013919de2a9809d001219dc313c627129d19de2f08ffe8b5b36e46db85bf2095154e4a085ad0aa61c12312c10508e516b64af8519813a002428c89490b5a157429c86270c4a253a2d6c519129210144568807206a31c493a8c3c8a33027428c88ad092f201c81a8c71092e30f228cc0090b2e15742ea85391041123e204899d179e269204ec009117e250420284091f8a3ecc04e88a71f7611c439e8fc30a2641e451f409d801210147d98d731aea22fc4a0859702f205b43bb876b11aa175445588ad206240b44039035242631c44358c3d01461a1425487e10b5a412c2e485c311ae172c28c8877091e027433b87d3132e28c44368c451c22436a28cc4c90a32266468e8a3a91af2894519848f09b621da3f0c5570fc1235620485af0b6a16c42d987cd133a26942a88bce8ac30eac2cb88411b9a1a2c2b08850917f10147e28d751ae622d2320c881093100264a080090c82229e2ac895e8f9b101c2e587cc8c83002429c85970c8220344568551117d19063208405100e40d44524641915a229c00485390b2e101c4a486410ace257c2e985b50f9a243a45fc8990ba5229e45389488f930f241f740098f92257c00488a78b361902004c7770c22180c35083ab0012203c47b8dcd1291002663880a3129212442df8405001222fc24a8fd71b0a229a45fc4051cce31ec45348b58bba229e2f0904a8f93101441087c9115a201c81a880d114b31c461e80a30d0a12a44a448218b5e102444c852d0b66208244cc5b10b6a16bc203899d0f9b03cc25b47c98b2e174c3e487cd0c4a21a64ab853b129d1f2620487c90f9a19042b3852d10431c8c4b6480d8756201c81a91af18e11f3626289488f9310143e6894f0f921f8640390351ca2484a3e6c7c90756201c81a84308f9323f4203840920f24a048fc47bf943a31144c9449189261244632477fa0b630f2382c4050812166438285030e231b8408d90ac8e0b10142048d5e8d871dc42e0904a8c83101c2028705094e1a1431bc0a318c9189e27084e3215918962038405081216842809225094e1b8434280a30efd1886202846308a23eca0cfc627033d187e33c867d056913de31580451652208227ac079238510f6033803718a9106e77d84ff03210be61d4868d0b121df217bc277007a12540e690e323d50aae24988be831318944db4043808a106a019c7730eea1f8402184050c8622d40c4843d1b7200cc6a982ab1b7a0bdc8858bca85ef34cc11d8d9723aa1b1c6e386611b8500ce21e81891b7200cc021889905b222d432187e105f227746e28cc309ca0aac6de861f1796198c3308d9711ae0bdc6e344f38e4e14b2234c0dd19bd10f62348189087a36f2234c4f30066010c44c837f071a11a48cb84f4887b062421e8dc50c3e13da21ec189087913de33384f30312010c45a86470066226432187e106fe0e34370830709ee365c8788c4723fe019c8b844f38eb206246e544198756414461e42f78daa461488f86ea8313105c0c442b18d92378a0c4c189008622d43688d9f0cb61b246d341898eea010c20287730c860bdc02188b5031222943648c4f0cb6315a0c4c6cf0fc200cc36886c9083237bc69f818918be30041584419808622d43f080330cb6377c69b8c5f18023222158c4f319210aae02182ab116906261118d3e809b1b446ef40438086013446a86cf0c42368a044d16720c6437a026cd970087010c15881890c6e36f43208dc50d861f840198c5f0c7a08f411d8225188e354c699804d033a27740448dc70832330a361c1891b8218dc6134641847a08ec623824b1aa518de98387750cb615fc2ba87710c6d06263ba857f0aea1dc498381890cb618de360862981ea12da0c4c8d50c420624212c6cf1bbd062646a8621260e0ac43f08033113e0624314842510be43b468186cb1a7518a60218033031218a431b823d020230da31bc225008518a61128c7288330b643e642b191aa1dd43b782b11b0218dc20c9307113e1a141588d810c6e00cc3ba83910ee60dfc0dd865b0c32007c0f2828d0066062469580430446040461f454180da482a20cc6a11b09079e6ba86d11b01010e02188d50eea1dbc0f392c51b090aae32d930683cf010c3678d74808723543f080330eea1dcc0dd82ab083218dc0218491101a2e72021c4190c6e0aac31281e70086046c46a87e1006606ec2a0862909b2488420d885f10d243b43f591cd188e013423783410e86338c4538dc68c531dcc3b7870b0e9e1cdc16c8db91b8e138c00545418236)) (q (ReplayFast.packedGroup 6 0x9c00f86150f761cfc1ec849705520b5c2e94497941e107424b85d285af125c1d78289072a22740e9917f05ad1a9680286cd201912be11284ae864f182c30886c108121aac4a785bf064e257c26380ff0a721a92259d15322a10c9e308860b129e16fc4af84b30b8616bc2bb85670d8203fc20485390d560c9c0d589bf0ba622ac81680ff126505fe051817e8d4b24ec2ae432792be0c9c30886030e961e1c3c786a5036203140848965012e24524b2c027003e28744c99321237a02623c3c3bf03610c9e29c86110c060c9c4b283bd077e1a944df87870e7225224b2c5390f1607dc39c8a2112910c9e3b786110c16180c01680270c2a0f641d990ef0d4a09941ca83fb055e0c9c97988669293174c4559031205a25245188965098a3f924a4cf5921b625224b2ca0b1462269452285d7098a147c80849578772417a4a7c60b0c221b04203862892930f244c84909874e09f40c144f789ee292244cc5b30b6a269224bc8ab115a40b481a898721b6125c524448f80660e441bf8288801300244af44098922257c35586110c16002436080ff081225b444c835521b6240440b888312820f54248895f091e065c06a88e7080a11cc248895f091e34d44a48407080a041c253489986aa10144c9899108e219cc1628984881312444af80ff0012101c202840901ea06ac47384b71212170c281897d113224ee455902d126503fe20385cb01fe12da499c90f21b625b2484c02d003e1014204921b1c9a04da004c7cd0011226644c877e902b0e7c6e64009902a1dc449987ab1276243c4b285b5073e00242e48841121227344a4491592760b1448a4933977e205449d82bf1249167e1d6859e902b243c2e4834f0e1a1ecc94283dd056e255c4998de1029620543eb8c8f129e4b744b280090356242251fc171215527963d590c4886f16242da87d50c22180c3bb86a10b120e7c3be8dcd057e10dc4ef888b8776222a4bac975001227924bec58b0b0a25f2519c405146645542228a3b88a6388a519c4051f6620847ef4881910222c224ec49d07dd28ae94888ac944b0fa415b49a1934225ba50dd0311bc1283e2c48587145527360b885a92095268600489a0937f162c2c3897a937b1bec3db8d429117031482a44eda4e2222c27649bb8ee246924dcc407080a16a406384a6936f031c09a49ab8b52031c0c8499d877e06424ccc3571cb122d61d688b492f3169c44d48df8df6235e1dc830691ab0b2c1f19226917f101c202869f019241a245cd04f030122d61658357060d229e1eb8338914b0d9c0e9830890f71314507486987a63d62416c90900122592406c3c919451f8645690350b1d1dfe43485d2891f16bc2d985b50b62123a38cc3e323c518ae3db83b30b3f0d941fd44f780122602248c5bf06aa18443058407080a12dc01f80f50d821ec42f2810508e6124224bca310abe2762248c59d0b3e286c0048978886f1a2c34689cc883b0f6487a435589220d5421f860b0c06101438c849709ee11243158757083a19d43a4821704921cf47e08f731f861b54039843689ef125c2028fb309ee1dfa24bc49106aa10fc013801f0886115424b80988e331014042462b880a18ac7db84611f6518ae22784491f7916f62de85e4892310141aa880d105a1c6412484911eea094443d824f0fc2085c3158fcc89231014416880d06aa1c64128887b049e1f841248217088201147c08073010a018c3a48ffd09223fea43dcf8f08823e72248c491011920b61aa84051f6a203443d8f7b049220b243dc4051f6a21ec79e880d042e0d547ee84571fce09447cb8107114a124c734487b880a3ed44068355049e20b67f384571fb920361aa843f004e007c04c47e1880a3c8c05747198e323eec2228ff68e33112c2208fc68e0b457c2754655a5fe1144233845d1f6d1786221844f1c4d146637c85e086ab0d5428c46218b920d3a2f0c40508124baa2a9c0f522fd146620285191c4a38b42208e328a33101428c844d08b23ed228cc4051f76111c7ee40b18b6a0f34933403f8b7e3c22004c009007e13dc20384090162154c2f185db0bbe11046d88db50b0502c620280b113561462058c4050161146620288b5010913de2038405081213dc04285e10bba02c44d5858289ef10142f185db0bbe364c6c7904a892322e47a0403f80121c1401f84910efe125e1aa8405042e3ecc22d8fdf04a2093c7ca80af080a3ecc22d8fdf0a7202143a480631fc23f8c17286d509ed12460048355080a14e404282170892110c2278fbd04a209247c68f7300e61d240318fc11f861b5421bc08d062e20b443d871886ab1884202880c807f1c1400487770a32125c22c84910882115c45387e108ae110410b86110c06041c0828437049e090474f8e6b1fde3df401f835504de09f43518fea86ab0d5432a873f1fd910de2208457020a041c10b88bf008a18b421b824911a910de2208457117e10dc7bf87551ef922fe8728f3e886f041408384570882085c022862d086e22fc12888d59d3e39ac04d827723ea3a4a45fcf990eaa3e6a21bc105020e085c1a282550eaa3a8421b8e6c914f1464004849708ae110424884590e0a085c2028e2d1fce094412782491f2e3c8c7bd88a5820e041473484371d39125e28c849712bd208622f9204892f10142ae88ad100e40d424b88a48a3310144108fc51f66) (q (ReplayFast.packedGroup 6 0x318411980370eea0e342bd874f1c063d0440d885b11a235240de865f215e219a046cdb5001202340de80751ada00cc691877507221dcc1bf838d03e637b432f86190c6618d431892fd1c0630946fc828905ca09e45de41f38066348c03a818d18c102361878d6d0066348c03a8c61046600dc1c3838d1a9207fc19d406f9ada00cc691807518c208cc01b806f061e02340f98d4903ff36d46848829105e42843f48f411b06380c6ed8737113249946f641f380de35b40198d2300ea318411980370eea1dcc0ff820b1b6a15f40f98ded08a647120f9cd6d0066348c03a8c6104660dfc1c686330c6a4bf47018c2505ca2e0a046c387071a0cec03f833c80df35b40198d2300ea318411987750ee615d42bd806f00fe36d4679808d1c0a14dc18c851f1722301c1018c2508a615f431a8dec811b36d463080331a461dd43b986650afa07440c68dec80df36d46a48d6d0066348c03a8c610466195c046882f00de33cc03d88bd195902366a48657011a38146b680331a4601d46308233006e1dcc3b887e91b06376c39c8e031e82206c42d81f300de33cc03d8527195a1ccc15386611bfd02366a4805f1ada00cc691807518c208cc01b8317011a20a441790a110e63d047018db51d8e318419a8c252302376a03acd6d0066348c1c88575070e0e342bd822d049201d403c8077195a0abc6a48db519e60ce414d83150f7e381429b851f17c509260198d231ada08b41bf8387071a10b441688bf0a121d0c3a7833b060a092454248bf8066348c172874f1c051426416842d0066348c6b6822d06fe15b41c6857b0e9e380c18288bf2386233c66a8d930a122e1a45fc0090e8638143ba838d0af6092485789e91a9122660198d2305ca1ce4701487b8896372a416cded0da2372a216c42d1a9200240de8ddb0066348c6b6822d06fe0e1c1fd877507221dcc2ba857b1b6a1f34416887b0a5a199442483370c3209243b386390c7e37b46fc82891b2609e46d08bc1068e2f1a43dcddb1b6a1f3441680331a4635b411680651c0a144c9668ba0905b36d46ed85750af631b467947cd801206f43ba8773089e110c6f68d930cbe18d430c442d9ada376c216882f10e636d468184491b951efe0198b7317c2018c894477f8cc21dcc3b887330a1a10ec22780631bd910b60198d23045a36d432b842d020a32b2396c387071a1c3419d90e88d87085c0198d23045e086463084f51a9118a61328c8b07be0e5468a803100f61a1404382888c4b00241ef82650596137c861817706fa1ba4017913f24fd177e1c4837b06050bfe17f80ae8bb7002405d92a0816f02dc09b4519951e3d3c54944f7a42e2bb21a9c0090c7a37c2043c00906a6029201cc0392202021a248c01b2291101e004872d1d851016566932d159d0d561e3916a807f03c41f29080803f147c702400986aa18a44af84050f9a13dc0d88171001216944dd89b9077e007c25c80d5020a040c0c884f91a8614e44af85190eaa21ec2ae9089007d10163e6800909ee173c20281b10ee2172451f4405880a14e41aa44059132173c27b81b112fa26e406a80f5141e174c4559031105a243a01fc40508ea28cc3df4009803e00fc00484910bc6177c2ed86c3070a1e9a004c009007f007c01f84068b5f0f94845440789ee257c3e681b10b5e101c4b645af93722882203c7cd12be226420388ab205a40c43e6895f1132007c25c80d501ea31142d7435586aa18944a04407803e101c8fc877e8a33155c28c489d873a1f22416cc45032e0f444f345af934a36644c544f789ee20b4314895f034e16bc44c85d5115640b448e801f113a26946cc8eef1315227627b882d0c52257c0d385af11321754455902d113a24946cc896c913b13dc416862912be16bc48e8ca912d920b648e862912be16242c58587035625ec45f897e8b5f06ac2d787af105916be00f90c089ef06ac314895f098a007c25c80f501aa101c25a85c90b5e069c48e84f7117e2274518899913bd13de4d084f712ea26668178c44932f1edc626496587ae25924c9c357216926462d98d98930f0f4c2f7498587b241724c0c0c5050d25f600f84b891c71ebc471496f8f6e31fa4b2c3571e41253e89a822d046208647b5494987664a9a49dc0f50565247648e801f05762494499c0f5097121ee263887a922b401c3639000913b13144cb4625803e12e420286248fab1f543be4793806609e4057402d872200b23c3c44b08ca3882314c01f007d18561c8861180660a1a305cf0d0446383a301c0f1097912de1d68998894b09e472f4497879e142a204cbd521b50c9e078916e804f040c052401f803e002400f84090b82101c25b80270206177c05286c281ff032484d401f803e182c30886c101fe102429c86ab0c06101c20280f511ce12dc25384a50b5e170c2df80a3018e03244af86a3092e0c9c4d28a4513b226041d38183100a40c46f081b1255627f224bc95f12fa10de96e81b0864f3d6416b85d306d625bc60d88ac803f182c30886c1080e007c2df8628805b00cc144401f864e257c507860b0c221b0407f84090a721aac20380f5096e16bc2e1801f005a06ac4d084f705af0f547ac402d92be283c2e9894911561c3481687931416292427b84371349007e20386110c161b0407a84b70b5e15dc2ba832712be283c30186a101fe102429c86ab005a) (ReplayFast.packedGroup 6 0x66469b4081806e360401a800b00660dfc1c683050606012c04c807903e500de0198d131ab208b41bf838d00ce4cac01b40678066344c17282e31bce3d84664403588160672005c0331a263564116837f071a313c12e800b060a379c1728b83006a00de0198d1300ea2d8413c827703c5002e0198d13189e00dc12e8d59045a367c0f38067136a07cc0058d810c5a02044888cc91912067c6f58f6313e9067e00480331a2600dc3ba87730cca186431c819f1bbd07ce0198d131ab208b469b872d0e6a37aa0f3cc4f1b3e11443a58dce801700240de80331a2635643ba877306fe1dbc1c68f610c7e0c0c66486190e160b8c332874b09b237ac0058dce8333012c0198d13004604f46cf84f91b9e110c0cc41e3991214a46ef41e1806608c41128cf683a3284423284671b7106765dd87e2831b08c410c8d3682a3046413c81e11ba502260198ef880e700cc619827918a500e60398089007104663c98dc08113022408c84251b79046604486d10dad01c6019811900e2345a08cc27904ee3232044c0750eea1dbc31d86a280eb00cc1c8837f050e14a4016403980e600cc0c68d131b7a3604316803904de01d46278459045e10f46cf407587220dfc019828704de344c3168045023234dc10c90e71036367c2208f1c807301cc0c68d811b7a007c0448073031a007c01c87590066344c1178c4f042e086469b84f5199236042b6857b1b9e140c27182c117a100e6039818d1b0236f403a801f056236f43ac8dcf0066344c1558c890eea15b43b787710af6418495286a724a6215c2468de702a213846278b9f04ae00e41568061194d063603a801f00661b4405782311aea00cc05787750ede0634623845f033a09bc3539253091a37146a79073118e36543a08dc6833b117c01980af008a1dd43b787e51146123441186a1214618e46e28d4b0eb236e20c6c15100660e442bf837f0ada1dbc253921082a3040444f4119801201241c6857b037a091427a807906820464805407580e6079c039801f00ea1b343678dbc8113115442140758066370468b8ddf0462115c3a680091bbe00cc3ba87730c8a37cc03a86470c9a18640de8d3a80eb00cc68b804501121d646e940738eae007a038c27d18dd01be10c822f186d007e0198d2300de36d403a8ded02a21b0c66a80711b2618b40398ddb088635e442f90ed003e35240c68bc8803f01bc6da80751bda05440398ddb0d8633540198d2300e2364c31684431af2217c87681e318c2138c2bd856d0a0620c40e8819d19e6007c60e41e3868a0cd40028e0480e701d40f18dec80e301d46f6806f0eb600246da80751bda054410b806f0c6a1d1470286530d8633540198d230eea1dcc2ba857b1bb614b428981f300e228544388619061a197c6a4821d00e63184027834119e60c7c8e841f39bb605446da80331a461f3410c8d4882a301d46f68db500de15d42bd81510e8a1d6c0c6852d1bb607cc228844318c2364c12881f5809e0d020f9ccf31c0a0e1c1c684510f9a31846a4834304a20c7c5c8415180ea37b46da806f02a206363a2875b1c0a144c6ed415180ea37b46da806f03e606346ff864f00e221d40a881d11c9635220e8c5750af620c429b87470a5d01c65e4843b1a9201c44188cf2831b00240f980751bda36d403780331a461dd43b985750ede15ec32d818d136a2e943a886191c06186c31a8d9311ba33540fa886d1792352441884f503a214da0fac04520e6428402186e5039d0636019818d1a4507ce03a8ded1b6a01bc0198d231742063612382511a9231845e4803700ef21d43f58b9880eb36d40198d230c4601d46ed844f00ee381428981ff086901de03780331a4601dc10f82371a920674630407780ee37fc6da80751bb601bc227864b0066348c311873b0cd2380c46388c5214243b42f680dd1c2233546798cad021e0cb403d843902ce3524286819d2326318203bcdb500ea376c227864b00de00cc69187730ee201dc6a48663031a0cac0ce873b0e663184701850d046e464c8b688c0831b00243b987751b6a01d46ed80771a92442c33181bd089e199c03783450aea1dbc2bd8e050a5a144c60f875d0dfe1b84378863f17fa30746c984dd09c63b9c66a82c90d86301c1b08ba080ef113c0198d230c46087c03980771c0a19248b6918480ef01cc0198d23043e113c32586230fe607d4462830f21da1dfa03ac06f0e8e36d403b807518c101de70281ff00de0e441c3820300ee0634122832906820834193914c831b36d46a4806f03fe082c0f9818d1b2507ce03b80331a46188c8ae8e031b2a10e4463810f214207cc66a420b90f636d2101ce051b6a15d42bd8cf30a6e147c1018d4910f622a2101cdb500de091403c8ba1013211140278d9283ff00cc1188d2283e700cc69185ed0ea6380a0f1c75b00dd06366e580331a460aac0838c94811b24dc15f892080eb00cc0c68d2280df00cc691806f1bda01d4630818d1b6901be03781f30ec200240f98e0500ea31846b6806f1bb600cc6918233006e1dd43b98633011a186432f8db503c63522046c1f31c0a01d46308d6d00de376c04680331a4606f46a48317119627cc171845d19aa3d846c941f3801235b40198d230eea1dcc1bf838d0cba04fc39b80630c32380c18282e513d501be03787431c0901be004808d00de35b40198d2300ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xabc019866704aa0e341bf83050676312c3dc804900ca349c67b8d4105ca2e24263804080cb00cc1c6837f060a1dbc3b8805f1ad2328418e829b16fa2dec5bc85890d8e3d6202fc033062e347c7008cab05ca0a6c5b8404980660e341bf83050ede1dc45bf8b95172e2e4c1d286cd0085011601e800b0cce00e401982550072002c01e8150808716242d987d4807b4c1c3b88775007a4862020c76f0ee22dc45c58b8d17120f4c2c485ee807b00f401c800b0cce00cc1c8838704ba010408282b4808307e4432889e800300040248217007b15fc2ba8a0d260d0006004803d0086053c02481bd0016199c01c80330eea15fc3b985750ada15ec00087c10c96010402282d900ca199430c88b30c3601e489d8059118a43b406e843b19b2017c036920d066e043c64e80f7211d01962bd857f006615d42b687c100821dcc3b787630c7e1c2c26c80e30a850116024803d000215ec2bf80330aea15b43e080410072002c021814f0cce0dfc1c680450e1a14b45fe93290ec501160048049007a00042bd857f006615d42b687c10082002c0a781bd0eea1dcc68f86650c32186c21a40418066143428985151a3e019466c4001801200e400580490086053c0de80330eea1dcc1bf85750ee20e342bd8623000218fc7b086190606191c33286690a5a231c850804517062ffc5fe81cf040201045fa871319a50116004800b0c4600e4024814f0ee61dd40de8043000218fc30c8f610cca00f401a80450a2610d2022cd5105c6330201ac0351ad10006004800b0072012402181bd0cce1dd43b980010c7618643328762800300e40058623009200f40a78667008a35746d18df30c9644ec17288c7118a42848768763039e03740008ce908761434032404580660e341bf8039060a002c3118049007a010c0a78045033201e4325913b00b2231c46290a121da073406e808918ee337c05bc10f2411022600481bd05ca324c676807f021e02dc017404580660e341bf8039060a053c13c802d177900f6021814f001600e4019857f0aea15b42bd8d0b1aaa188c11a8d9b2276231c85088f9198a3d846eb819d1e82072c01e8c830a520112021c00b0086225a022c2791ba5010e0a7800b0072007c0448623008635346b882352276231c46490a10fd2360c61f9077020e31ea021c0431aa208c43258623186244ec10a8c3b118e231465d81c921da11a2021c623046a06d40d981d1186236ac0f180450c461dcc3b790732142010c40e81cf09b20b64385863904f2368a0e8c6230ee615d43b7857b1886316c6d0913b05b2231c83990a10086353c40e84d90e1618e439a8c530a5a31743488513183d06ce11a81b50c4606cc6d581d103c7231c32487351b5d07460da8dab008a1dcc3b790732142010c6a7881d039e1364246826f05b21c2c31c82431b4506ce11a8e53036a188c3b9876f0c96368489d82d9118e231483990ed0086037426c81b303a2334438586390a8d07460e48ce28367188c89d88c7118a43b41488541036631ac63381c9821e012c10941b3820232647b18c96829f23c40054049801601240e8814e833f416468e415198962a2a0a7c0390016312c33380330092096208cc7dd257901260058667007200cc1c88387189609540a7807500922d9415d832f168101261c3838d00920ce4019866704aa312c2ba857b023214bc1c6804f00ea0e1c19c87750ee61dbc3b887330bfa10bc351857f0ada041c25541198cce1d8c2bd85750a6201d433380330eea0dfc3b7838d1ec2494c1818bf7033e04640a888e8833f1dc45b18b6f16d62d843898034829f00e400f800b009200cc33382551896053c39a8b3d0ee22e9c1c3838d06722e3c2ba857b0a62303c5d0414f80720e1c1c6800b00920ce4019866704aa312c1bf856d0ede15ec1828501029e2e3c50b8d651a820c54676414f967a002a024c0330cce0954625837f071a053c18181f5009201e459e8b828093053c2bd856d03ea140c019838d06fe0c0c1c8857f0ee615d43b7870b0c720a241a0804900e212b44498b6116d22d9c5b28b25081a049465e419d9aaa0b946eb41999b560b946a840378632336a005c00b003e105c3aa803680e735341728d88806f1dcc00f803903321d24019877507220dfc01b819f0c6a18c4144857b0ada1404019876f036601cc0ce81c91a16346c67e845d142d06762bd856d0a021dbc6b2819d142d07260e482791ba636146f9845d0a8907265b28b6105ca362422e8dd680e706cc0198c3b186601cc0f88c5a836700cc0d98c3b045a30ca0cfc7730eea00dc0cf41b3806608bc11c8cfa833f3a34983403780124a4c01b419d9aaa353422e8c3a833300cc1bf838d01031d241824079806601e467d8d1b05ce32ca03cd0f305ca0ba465d4067845a086469340378cda466201ac0331a3e0b8c669400b8072007c019837f071a002c01b80350606041c0198d1307220dfc644828704ee2a6a01ac037001600cc01a825500f24ab46898d59045a002402580331a2606cc1c8857f020a041c65380a1191236f417b809b005e00f413b8ddf0216043c0e48ce71036207c03487f10f7a47ac1fe848d1bee360201bc00b0066344c6ac822d00ce36040ce80331a26041c64482ab1b7900d600580331a26356411680371b0200d40408b8305ca0b8c6f38cc90096053c673809900f2) (ReplayFast.packedGroup 6 0xa7c4a9814b1bc2204c3e382951df90a7e2e292a2841706f40928bc51d9a3ae44a9831f0e463b520cdc17b126e24141648035037a066c49083e51216082c4b081f712960bbc3708f5f0361082e2dd83c30746240c193929d1ee1066e3c8817b05260fac0cd8905006a00ac00e82f3026e082c4b08905006a00ac00e82f3026e07dc4a581251dad05ee4828035005600741798137037a00940bd83db07b20f740b0892112d20fcc105896125ba252c0928ecd03da244c9498105053639fa105c76d074605b416481bd03763b5c7b88f2b1dfe0ba418f929f10d505ee015801d05e604dc12e86050c2e415c2bd876f0ada15d403c8961041600042ab907f23c225143458d5c806b00ac00e82f3026e097401281bb02f6058418a83db20ae0cb449482e300f20a7c18b80350e6a348a196c02b003a04dc49481bd196e0c5c66980790e6a335218ac929068e24da0bdc2f302f624a4015801d026e06f40dd834912260c5475b8eb5062e0b9475e832f1d750c561a48913037a06ec18a83191d7e3b44172832f1d9d0a7e0de81bf038206ec1a382e3126e33dc1ed839482f70bcc0de81bb02f60c5418c892905ce0b8c14f8f1882f70bcc0de81bb02f63ba4171892882f706ec196834905ce0b8c4898ef702f60cbe39b92ac865b0bcc494425d803a00ac0b882f3026e0cb4494802b004a05cc12e8161037a06ec1978d2519f2337465c831f05d2359c6b187351ad50cbe0de81bb065e0b8c66b831519e90cbe65a8315195d0cb6497825d870a05cc0de80250056070412e42f3803a00ac0e081bb060a0c0c380813884bb0ce411dd2e1067508061bb833883970d1c9764177868e4b7a05ec3df04ca0ad40b883bb072a0b441698297017a032c017414f83aa094a07cc1f9216901f60ba8177005e009c8c54023804615dc2c087e706f900b615a80f7055d008e1ec83ad07f61edc03e83d90046410c1d6905704ca00b481481df00a60802016c07d019200b403e8285061218e41ec8023208609941d690c307f61a8430386791e5e053c8ed87491b5101f601184df07b2410c13283ad209a0a1c0ee807d03e603e48b7407d875a099414383d90046391431e8f1b20ae0724892807d130900b61328023075a0f64016904906fa0e52016c3d904ca00b481483ad00460bcc3ce8394805b014401183d9218609940a783ad0d0a19e40188f1b039618ec081802c8397008c342803109be0a141ec826504ba17f43188103055e072c11d91cf08ee08b454582ff8caa4c043e985e11c4108ee12e86310475072e13283d9075a097434e8103055e18c42fe861b00461a1401884df07f60a1413782d90526072c11dc1071b51072e2f183ed239e11d411682c7106a42840e582ff217e02ba116c22d065a08ec11c8e12865b08b4793823d1c1d08b611686ec84bb0f6401186850062410c1d6905700a20802011c3ad071a00cc18287010045095612a894f134d00b602282ae80470f641d683fb03560cb41c68033060a1dd41c8876f0e921cd4011802d13520a1a011c38d00660c0c08d83050eea0e443b79253065e01c43749187020e040c09c8f2104ba008c8b7432f8dc21dbc52790ad15550cb61c68033220d0cae16586250ee600cc01680e306090ca62e1913c864f30bc0ca42418482473a136c26d1e590c768d684b902861aac8a2404180821e92186c5b104610bde2df85310ad21792158c3bf0b5604cc8ba42ab8b561a7c6f442598e461bbc1238258852f099414b42a784ca420414bc2af20aa0d4c143429184ca02f407c90d685130e7445c889c8507201c81a90408503220424c42598b8a1e82128c59d22b509362e0859d0f4a01043d342498b22049427642478d721acc01e424585020a0c1ca40778cae01dc8c942438b92434a11bc78b0ace15bc3d290570281027e84a90788013027c028800881bb181c1ad82cb0c1217f406e4235877a4b2c69490750d2a00f2020c66120ea19e402042338e4a343a118c5850ba508be90988ef18e1084e2dd8212843f2014475821c842b165c69082150831033621180cd094d08766388c3d042b028c3428d5684270f54818902d188a1e6406a86ab1add083626485b10a45082e1c6876f06fe00cc181870a8407172424486b30975063e02a8efb086618fc3c740098012063a100c009199507fe004929a83eb002437a41f38012449a0f8c0091e69079e004908283c7002414b41d180121b6a0e7c0092485036e00480da839b002492341c9801249120dac0091d8506ce0048c48833b002439740fd801203f20ccc00922f5062e004818a82a300248cd414f801231f20a0c009187103de0048df081c7002461a40dd801236ea044c0091b5901b6004918880cb0024843405f8012402a024c00922390116004910a808300240a0403d80121862017c009005d00e62e287230f41004600886ea806f0d6c85a401f982200dc693400b806635a468f82e51c0100060008045001604141264001808a00e4005803d1896000429c8667003e00cc1c8837f070e1dbc3b8838d0e7e1d2c19d830504aa0abc020804900be32842f1829b16fa2dec5bc8b7116e62dd42c483a50fa1017e019838d06fe0c1402f8a8680930e441c382af00660e341bf83050a721dbc3b88d2719ee350464f82e50bc62e045c58b8d16e22e241e482a10b123d62020c391070e)) (q (ReplayFast.packedGroup 6 0x672124cf0f185508ee1d983dd0081087616986de8383132c2a59316837f162c52640418f5e010447141bd8ede4b5a0ddc8010d3e034475290a7051505ae3d581f682c70b0c54041378b122a52080c3dd0f660ada046c70d0c4101be24e85d2809b1eb4126401d877a1a7c77940059232184c30681bd037e07040dd801d00de0ebc98182870d0a00c4080808d00561b041f883d707e60014081804d1d620a6c7c54005875e06fc0dd89db053a0012046c3af037e06ec14380c5011904060df81c10ee20f741ca408d92c206fc0dd83af050e028c981868518ca2412037c01d011900ae3b792c8803b007448c81bd037e06ec49b83af054a107200ec919037e06ec14e8905037606f41ce801d058a00ac1e3821923ae21541918961037e07040dd876f077a094498182870d0a028c0188299072a0f9c516402b82d606fc0e081bb130600ac3b783bd04a24c0c14389950d0a028c2ca803126463482015c39d037606fc0b5899f043a2634012c3df0a39007612a8345037606fc14e816b07da06f400e8025005607049569293012e0004172806f026e322c314823b225e0ef4124810114261cdc0b185270a0e132c145852b093e34f2172c345076a0bca171c3e707290a9608182868543164c96a429d8776260210cc21923ad0a662ca8d2084f317043d34271873a16540c0425d8a7645aa12ac2c512250926482896112524ac44a5418d8dc2063207cc35901f108e63ee889c8433214c818902d0431088681f83ee8433311492a90da8403152410041e18b12174a0c6c11b206d05ae0de81bf07ca05ea0b0c41f0ad64352040c5ab1339002e005893705862462037c315125d007e2da83a91081002e00f836500de002c1bb83d703560012037c00b07ae24ba035d02d23460a643cc406787521a3426385f2803f002c1ed890b003e002c1ee8968803f002c033800b07ae01ac49783c112521db40b7801e80d716ec00583c1037a23f4409819701aa0f043cc83f30099019e1ec8920809b0a8414e8e98803f0b249688918801701ac0058369003e013403389a6809b01ac00f806f02c2002c1b4835f009a019e0de81bb031901363b4876f0ee206ec4d789c3138a27044d983a50b120b241e78c231a4609c413c91a32471007e1fc800b80de0584035837f0ede1dc4309860507f61a8c005816b255a09244e189c5138216cc346804d0bcd002e30986050ede1a8c00081bd003a07043a4873d0ce60cec0338071058226bc4d98079001602dc00f4067837a06ec4e389a713920d240338cfa80df01ac1bf81c1037601bc1b2808107f506366a482191a4505ae0de81bb03c20634689406f80d60dfc3b786130c0a07040dd86a302d60c141b18221037a06ec083891303c201bc689416b80d60dfc0b5422180e224620b5c01d005607040dd83650e024d1c181406b837e070403583b3072a15bc0188685266501ae0b5806b0d0a08e411089d50d16272c4ea83b112e60eb44e38107256239744e74249837a06ec12a422182d6088411cc1bf004a070463a839484430fdc0b5806b020e06ec13e84a482d705ac1fa83ad25260884489416b847206f400e81bf004a07040dd839507f602948d9807d014605ac0b88173003a00941b4835f06ca260c4b889c3134e1fbc4d989af074e1dac638826107a20c4a11cc1bf03820fdc1ca83f9037606f48d99293122501ae018806b20ad05ee07882ae81333b3c1128ee080d70ec41d681bd003a00940dd825d042e0fd44a789290472069c0828107013210fc237846d00d60d240bd892e80d700ac00e8137049206f40dd80af1d0a3b047868e4f1e3e3c9414d806b0076138c77a4239875a0974110c92907ea06f40dd82490c16088411c8e0c84bb244c1d6839707ea2584956867302c2069c49e895b04ba242a14aced31dca0b94764425d898e16da128c69f077a4c0a11dc1bd0382414a0bdc1bd004a00ac0e083d7047605ea124c1c512310876191926e8417201c81a821c82f706f40e088a682c306b40bd8161129616642aa915a82c306a40d781ad02c21ec40de892912c2241449b890b12d20f1c2dd890321b63664355893b124108062cc85bc833716642aa85e482f705844948961256224120b0c605037a0074012802b038216743da81610a7215542a78559027a47c40bd893d1252254c26481ad035224140b1890b024a09245e2819b0dc224bc04c878b06c208020cdc19b04163b7422c8ed88417111c2268eda8337382470384411c1505ee0b08555129505863da8250806b1be4915400585e624a401a802b003a0bcc09b825d037a06ec002905719f6349c03c8d6d0e9208649568912800b05ec49b83c3120a0e8c0b682c9006a00ac00e82f3026e066c10589690eda05841f28921000a050c9368853107a0c848d14005924206ec14a81ed12260a940029128854b1db41d1816d059206ec1718ed5054a3ca409288eb05d2252c4358faf0df22582171c713063e254c75c8125255e252a14ac1bd03763b34786812505d2252c7b687350e963dbc8b1871312a5058649b890507460b24012802b02c2242c8eb912310a621544a9902d100e3474938870d1296153426581b10bba14c2105c3e90f6206c20cdc17b126e0f0c48283a302da0b2401a802b003a0bcc09b81bd004a066c4b483e907ce058448589210416252c0fb89610ed6) (ReplayFast.packedGroup 6 0x13340a1820d111e221427584e902361b847f844cd859602744ae833d07c2129448644b3813a2574341892b074a12cc49c83c900861b147ac44a58806100425244b3813a25743b585b1080610040d284ad921a12960b7846a86df16241cf836e86e30ff420184011b223634235436f88061004037836f06e211aa24ec2c313a108ee2d1823a88670ffc20185b12621063e3eb88af0ba501062e4804080b30efc2d5818f0102016427f84330c760a821fac35b07e9123e20183ff005241c41864489834a266a04ec1af013a24e223dd2130b2e3d4a10fc213043d117e0008249985609240778026813b06b404e8907128e166c23d8539083a06a422f896a88f702744a3859b08060ffc0d4890d08f625ac119841d1262153c4aa85b9081511ee0d689070352117e486809d128e084c10f845f12c511be743892a88db145c68e445f8f6a313422ec2c3123511163da8c4c831b165c0c6443987fa100c2c786e5110d027622f816f013a16ec21c8963088a16542c68907229e2532222c09d0eda1004201845f0b7605bc43b887d07e223f422290da8873100c2008438813b06b404e442587fa100422e409d884a027449f44699486226c4f8409d898625ac48383ff013a258c3d68fe4813b0ff4200809c809b0f9c0264425884a117e0d4890c88bb0e7c2c9868b10a237321edc41f07b61b846ee856b0d0a18dc86a418d87920e7c144818d0441114e370877d0d0a3772223c55922b510962ac84250b3a456c3da8424888b0ff420086c50d921262221d1e523f110ee04b847a885f0e7c8eb442d8e4641e2212c44312c61dac0b7842f085a204c21283f0885b10ec1e3842d032910be4b1896b085e10ea216c233085a24c40a58954888716ec2dc896b085a255221ec4e510d510ee0d789388873164c3458f88886b1a2c61e409d8d160272217c3d502de10943b58403080221347c489010d8a1e62216c5590f621c8c83c856922b510962cb81ad120d10762e087b10bc9105e20183ff0817052c29188951032378209ec18725b604f2203c1cd1d05089e7d38e3d044e3e1a1fac2cb11ad0fce2e1854d0a690fc6200840310950fb61ef910887d70eac2f943db8b4242b4435811b11ea47b488a43c18b421be42b58501244a1334349802e86bb0f7c1ae910880830f741d985a700810d0614d834087630f9c82e438d8d8a17ca1c3c71310190dfe2df91c086d318e4172c67b005d001600282e48643001419040bd800a02f2020c005008108ee002823a815f00140574009800a0022123c005048d08d6002823484b3001412c404d800a013206ec00501b90d0e00285da83ff001420341f5800a07fa0f3c00503e9078e00281e683a300140f141cf800a07420e6c005039d036e00280da839300140e641b5800a07220d9c0050369067600281b282a300140ce40fd800a03f20a0c00502a10226002814080db00140444065800a01b202fc00500c900f6002805e805f001401e400b805e0016005826f00090ce63918eca866b4544259900508be38da197c0c720410cb634584188657050c91a427987ce09e2191c3e500550c7e265854d0b8613ca172c7b70766036a169c5a70f1d07760ee81f2858f01a404d87c48437133410d42a7827e1bf2031c76100c61d9a150c3bf26150a6e00d801702cd02f60ba805f06f901ce1ef918b04ca0abc1028051017a420418f82d30d560c84645807306fa0e541d7829b03520a8454b8a4d152a2a245428a93054b0f242d992b885433cdc14dc3df23160994157820505a60144039837d072a0ebc6458a8907be462c132832119160a6c54a901d07be462c13282af040a014405e8c8b149a0f7c8c58265055e420418f820505a61aac64582a1078e0c3c8a290db1a222404481880510a6205c4d689b118e2484c44e8c450136043401d835100d223ea150c26519162a5a14dc2651916299a039c3df23160994157820500a2032405180bd0642322c039417d898a4c22039ca9500e61a2c546407398ca2932028c48f0eea0f7c8408265055e1dcc022863106fe0a9c028810723fd01461ef918b06fe1dcc153908104ca0abc24780e30d0a00cc14e831f0642322c0398050815f073c6754051814615d4057807900a206845a58c65163901ce1bf83df0ee60a9c051848f0eea420413282af008a1a7431d863101c61a14019829d0ee2462c18f820505a61aac1908c8b00e602bc1cc80790236014419e870d02fa2ed46328b3082fb0f1c2dd879b11fa201c81a817d16560a8459740af97163194593407384ca00cc14e877104de0a4c0398b8d17162c9c4668b8080e700cc0398107058e20d441b90a10fd2207414d82a505ca02bc22b8bfa85a70f7c1bc82d105a6017c153432187be099415782050ede0ef4190805f02ea49f2190c3bd0ede0f7c132837d21760a9a18fc3b506550ba62e287230f560f9c3d241bf902640c481a88ab03774b5436785d4826f161c5468137037e06ec0b141cd86b60732106c53b041909160198244819b16a4066407380e60ba218bc17323610c5622b8820806b168c01a40b787ae264a028c051016d0c4e1ad88d48607112c2a042f38b4e1c0a119c7b104650ba60198cfc85cb00cc61942a58066344a14dc03319f509561dd92e4839b0f7c0e64251873220fa126c631259d0666306819882a30d6c0a8419d87c6))) (q (q (ReplayFast.packedGroup 6 0x2552009c2e5005d001e003890c8023001c0d3890c800f003420d858b0026001c173836e800f106c2da800d0b1605b4201840100220c7c3b583ab0aca21341f8880f11ea22b4435877d11ca001c0148a0085cf1dac4b1401180221dac18f4011801a05b420084030836162c2da884d11ea0b9c00886e110d60c7e009896285cf106c2da801302360c7c4b14011801a004c1b585390a0e00340b684010806106c2c585b5109a23d400980110d0a30f41738a29083e431c50c84cb0a7a2902173c00d02da106c2c585b507e222b469a4011801a106c2c585b50802100c0b68565101e060c0518539262a0fc4456884d11ea004c85c8011187a34d45144011801a106c2c585b50802100c0b68565101e060c1f888ad0baa12544a34007801a05b420084030836162c2da884d11ea21ac1f888ad0baa15944078183092a06043ee85f90bee001c2f885eb0bea0f1c00883ee813b05744b540138026064c0ae800d02f202740d8810112d5063e1de8c4d08564a3c31f8788805305740c7841a8027106c0098029029908ee2e4823a82531be42d1800d0836162c3d5816b06660ddc1cb81810236141c282863b0ae21e943d386790111004e0098029832600340bc809d086d004e006841b0b160dbc1b685b50ba622b44038181110a22ac446877702ba17dc20185f107fe0b9c20b80290e2e236c3fe88d3002649c451c89e513f1004e006841b0b1617dc1fe8013000e100c2f581290dce13a2173c15d07fe290c3d58db2837b14e40de415d85ce00340ae92dd08720dae1d5896282bb100c200841b001a45f447e85b302ba162c3b6816d08d614e4075814c82bb0b9c212880f001a106c2c5840308021db40b685b308d60dac1ea83d3079e2434491893106be10e44a6814d24e20574395846e8873003420d858b084a203c0c180a30302046c17385b3080610048be88ad0baa1db40b6846b0a72213447a92dd12c621ac3be91af0dc21a147b3894685cf24e420d85b3001a162c201840122fa22b42ea88fd07921b243cc401185ce242400843c1883616c41e044338e0222d2212c00d0836162c0b6840308021db42d9856484b309645f2824684870f742e48243033a0a9c3d243c1801a106c2c5840307fe303401443718e4e1c74017436989964b6218fc00d02da100c200847a86330e740a585b9064d0b962688f42819b16a40b884830b860ca4066858301d203bc269800a83230eec06281908503171c03281a0801b0274006895c8013132c194848320fe002486a400d801a241a0a6c14d129906f62b9914281d71e643cb86ab0e1a110a006c0eb037a00340d58939034616cc3b68539129a24342c2853b02de25541f888fd10264c3c622870d01aa027a075c96b01d606f44b1820d8b9216ac3b781710f56350c84e8c690dde1bdc1b4824704b2160c26b81130102040c25c41bd81d606f44b183bf02d625aa0dec0eb001a258c2d98539034a0efc868868512aa14f449f81bd0376251a0dec41f05e64cc41e041bb87fa10042c384c5050234d20d2c3bf21a21dbc2d2817109960fcc18f8e8110ae1c74172418f92d62534080814d8a762552075c18f0b121dac201840102de16d443b88ab11d606ec0d58938801b241c0a6841b001a16243b681a306de2432006c00d12aa03ac0d5890681d7258c0a6841b0b66241c075811b1272069410681bd055612720d2c9470b661db42c381a481d724e448380eb077e26aa075c14d0792106c48385b30eda0ff42018401006a03ac02c846b1eb20dc46bb87550d8e35f2106c3fd080616143828230829b241c006809d041a25ac0a68425063228f40808a0486331dac2c4831914060dbc2444319820216243b584030802068c18c898e884b29040808a06829b258c0a6841b813a2572205c4c5084905360a6840b0e46068c42382bf1311102e0d1899a86df100c200831982de16d4235420d841a0c643d58a2f14860dbc0d189a286df0efc3b7817106de30ac51c436f813a291c2da83fd0806161411888ad110a13ac08d89aa8633083418c8a2f189a275c16181ab14110c66106836f0632288c62682c313a50c666a1831921390dbe6a1909d0c7209640d58a02841b0efc04e83fd080208343d58a470b0e13142058a3921a21a141b784988817161c1fe840308020dbc24c868505421b84274915f0ab90dbe43f85ac841b12341df85ab013a42746a181f70d0a1b8420d820d06de1b7418c899b147a16d41b8436f891a083404e83fd080610045238a3909d213143208888863318e412c430f8d5603d436c414d8b6a0532106c09d01d628d42c68a2681d716142c38a1e81cb03ac072800a829b05bc20084030ed6162442588ad03c1003604e895d120e00342c285870b1225344a389630df24b74400845d1271003604e895d07fe100c006870d0299003604e895d07fe100c006814d80521f5c45791a0801b00344b1820d12d61eac0a6420d813a25742d8876d034b12940c7c1a31219053604e895d0b62100c1ff86dd121a40541f1840b126100360068931013a25742d8840307fe063c291814b063224340d2836f12710036106876b013a25742d8840308020c3c21984ad0bee004c00685f10326053440188e10e2d063e04e818f12b910ce04e843312b908363b5809d12ba16c41fe840307fe1c4c49884b3129a10e449583b706b6) (ReplayFast.packedGroup 6 0x11c615f828385062aca19ccae715de10e454f4283867203cc16690bd15e22bbc2d983d30a16068c2ea86ab14ae22b41d58807206a450c30e828303021dec23e8ae909b645f219cc2cd067203cc250815b0d56068c1f484bd15ce2bbc52b83ab0c4e1a2c6e68a9f11e60af414087d91512019436981d50126199c23842cd8b5a144c2d180f3034612f42db8ac082730b3406081388b6f16cc5288ab71562162c1ce85d5115a22dc40387dd0afe4c1493684cd01460d141a58aaf15061bec2b245ad857e168a2d2c2c31531168e559851315ce2bc42ccc587130d164615d8a9e8b1b0af4544414f8126053a2c0ca51086a2afa2bfca991a622942140c3e9018202e408182808afb483c37f802e8a8f057c5f98bde83d3078c040405383d2015c0298080847f40d411f450989c614222a2c3af255108fe7a4823e8917161c29642d58d6221a211ecf0f0b8612e447390950a8d088e11e82231f0d034675280d10a89075e33c865b0d81033e31c830a817f0994067826503ae07ec0d982d5017d019674181550502122c032457b8b8a1e322bbca8313222a5a2b9c5df209915c65288c71157d053e00c914d0502230c0a7447184ae20ac848422b88e211e4027931e8453140c7784227844e08a470f822b1ee110c64099031100e40d445584308adf24542b6c6c50d9a400a2b5c17510490a2e71f828a8acb074c7a6904c8a932ae429f8ab48a8f19fc3604545850e27742a1c28d0c7a0a1a284c60f0d82140c284454196362b4c1e08b068a6b16cc53f45318afe47e2297c5890b0e2fb212cc3a507462cfa0fac2b7070200e43918d2904b207d2258c3ab096114b62628986896323f425889008a4f1bec29388de8a5711c402784788a530c1c293d25f21b1148e2298c7e8a3f0f241e18b568a3b169c0f3432384ca0c8a289c7ab1449110e45688b70fba110a270c175247512d624184b519c2091a05fc4e1017e002a147c2f11f520a3a284c26905190b8e3b8826505c514062808ea487e71c8c1f9450780f6423a0afc5b50fbd055e0af8157001514161e488ab21d622da281c69d0d2e00ba270c4e10015140606885a902e2120c27d42298452089a27fc6fb100113ee25384fb095513e62a891ac89eb1cd43a0830689e700cc8f744eda2aa0c5451d8fb280cb056c0328049014113a62c485871609139e571834715a51396335866f005d138e393853289c3012474541a58a9a069226ec57b11b2000226bc6ab097113361cc92bc8997132c98b44b3982a304c2c78bf8895b1c3494482b2894b16cc58a449d8cb60aca088c17104ca04f4088802a893739bc73184e71c911256349806c833306640174115822a0aba247cd29011112262c3853f081a1744440849a88f702243d1446f85a2002a234c7ab1a5208d496581b30e421e8a22ec7ab03e9114e34d8695005d046645b83990231110e1cf8f5d23ad08e645688b71eba08e220bc3a30305020e3b0806301061d9a201c403082d10e62c485d520da157a11fc807205508a611f82288227044c859443785862a9a212c3c907863022163c773217506760ce91f0800f001c163422f800e08ba00ac0070029108600387ce8837001c43c4417800e17ea205c0071175100e00387ca8803001c3e143ff8b36156420e43fd8ee606d21f8c7b1177d0f061d2884086df162c5a4436d88a61dea1b5cca9154d0cce1658d1882530d5c09441879e9a177c370818725821de218fc965263602da153c555054d059e3d58d2902cd067600d84d682cf1e9438d819c822b045403f816686370d9401142e7a56a22b2172c3eb05331b1498441f598d208d20efc0690377035c0aec807206a001c1d585972426060c6e6810d00761fb20a6c3d50eda05bc818902d0636468a094c3ad05963464006409d915634d2014ca2b1a6900462ca83d5053233fc982400d902623f468e925b0e1a050c4b24007813a001c0068a250e463b2c3d5812903e900360ef801108360b9c172870d005200345008333140500a620d89f9066627ea006c14d03be106c172870d001a0e74014926d068e05741998a37093a106c172870d02ba0ccc18f81df0f5606ec6268a1e866714ec24741bb883613140dd83c10d0a14ec63f89ee82bb0c7c0a6815d083629044f887ab08d231fc2d386850376288a18fc31f083505360ef841b063e00343b5814c85cb001c006841b0b1605b42018401190e3b2c3d581f50ed60eac1728877115623ac2ea86cf0ef90b96008841b0b62280c35f82e485cf106c173831f8b622552173c00d000e46ec3928ecb03ea1dac0ef814d8836162c0b684030802053423541f58022281c35f82bf13c5077e00381df03ea28943d5896283eb077c20d895512c616c43d5833303ea1a140dd41f58052001c00887ab02d646ec0fa88a1072e27dc4ff92bd13d90b9615f89e083bf001c094c011083624e420582bf128e496449140298ee2001c0b9800d0836162c0b684030802214c0ef82e50052258c3b588770b622554615840b128d00a642a8807001a106c17285d90236077c42c8883025200d429c802885cb004449c41df802224e44a6841b001a162c003885911060b9451287ab12c6215481a83ab0efa1a1443586e1100e484c3918ecb24e21394495855d241e102c42e84c7048e251c48d893f0cde077c21042e5883600340a68029990a)) (q (ReplayFast.packedGroup 6 0x1640d38a7501ea056c20185510639056e0c78059034e29d406c8a5b02022c1c2d983d91952175455188ab0bce0e9c90a8b0525562b620aac7b712ad01961f280f12452056c0aa84bd04ca00f403283bd210a49020c7c4c5031e01641f280f12452056c0aa81430346069c25e858703d644842c382510586293c54e8aad02da0e741e184970eda16cc84c86ab0baa0ad445688b704be1f743e38311113909465788a57153e16cc01441eba03a42040f586ab15e2125c56a41eb84ca420401e916f055e1aac82681eb26122b4c1288ae2831f063c8908058831f063c02c82e9098a29c453f858726121aac4994339858629a2174c101031e29fc02c83390a26063c534818f0b6600a41744513898a29fc2d985870356292c96e831b14ee29b417385d48673063c2628a7d0d1629f453f85b307d60ba60d58a4a831f063c08084c500b2144c17483388a3f147c52743398b0e16d42ea88ad206a0ce4161814f1555144e0c7901d00b1063e0c785b50b0e01642898af1098a34d45f988ad116e035440390350fba053c1618b1b155a0c841328ae3099a2b4c2978a65018a41341628a968a5f4c1416280a3209a2a5a296c2c1151114ae1628a808a470d149718a9c8a3f0b0c52b418f8b6a144c69a88ad100e063c2da85131a6a22b440380590636150456981ab25ba29949388b0e8a27144c19588aa8a2716d469a44f9873a1412279c3df2219137e90781e9036a114c10482b289bb0eec13280c50a85136e132829c88df03e49314133826604b407e409786c207e404b928c822311bc1df876f07be05c406284df02220202237c3df02e20994190802b1a5a039c076846e89970f7c0b883bb04ca031444582c70a8600b217dccc705f60a72259c0d50641126607a832080470d5c011425792ae159c2b48365241e4b741d985230b3e1c9c1c085270a6d063e5568d3103562992049c09304ad036624c8b4480b3016455b818f01b201640808b06831f063c2c2805901b213a496e8afe831f03640d3805914ea264448088171106063a24cd2dd16850fe60d58a5a80b3131402c418f8b6a0f440cb81950ba60354259405980b2132c1fc80d880b303640d580d90202132c0c78059034e15442c384990a6a175224cc8ab115a40b481a84990b660f4c07544cb8996161c2da85d5115a40d402c80d903561602265c5870b6a17544559031031e0f440af819501aa050c27c44b3828614e48d6418f81b2063c1fc80d900b2063c55f81ab0b0e16d42ea88ad206a10d452843f9834e29aa0c7c0d90202161c259818f130e132a0c7c5870b6a0f442ea88ab206206540a1898707f2063a259c0d900b2157445684b30b3206ac81a8101034e1262259c0d90202016426d836503560eb42ae88ad0b3212ca26dc5b50b321502265c1a714fd12ce58d8a65206a157c11f8aac891f0eac2474499964610d45af448f874a2c7a239c68b0d1e2aaa04fc6ef005d016602c84730b0e036496e809f031e14b42a4418f95fa14fc587409f898a036402c84730f6e069c2ae92dd0356027c56085c3115a201c455903114fe2c3c53285b507a234c49388195155a2b4c0a1920f12ae148c2b487270a6d027e2c3898703561edc2ae88ad100e4b7455a8ab90afe10340c78fc480ef02a40034059891e03643db855108e6143402c809f093213142d985510b0e14342ea88ab00ee0cac525449994ca131403bc43f1fca040c0828e711c6e11e405480770ce647647c1448f834e0362195d02d2062170c8b4925b1a3a15e4195448987a629aa239c10101b103461dd80d08453120c11443f98a9a132a004c54b00110c661e68318845b0fe411644718d9e15b217dc2fb09e510b63d5848e882315d426e41678b92059a186c53b0619103e2a8842c84371dcc10d4259873209621c2c3c70a3d0c9e1328c8a81f30f7c07c40dd87be037211bc7ab046d08861ce822083eb0f1c193407d870a01f206cc0d9059a07d2201c4c715e50b3615f8ab681b3131406c423d81aa2fc204fc4b9047a198404f41bd8b120e7c03741a58b6a23f440988ad1a3a436c92d8c450ba61c34355814301aa06f203dc5c30aa24b4c391842d207a479404f84d323f201ec35984e50a5603a400540598aa2350c0d28059045611cc39b8105013d07d606c84c515cd053e34592d481b30b340fa80d9029e0f1c2da8ab71582161c2ea8bf32612426445580d50d561c348188195028645820a7c1f5029e29aa166c1f515650a0e208840f080507d615f81f48503296c0d28afe83eb03640a78ae715e229c42c383d30a16057c35580d50971036606c828303ea0a042da852f0baa22b481a8ab7102a2afa0fac28101b20b0c0fa8a98853f04340034283829e29ac140c2bf01b1049e04b847881b32acc14090bd029e036453883d10b6a175445588ad206240d40ca814306260a7c2598aef07822b1206cc281217a0a0c1e885b50a8e175406c80d7115640c40ca8ae7024e16d419c4127a17a09bc0a185b50baa22b4442887f126a2bbc56a815d028a1a2c1e08a57158a031409a8ae90e4640f4572921f081a122424c856309d600ec09387ff00290a0e0a78a7085032acc2c881f58f5607d20a7c283059a11c40a78abf073e2adc56085b31081053e2d280f303462afc25083e9097a0a040328a51156e2ac41e1868b08320d141a5814f1505) (q (ReplayFast.packedGroup 6 0x2aa431381ab14c102ae00881ab019e00440d38a7b162e2c0c53080ab163201ee466807a8157033c58b8a61160610d447a87db2426046c3458c65014600445df8abd041e02ac15e8a92819f06bc0084077922e0a4c0d4807714d101ee2dd868b075610d46328b3511d623d4054891f20621f6c92d8c45053e484a008c01100f62bbc067814585862aaa067caef203a0afc55f40ab876a074c826918d05160e24067407b802201ec0558b03065a23dc3ee82bf157a3a4415f8abd0d160e7c56f926d099a0b0c8d58acf1552074c1da826509b60a1c31b8a60815701ec0088145046602aa0e5c10d045d02ae1b481eb073e06b452d859701561df434282cd035a296c56c83e70b821ec489b87a516021c346f083190396204c1a293191591051600882330289063616182bf15310516008807b0b260e7c6e688f511ee1f6c3ee82bf015605140d48a6a828b06a4537926d05860d2c8988a6914ce0ed40e981ad107640cc52540ab91ee1f7415f88f50fb60e7c16182c5085e0d140a28ab1153202ac54184cd14a215c455781810146074c08d8572828b23ac8188145153a37843d89137154d05160d6839f11ee1f7421788f50fb623ac81881450302046c1f383450b821ec489b82790f4a1ad40448373031a4ac41a382a715b506365618de11599051652a8de10f6244dc52f407b80222bb40d68a57070a08cc573868b086a23ac3138a9f032640c463280a315aa37845758ae70f62153c391807b056e080417b8ae506ee0e0c574914d09860a3c9744011802205140d68b18828b00440a281ad162d05160088145035a2bb20a2c011028a06b4581414583460f24161839f1b9a23ac15f82c511ee1f741f78345028a06b453d83f515bd0516055818d25c606b453d40ab835a2af2008c01101562bc45838a651636189c55682bf158209941628025152d02ae00880ab15de2c5c1618aab028a06a453e4145857e2afc8de8144815702ac5768ae714ae10d431388eb153e0ba41c2c1a914e10ba68168bef21c22aca055c0ab16060b0c55182e906d306a453a42e9857e2adc8de8251858a2a32055c39f07921a2c6e682c311d623d447b82bf058a1f6c3ee83ef068a06340558a4b0a3e29448de8a4c8157164c6328181015202aa0c6c18d035203c40398aa8831b06a455e40aba06202ac9718a6905d2299a055ca6b123e01de92d829f18890046008807703522c0a03bc01100ee06a458c4077802201dc0d48b1680ef004403b81a914c101de03b81a915bd01de055843511ee1f7403b868b18ca028c313889d057e06a455491ab20ca2af203bc077015706a45764077899a06a45674011831a01dc008807704a202ac0a7cb13022f0e1458d40ab8b26045c5718a5515aa1a2c055814e822f045c58a8a651bc2204421a425180ee09441b48b13070b47cc57043698b26045c56e892d14aa2b54345814f18ca23ac1e280a92062496c6228147000d045e8f983f515d501de5388a7f149629f434583c90c4e319420c8a69057e0b14051913114d64194533401180ee00445718a5515aa2b8434584350157189c63283c5153a0b140518ab120ca2a1a008c11716362bbc5318011057e028c0558abf155609948268145858a2a5208bc11715e22994161868b155a319415f82c501462b048328a96822f16ec34583f5126a295c21a83ab18ca23ac59a80a92062496c6228145000d01de12884030f76153c03b8a5515c22b0c21a92b111d60da456d40778b8616ec03b8aef14c62b441ce8347099a0afc8a58853157e1aac69c80f5022d01de2dd838524b6311434583f5028a2b1449a8a5704b2319459a80768807100c52a8ae115be2b0c958820115b5100e2018aef14c62c5c5688595068e080414481251619100e201820107ea2ba456292b114ad100e57683f58b260e7c87f814e870b204c81a838525662b121c2c593102640d40a7432d962e2054576425195e2299458d838509ce0cb20c6cb03160a2b9c5838a5b15b229d42cb825107560f248f98aa3057e43fc5808ab725aa467434286e1031a2b247228c7901462a341a58d20831b4ac41a3818d15fd0f0e2c492d4848b386c383867d060a091484b439b8b662014403880f205a22b447b90db24ee1752199c35b06650e3606a84ca83d30f742cf4135902e240492440cb818a04d200cc3e9022a128200bc019002e032c0f4431d81ea07e489c4237876a1dc43d586fb18fe34a434a8236862f1ecc9544311876a09943088316831f0b2c1f081730056099c1da911b031d0ba61328024856b37941ad867d212e3d32148c6fb07e90a064b280b7092201fc896924a84eb25bc37d9230839b07e4256917e811f08140478252831f0d6c37d911724be01b40e68f2082b703bc093c091021101660c7815b15ce07ac02c901d031e2c1c09382750b1616141404275831e049c0ad8ae700b203d413a839b073a0e645518a5b1592031426e82910b56137c989427580b2063c0ad8ae701ea049c13a8ad9056a29d403281ea856b063c0ad8ae70a0a339429c831c84eb063c02c815b15ce03d4093832103d70b0c5514127831e07ac56c815b15ce2c141cf84e90b660b145468127071a125a093c18f08061544339812684a34b9c1cf90ff029a09d461e41eb831e056c57380590e560b142a98a8c812f2bcc04b8a8c82b706ac0c78101160e) (ReplayFast.packedGroup 6 0xedc2d489b706c2031c4d580cd19c21dd41b88410830f01ec29c8a6b0b6a2acc91e8abf0b120e7c0df88410bae2adc0a189b706c21c8c299407b94d616d40b78ab3123e01ec91e8ac10eda061c02c8ab71576161c69a91f306aa0b5c290880d115a2ac403481470d5e1ab428d870f110a0a44341846b02362ae423f8234830f29ac03d8ab309fe169203dc5b515660f1c55f85a50b120e7c0f081bd108222b41a28ab700f640d406381d3030e4132048c09102110c6616b910323cd063e0c78319034e2aca0aac5a702a90c660d38319031e2b121b9c94f0f06385a1a5c8ad06190c661b9818f034e068c52b85cd01e60fd418c8aef07560d2c57585b1108244f4573434b869601621fac1a703190fa64208aa2876314ec52e4373831e0dcc0d385b31322240444182831a6a2b9a1c2c80b15a90dce0d38af0838330ac0008009801207021b6c53b161d08de29c853d07b62bf20c7c18f057e2aba0c7c2bf0506063c0d18a50831f01641ce8ab7157616c40c78ac107d200a44208a99046e2afa0c7cabb0b620e742c583c9098a00a44208c9b15322afc0c7818486d314e455f8abb07b614f455a4361957214ec55d434b81e60ca219ac2c3149d06862638afa81cb039408491dd03410cb62ab836c864f1c4c4058891191d0c963898c9a86330fa411b42f78e0248fa139c16f079a1dac6f08813100e1f1c1398c7084372d4c10d850285d7120c2d090b9225641f20f6c2c903da37840a5924c85d3155c20f90d5090a12a49298160859f3d245a942b38b52033204ace352396113c7154091812a024400542a7844a146209cd04d06ce229409c8d86837306e45f382bd173507f60fe829f81ea06d415942698f560ef43b783e90b9a321c216869504d20c94081828c819f033c008828f81923292142c0e722f109b61a1826c82ef03d42e18284811f0d84047402f82ee00ba067c0cf155109d61b283d7059609d2145c3d90c55033e0678bdd07b2252414542758766252413a428b85822a4a144c0cd13550a1624186d90b0613440da428381e6433a13fc0f1219d099e1ad826684f3109c25342718b9605cc24180f3212a160a136c4a90956109c243800a84cf1bec165806d08dd095e2d3827f19c212520d9c5c901ea495a06dc3e70f561e5412b80db06f2099c0d9826d005d099e3d586ef2191095e30386bb08f505463c590750c720542066c5c3018e05c424180cd09f5094634c851c80a70efc2d590a900a500b61c482cf00590056422801484971e04918422b82de08aa11ac28309d508ae1ce83c90eda227442a85610b760e742ca83c9113a34840fa828910a602a40869031000e065a103c7ab040d027e3d5809e841b0f8c96140778f5601da103c3e708d2159c87d87a50d6a10b2013c26507ce0ef4190810301da009c82a8543058e114c0d982070761080e4088de083730b1415f8b7882cf099c81d409f9a520ef4634816708ba0e040dc90cb013e1e220dcc5690d2a114c3c2842d0dbd06de0db81b9234508061ea848883ef292c0a58a5483d30eac1d48a4e83cf0e941d58a5283871ac4204418d857e16420c2cab10e262aea0bbc3df03f20d8403692ba82b729341a68a52826b074c82685650e22177a024c2b91535009655582b9157d0046008802500921edc09a8abd07b209e209ac1a70f6e29ec10789bd05762aa42a2825703d22b7c5888b1900cb37843588134809300940088177009205cc57680f3058a0afc5498abd064e0f941328ceb00ca00ae08a802a80932bb40d885ab0322046c06282c5057e2a4c55e82650222136c8268adf03862b3c1cc8347099a0b241758854802f16ac0c8812b002e03140b883bd040612e43cf86b903ce114c78d815b009105de01280cf95da0b0c5544077877e07dc1064025835e009201dc2bb155900960088025007601dc042c591156501de0c6803b80762b9c54f868f0b3a13c43da8ac5035a295c2df844715ca179426181850aaa2ba201dc03b03d501861a38a54807706a40d687b509e20b0c1628a4f14d22a6c540803b155a08cc89b8a9d154e0d1c18c403b89e22a6c0d48a690f6a00ec44e84cd068a2a749719147100a0de493881f7154901362ca930480770e7442988552062201c2ca8d3104e2060c01d8076804b009400887b500c20b34573402580221ed4012808504a22b9a012c011077a16740d48265009a02145838a750b7e00942f28ad923e6153c580408580221ed4030c1ad002216741de81f720ea1e2c31c8061088e10aa030c0610b3a111c1de81f7010902ae52b8ae9024a2b12042c08509863f142068ab9057e2ba2042cae5057e2ad2030c59d25960ef40fb84f120ea1a543c5863904ca4874030855909ca08aa030c265046a0ef40fb878b0dc241d40428105020e0c8414380ab0496033c206806115d22b2c1a38ada810b0ef40fb82350f161b840bb80850e9e0cd41004085810a080657282c5151505de33681fd066a096c1b080ab95ae2b9457a8a5902ee2b1a03dc07b15060b1455940619f2609bc0558103020e0a147d08e9b1c3e3cac261806118b1033e7e286c90da23f6432d8fd281573e4c73084931f4101ee15f858c802300440678b03162e080403d81ab002101ee00880cf162e2c0c53080ab163201ec59040ab81561ecc00842798b3e083a055c0cf16062c5c00880ab0403))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c86c88270bbe0c1c0c586f303f901360d382d9002e33ac0d1826b06f60e24078827f00b2064c14985cf045203641b6835b0536079406990d90c3617f402691732162411472b90cd01321eec3ae855b087e1a9405680e11d323ab42578ea081c303843fc87fb20e621bc08584fd1fa60c0c7dc410b9dc60c0c76f40ad9d663f6c73d8f132045026616c801719d6068c02c835b0536436407881a703260a4c2e7877718fe1d6408491dd0682042c21f817f013202b40c48519058a13da0c4c6cf1d4d02b607087f911a61b9c36a80ad0d9639dc7898fd0813302647548e97054e3aaa04cc0e10ff21ff40c48519013246547e782251eed062673990131e263f220bfcea301c21fe483988d302fe17a4373849b1f7e1b540c48fc282ff39bc8048f131f81036616c801701e233ac11481a7034609ac1bd827f00b20f942e786e10df603643dd817f05360d143a980d3044209121c7cb0708722c6a06cc6fb01b20e3c0e442fd889a3f9a0c5c6f305fa062a1ebd19f039109fe16c827f002d088e11192028443173c27b8e1d07ae297c212822087af173c27b853b08210e161c4837b25fa3cea1b6d25f24c10c2e083804f1fa9079614d90d903ca0c2a027c0c3009d0d6654e880b15590bd61c28af084eb14ec29e8af483b307648e3418b85ea062a0f0c1e104e90cce5268a8d1a622a0213ec3a70b16060213ac359250d07ae0f58ae6848b1a9c73a901704fa09120f0c1f9191605641ac815304d60784005424588e62a8a117c3b9048a14a2114c847109244e200cc389059600620f0c1d924ba177a0bfc29b24c204561c4811481b3187c929406584ca0ed46e8404f809e129a026c6010bfa1cca00bc18f00f6013400b81e106ca16c428680d900ca0f5c16581ab08560db426c843304ea046c18f83d10e521c7c11785d30a7a05fc2d885d30a7a0eb469a8419001a0ccc15d8a5b14b208a45274419960e08dc532417f88562c6c531841915f600344bb880702fd0db6215850d085a10c41d6836d001a0b5419983b086db259c532836d019910c658d8e1d05a910b62d88a7d14fe292c53b84b12369106658d848b160901962d881ab085610b413a81170832019429c853d075610c41ed8841075110c657e842fa3e62b5a13ac42b14fa29fc525848b130e0b5453a84c70a720f6c53940d982aa26f43db92dd01b210b42a28274885b107c186853b1156106481691b514fd08be45588ad2062344440381951c8e259c5328b1b0292051c117442b8b12162c531441f86d229da20cc3d10b62174c8b588ab029640b48da8ae284f3168424180ef01d20d0c13c800a881b1dc42e491fa86272b548f98af081d70edc4d54017809a01ec0c780eb002e0afc2d8850d0b9e29c449a8aef0626295c06683ab0a7214f427b884115ca0f6c573431394e22bbc2c483d10a1a173c06584f722d60b540a1814b15e20c4c56a401781d6013403d818f0b9e005c0d8415194e2378456a4017819602a415f83d10b560ed428685cf09ee2ba42c2830d099245ac8f382d5115a0aac0a580d515e222145738ad50322054408d801709d61034572441185862a92201c5cf153e2bbc2f384c50b120be457388f5136e220c27b85d280cb29940328a5487eb2a941618ae887532b648f98b068727161429d829086d32b6c8f98b0e852345ac0a5823f95aa0b0c54e40eb831a01ea026c07b031e0134075839314f216d41d4823f1626131434583eb06d108fe1d48a790b6a0eb458081ab01920a440f08a5f06ca0fd458a8991130e23f4263823f183e25dc70e43f58ba60b54456823f18410ea61d4848b03c22c521d4c28f16010e4e03d80eb06df0aec55343698356297a1aac4e30ce908f681a81a481d70d54026807b047a0da41e8805902020d9429c81ab0b6a0eb419480d5032e204c40b903512020be40758aad047e29921b4c23d0b120164080824903560da406a86d90d5621a45328967019908f602c810107a216d40aa8b1b21c2240411e832886d30f442da819723ce205c2c58585120243845a34361873606021aac04d00f6063c080805902aa29f40d5836514fe264447e903505f20eb4534823f14950d461d585b523ce45ac2e9906f03950c661d5843085ef028c4bb42918b120dba144c58505a9070e34683a9038503362c583d10b6a45ac8f385d300d2035c4569035019909260e083930491033642e815c809b063c03d8e55009a026c06283b700b216a44d5861501990136026809b857e2baa026c04d076e016404d89aa81530afc538409b8b5203341978771254a14c2026c3b70ede16ac1448058802b0e742c583c70b6a34d426288ab115a22dc5f99031100e1f7416285d71bc201341f78069028e0d4404d80a9002908d6199800c811b023429242018d921b3c20441cb80d2072c0c0407b80f62aba0c3c5a90ede0efc1444185819a3a9203dc07b031e29ac0c28059156e2aec2da83651a6a22ac8188de115620f5c1658d1103c22b020c2c155157e162453581e1158208040d58a5107560e6c9098185030e0da41b04187823616240d282f7206a10f455c41858356055455f8589158216d42e983191946061c0c241e187ba074e3d9859e830f22b44558365075a0f5c16583331a222cda03dc18f0b9e06c40c78a6b00f6061c56081d300b22aec1b091f30d062ac20e9c18f00f6) (ReplayFast.packedGroup 6 0x16d407085d2836b16c42da8b58832f0f548f385171dd905561d081c502a901be2d9806e832b0efc0b5418b847a163a0c4c589040105d63f0830c80df0f24037415586920bb20a7c3d507a22fa2098c8fd102622b409885d282830b241ba8de0821b16d42c585d305aa029e455903124b622b4403858b074e09f499280a7021a40c40b7801d8eda0f540db801c827f0bdc9924139a06240b4098c46d24b500561a380148257028c20b41279eba1f22085c80b204e1332076c4cd17c60ae45e140e58a7a2baa068c27923a5032e0ba84cf0819020e0a58326803f23ac47a90310fb60654818876b02de065c0db81ca803b496c0038c44803313bc24f4015829607d2006c00d05b2005c00c85cf002a008c0d883df04ca05c417d4015801a0b6400b901d003a049c00682d9002e099400c801f00b200545ae80c5209a032c07e8141029e00be1cf8840803f173c00e81270f76003416c8017076a099406480a1209a0a342a18697003e37542d48ea5005e034412a81e3010603b42ad920f06e20394281401f8b9e049c00f40cb94e20b14533401d801a0b6400b8265003a049c00c8207002a0314065904d261a04ac20f853b061a22ac8188151021614846f080d515c6135c16b412b80b22bac1628a90802b0164010812b026203f40a080150163052c26280b0826304ac0108a7514fe29c453784c507920c92095c05916ba29e45808aeb15ba2c5452f84f91a69049e00682d90636005a085ca7f070e29ba00ac92d002a2952016c77107ce430c1da80c9005a0df4171402d876a099406480a100ca0a342a1802d001503963af82090939036656c8a551a622a7201bca790a7a29ca017c0a101d6031c0f180ed024d007e00c81b0801b00640178037001a02b400f85b100b20364201839f05860fa206cc1e9108207aa056caab05862bba006c1ab003200dc01782d9002e04e402c8b5d0176003405684c5160d02ee53a8a4b005229a201bc1550b6a00bc06c80e50176100c01b89b7078e10442c280eb025604c416c8017058606fc55385d70726050c05082cb06b640e4005403781b203944db81550b6a00bc05d840308221614075812b02620edc0b88b131c3a042c00c82d9002e173c1ef82cb06b6467c0e4804d060a09ac005820520721c6401b81431a8e1eec386806d027e089c8a081db176902ee16c801701b204c4075812b014202ec005417f883e4bdc12e4155803204bc072c1ab01b300642e781b105b2005c00c8139005e05545ae817f001a2c545568b1b14ca0be4346806718ca23d457e80a311060ba41868b0e801b0eb406c81e9001a2a9c52791f3046a2a72006c2d9002e0f6417c868d11d640d40219031205a003492d8d1d0a2e485456e40d985b2005c00c813906ca0eb40178b1314c62aac08b82cb21fa003406c880704fa039408d84f482ff2d7453e8a4b14d229fc53c81e90d1a019c0218a730a7214ec1ed8a7682ab0b64069801682730f640e940dd8b120eac1b040998a9a42da017c2d9002e0064145809901ba48f4017805916ba04e4097402f8df60a840b883b907be0b2c1ad8305233e18f4017413980b2050407e8d35115640b41618359154d03f602c83a91601037616c801700320a2c72a402f81ba0d6c16586fb077200bc79d40998df60ee416c801712f205542d3809905a61a4c1338139136e05fc07e818902820f1c58a8393161d06260c48aa723e62a720c4c2c3028103f6075812b02620b6400b920f090603f42e181b5097d05fe00c812e82830c4c575413982aa006472a401f80b229e45808aa7003e2c4a097c33914e1042e14883c7079a2b52073ca75149634c453440e587be0eb41ab83fa817703b419440a184d6039c24380bb014100b6076802c81b30b2c1d6828081a703d419440998bfa17fc128404d859613cc01983048033006416c8017009a0f940b983b504ca3c6c0a080f1007e0a5c06080b9013209941f282af0e02034c6c381fb03e5034e0b9814124d502661b3924080c700cc8d340218b16161c52d401984fe0b6400b805901e2008400c84a1177e4234423913906f609ec27a402184fe0b6400b804d03460164078870107ca33ac2e5806306b60d9c920829b0042034c0728109025e0d048b9855720f5018e16c801719d601340d1827f00b2069c078870107ca05cc2e7809901b2078408a810b0f76018c8ac8aa105862b92085c76f0271036638083e501b21eec3b38761070a212415740d98ede042a04cc2d9002e33ac13f81a7009a068c06c85b100b203c438083e502e614e42ab80010132078408a813909d2174c455902d06b20b0c17a4139877208bc1ca4099809a155c000853905b2005c675827f034e068c06c85b100b203c42e7810b0f7613a435385d3115a40d404c8473098a4032085c70107ca0ee44508e1b04960ad408a40e1a4d222b206cc059086e2baa056c38f1559013616c801701e20f940b9804d04ca0ed40a0803f1e360a5c0629241036a1bfc09c404d85b2005c078827f00b20f942e7804d0b5e0abc33181a319d6069c35b80ad06ce0784010829b01a6436441381b50de60c241208108815b423467583e5055e49048588849059607241b683b90f761d7c3b0855b09ca425410e409995462c1442e8a5a809b0b6400b80f104fe01641f2817307120dec1c881a319d601341b381e10a4e)) (q (ReplayFast.packedGroup 6 0x842da805900d60a4c96e92ab0356074c07e8083162a297c69a84c5014e0daa041c00d032605fc1b480b103ee14ec0e28ac280d7009c010806b25ba074c01780fd06d2020c058853b05aa2b8a048c53b05a901ae02c806a81072b045588083157101a65648ad914b62f1457f402fa556009e01380210326079457385b51a6a22ac8188151001a2b141e08aef13ca01a2013c00d004216d40138091159200bc5684091804e024401080690b6a0e6406f8015015a3a4456c40ad804216d41cc802701be005405683c115c102b60488e9100d1009e0488021078e00342da8059004e2b245668587098a34d4161815f11562a6c06a90310642378456140278122008403485b500b20e640568b01002a2b6401381ea815b00842da84c51a6a04642c3802100d202441cc83c70b6a057c2ea80d5115622dc81887dd0bae475c0a18345069a02b41618207153902b6013928702c502460568091004216d40c0409180b2075400680690042024405d85b50732005407380770305039e2da81c70572279454e40ad857e01ea048c09f00d300842da8059001a02440348b07162a2bc45698587078e0e6400a8ae3098a0f04161815f163612cc5564069812200842da83d500d22b9c0f2858723e62b542628d35193622ac3868bef0aa6025e2968a9e80d3024400680210b6a01640348167015a2b2458080fd0732039c42988ab23ae174c1a6853d012d02b6034800d004202b40c48ad0815b01a404880210b6a037c08880f3031202b2088c189022d03ce01085b517de0272073c13925c60d1403740698042024403480fd093207aa034c0210122003402c8069159a47cc561849901770b0c54d4069804216d402c839900d234d416188ab0a0a2a9c5f78adc80d30e642c38021017601a406280210b6a0272062d1f3027201bc161852280d30efc010839923e6161c1ea82930b6a09bc062811120aa24b434284c51a6a057c2858c9b115622b403488b0817703d405d81cd066902ee01091f30732161c1ea82930b6a09bc24c8a55125a02ea048c0f30042053c09382cd0916161c04880210b6a01ec48f8399098a34d4161815f0a16326c45588ad11621b14034c6ad0d5e1b1c81881390bae01a403740bb898a34d4115815f0a16326c45588ad11621b1c36286ad0d5e40c403485d680930034024807a804301640068021022a29d453c8a6d0b6205f41e08a7d01ce29fc0d582070175039e08a8a7500b229e42d88d35115a201c455902d001a29b41e08a7d004205f44058a6f093206ac073417d804206ac08a8a6b00b229e42d88a75001a29b40108a4b091634d41e08a7f115a29f44039271047629da08ac1a7004103c61008b0681bf01640be81e08043003402c802101be29d453c8a7114da16c40788a6b078234d453e88b70fba13345378111067103c605480df83460082035c091162900ae574817515dd00862e781b10042003402c817300d60f9407880df158a294c5648acd073a131416185b11536210401f8ad10d5600ac98484a115a5037e07883e500b2037c57381e514ae16c41e08d3500522bbc4558a9f06420724816811509420bd206fc05901be10dc06f81fb03d60cd42d88d35005222b445b88070fba133454e82c5063a0cca0fdc0df066a03c40f581cd8b6234d445588ad205a201c6988aad06b2073429540df9e6e037a0bec3c11625037e01f86ab0042016406f81e102fa2c5206fc1fb007e1aac01085b103fa037c262930904030f0458d41fd87ca03c40b98059005633aa0fdc03f0d5603c41f281730042016452d8a5f0b620f042628a63261200ac2508a6480d7063c035808500d601640fd818300d616c40c681c7956e00a454c406b801a01ac0e38ae703ca16c41e0826915dd071e02c81c703ab0afc55d41c78b620604006826883070afc5284181857e056655b83c1157d01ae079809100d6049e573848b1565024602c8abb09160782035c0f307920e640a9802100d60ef404885b30baa4c24358812681e707d4560406b8b6202e4079806b098a0b32035c3c90eda0e640b680590baa22ac45688b7205a201c3ee818303021f24051834d05b615dc427806b04be07f414383e103aa101a0a9ca5b14a2122c53240df960e0a94582409182da16c42e580f30eda042c048890301be0a9498785d30d56143c25d847d22fa21dc42a81c707dd024605c80f3160a2b8426083e115f63a0c0ac8153007a02420fecabb15662b040858ab0824f22dc3ee88ad04b22acc5288ac1024e2afa0fdc36f157507d615f8af080570994190802a831f005c0c78a6c83e7172406485a116a6032c670869704f202248e986b9048e086c1c58d04838f201447588090bb1037e1d188ad1d1222da035c3d30eda01aa034c76d00d205bc28d81470e1e212c23f80df0ff2098c20584010f8e104c0e382dd0c5d06261cf85890b6a062414c85f283d3085c1b941e580b22baa0f1c5a104d9078602c8b0081971684065414f878e053a032c0c100c9074e9868010839703bc19441c982e60c8a0b3c4e90021005e16c8016817302e40b340bf855a02fa09ec13d027502d62c582e48167172425a4003816a000c05941b785f206dc086413f8f66090a091c807027d047e2da84b106320eac2c280dd1b320e6c622925b023e048c0038c70838b0e8c2c2812501c106de09c88ea81c3) (ReplayFast.packedGroup 6 0xc00280090092294401485890042092455d81b701ae2a6481a82ce809306ac0c48ab2801300140018abf00122944014858b00f60084147824915322aec06b8807021a494420b85390a7a046c0519273156900a603d8ab9010649c455d832b100900260d58ab300420a3c2d2400580d6000e00280290012005c0108049049213641d585890ed60f440b780210136035c00190350ac20d44196853d158d026e0bc85890042254406689870a72131c06f4049802e01245658927023d01262c48021004a4ac40018b090d620b540e18189228a14e45528ae90286481c06483af0a1100260148005002e002201dc24914bd00262c48021009200ec001809b14be261c00484c714b1026e01081710356070404d40b1a06a3d14197404994a60afc0d58ac4807716241d28003007629740c58a5e807700842c481ab065e1a143be9035078a06940784003804212340014029800a005c0148021004a2b4c4b392b1019a2c3c29c823707b6117c58a4029804a29940d581f4800b03cc01d80050052162c0248b1322ae06844c340498b160084124828f154e26444c384c711fa048c57b40298b16005c01080d7100e01245688987098e00a420b4049802e008414780b100924b7456240b18042162c06b8807082e028c4bb80b10a7a4b7415f8ae48163162c16a4005802e0014010801701620ca406a8c45102e240487040b196122b34048c991244649c2002c58b01da02440418005161902460488aca800b00842c580d7100e0094041841706d2028c16a825706be00143db8539016209d201dc021004a2c6c147803a81e703cc0108a63051e0aec52740f3857e00840d58aef05560632078c5cf182e13dc14440ed857e14342e784f705122ba2034c06914d9036653b817514d9035e2da81308117009453f4047804a2992001c58902ea0e943b683d10b6a05bc6cc86b10386261c16a88fd11fe240481691450812131c28b85150a2240d42b08149028e065c34486870d9621343bd80d7090220cc371815d0fd61fd421088630836000c20a8659054607bc3e3808b05c20b7c023406b958200960358024817f0f9c3b885a9017e01da020c5a91d4a05c406487710b92120c06c90d50a010096012807b057e00940208017158900960178024810714ec0e24025804a020a034d2b114ed009601287770042031c03480f3004a1ddc01085a9018e03c40b882d90366172419780d920fa1a14752912b0786045410688f70e461f7407640f3804a1ddc01080c700d203ca05fc3e70b52031c1dd81911a5a136c132905502663d2c15780bf203d03ce0128175004216a406380f102e20b64089841080ef0eec0798190804b008406380fd004203c408b81b300ee009208bc0210b52031c0b882d9022703640c840f181e20fcc07887230b8a008416c8077022604562d480c702e20cbc06c907d135644ac94c411381e200842d48771030903c60d18021018e03c407ec19500d317240f9806881e301042e784f700ee30640da802105b2174c45588ad206240d42d480c702e2172419780d920fa1a1475289ab22560e5c106877d01e103ce132856b027903c66028b5a81cf201c1a540d9a0fa044c20640ad832204cc265408380823952035c1b300410106941806b00820082035c1a703560364035807b14a229ac9588ab900f616d40ac81f3015901ae06c8017015a1ecc08092bf0a8a0084073806b14be2b340f992b1161101ae01092bf002e01ac56181f3010501ae010817503e629740358ada81cf0af453340df94be0f6c57b40d9802e02b41d78abf14fa298c568802102024a5418b81f3162601ac57040ad834e1ecc2e4834f0e1a431408080d90356003421580ad14a62a6c5688a6d124e2b341d585b507a2033417c853b003d03665358abf15622aec54c820305f102b600680ad14fa29a42478a6f14961dac13082c907960be40b688ec815b059405682bb154e293c54e8de1258e4bb2056c3d115562c4c57082610742052c67880ac81a316c425240cb900e105a058c66b0ec902b60b78140801f0414007409f824a2a3a04ec2c906920bba046c2710361020e03d83cb002e063c565814b0a760232035c083069201aa041cbc5151d01ae1e881ec80d30bac06580d080b3032434f83bd20a900be14180208053028c4bb8afa804f14e41ed80368043016401085b5005e01a4013806b07f201ac014802701064a0c55b40838052009c035800d159200bc58287b302ea2bfc4a18021019a14e42e490c5027e0d3c56c834525dd01ae006802f004e00842da806b15a221040d581e680d700a40178027004216d43d983c10b6a34d486288ab14362b82014c021005200bc2da805900d3003406f8acc805300340178167004e00842da806907b200a45648ad3016234d456188ab06be49e2014c02f004216d4078802700d206ac013802f004200a45828a5b036e233455140298b6a01ac1e08a6300522aaa035c3d90b6a099495b809c80d300340348ac915a6122c03d4069805e00842da80f1004e008401785b502b201a40d5815280d3008401781670916250c58286b121c2070c8a288fd029206ec0cb402f804e00842da8059076601ac0d5800d02d600bc0f08acd14be2c241738d34805f01ac01383b302d600340d58021005e01a42da809f1a6a22ac4569031100e378406c406b804e))) (q (q (ReplayFast.packedGroup 6 0x47c466801f05f22a6a00ac005001e008400182930b9e016454d80a701a6101496e8aca801300540028009158a06245364015800a00840018ad1158a016405d400f800a00545294009804a2b4a003c02515a6001600b80070042003c002853900120f6c124802100060094068801d004e14f4263806707d602d4553868500d60392013c01d00062bdc0178037009206dc57288cd15410076012932e8013005c00392b10042000c00480d3161100260128017000e4ac45878015000600bc03480dd036e062405588cd1549001e00b800f000a008400e800715f614f4004400780420074004858b003a009458d8021005e001c53e401d8042000c0698e1c802f001400a8021002e007452c853d007500760108015087629344bb80c9004d005e01080150006034c00b40078272001c4bb400f8006003c1ec83b3004201642d387b725ba252495583fb0f160d143708015005200741608a8f25be2a1a014ca4d004f0b04527401d953a2a0404e8aa4802f0ec452f400f8042169c3b780150b9e0232003c805025500160018005000e005c3b685b3001e05b42c583a30ba622ac4568807082e49c4051801d0052009c1e782c91eb2468c355825f0b5e010a014c5b30b1601bc2e9401d801e162c00b85b30ba622b4403927111560e8c0b6876d000e0014001801d004e0f3c1648f5923461aac12f85af25ba29da013c1a714dd0076007858b002e16cc2e988ad100e494408d9271116e1f74455902d000a007440584cd15d200d4575401d8006008402c823e801f001c0078005000e005c00e85b300520f3c00a8a63004e295a014c5b3002a2cec59c83c9004f01840de401d8042169c3b7801504e2292a00bc017003a00840128b1b2562011c0158b0e803b001c01085a70ede00941388a7e800f0014003801d004e00741ea85b5002a000c52a842b14c6174c7ac91e7074a22ac28286ab01aa053452b825f1cf100762da816f00060a4c2c583a301c2174c090811d115622b400e80ca804f001c00280210b4e000c02c801514aa009c52b80290b0a4b7452e4027802a47cc52f80030042016452783a10b6a141402f823114b9001e00285b500060a4c01280170b160e8c07085d302420474456896725ee201c8f3916b000e105a002c003052600142d9802702da162c1d185d3115622b4403841724a249c40518121023a00740298077034e010e0108a7714fa1684919804280ef000c149816d0b160e8c45588ad100e105c9288121023a0074037c02f14e208e453e405380060a4c00285b3004e05b42c583a30ba622ac4568807082e4944090811d003a008402c92ab005e04ba00ed0310039009e0138053001d01ae0649066801f00540074053804e014c00280030b6600541af92e3115610ac2e9402780a6001400a842b004d014e029800480bf09240104053802a000c0108059149e00bc525805314ae43f41608a4c80a70054001802100b20cd2007c1a71495001600b800f000a00840128b1b0056011e2c58003004a321401788ad14fe201c81a8443082e30f442e8af101461a148338aac800b001400b400f801e005c0028021004a00ae1248b14801f005c01085a7000601642c58c85115a201c20b80a3004a2ab42868021000603d483e810904ee341c0074005800600140128b0f162a07143018a7e804f009c52b40298b66174c4568839002a000c52a8a57149e0ecc3db92970f1629343708154804f0f241cc8015000620340378f590e1a0d140ad86ab07d900160128004802f00540234005800a2c3a00ac003002e005401085a9018e05c40d180f519c229e436c83fd02ed005600a8029004e005c01080030312034c5894029802e06ac575802101a6000a013c0270042000c02c80170586061c55340278042005c0d5818715d5005e00a80210b5200340d58003005e005c0138a6d14e229f408580d914de0b0c0568a68804f005c00a80210b5200340638003004a00a40158111015a05a417480490a7a009c2c481448093062457d402b802e005400681ab00422b145778589074a02c406b4029802e005401085a9001a06ac00180251c3200ac08883df009205a401484108093136c0198076805700340158ac4802f00bc01081ab00060164097800d000600840638081077e00548f980170df2434415882f3025a1a4c024806b1585012601080c7002a000c02c80170df206ac006805323e60ac41df82f30142020402f812d21a21a4c03d80490042000c02c82c30732000c54e808f040a04dc1a68218809347cc006808301220b0c02480278006009c6724091804214e429e816101170b0c5504083800601ee56a806b80da3c440cc4017802a008406380810236000c02c85a90356005c2c283f4802f003406b8885002e104401482c300930e6454d402980060c34013c0c51155005e28680210b9e2ba427b84c9236e41f200ac1ab004a2bc400a8b15002e000c01085a902e2136c26e803302ed0056012800d15a606ac5788399000616c40178a7f002a2b8c0138b1b0b1206fc1618dfb071a2ab2013c02503562bc4010800300b2005e1618aac801309245894003805e000a002c0e724e1000e0018a6b000a000c00b80210052012453e8009149609242c48021004e0b52004c0030011012615f92dd14e100a653b8a6d001202445254009835602a2002c08b0007) (ReplayFast.packedGroup 6 0x2a2200bc04b001a1114162809680270eac1394003804a448400280130006040400680410361004e009810100cd004e058807a80070404012801306ce000c01082b680070094080801306ce0f9c001401380260094080804501d60032009c025020200140d880250026001400b801b0e4612e4060903c8037004c2a8872301f6006a009d1210e46013c01586b90d6615f4907824700720264012810100263d3401f902900ed00fe3cf8003049a36fc790801703b24362009c013000500ae391804f004a00e42e281010ee21ea42bd838100561d2c00180050136361c05586a7056606c2015c00500561d8c1808f61097200fc283808309c648ba027c025000a00e42e281010e461d243aa804f0f5215ec1c0837725fa12e428383551b0e01da027c025241e04041238671000500e6907872300720adc1c08377048e4bf4799404d810a06342d2404b835e026a010c09b0f76000c80e8020808b00140d8401588f20054015403d8352001201ac475017e00aa017c2c300f500ae0158ae5035e00d2015c02b005e0744006402f801a0afc0178a59005602d4022803516a22fac1e3808b0416085442a8345007a0b145ed80ad16ed00962a78024808b0114015403d806a133401e4045a03a022a01ec23315ad00ae0158afc805f00340bc8001006a16fc280802e805700341618001016a00d42cd85bf090600ac5a6800901921a741be82bf16a203d432881cf061500ae24180350b7e166c161802b073a00041e48213043e0afc42983ef068a0b1402280f5014235bc3559145028600f40e584e10686002c0278650808b2fac1478bb6807b00f45b28bd3250e10ba01ec05900e610bc60f402b805600d2017c2c3035a2cca015c1ad14b1009620e859b0019008e3d9808e803f165c0e180cc8037483c1234017876e05c416583e3208e1cc42bd8715067a198c00b868100fe08442be80130609005604a80c7018a032c716400f835e06ac00a8265003602f41d7800f07b203d41af82af00a20cc200ac1a7001e007c046870d002a020200fc725001d005601d807b0086067c42e400f86be06bc007835d1dde007a007c015001e06bc0474015802e006c1fb8014800f166c241800680370f7c7ab4015802e0054006401785521c5200ac01500360d0c052802507be0b1c00b8c8b035e007e013801d858201ea00bc01500360d0c01281af0136069c35581ab001e0414156833f028600ac129801f03c612a409d842308523a340ff870b03d2005c00e8023013e0a5200fc2530d0a4bd489581e900ba007c05d801c80572184683825b25ea12a2012c3df04ca02f401e82c720aa0a1c2a18353053d005600a82d100160284006401580fa06bc0d386ab07be06ac007833b067a07e415682a902861aa41ca82c70ee200cc028802300f21d2400a8107045a009a011c069228a017a00ac0e300e201ea007c3df00460eb41658357035612dc0d7809b010e046c00780b712ca03e410280150552013437090a70e92019411681070096029486c919f058e1c240224015801e02dc10281a7010e0c7c4b2835705960eb41ef828502ae1ba402b80a50049003e0d7809b096e069c0d58023002a0cdc031802f149e00ac09487b3001d01360fc820505960c14620804c802b021c0d781a7096e0d5c16583ad07be480408780a30e561cd46a38d7f060a0abc340873f0e7a01b4321801481470b2c1ab81a7010e493c395912c810f0eb425b82cb09ea0eb41ab82cb060e3c541ef80b7040a021c1eb4065803e42b400e401588ee0052031c357059634540d782c1004d00fe01f8f8d1f1e11847c8403f807e3e7422b8fa2807f116c22a8f9e800b00140d38028800b02340b980a3015e172c0d180cf007e1af401d800d0b2e001410d8061256201aa002cceb07ca09940bd807f017205cc0028065076a029c1a280630015033e03d82c3015f069c03340a383660032046c09b006d001667583e504ca05ec03f80b900ca001405780a3011a3482066c6b121c2451477581df11f9032e063844b1c71031e04a80c508c2112471740c588ca118c17e4095812a472c23384511fbd02fe05f84ed062a1e1a060c165245a134c20740bf89da02fc22c84411c5d02fe713844d1f6d02ee08d86768053019c15f806e8043008416282c1005101de0088029057e01da008c2bb0586004205ac1a9006900961ec83ad05960f5c1824017804a1a3c346801705a6007a058c2b900dd02b606481348043008416180248027076c009401585fe096c70b8014814f0ed41ca81f103ba030405340ab88e215bc36486d12035029e1bc91f6813b032425482f1268900b601680be8007000c0dc409b8006033a048c0031ec9023e001820e811b000c6054083800646aa040c00314f501ee0018aa880ef000c5dc406f80062af2035c003161501a60018b5480cf000c576406180062b3a02fc0031805014e00189588093000c588404780062b7a021c003163100ee0018a60806f000c58b403580062be2017c00317ad00ae0018b4e8053000c5e6402780062a4a012c00316d900860018b9a803f000c5d9401d80062cb200bc003175500560018ba28023000c5f3400f80062f62006c003002100260648d56800f16fc2c1400584ca0ed418881dd050d000e006802f000e16cc004800f0b160014001892714da0f5400a8ad10756)) (q (ReplayFast.packedGroup 4 0xa4162802d004e004c8de8020803f01ec015801d8356000e04d80370076011400e806100060034958824900d50076002808100a6026c01b803b00060074010801f00de00bc466807a803b00ec04d8037001a00741b180ad00f60aec0d9806e803b009c012901d003900960128026805f026c01b85970756003400280810d1a0aec204830f00dd00ae16180668027004c16280668027009c009809b0f75004e002800d002606c4064832f1d4a00ac159839100660a72015c0050122059478186c90da23c2c78381d709b6093c328400f806a44147628055264d000e0d780490006003c02381a723e60202007c1af001e00f4040400f805606bc0068997006e000c02981ab001e00ec00f806e805706bc03d81ab0136069c01d80370102165c001802b001e070c037402b835e000c0d38081009247cc02340238042000c1f88011835e01342e087b1001a066c1ff80c9013a1a5c34e80890fee0ddc1c1828705e203fa001c03d004200ac03d800300221ecc1ee859f0045000e03d8003002700bc0334003801a036c01b83e70006012404087b30356003c2cf803b008e018416480128057008480e8025004e4afc0144025857a01ba010c02515e2010c15f8021158100960d780428043003400dc0f51d89005e04d800d088a005c54081af0586) (q (ReplayFast.packedGroup 3 0x1944084801b01aa03a407780010846002c0038021081a135405940079dd602a453540018006003400c86850062166c670907d003a001408480150bc6035432881a90d5616fc009842700b60044000800709a2091c07b80210126088c7758a668023000c3428031001a00443079133033a20ac003801700ea4a92009c0010025007600181051d890066083800d000a128c01a4005803200140064019800600342cd8019003a008c2ac85550f22075c8528d5701864bea00ec003001a00642df8cbf00361ec40eb80090099006e0d78002803300341bf8002802700647d440058036000e00e8067001a00140408003003e) (ReplayFast.packedGroup 1 0xc006837f000600340008d57020e0004001800d1aae002419780050206003a000c0030d5600342cd86850062006483e81a9003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32160 : (runProg 6 (evenMask 217) (s32160,get4 s32160 0) p32160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h72 h76 h80 h88 h99 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R Z7803 u104 104),(R u1 Z3 1)⟩,⟨Z971,Z4527,Z971,Z971⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5620,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6704,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z1128,(R (R Z4937 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z1894 u39 39),(R Z6072 u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2720 113),Z7054,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3885,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1353,(R (R Z5023 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2183,(R Z6368 u99 99),Z2183,Z2183⟩,⟨(R u124 Z2988 124),(R (R Z7369 u64 64) u99 99),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4188,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),Z5341,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6548,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,(R Z7605 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3493,Z7846,(R u65 Z24 65)⟩,⟨(R u24 Z994 24),Z4596,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1750,Z5862,Z1750,Z1750⟩,⟨(R u49 Z2525 49),(R Z6839 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3733,Z244,Z244⟩,⟨(R u24 Z1158 24),(R (R Z4956 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1967,Z6128,Z1967,Z1967⟩,⟨(R Z2781 u120 120),(R (R Z7144 u64 64) u99 99),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z476,(R (R Z4066 u12 12) u76 76),Z476,Z476⟩,⟨Z1381,Z5068,Z1381,Z1381⟩,⟨Z2210,(R Z6398 u64 64),Z2210,Z2210⟩,⟨(R u124 Z3030 124),(R Z7513 u99 99),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z776,Z4248,Z776,Z776⟩,⟨(R u29 Z1505 29),Z5376,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),(R Z6582 u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3258,(R (R Z7711 u64 64) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z4687,Z1018,Z1018⟩,⟨Z1819,(R Z5994 u99 99),Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z6877 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3780,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4978 u12 12) u76 76),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2041,(R Z6200 u99 99),Z2041,Z2041⟩,⟨(R Z2835 u120 120),Z7204,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4084 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1411,Z5148,Z1411,Z1411⟩,⟨(R (R Z2265 u12 12) u60 60),Z6440,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z3085 124),(R Z7534 u99 99),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4294,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z6612 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3319,(R Z7745 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,(R Z6028 u64 64),Z1835,Z1835⟩,⟨(R u113 Z2612 113),(R Z6991 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3856,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1317,(R (R Z5000 u12 12) u76 76),Z1317,Z1317⟩,⟨Z2150,(R Z6258 u99 99),Z2150,Z2150⟩,⟨Z2946,Z7280,Z2946,Z2946⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4114 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u124 Z1448 124),Z5314,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2303 45),Z6520,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3101 124),Z7554,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z930,Z4399,Z930,Z930⟩,⟨(R u93 Z1591 93),Z5522,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2477 80),Z6658,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3351,(R (R Z7773 u99 99) u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3454,(R Z7809 u104 104),(R u1 Z8 1)⟩,⟨Z981,Z4551,Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5697,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6755 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3712,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1143 u88 88),(R (R Z4941 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6080,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u56 Z2745 56),(R Z7086 u99 99),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4052 u12 12) u76 76),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1357,(R (R Z5036 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2187,(R Z6372 u104 104),Z2187,Z2187⟩,⟨Z2992,Z7390,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z709 80),Z4199,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),Z5347,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z6560,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3206,Z7625,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,Z4615,Z998,Z998⟩,⟨Z1757,Z5958,Z1757,Z1757⟩,⟨(R u49 Z2530 49),(R Z6847 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z265,Z3756,Z265,Z265⟩,⟨Z1187,(R (R Z4961 u12 12) u76 76),Z1187,Z1187⟩,⟨(R Z1973 u104 104),Z6150,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2786 u120 120),Z7155,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4070 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1394,Z5078,Z1394,Z1394⟩,⟨Z2231,Z6410,Z2231,Z2231⟩,⟨(R u124 Z3034 124),Z7520,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4258,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1509 29),Z5383,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),(R Z6590 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3263,Z7725,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z4732,Z1025,Z1025⟩,⟨Z1823,Z6002,Z1823,Z1823⟩,⟨(R u49 Z2577 49),(R Z6909 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3799,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1255 29),(R (R Z4982 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6212,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7210,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z530,(R (R Z4088 u12 12) u76 76),Z530,Z530⟩,⟨Z1415,Z5181,Z1415,Z1415⟩,⟨Z2269,(R Z6448 u64 64),Z2269,Z2269⟩,⟨(R u124 Z3089 124),(R Z7539 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z904,Z4322,Z904,Z904⟩,⟨(R u29 Z1557 29),Z5455,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6626 u64 64) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3324,Z7751,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z6038,Z1858,Z1858⟩,⟨(R Z2652 u60 60),(R Z7002 u99 99),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3868,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1327,(R (R Z5005 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2157,Z6276,Z2157,Z2157⟩,⟨(R Z2969 u60 60),Z7307,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4118 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u124 Z1457 124),Z5320,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2314 109),Z6528,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,(R Z7560 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z934,Z4422,Z934,Z934⟩,⟨(R u93 Z1595 93),Z5541,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z6666,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3357,(R (R Z7781 u64 64) u99 99),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3460,(R (R Z7817 u64 64) u104 104),(R u1 Z14 1)⟩,⟨Z985,Z4564,Z985,Z985⟩,⟨Z1730,Z5715,Z1730,Z1730⟩,⟨(R u113 Z2516 113),(R Z6798 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3719,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1147 u88 88),(R (R Z4946 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,Z6088,Z1936,Z1936⟩,⟨Z2754,Z7092,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4057 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R (R Z5042 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2193,Z6379,Z2193,Z2193⟩,⟨Z3012,(R Z7492 u99 99),Z3012,Z3012⟩⟩,⟨⟨Z722,Z4212,Z722,Z722⟩,⟨(R u93 Z1497 93),Z5357,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R Z6567 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z7691,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z35,Z35⟩,⟨(R u24 Z1002 24),Z4620,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1762,Z5974,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R (R Z6855 u64 64) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3761,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1196 u88 88),(R (R Z4967 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2019 103),Z6172,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2796 56),(R Z7169 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z502,(R (R Z4075 u12 12) u76 76),Z502,Z502⟩,⟨Z1401,Z5087,Z1401,Z1401⟩,⟨Z2238,(R Z6418 u104 104),Z2238,Z2238⟩,⟨Z3044,Z7524,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4263,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1529 93),Z5401,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),(R (R Z6598 u64 64) u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3296 124),(R Z7731 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,(R (R Z4907 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1827,Z6010,Z1827,Z1827⟩,⟨(R u49 Z2588 49),Z6949,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z293,Z3842,Z293,Z293⟩,⟨(R u93 Z1292 93),(R (R Z4989 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6224,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7225,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4097 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5225,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u124 Z2276 124),(R Z6500 u99 99),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3093 124),(R Z7543 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z908,Z4343,Z908,Z908⟩,⟨(R u29 Z1567 29),Z5466,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),Z6634,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3328,Z7757,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1096 24),(R (R Z4926 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z1865 u99 99) u104 104),Z6050,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u124 Z2669 124),(R (R Z7015 u64 64) u104 104),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 Z334 72),Z3876,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1336,(R (R Z5011 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2171,(R Z6291 u64 64),Z2171,Z2171⟩,⟨(R u124 Z2975 124),(R Z7312 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4126,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1476 29),Z5327,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),(R Z6536 u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7587 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z957,Z4447,Z957,Z957⟩,⟨(R u80 Z1638 80),Z5579,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2497 49),Z6678,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3375,(R Z7789 u99 99),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7831 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z990 24),Z4583,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1735,Z5736,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6812,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3726,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1152 24),(R (R Z4952 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1945,Z6108,Z1945,Z1945⟩,⟨Z2777,(R Z7106 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z455,(R (R Z4062 u12 12) u76 76),Z455,Z455⟩,⟨Z1370,(R (R Z5050 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2203,Z6386,Z2203,Z2203⟩,⟨(R Z3023 u60 60),Z7498,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4228,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),Z5363,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z6574 u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),(R Z7699 u99 99),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1006 24),Z4671,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1788 u39 39),Z5986,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),Z6863,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3765,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u24 Z1203 24),(R (R Z4972 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6190,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u103 Z2830 103),Z7177,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4079 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨(R u124 Z3081 124),(R Z7530 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4277,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),Z5426,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),(R Z6604 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3309 124),(R (R Z7740 u64 64) u99 99),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,(R (R Z4911 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,⟨Z2600,Z6953,Z2600,Z2600⟩⟩,⟨⟨Z317,Z3848,Z317,Z317⟩,⟨Z1307,(R (R Z4993 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2136,Z6240,Z2136,Z2136⟩,⟨(R u113 Z2927 113),(R Z7248 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,(R (R Z4101 u12 12) u76 76),Z555,Z555⟩,⟨Z1441,Z5262,Z1441,Z1441⟩,⟨(R u124 Z2285 124),Z6512,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3097 124),Z7550,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z923,Z4368,Z923,Z923⟩,⟨(R u93 Z1581 93),Z5502,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6650 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3335,(R Z7765 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),(R (R Z4931 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z1869 u99 99) u104 104),Z6062,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u113 Z2708 113),Z7029,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3880,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1348,(R (R Z5016 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2178,Z6358,Z2178,Z2178⟩,⟨(R u124 Z2984 124),Z7318,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z671,Z4152,Z671,Z671⟩,⟨(R u93 Z1485 93),Z5335,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6542,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R Z7596 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z967,Z4487,Z967,Z967⟩,⟨(R u80 Z1651 80),Z5599,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2504 49),(R Z6688 u64 64),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3384,(R Z7798 u104 104),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,(R Z7804 u104 104),(R u1 Z4 1)⟩,⟨Z972,Z4531,Z972,Z972⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5646,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6708 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u12 12),Z3677,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1139,(R (R Z4938 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6074,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,Z7082,Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3886,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1354,(R (R Z5024 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2184,(R Z6369 u104 104),Z2184,Z2184⟩,⟨Z2989,(R (R Z7376 u64 64) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R Z695 u16 16),Z4190,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),Z5342,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6550,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3199,(R (R Z7611 u64 64) u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7847 u64 64),(R u65 Z25 65)⟩,⟨(R u24 Z995 24),Z4599,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1751,(R Z5950 u64 64),Z1751,Z1751⟩,⟨(R u49 Z2526 49),(R Z6840 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨Z1160,(R (R Z4957 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1969,(R Z6134 u99 99),Z1969,Z1969⟩,⟨(R Z2782 u120 120),(R Z7146 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z477,(R (R Z4067 u12 12) u76 76),Z477,Z477⟩,⟨Z1382,Z5072,Z1382,Z1382⟩,⟨Z2211,(R Z6400 u64 64),Z2211,Z2211⟩,⟨(R u124 Z3031 124),(R Z7514 u104 104),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4251,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1506 29),Z5377,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),(R Z6584 u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3259,Z7712,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z4691,Z1019,Z1019⟩,⟨Z1820,(R Z5996 u99 99),Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R Z6882 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3787,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4979 u12 12) u76 76),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u56 Z2042 56),(R Z6204 u104 104),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2843 56),(R Z7206 u99 99),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z512,(R (R Z4085 u12 12) u76 76),Z512,Z512⟩,⟨Z1412,Z5158,Z1412,Z1412⟩,⟨(R (R Z2266 u12 12) u60 60),Z6442,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3086 124),(R Z7536 u99 99),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z883,Z4306,Z883,Z883⟩,⟨(R u29 Z1554 29),Z5448,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3320,(R Z7746 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1065,(R (R Z4919 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1836,Z6032,Z1836,Z1836⟩,⟨(R u113 Z2614 113),(R Z6993 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3857,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1321,(R (R Z5001 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2151,(R Z6264 u104 104),Z2151,Z2151⟩,⟨Z2953,(R Z7282 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4115 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1450,Z5315,Z1450,Z1450⟩,⟨(R u45 Z2306 45),Z6522,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3102 124),Z7555,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z931,Z4415,Z931,Z931⟩,⟨(R u93 Z1592 93),Z5526,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2480 80),Z6660,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3352,(R (R Z7774 u99 99) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,(R Z7810 u104 104),(R u1 Z9 1)⟩,⟨Z982,Z4552,Z982,Z982⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z6756 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3715,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1144 u88 88),(R (R Z4942 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6082,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u56 Z2748 56),(R Z7087 u104 104),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z406,(R (R Z4054 u12 12) u76 76),Z406,Z406⟩,⟨Z1358,(R (R Z5037 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2188,Z6376,Z2188,Z2188⟩,⟨Z2997,(R Z7394 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z710 80),Z4200,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),Z5350,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6564,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3207,(R Z7629 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,Z4616,Z999,Z999⟩,⟨Z1759,Z5962,Z1759,Z1759⟩,⟨(R u49 Z2531 49),(R (R Z6848 u99 99) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z267,Z3758,Z267,Z267⟩,⟨Z1192,(R (R Z4964 u12 12) u76 76),Z1192,Z1192⟩,⟨(R Z1974 u104 104),Z6164,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z7160,Z2787,Z2787⟩⟩,⟨⟨Z491,(R (R Z4071 u12 12) u76 76),Z491,Z491⟩,⟨Z1395,Z5079,Z1395,Z1395⟩,⟨Z2234,Z6412,Z2234,Z2234⟩,⟨(R u124 Z3035 124),(R Z7521 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4260,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1510 29),Z5385,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),(R Z6592 u99 99),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3291 124),(R Z7726 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R (R Z4904 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1824,Z6004,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z6918,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,⟨(R u93 Z1281 93),(R (R Z4984 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6214,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 Z2852 56),Z7213,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z531,(R (R Z4094 u12 12) u76 76),Z531,Z531⟩,⟨Z1418,Z5206,Z1418,Z1418⟩,⟨Z2270,Z6494,Z2270,Z2270⟩,⟨(R u124 Z3090 124),(R Z7540 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z905,Z4334,Z905,Z905⟩,⟨(R u29 Z1564 29),Z5457,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3325,Z7752,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z6040,Z1859,Z1859⟩,⟨(R u124 Z2662 124),(R Z7003 u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z331 72),Z3873,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1328,(R (R Z5006 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2158,Z6278,Z2158,Z2158⟩,⟨(R Z2970 u60 60),Z7309,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z618,(R (R Z4119 u12 12) u76 76),Z618,Z618⟩,⟨(R u29 Z1468 29),Z5321,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R Z6530 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7582,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,Z4430,Z936,Z936⟩,⟨Z1604,Z5549,Z1604,Z1604⟩,⟨(R u49 Z2493 49),Z6668,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3359,(R Z7782 u99 99),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3462,Z7824,(R u1 Z16 1)⟩,⟨Z986,Z4565,Z986,Z986⟩,⟨Z1731,Z5718,Z1731,Z1731⟩,⟨(R u113 Z2517 113),Z6800,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3722,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1148,(R (R Z4947 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1937,Z6092,Z1937,Z1937⟩,⟨Z2768,Z7093,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4058 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1367,(R (R Z5045 u12 12) u76 76),Z1367,Z1367⟩,⟨Z2197,Z6380,Z2197,Z2197⟩,⟨Z3018,(R Z7493 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z724,Z4216,Z724,Z724⟩,⟨(R u93 Z1498 93),Z5358,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),(R Z6568 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3232 u64 64),(R Z7696 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z4652,Z1003,Z1003⟩,⟨Z1763,Z5976,Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R Z6856 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3762,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1197 u88 88),(R (R Z4968 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2023 103),Z6180,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2827 103),(R Z7171 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z503,(R (R Z4076 u12 12) u76 76),Z503,Z503⟩,⟨Z1402,Z5092,Z1402,Z1402⟩,⟨(R Z2239 u99 99),(R Z6420 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3051,Z7525,Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4266,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1530 93),Z5410,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R (R Z6599 u64 64) u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3297 124),(R (R Z7733 u99 99) u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),(R (R Z4908 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,Z6012,Z1828,Z1828⟩,⟨(R u49 Z2589 49),(R Z6950 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z298,Z3843,Z298,Z298⟩,⟨(R u93 Z1293 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6228,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7243,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4098 u12 12) u76 76),Z550,Z550⟩,⟨(R (R Z1438 u12 12) u60 60),Z5230,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2279,(R Z6504 u104 104),Z2279,Z2279⟩,⟨(R u124 Z3094 124),(R Z7544 u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z920,Z4347,Z920,Z920⟩,⟨(R u29 Z1568 29),Z5467,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6636,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3329,(R Z7758 u64 64),Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1098 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6052,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u124 Z2674 124),Z7019,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3877,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1341,(R (R Z5012 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2172,(R Z6292 u64 64),Z2172,Z2172⟩,⟨(R u124 Z2976 124),Z7313,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4130,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),Z5328,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R Z6538 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7589 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z959,Z4474,Z959,Z959⟩,⟨(R u80 Z1642 80),Z5580,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2498 49),Z6680,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3378,(R (R Z7790 u64 64) u99 99),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7833,(R u65 Z21 65)⟩,⟨Z991,Z4584,Z991,Z991⟩,⟨Z1736,Z5741,Z1736,Z1736⟩,⟨Z2522,(R Z6817 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3729,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1154 24),(R (R Z4953 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1947,Z6114,Z1947,Z1947⟩,⟨Z2778,(R Z7127 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z459,(R (R Z4063 u12 12) u76 76),Z459,Z459⟩,⟨Z1376,(R (R Z5056 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2205,Z6392,Z2205,Z2205⟩,⟨(R u124 Z3026 124),Z7499,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4231,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1502 29),Z5368,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),(R Z6576 u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,(R (R Z7704 u64 64) u99 99),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1007 24),Z4672,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1789,Z5988,Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R Z6868 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3767,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4973 u12 12) u76 76),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6192,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2831,Z7185,Z2831,Z2831⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4080 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1408,Z5136,Z1408,Z1408⟩,⟨Z2243,Z6432,Z2243,Z2243⟩,⟨(R u124 Z3082 124),(R (R Z7531 u99 99) u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4280,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1534 93),Z5432,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),(R Z6606 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3314 u120 120),(R Z7741 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),(R (R Z4912 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1832,Z6020,Z1832,Z1832⟩,⟨(R u113 Z2602 113),Z6954,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3852,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1310,(R (R Z4995 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2146,Z6244,Z2146,Z2146⟩,⟨(R u113 Z2928 113),(R Z7249 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,(R (R Z4102 u12 12) u76 76),Z556,Z556⟩,⟨(R u124 Z1443 124),Z5266,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2290 u76 76),Z6514,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3098 124),(R Z7551 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z924,Z4374,Z924,Z924⟩,⟨(R u93 Z1582 93),Z5511,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2468 80),(R Z6652 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3337,(R Z7767 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1109 24),(R (R Z4932 u12 12) u76 76),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R Z1870 u104 104),Z6064,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2713 113),(R Z7035 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨Z1350,(R (R Z5019 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2180,Z6360,Z2180,Z2180⟩,⟨(R u124 Z2985 124),(R Z7319 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z688,Z4156,Z688,Z688⟩,⟨(R u93 Z1486 93),Z5338,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6544,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3181 u64 64),(R Z7598 u99 99),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z968,Z4491,Z968,Z968⟩,⟨(R Z1654 u88 88),Z5608,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2505 49),Z6694,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3385,(R Z7800 u104 104),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R (R Z7807 u64 64) u104 104),(R u1 Z5 1)⟩,⟨Z979,Z4535,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5661,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6712 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3708,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1140,(R (R Z4939 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6076,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z7084,Z2734,Z2734⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4050 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1355,(R (R Z5027 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2185,(R Z6370 u104 104),Z2185,Z2185⟩,⟨Z2990,(R Z7382 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z696,Z4192,Z696,Z696⟩,⟨(R u93 Z1491 93),Z5343,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6552,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3201,(R Z7617 u64 64),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7848 u64 64),(R u65 Z26 65)⟩,⟨(R u24 Z996 24),Z4600,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1755,Z5954,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6841,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z3739,Z255,Z255⟩,⟨Z1161,(R (R Z4959 u12 12) u76 76),Z1161,Z1161⟩,⟨(R Z1971 u104 104),Z6146,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2783 u120 120),(R Z7147 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z478,(R (R Z4068 u12 12) u76 76),Z478,Z478⟩,⟨Z1383,Z5073,Z1383,Z1383⟩,⟨Z2212,Z6406,Z2212,Z2212⟩,⟨(R u124 Z3032 124),Z7515,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4252,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1507 29),Z5380,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),(R Z6586 u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3260,(R Z7717 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z1821,(R Z5998 u104 104),Z1821,Z1821⟩,⟨Z2574,Z6887,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z287 72),Z3793,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4980 u12 12) u76 76),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u56 Z2044 56),Z6208,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7207 u104 104),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z524,(R (R Z4086 u12 12) u76 76),Z524,Z524⟩,⟨Z1413,Z5163,Z1413,Z1413⟩,⟨(R (R Z2267 u12 12) u60 60),Z6444,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z3087 124),(R Z7537 u99 99),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z894,Z4310,Z894,Z894⟩,⟨(R u29 Z1555 29),Z5449,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R Z6620 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3321,(R (R Z7747 u64 64) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6034,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6994,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3861,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1322,(R (R Z5002 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2152,Z6270,Z2152,Z2152⟩,⟨Z2965,Z7284,Z2965,Z2965⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4116 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u124 Z1452 124),Z5317,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2312 45),Z6524,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3103 124),(R Z7556 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z932,Z4416,Z932,Z932⟩,⟨(R u93 Z1593 93),Z5527,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2482 u104 104),Z6662,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3353,(R (R (R Z7775 u64 64) u99 99) u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3456,(R (R Z7811 u64 64) u104 104),(R u1 Z11 1)⟩,⟨Z983,Z4553,Z983,Z983⟩,⟨Z1723,Z5708,Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z6793,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3716,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1145 u88 88),(R (R Z4943 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,Z6084,Z1924,Z1924⟩,⟨(R u56 Z2749 56),Z7088,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4055 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R (R Z5040 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2189,Z6377,Z2189,Z2189⟩,⟨Z2999,Z7490,Z2999,Z2999⟩⟩,⟨⟨Z714,Z4206,Z714,Z714⟩,⟨(R u93 Z1495 93),Z5351,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R Z6565 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,(R Z7689 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1000 24),Z4618,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1760,Z5964,Z1760,Z1760⟩,⟨(R u49 Z2532 49),(R Z6849 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3759,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1193,(R (R Z4965 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1975,(R Z6168 u64 64),Z1975,Z1975⟩,⟨(R u56 Z2789 56),(R Z7162 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z492,(R (R Z4073 u12 12) u76 76),Z492,Z492⟩,⟨Z1396,Z5083,Z1396,Z1396⟩,⟨(R Z2236 u99 99),(R Z6414 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3038,(R Z7522 u99 99),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4261,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1527 93),Z5388,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2381,(R Z6594 u99 99),Z2381,Z2381⟩,⟨Z3293,(R Z7729 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R (R Z4905 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1825,Z6006,Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z6946,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3829,Z291,Z291⟩,⟨(R u93 Z1286 93),(R (R Z4985 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6216,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7216,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4095 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1424,Z5212,Z1424,Z1424⟩,⟨(R u124 Z2271 124),Z6496,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3091 124),(R Z7541 u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z906,Z4336,Z906,Z906⟩,⟨(R u29 Z1565 29),Z5459,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z6630,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3326,(R Z7753 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z6046,Z1860,Z1860⟩,⟨(R u124 Z2663 124),(R (R Z7008 u64 64) u99 99),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u72 Z332 72),Z3874,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1329,(R (R Z5007 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2159,Z6284,Z2159,Z2159⟩,⟨(R Z2972 u60 60),Z7310,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4120 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1472 29),Z5322,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),(R Z6532 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7585,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z941,Z4435,Z941,Z941⟩,⟨Z1606,Z5557,Z1606,Z1606⟩,⟨(R u49 Z2494 49),(R Z6672 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3372,(R Z7785 u99 99),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z7825,(R u1 Z18 1)⟩,⟨Z988,Z4566,Z988,Z988⟩,⟨Z1733,Z5723,Z1733,Z1733⟩,⟨(R u113 Z2518 113),(R Z6805 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3724,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u24 Z1149 24),(R (R Z4950 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1940,(R Z6100 u64 64),Z1940,Z1940⟩,⟨Z2769,(R Z7094 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4060 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R (R Z5046 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2198,Z6382,Z2198,Z2198⟩,⟨(R Z3020 u60 60),Z7494,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4218,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),Z5361,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R (R Z6570 u99 99) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3233 u64 64),(R (R Z7697 u99 99) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,Z4655,Z1004,Z1004⟩,⟨(R Z1786 u39 39),Z5978,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),(R Z6857 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3763,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1198 u88 88),(R (R Z4969 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6182,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2828,Z7174,Z2828,Z2828⟩⟩,⟨⟨Z504,(R (R Z4077 u12 12) u76 76),Z504,Z504⟩,⟨Z1404,Z5110,Z1404,Z1404⟩,⟨(R Z2240 u99 99),Z6426,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u124 Z3079 124),Z7528,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4274,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5417,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),(R (R Z6600 u64 64) u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3302 124),(R Z7734 u99 99),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R (R Z4909 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1829,Z6014,Z1829,Z1829⟩,⟨(R u49 Z2590 49),(R Z6951 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3845,Z300,Z300⟩,⟨(R u93 Z1299 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R Z6232 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z7246,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,(R (R Z4099 u12 12) u76 76),Z551,Z551⟩,⟨(R (R Z1439 u12 12) u60 60),Z5242,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u124 Z2280 124),Z6508,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3095 124),(R (R Z7545 u64 64) u104 104),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z921,Z4362,Z921,Z921⟩,⟨(R u29 Z1569 29),Z5494,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6638,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3331,Z7761,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1099 24),(R (R Z4928 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R (R Z1867 u99 99) u104 104),Z6058,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2677 u120 120),(R Z7021 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3878,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1342,(R (R Z5014 u12 12) u76 76),Z1342,Z1342⟩,⟨Z2176,Z6350,Z2176,Z2176⟩,⟨Z2979,Z7314,Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4136,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z5329,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2320 109),(R Z6540 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7590,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z960,Z4476,Z960,Z960⟩,⟨(R u80 Z1644 80),Z5588,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2500 49),Z6682,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3380,(R (R Z7795 u64 64) u99 99),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,Z7835,(R u65 Z22 65)⟩,⟨Z992,Z4588,Z992,Z992⟩,⟨Z1737,Z5768,Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3730,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1155 24),(R (R Z4954 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1950,Z6116,Z1950,Z1950⟩,⟨Z2779,(R Z7138 u99 99),Z2779,Z2779⟩⟩,⟨⟨Z465,(R (R Z4064 u12 12) u76 76),Z465,Z465⟩,⟨Z1378,Z5057,Z1378,Z1378⟩,⟨Z2206,Z6394,Z2206,Z2206⟩,⟨(R u124 Z3028 124),(R Z7500 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4232,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1503 29),Z5373,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),(R Z6578 u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3242,(R Z7705 u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1008 24),Z4675,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1791 u39 39),Z5990,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6873 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z3769,Z281,Z281⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4974 u12 12) u76 76),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6196,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u103 Z2832 103),Z7186,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4082 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1409,Z5138,Z1409,Z1409⟩,⟨Z2247,Z6434,Z2247,Z2247⟩,⟨(R u124 Z3083 124),(R Z7532 u99 99),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4288,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1535 93),Z5433,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R Z6608 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,(R Z7742 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨(R Z1041 u88 88),(R (R Z4914 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z6024,Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6957,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3854,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1311,(R (R Z4996 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2147,Z6250,Z2147,Z2147⟩,⟨(R u113 Z2934 113),(R (R Z7257 u99 99) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z557,(R (R Z4103 u12 12) u76 76),Z557,Z557⟩,⟨Z1444,Z5302,Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z6516,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3099 124),Z7552,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z926,Z4384,Z926,Z926⟩,⟨(R u93 Z1583 93),Z5516,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2471 80),Z6654,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3339,(R (R Z7769 u99 99) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3671,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1111 24),(R (R Z4935 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1871,(R Z6066 u99 99),Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z7039,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3882,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1351,(R (R Z5020 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2181,Z6364,Z2181,Z2181⟩,⟨(R u124 Z2986 124),Z7321,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4164,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),Z5339,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6545,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3182 u64 64),(R Z7599 u99 99),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z969,Z4512,Z969,Z969⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5611,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6696,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3413,(R Z7801 u104 104),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3452,(R Z7808 u104 104),(R u1 Z7 1)⟩,⟨Z980,Z4547,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5666,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6754,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3710,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1142 u88 88),(R (R Z4940 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),Z6078,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2736 56),Z7085,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4051 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1356,(R (R Z5028 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2186,(R Z6371 u104 104),Z2186,Z2186⟩,⟨Z2991,(R Z7387 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z708 80),Z4196,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),Z5345,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6554,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3205,(R Z7622 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,Z4603,Z997,Z997⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6842,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z264,Z3741,Z264,Z264⟩,⟨Z1167,(R (R Z4960 u12 12) u76 76),Z1167,Z1167⟩,⟨(R Z1972 u104 104),Z6148,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2784 u120 120),Z7153,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4069 u12 12) u76 76),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1388,Z5075,Z1388,Z1388⟩,⟨Z2225,Z6408,Z2225,Z2225⟩,⟨(R u124 Z3033 124),Z7516,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4254,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1508 29),Z5381,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),(R Z6588 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3261,(R Z7722 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z61,Z3587,Z61,Z61⟩,⟨Z1024,Z4707,Z1024,Z1024⟩,⟨Z1822,(R Z6000 u104 104),Z1822,Z1822⟩,⟨Z2575,Z6903,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z288 72),Z3794,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4981 u12 12) u76 76),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u56 Z2047 56),Z6210,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7209,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z525,(R (R Z4087 u12 12) u76 76),Z525,Z525⟩,⟨Z1414,Z5177,Z1414,Z1414⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6446 u64 64),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z3088 124),(R (R Z7538 u64 64) u99 99),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z903,Z4318,Z903,Z903⟩,⟨(R u29 Z1556 29),Z5454,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R Z6624 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3323,Z7748,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R (R Z4921 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z6036,Z1838,Z1838⟩,⟨Z2628,(R Z7000 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z329 72),Z3866,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1323,(R (R Z5003 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2156,Z6272,Z2156,Z2156⟩,⟨(R Z2968 u60 60),Z7285,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4117 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u124 Z1454 124),Z5318,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2313 109),Z6526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3104 124),Z7559,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z933,Z4420,Z933,Z933⟩,⟨(R u93 Z1594 93),Z5537,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3355,(R Z7776 u99 99),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R (R Z7816 u64 64) u104 104),(R u1 Z12 1)⟩,⟨Z984,Z4556,Z984,Z984⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨(R u113 Z2515 113),Z6795,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3718,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1146,(R (R Z4945 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1934,Z6086,Z1934,Z1934⟩,⟨(R u56 Z2750 56),Z7089,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4056 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R Z5041 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2192,Z6378,Z2192,Z2192⟩,⟨Z3011,Z7491,Z3011,Z3011⟩⟩,⟨⟨Z715,Z4211,Z715,Z715⟩,⟨(R u93 Z1496 93),Z5353,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R Z6566 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z7690,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1001 24),Z4619,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1761,Z5966,Z1761,Z1761⟩,⟨Z2548,(R Z6850 u99 99),Z2548,Z2548⟩⟩,⟨⟨(R Z269 u8 8),Z3760,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1195 u88 88),(R (R Z4966 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1976 u104 104),Z6170,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2792 56),Z7165,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z495,(R (R Z4074 u12 12) u76 76),Z495,Z495⟩,⟨Z1400,Z5086,Z1400,Z1400⟩,⟨(R Z2237 u99 99),(R Z6416 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3043,(R Z7523 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4262,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1528 93),Z5389,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,(R Z6596 u99 99),Z2382,Z2382⟩,⟨Z3294,Z7730,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R (R Z4906 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1826,Z6008,Z1826,Z1826⟩,⟨(R u49 Z2587 49),Z6948,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨(R u93 Z1287 93),(R (R Z4986 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6220,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7224,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4096 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1435 u60 60),Z5217,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u124 Z2274 124),(R Z6498 u99 99),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3092 124),(R Z7542 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z907,Z4342,Z907,Z907⟩,⟨(R u29 Z1566 29),Z5464,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z6632,Z2435,Z2435⟩,⟨Z3327,Z7756,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z4925 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1864,Z6048,Z1864,Z1864⟩,⟨(R u124 Z2668 124),(R Z7013 u104 104),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3875,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1330,(R (R Z5010 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2164,Z6288,Z2164,Z2164⟩,⟨(R u124 Z2973 124),(R Z7311 u99 99),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4124,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z5326,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),(R Z6534 u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7586,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z943,Z4443,Z943,Z943⟩,⟨(R (R Z1629 u16 16) u64 64),Z5572,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6676,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3373,(R (R Z7786 u64 64) u99 99),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7826 u64 64),(R u65 Z19 65)⟩,⟨Z989,Z4568,Z989,Z989⟩,⟨Z1734,Z5732,Z1734,Z1734⟩,⟨(R u113 Z2519 113),Z6807,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3725,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 Z1151 24),(R (R Z4951 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1943,Z6104,Z1943,Z1943⟩,⟨Z2770,Z7104,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4061 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z5049 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2199,Z6384,Z2199,Z2199⟩,⟨(R Z3021 u60 60),Z7495,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4220,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1500,Z5362,Z1500,Z1500⟩,⟨(R u45 Z2339 45),(R (R Z6572 u99 99) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3234 u64 64),(R Z7698 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z4667,Z1005,Z1005⟩,⟨(R Z1787 u39 39),Z5980,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3764,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1199 u88 88),(R (R Z4970 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6184,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u103 Z2829 103),Z7175,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4078 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1406,Z5114,Z1406,Z1406⟩,⟨(R Z2241 u99 99),Z6428,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3080 124),Z7529,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4276,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),Z5421,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R Z6602 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3303 124),(R Z7735 u99 99),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R Z4910 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1830,Z6016,Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z6952,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z314,Z3847,Z314,Z314⟩,⟨Z1304,(R (R Z4992 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2133,Z6238,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z7247 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,(R (R Z4100 u12 12) u76 76),Z554,Z554⟩,⟨Z1440,Z5257,Z1440,Z1440⟩,⟨(R u124 Z2282 124),Z6510,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3096 124),Z7546,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z922,Z4367,Z922,Z922⟩,⟨(R u93 Z1580 93),Z5501,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6644,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3333,(R Z7762 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1868 u99 99),Z6060,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u49 Z2687 49),Z7025,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z340,Z3879,Z340,Z340⟩,⟨Z1347,(R (R Z5015 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,⟨(R u124 Z2983 124),Z7317,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4149,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5330,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6541,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7594,Z3158,Z3158⟩⟩,⟨⟨Z962,Z4479,Z962,Z962⟩,⟨(R u80 Z1648 80),Z5598,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2502 49),Z6684,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3382,(R Z7797 u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,Z7844,(R u65 Z23 65)⟩,⟨Z993,Z4595,Z993,Z993⟩,⟨Z1749,Z5777,Z1749,Z1749⟩,⟨(R u49 Z2524 49),(R Z6838 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3732,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1156 24),(R (R Z4955 u12 12) u76 76),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1956,Z6120,Z1956,Z1956⟩,⟨Z2780,(R Z7139 u99 99),Z2780,Z2780⟩⟩,⟨⟨Z466,(R (R Z4065 u12 12) u76 76),Z466,Z466⟩,⟨Z1380,Z5060,Z1380,Z1380⟩,⟨Z2209,Z6396,Z2209,Z2209⟩,⟨(R u124 Z3029 124),Z7512,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z768,Z4246,Z768,Z768⟩,⟨(R u29 Z1504 29),Z5375,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),(R Z6580 u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3246,(R Z7706 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1009,Z4676,Z1009,Z1009⟩,⟨Z1818,Z5992,Z1818,Z1818⟩,⟨(R u113 Z2556 113),Z6876,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3773,Z283,Z283⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4977 u12 12) u76 76),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6198 u99 99),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2833 103),Z7202,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z510,(R (R Z4083 u12 12) u76 76),Z510,Z510⟩,⟨Z1410,Z5146,Z1410,Z1410⟩,⟨Z2253,Z6436,Z2253,Z2253⟩,⟨(R u124 Z3084 124),(R Z7533 u99 99),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4292,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1536 93),Z5441,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6610 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3318,(R Z7743 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z1042,(R (R Z4915 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1834,(R Z6026 u64 64),Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z6958 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3855,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1316,(R (R Z4997 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2149,Z6252,Z2149,Z2149⟩,⟨Z2942,(R (R Z7264 u64 64) u99 99),Z2942,Z2942⟩⟩,⟨⟨Z558,(R (R Z4104 u12 12) u76 76),Z558,Z558⟩,⟨(R u124 Z1446 124),Z5312,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),Z6518,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3100 124),Z7553,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z927,Z4388,Z927,Z927⟩,⟨(R u93 Z1590 93),Z5521,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2474 80),Z6656,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3341,(R (R Z7770 u99 99) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z4936 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u45 Z1880 45),(R Z6070 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),Z7042,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3883,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1352,(R (R Z5022 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2182,(R Z6366 u99 99),Z2182,Z2182⟩,⟨(R u124 Z2987 124),(R Z7352 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4184,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1488 93),Z5340,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6546,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,(R (R Z7604 u64 64) u99 99),Z3183,Z3183⟩⟩,⟨⟨Z970,Z4519,Z970,Z970⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5616,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6700 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3417,(R (R Z7802 u64 64) u104 104),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32160 ok32160)
