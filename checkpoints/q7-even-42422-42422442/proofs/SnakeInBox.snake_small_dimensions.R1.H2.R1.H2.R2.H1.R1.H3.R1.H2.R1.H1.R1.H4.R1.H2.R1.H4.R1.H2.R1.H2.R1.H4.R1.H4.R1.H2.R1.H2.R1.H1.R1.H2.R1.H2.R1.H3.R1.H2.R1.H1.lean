import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s30156 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 7986667575) (lf 134152767569976) (lf 77978150488493595035746308)) (node (lf 990895282651824268) (lf 783718705078321192) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362543159) (lf 963862689703706664) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 8265105231896812109908) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 127554489745446) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 954870336271843392) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228243487) (lf 7895963155152276619294) (lf 4228243487) (lf 4228243487)) (node (lf 123709622395033) (lf 8781623031379431981064) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 6420178585566483398790) (lf 3473755) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 6641602564839673528336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 7379562412976084877352) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 118756651761676) (lf 876647) (lf 876647))) (node (node (lf 7822230220957885309074) (lf 963877532842246168) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308936883) (lf 7084306412609045069848) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 7896125293534955274286) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 872488965) (lf 1693417238545760312) (lf 127557308317776) (lf 872488965)) (node (lf 1400995) (lf 819749701120606252) (lf 1400995) (lf 1400995)) (node (lf 101717107974297) (lf 918829991964803118) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511405016791359471638) (lf 7674485120582419595272) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 7379454317793767399556) (lf 3473717) (lf 8560262124484747264048) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 1008918479804039244) (lf 92919941079177) (lf 92919941079177)) (node (lf 1441187619047669808) (lf 7527055295275178770462) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1827027) (lf 78074720927756) (lf 1827027) (lf 1827027))) (node (node (lf 44533509398537) (lf 3342703) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943850287122137102) (lf 8264925050528321617936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729796874249) (lf 7895990184446622285868) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 107761669537806) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118208171548823) (lf 98966516031540) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573461) (lf 7895990173451506008088) (lf 134702322573461) (lf 134702322573461)) (node (lf 1712209) (lf 8265042163909842763828) (lf 1712209) (lf 1712209)) (node (lf 1941733) (lf 114359276273686) (lf 1941733) (lf 1941733)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 1998964) (lf 11074183301)) (node (lf 99517413499013) (lf 864786790463569966) (lf 99517413499013) (lf 99517413499013)) (node (lf 499755) (lf 100066027749430) (lf 499755) (lf 499755)) (node (lf 9076798002144061571222) (lf 127552476479496) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 112710479093899) (lf 3506497) (lf 8560226106682844512324) (lf 112710479093899)) (node (lf 8560081976655523119240) (lf 8264825971336519286800) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 7527136360068471586846) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 129751768203276) (lf 14832738461) (lf 14832738461))) (node (node (lf 7674638247921714299016) (lf 783705504496336912) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416622125) (lf 8265006115321614434320) (lf 35737416622125) (lf 35737416622125)) (node (lf 119310502109321) (lf 864785691690139692) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 7674593210272011567118) (lf 16443547813) (lf 16443547813))) (node (node (lf 13745439023113) (lf 116559172567124) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772698647) (lf 7896071238244798824472) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 7822338321638029361206) (lf 14027399313) (lf 14027399313)) (node (lf 16040911023) (lf 127554355527716) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 8707908128071660404772) (lf 13355786375)) (node (lf 127005338443943) (lf 1008913530995081268) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559221) (lf 954875281658249292) (lf 12953559221) (lf 12953559221)) (node (lf 53332287332377) (lf 96766150443016) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1171471) (lf 3440975) (lf 118761215164496) (lf 1171471)) (node (lf 59926403915789) (lf 6420178585559972954128) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 6420241649148895789096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 53332555800657) (lf 7674638245168773726220) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 86321931657363) (lf 774708756306296856) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460911) (lf 864776900563173400) (lf 12953460911) (lf 12953460911)) (node (lf 1053954476615417994) (lf 7084360467899201519662) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 8560172033800502018062) (lf 16040911047) (lf 16040911047))) (node (node (lf 119307280507017) (lf 878301993499017246) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968418983) (lf 783713207050420254) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 1008911876090347584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 129757943038128) (lf 108863462883376) (lf 129757943038128) (lf 129757943038128))))) (node (node (node (node (lf 1335429) (lf 16577781943) (lf 118760409858116) (lf 1335429)) (node (lf 1288081174635470870) (lf 878307491728326696) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 35737953542169) (lf 819749700650844204) (lf 35737953542169) (lf 35737953542169)) (node (lf 9002984002601856041108) (lf 7231754255613330292744) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 110511187370119) (lf 3375405) (lf 7231952435987167510576) (lf 110511187370119)) (node (lf 31339370061861) (lf 1008911876090257472) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581247) (lf 6715389548831227346974) (lf 1581247) (lf 1581247)) (node (lf 1008925627905540248) (lf 127552476479496) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 783713206245908614) (lf 3440993) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8707709976289488437388) (lf 7527046280379342618640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535120453641) (lf 8265006128515753967656) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 81373390077966) (lf 1876163) (lf 1876163))) (node (node (lf 17044108140563) (lf 86871888125982) (lf 17044108140563) (lf 17044108140563)) (node (lf 8929043885775664726162) (lf 6641602569237720039448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 8265096203806836424750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986469458493610) (lf 114359142055956) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 2483134469) (lf 16376365244) (lf 1704016) (lf 2483134469)) (node (lf 29140078338053) (lf 918828892922937388) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115288703145) (lf 1008901984512376878) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441748119) (lf 8781289765007005958152) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 13624254603) (lf 3424567) (lf 135251742343216) (lf 13624254603)) (node (lf 128105521160359) (lf 1008922871206674499) (lf 128105521160359) (lf 128105521160359)) (node (lf 869299194305118384) (lf 6715425577628246376478) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1810525) (lf 81373255860236) (lf 1810525) (lf 1810525))) (node (node (lf 10035389090457605750792) (lf 3449251) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 131403519221927) (lf 810727102998806544) (lf 131403519221927) (lf 131403519221927)) (node (lf 99135754527527676485877768) (lf 7527082324569524437036) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 127552879132686) (lf 7315693637) (lf 7315693637))) (node (node (lf 100615985488019) (lf 105563585773603) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025301) (lf 7527082313574408159256) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412361) (lf 963869282075787316) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 1228822) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 8560036937906308562980) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 107214061289518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1414164371881738282) (lf 900825489059938368) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1777753) (lf 6789140484234552836104) (lf 1777753) (lf 1777753))) (node (node (lf 95118293082253) (lf 3195205) (lf 118760409858116) (lf 95118293082253)) (node (lf 3154485291) (lf 783712106733486096) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 8265006123018195828766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338127) (lf 1146892) (lf 6510338127) (lf 6510338127))) (node (node (lf 1543675923) (lf 918841536031588368) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622097) (lf 7822338300747308433424) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107132035209) (lf 7822320301741961707564) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986815079) (lf 6789194530728616263694) (lf 7986815079) (lf 7986815079))) (node (node (lf 31337759285257) (lf 117658213859395) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855654) (lf 7896107267041817853976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 16040927441) (lf 96768163708966) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 130852890460196) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 1008906378532118582) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685058221) (lf 117658213859406) (lf 12685058221) (lf 12685058221)) (node (lf 6510288969) (lf 7969876220142187741192) (lf 6510288969) (lf 6510288969))) (node (node (lf 43432789811215) (lf 3424597) (lf 129756868477016) (lf 43432789811215)) (node (lf 90673421238059478307602444) (lf 7379409277394614468624) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 98531217785703672605851654) (lf 8264916056523206393896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348688) (lf 7305793435686459179020) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 117108525670547) (lf 810731500307120152) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686313) (lf 954848893110747160) (lf 11879686313) (lf 11879686313)) (node (lf 44535388872717) (lf 8264952088618760306734) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 108861181181966) (lf 15503777959) (lf 15503777959))) (node (node (lf 119309428007061) (lf 878307491057238046) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925158) (lf 900806797362266142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 8265060189303468556360) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 129754184122416) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1335431) (lf 7986815065) (lf 1605700) (lf 1335431)) (node (lf 122056462221454) (lf 92369916117032) (lf 122056462221454) (lf 122056462221454)) (node (lf 3825639449) (lf 94568469610540) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254343) (lf 76974940848136) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 92919001391241) (lf 3506477) (lf 7305793455477668479024) (lf 92919001391241)) (node (lf 57727112224777) (lf 1008916274136809539) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819226783) (lf 774706002561171486) (lf 12819226783) (lf 12819226783)) (node (lf 761931) (lf 78074720927756) (lf 761931) (lf 761931))) (node (node (lf 26939175854093) (lf 3539297) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189316623) (lf 8264916043329066860560) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933703852101) (lf 963862685006020648) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 7305586271203111387150) (lf 1892547) (lf 1892547))) (node (node (lf 47830836371463) (lf 107213659275304) (lf 47830836371463) (lf 47830836371463)) (node (lf 64325255864357) (lf 7822194189957278826520) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 7527091336166825705524) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429720636300764741676) (lf 96766955749396) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 4630814725) (lf 16510730430) (lf 1769560) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 963864889196724268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7084382990303170461848) (lf 918833290499686452) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311441649815) (lf 90169080578056) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 1155085) (lf 3359035) (lf 7969930289725995352120) (lf 1155085)) (node (lf 101716168319113) (lf 5829855753602429288464) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115490054320) (lf 8264952079822667284510) (lf 106115490054320) (lf 106115490054320)) (node (lf 15101305045) (lf 91268860657676) (lf 15101305045) (lf 15101305045))) (node (node (lf 114908697059469) (lf 3416479) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010555477762724118670) (lf 819734302253563920) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035271) (lf 8264952087519248678956) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 1163278) (lf 15906709733) (lf 15906709733))) (node (node (lf 118208171532423) (lf 109962102800456) (lf 118208171532423) (lf 118208171532423)) (node (lf 6936804533563976614036) (lf 7379517368183718068248) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 7379562420672666271798) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 7969822184643240591382) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 7969786163542802956324) (lf 2617368583)) (node (lf 30239724216359) (lf 1008913530592428078) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564851) (lf 963875883843240000) (lf 1564851) (lf 1564851)) (node (lf 48934106603545) (lf 8707610875103090622472) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112710479093893) (lf 3424585) (lf 8560226107782356140102) (lf 112710479093893)) (node (lf 11745452171) (lf 900805697045331984) (lf 11745452171) (lf 11745452171)) (node (lf 125907840344261) (lf 7822338308443889827870) (lf 125907840344261) (lf 125907840344261)) (node (lf 6375989279) (lf 8707601870102859120652) (lf 6375989279) (lf 6375989279))) (node (node (lf 12013723795) (lf 963849490866397200) (lf 12013723795) (lf 12013723795)) (node (lf 35737416572945) (lf 1008885487811280912) (lf 35737416572945) (lf 35737416572945)) (node (lf 8560226109437932765320) (lf 7896125292435443646508) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 8560081961807954444302) (lf 7449927719) (lf 7449927719))) (node (node (lf 10330573011789929414664) (lf 756694358199435294) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802102669491) (lf 954846689524039704) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916691) (lf 7896107289032050409536) (lf 14295916691) (lf 14295916691)) (node (lf 15906709681) (lf 118758396592166) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 13745036271623) (lf 3178789) (lf 96768163708966) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 918839888039215168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1548461) (lf 1008923974744932438) (lf 1548461) (lf 1548461)) (node (lf 119311441764553) (lf 7969885227341442498568) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 43433863667727) (lf 3408215) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739125901) (lf 7895918111459421437968) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575462789314) (lf 783718699374067752) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123709890961617) (lf 107761535320076) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 99516071190661) (lf 864774695835664408) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460905) (lf 6641539518842936737816) (lf 12953460905) (lf 12953460905)) (node (lf 100344237589254090412032012) (lf 7379562416274619760686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 8560262105793049591822) (lf 15638257865) (lf 15638257865))) (node (node (lf 7969822186296669536392) (lf 86866653634590) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653868811560468630) (lf 963857192145567774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530389) (lf 8265105225299742343240) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852433461) (lf 1441840) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1597579) (lf 7852466233) (lf 129755660517446) (lf 1597579)) (node (lf 303139) (lf 1008913530189774888) (lf 303139) (lf 303139)) (node (lf 3825541145) (lf 810743600907714606) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 6124958618387998687240) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 6198790635083801870468) (lf 3522863) (lf 7969885249331675054128) (lf 6198790635083801870468)) (node (lf 57728185999369) (lf 954875276826345539) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 6641611579735509680158) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1558297154291384394) (lf 7305550241306580729868) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 44533509398543) (lf 3342697) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049777679) (lf 7379481334988652527632) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 7084333445201925619756) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 90169483231246) (lf 1925283) (lf 1925283))) (node (node (lf 100615582834835) (lf 95668451639342) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 7084333434206809341976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100948774286038799349235726) (lf 864790089736650804) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726093) (lf 96767089967126) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 1900648) (lf 13221568645)) (node (lf 125905692598437) (lf 810743601377476654) (lf 125905692598437) (lf 125905692598437)) (node (lf 864792845495894168) (lf 1008905283047260212) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 135804653068487) (lf 107761266884616) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 86321394720907) (lf 3375425) (lf 7969885260326791331908) (lf 86321394720907)) (node (lf 128104984289417) (lf 6715299469142098378768) (lf 128104984289417) (lf 128104984289417)) (node (lf 680003) (lf 7822239229252087496734) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 108861046964236) (lf 14832804045) (lf 14832804045))) (node (node (lf 114908697043081) (lf 107212853870608) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959783715618958) (lf 7527136352371890192400) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595147913) (lf 7896026213243641315372) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 90169483231246) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026205551489900690) (lf 112160655638595) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857884217955877012) (lf 7379562404179991855128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912724066449) (lf 8265006136212335362102) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040943791) (lf 101166076067876) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4765048839) (lf 3490065) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 918833290969448500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548349) (lf 954873082634993736) (lf 1548349) (lf 1548349)) (node (lf 48934106505241) (lf 7305703361494888349704) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 7527046280383705464964) (lf 3457357) (lf 118760544075846) (lf 7527046280383705464964)) (node (lf 1417261) (lf 963856091828633616) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 1008893184392675358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827031) (lf 7969741114352389636108) (lf 1827031) (lf 1827031))) (node (node (lf 46732801122323) (lf 107212853936152) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 774704908015599640) (lf 11879702701) (lf 11879702701)) (node (lf 5302231115) (lf 7896161321232462676012) (lf 5302231115) (lf 5302231115)) (node (lf 16577798375) (lf 7969822180245194080270) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122774184073) (lf 783713201077731358) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 8265096191712208519192) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 7896125303430559924288) (lf 1744981) (lf 1744981)) (node (lf 130857723297968) (lf 135251071254566) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 114360350015526) (lf 40133852274697)) (node (lf 22542605918217) (lf 105558351306816) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592303) (lf 7084306415907579953182) (lf 4362592303) (lf 4362592303)) (node (lf 119311441666201) (lf 8560226073697495678984) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 96216999387271) (lf 3539287) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304007577741) (lf 7084306408210998558736) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575395639430) (lf 7084360464600666636328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709958095056) (lf 114358605185036) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117108525670533) (lf 918817891968114712) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 711652309242986520) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 7896071250339426730030) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638012073) (lf 8707908115977032499214) (lf 15638012073) (lf 15638012073))) (node (node (lf 103364630315148) (lf 1008893184392585246) (lf 103364630315148) (lf 103364630315148)) (node (lf 31339772813337) (lf 810740302372831272) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704738771141) (lf 7896161338824648720460) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547829) (lf 118759604551736) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 1106053) (lf 16577880279) (lf 1507384) (lf 1106053)) (node (lf 1302559) (lf 878297596123529256) (lf 1302559) (lf 1302559)) (node (lf 3825655849) (lf 1008898685977493544) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406084) (lf 5239505895649074839560) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 84122371432583) (lf 3408169) (lf 129753513033766) (lf 84122371432583)) (node (lf 31338833174537) (lf 963875879145463872) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 8264898036627138740254) (lf 12953575607) (lf 12953575607)) (node (lf 1008925627905638600) (lf 118756383326216) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 711647915559436422) (lf 3318163) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707655931444491223180) (lf 6715389541134645952528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 40136939708425) (lf 7527136365566029725736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 127552744914956) (lf 1892581) (lf 1892581))) (node (node (lf 7822230218758660702340) (lf 1008889885857701912) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 7379454317788934766616) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 8265060175009817395246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 91269397528596) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 1409359877) (lf 16443613373) (lf 129756331606096) (lf 1409359877)) (node (lf 1466531) (lf 864785697394393132) (lf 1466531) (lf 1466531)) (node (lf 106115288719529) (lf 95667981238318) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215052822) (lf 7969633025762309292040) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 1138699) (lf 3522869) (lf 8707836077074692112432) (lf 1138699)) (node (lf 101716705222823) (lf 117653516173379) (lf 101716705222823) (lf 101716705222823)) (node (lf 1441187618913452080) (lf 783713201815928862) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1827019) (lf 81373255860236) (lf 1827019) (lf 1827019))) (node (node (lf 10035244958226898321416) (lf 3482023) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318524510351) (lf 7084360451406527102992) (lf 97318524510351) (lf 97318524510351)) (node (lf 57730333745161) (lf 8264925065921484406828) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 108861181181966) (lf 7315726437) (lf 7315726437))) (node (node (lf 100615582834823) (lf 107214464581684) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447573) (lf 8264925054926368129048) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535523156041) (lf 7822338320538517733428) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676909) (lf 118757322850326) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 2015350) (lf 13221666949)) (node (lf 125905692565637) (lf 878307492130979886) (lf 125905692565637) (lf 125905692565637)) (node (lf 516147) (lf 954863187030343734) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 129751499767816) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 86321394720901) (lf 3522881) (lf 114362363281476) (lf 86321394720901)) (node (lf 8560118005452542083208) (lf 711654512695427088) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 864777995108745246) (lf 1613893) (lf 1613893)) (node (lf 1810589) (lf 130851279847436) (lf 1810589) (lf 1810589))) (node (node (lf 936845489248256140) (lf 864770297789153296) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 26941189365777) (lf 7822320286348798918672) (lf 26941189365777) (lf 26941189365777)) (node (lf 128106595131529) (lf 7822284272944942678060) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 7969741115451901263886) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759301653) (lf 116558702215235) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424767508519) (lf 8265006119719660945432) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206673) (lf 7896125297933001785398) (lf 15101206673) (lf 15101206673)) (node (lf 16040960233) (lf 129753378816036) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 10134610055) (lf 3522841) (lf 127554355527716) (lf 10134610055)) (node (lf 100616656707719) (lf 864791194952532022) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953559213) (lf 963882480913006668) (lf 12953559213) (lf 12953559213)) (node (lf 5973385289) (lf 101164197019656) (lf 5973385289) (lf 5973385289))) (node (node (lf 25839664226315) (lf 3457359) (lf 129756331606096) (lf 25839664226315)) (node (lf 90671650296583557193433100) (lf 6641539514444890226704) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 7084324435803647606824) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 7969786150348663422988) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 99516071190675) (lf 783715955561054232) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702673) (lf 900805697582202904) (lf 11879702673) (lf 11879702673)) (node (lf 1679437) (lf 810743595673223214) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 7674737325460087685134) (lf 16040911015) (lf 16040911015))) (node (node (lf 119309428007063) (lf 864777994168983582) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505322663) (lf 810734804814692382) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762089264516544363790356) (lf 7896161332227578953792) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 114361021104176) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1597573) (lf 16577650871) (lf 127556503011396) (lf 1597573)) (node (lf 1288081174635470862) (lf 900812295390167080) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362543157) (lf 864785696924631084) (lf 4362543157) (lf 4362543157)) (node (lf 9003002017000365523092) (lf 7305541231908302716936) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 84122371432581) (lf 3391789) (lf 8560118009296671146032) (lf 84122371432581)) (node (lf 57727649128485) (lf 1008913531800387648) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292335) (lf 7084324430306089467934) (lf 12819292335) (lf 12819292335)) (node (lf 1008925627771322520) (lf 8781713103371979554824) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 783713206178758790) (lf 3473761) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1433647) (lf 774698305979777040) (lf 1433647) (lf 1433647)) (node (lf 57730333745223) (lf 8265042157312772997160) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 82472901722126) (lf 1876131) (lf 1876131))) (node (node (lf 30238650343447) (lf 107212988186654) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 6715389545532692463640) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 8265105211006091182126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 118757188632596) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630618117) (lf 15839494332) (lf 127557845188696) (lf 4630618117)) (node (lf 55528894341157) (lf 94568939372588) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288703129) (lf 819754098697355316) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610110881991) (lf 78074452492296) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 11476787339) (lf 3506487) (lf 7674728341350577111096) (lf 11476787339)) (node (lf 128104447402121) (lf 1008922877850550356) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115624304824) (lf 7084360459103108497438) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321749) (lf 82472767504396) (lf 6510321749) (lf 6510321749))) (node (node (lf 10035389090457605734408) (lf 3539321) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 131403519221903) (lf 8264952072126085890064) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 810742496161595436) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 129751902421006) (lf 7315693605) (lf 7315693605))) (node (node (lf 118208171532435) (lf 105564056289344) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702859460773) (lf 7896017195049270280216) (lf 134702859460773) (lf 134702859460773)) (node (lf 44535523123217) (lf 1008905279020580916) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906676941) (lf 7305703369191469744150) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 8707610890496253411364) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 963865983540813870) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564861) (lf 918839887569453120) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 8707601867903835865096) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 112710479126669) (lf 3293509) (lf 129755526299716) (lf 112710479126669)) (node (lf 11745468587) (lf 810733704497758224) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115941660810297348) (lf 7527172388865490616350) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338079) (lf 6493992581253686394892) (lf 6510338079) (lf 6510338079))) (node (node (lf 10134659219) (lf 79170072240144) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 7896125277042280857616) (lf 35737416605737) (lf 35737416605737)) (node (lf 128107668906121) (lf 8265042159511796252716) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 7231916388498450808846) (lf 7047274567) (lf 7047274567))) (node (node (lf 48929945329673) (lf 117660831678550) (lf 48929945329673) (lf 48929945329673)) (node (lf 93696104730989123407855638) (lf 8265042148516679974936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933395) (lf 7527172407557188288576) (lf 5704933395) (lf 5704933395)) (node (lf 16040927409) (lf 101166210285606) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 134151425392676) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 900825489529700416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12685058205) (lf 123155772080206) (lf 12685058205) (lf 12685058205)) (node (lf 6510288921) (lf 8560172030501967134728) (lf 6510288921) (lf 6510288921))) (node (node (lf 43433863553039) (lf 3473749) (lf 130856380121176) (lf 43433863553039)) (node (lf 97318390292645) (lf 7526983229984559317008) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 6641611585233067819048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457315920) (lf 7969876222341210996748) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 86321931657349) (lf 819744752580083736) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766673) (lf 1008892088639291416) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928820162573) (lf 7527091332868290822190) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 7969930266636251168782) (lf 1908841) (lf 1908841))) (node (node (lf 119309428007049) (lf 918823944785068062) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 918821195871780894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400518164) (lf 1008916274136858696) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880243) (lf 130853695766576) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1597575) (lf 7986815033) (lf 114362497499206) (lf 1597575)) (node (lf 122058542669974) (lf 107213658636328) (lf 122058542669974) (lf 122058542669974)) (node (lf 35737953443865) (lf 954857689472204844) (lf 35737953443865) (lf 35737953443865)) (node (lf 48934106488855) (lf 5534662808028219293704) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 110511187435657) (lf 3359023) (lf 7969876242132420296752) (lf 110511187435657)) (node (lf 31339370061833) (lf 1008916280780783688) (lf 31339370061833) (lf 31339370061833)) (node (lf 1564847) (lf 7822194193255813709854) (lf 1564847) (lf 1564847)) (node (lf 778323) (lf 6051171644292049518604) (lf 778323) (lf 778323))) (node (node (lf 44531361898509) (lf 3178857) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026184060967) (lf 6641611572038928285712) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874309) (lf 1008898681950814248) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 7674521152677973508110) (lf 1892515) (lf 1892515))) (node (node (lf 47832447049751) (lf 94568940011564) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987297813) (lf 8264916047727113371672) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806735) (lf 8264961099116549947444) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639370194860736556) (lf 118757188632596) (lf 1639370194860736556) (lf 1639370194860736556)))) (node (node (node (lf 9463472261) (lf 16510599358) (lf 129757942218856) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 963864884029186092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 864792845495992488) (lf 98966516121652) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415255) (lf 91268592222216) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 24740152582155) (lf 3391803) (lf 8707800052675719594040) (lf 24740152582155)) (node (lf 128104447385737) (lf 6346364587667236257808) (lf 128104447385737) (lf 128104447385737)) (node (lf 565315) (lf 7084369466302363254814) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 96766418878476) (lf 15101305037) (lf 15101305037))) (node (node (lf 97316511015049) (lf 3383707) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715651750) (lf 7896026197850478526480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614601) (lf 7084369473998944649260) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 6493992582353198022670) (lf 16443580645) (lf 16443580645))) (node (node (lf 118209782210711) (lf 109961632350275) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 7527091320773662916632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 7527136373262611120182) (lf 53331750395921) (lf 53331750395921)) (node (lf 61029808201775) (lf 118757322850326) (lf 61029808201775) (lf 61029808201775)))) (node (node (node (lf 4764852231) (lf 3375377) (lf 8560081973902582349860) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 819754099167117364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564843) (lf 1008911880117026880) (lf 1564843) (lf 1564843)) (node (lf 6510288983) (lf 91268592222216) (lf 6510288983) (lf 6510288983))) (node (node (lf 112711552966797) (lf 3457353) (lf 114362497499206) (lf 112711552966797)) (node (lf 15772016811) (lf 918820095554846736) (lf 15772016811) (lf 15772016811)) (node (lf 125908377215173) (lf 7896125284738862252062) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321431) (lf 90169349013516) (lf 15101321431) (lf 15101321431))) (node (node (lf 14161207443) (lf 1008885487811190800) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 8265096187314162008080) (lf 97318524526761) (lf 97318524526761)) (node (lf 8560262138234951729288) (lf 8265060173910305767468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798663) (lf 8707655914397899292686) (lf 7986798663) (lf 7986798663))) (node (node (lf 10330573028832560988180) (lf 878294296917508126) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015777091751) (lf 963853888912998424) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309215443) (lf 8265042170506912530496) (lf 16309215443) (lf 16309215443)) (node (lf 15906513073) (lf 127554489745446) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 22541129293831) (lf 3195173) (lf 8560118003799113007142) (lf 22541129293831)) (node (lf 1384489) (lf 918839882200670272) (lf 1384489) (lf 1384489)) (node (lf 1548445) (lf 6346436652957855711262) (lf 1548445) (lf 1548445)) (node (lf 119311441764505) (lf 8560181037701221892104) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 87420906365067) (lf 3424599) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511141) (lf 8264852992934283558928) (lf 103915728511141) (lf 103915728511141)) (node (lf 963880284776317062) (lf 7822203205952626606120) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1013431976714764496) (lf 7969885229540465754124) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117108257235077) (lf 878307490654584856) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879653521) (lf 6715326495137909162008) (lf 11879653521) (lf 11879653521)) (node (lf 100344827939109294114947084) (lf 7527136368864564609070) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257833) (lf 8707836058382994440206) (lf 15638257833) (lf 15638257833))) (node (node (lf 972878684850667656) (lf 107212987547678) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1515577) (lf 1008893188419354654) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 954875276826361932) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 107764488110136) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1335443) (lf 7047159865) (lf 135253218738246) (lf 1335443)) (node (lf 319523) (lf 783720904101576748) (lf 319523) (lf 319523)) (node (lf 94298575369917379513745432) (lf 819750800162471982) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 103367511432038939215151174) (lf 6493893499862860808200) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 7379382255801213173892) (lf 3375413) (lf 8560181059691454447664) (lf 7379382255801213173892)) (node (lf 89462576903014139050622984) (lf 963882476215304259) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 11806208975238779568176) (lf 6715398556030482104350) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827037) (lf 7674485122781442850828) (lf 1827037) (lf 1827037))) (node (node (lf 26939175837705) (lf 3244397) (lf 26939175837705) (lf 26939175837705)) (node (lf 91276186993368266130636814) (lf 7527055287578597376016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259970569) (lf 7379481350381815316524) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 91268994875406) (lf 1990851) (lf 1990851))) (node (node (lf 118207768879251) (lf 95667981148206) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593222676) (lf 7527055291976643887128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100949364644900102929465358) (lf 7822284277342989189172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726061) (lf 101165136543766) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 10000375941) (lf 3195139) (lf 130857722298476) (lf 10000375941)) (node (lf 99517145063557) (lf 819750800632234030) (lf 99517145063557) (lf 99517145063557)) (node (lf 864792845361676440) (lf 864791194482769974) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 135804116066455) (lf 108860778528776) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 95117487743115) (lf 3408193) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 128105521160329) (lf 7084234350616960499728) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 7896026205547059920926) (lf 1614019) (lf 1614019)) (node (lf 1810645) (lf 114358605185036) (lf 1810645) (lf 1810645))) (node (node (lf 114910844559501) (lf 711647910458277904) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959233624260750) (lf 864770298527350800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311039013061) (lf 8264961094718503436332) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676933) (lf 6494001589552452780046) (lf 15906676933) (lf 15906676933))) (node (node (lf 7896026202252887867526) (lf 112163273539660) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 7527136356769936703512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 900819986267308086) (lf 15101206733) (lf 15101206733)) (node (lf 1958119) (lf 108862657576996) (lf 1958119) (lf 1958119)))) (node (node (node (lf 9597689991) (lf 3522833) (lf 101166076067876) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 98966985883700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575925) (lf 963880281889751112) (lf 4362575925) (lf 4362575925)) (node (lf 5973401625) (lf 7674638242969750470664) (lf 5973401625) (lf 5973401625))) (node (node (lf 7527046286980976582794) (lf 3490125) (lf 129755660517446) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1008892088102420496) (lf 26941055082509) (lf 26941055082509)) (node (lf 7822338331541218279556) (lf 7896161313535881281566) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 8707610877302113878028) (lf 14967038111) (lf 14967038111))) (node (node (lf 46732801155093) (lf 711652308504789016) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 783712107270357016) (lf 106114751783081) (lf 106114751783081)) (node (lf 15772262603) (lf 8265096202707324796972) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 7305793436785970806798) (lf 15638257863) (lf 15638257863))) (node (node (lf 101715094462613) (lf 878297595452440606) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 8265105198911463276568) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 8265060184905422045248) (lf 46734814781461) (lf 46734814781461)) (node (lf 1071986469257216176) (lf 1359910) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 8707836071577133973542) (lf 40134926016521)) (node (lf 57727112241189) (lf 107215269249088) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592287) (lf 7527028273677414498334) (lf 4362592287) (lf 4362592287)) (node (lf 123709622493385) (lf 8707800026287440527368) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 96217938927759) (lf 3359067) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915460010125) (lf 7379454313390888255504) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646665) (lf 8264952085320225423400) (lf 1646665) (lf 1646665)) (node (lf 123709958062288) (lf 8560262104693537964044) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 117110136348821) (lf 83568118751256) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 7895918115857467949080) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 8265006131814288850990) (lf 121510062301381) (lf 121510062301381)) (node (lf 1049465172316979368) (lf 129751902421006) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 120956816359564) (lf 1008913529518686238) (lf 120956816359564) (lf 120956816359564)) (node (lf 3825655861) (lf 864783497901375528) (lf 3825655861) (lf 3825655861)) (node (lf 119311307415701) (lf 8265096220299510841420) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443416757) (lf 127555697705016) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 1138821) (lf 16577880247) (lf 108864805060676) (lf 1138821)) (node (lf 1288063580368977934) (lf 810740302842593320) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 3825655833) (lf 783720903631814700) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 76974940848136) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 92918464454791) (lf 3424553) (lf 130853024677926) (lf 92918464454791)) (node (lf 57728185999399) (lf 963877535526600768) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575599) (lf 6420241643651337650206) (lf 12953575599) (lf 12953575599)) (node (lf 1008925627905638552) (lf 8707908112678497615880) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 783705509597364358) (lf 3375457) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8707709976289488486540) (lf 7084324422609508073488) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933703852103) (lf 7822284270745919422504) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349))) (node (node (lf 7822230220957885309060) (lf 1008913529116033048) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16308953267) (lf 8264898033328603856920) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 963865983540903982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 96766955749396) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 2483101701) (lf 16376496348) (lf 130855843250256) (lf 2483101701)) (node (lf 1351717) (lf 878307491996762156) (lf 1351717) (lf 1351717)) (node (lf 106115288719513) (lf 954858788983832622) (lf 106115288719513) (lf 106115288719513)) (node (lf 103367511432038389123694614) (lf 8559928836122088685576) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 9597722763) (lf 3359031) (lf 118759067680816) (lf 9597722763)) (node (lf 97318121824393) (lf 123151745400899) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 7895990176750040891422) (lf 106115557171377) (lf 106115557171377)) (node (lf 1728715) (lf 6051198665889813790732) (lf 1728715) (lf 1728715))) (node (node (lf 10035389073414974177288) (lf 3252619) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403519221931) (lf 7379508356586416799760) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527527676485877828) (lf 7084360466799689891884) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 114358739402766) (lf 7047258181) (lf 7047258181))) (node (node (lf 118207768879239) (lf 100066027659318) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973625493) (lf 6715425574329711493144) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750412365) (lf 7896125296833490157620) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941709) (lf 127553416003606) (lf 1941709) (lf 1941709)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 6494001601647080685604) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 918829986596020270) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 516139) (lf 963870386285101110) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 130851011411976) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 95117487743109) (lf 3547567) (lf 8560262135479863541828) (lf 95117487743109)) (node (lf 8560118009301034123400) (lf 756690508969213968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 46734412161093) (lf 7822284265248361283614) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 134149814779916) (lf 1826911) (lf 1826911))) (node (node (lf 936845489248256136) (lf 878307490117713936) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35737416622121) (lf 8265042144118633463824) (lf 35737416622121) (lf 35737416622121)) (node (lf 128107668971721) (lf 7896071249239915102252) (lf 128107668971721) (lf 128107668971721)) (node (lf 9003074085041038983332) (lf 8707610878401625505806) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 48929945346069) (lf 116561320050772) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424767508503) (lf 7527172385566955733016) (lf 65424767508503) (lf 65424767508503)) (node (lf 1008921229187940496) (lf 8265060179407863906358) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040960209) (lf 130852890460196) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 8781713118765142343716) (lf 11208351879)) (node (lf 100617059360903) (lf 878307492667850806) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559197) (lf 1008918477186793548) (lf 12953559197) (lf 12953559197)) (node (lf 48933972287513) (lf 7305793433487435923464) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 25839664226311) (lf 3539279) (lf 130855843250256) (lf 25839664226311)) (node (lf 90673421184014633310388236) (lf 6715326490739862650896) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 47834058006599) (lf 7527046293573482151976) (lf 47834058006599) (lf 47834058006599)) (node (lf 12986944728738600517712) (lf 8560081960708442816524) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 117108257235091) (lf 878297595049787416) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 918820096091717656) (lf 106114751766697) (lf 106114751766697)) (node (lf 42336231399437) (lf 7822230230848925761582) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 7969885230639977381902) (lf 16577781959) (lf 16577781959))) (node (node (lf 101715094446217) (lf 864780749256523806) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968320663) (lf 819742004069449758) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632852) (lf 8265096213702441074752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 118759067680816) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1138823) (lf 1112522164304265398) (lf 129755526299716) (lf 1138823)) (node (lf 10551960982613777367054) (lf 918826693899681832) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 31339638497305) (lf 900814493943660588) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002018649834291348) (lf 7674476113383164837896) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 92919001325701) (lf 3440941) (lf 8707691961886615994416) (lf 92919001325701)) (node (lf 31338833158153) (lf 918844280247222339) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292319) (lf 7379472335485979164702) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 129751499767816) (lf 778333) (lf 778333))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 26941189349415) (lf 7822194185559232315408) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933166964745) (lf 918826688195428392) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 6124994650483552600078) (lf 1925351) (lf 1925351))) (node (node (lf 47830836387863) (lf 92369916756008) (lf 47830836387863) (lf 47830836387863)) (node (lf 29140480991253) (lf 7084324427007554584600) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898083468) (lf 7084369478396991160372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 59930162339885) (lf 129752305074196) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 2483200005) (lf 134156258083004) (lf 129756868477016) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 107213927071788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 101716973658265) (lf 864790094971142196) (lf 101716973658265) (lf 101716973658265)) (node (lf 122610110881943) (lf 81372987424776) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 13624270987) (lf 3522871) (lf 8560172056890246201400) (lf 13624270987)) (node (lf 101716705222821) (lf 1008923970718318659) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115624304816) (lf 7527082316872943042590) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510321741) (lf 82472767504396) (lf 6510321741) (lf 6510321741))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403384971407) (lf 7084369458605781860368) (lf 131403384971407) (lf 131403384971407)) (node (lf 110514274869385) (lf 7822230229749414133804) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 130851414065166) (lf 7852564517) (lf 7852564517))) (node (node (lf 118209782145171) (lf 105563585798208) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702859460757) (lf 8264952076524132401176) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412305) (lf 8265096207105371308084) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906676909) (lf 96767089967126) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 91270471270436) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 963877534318641198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548467) (lf 105563585888320) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 90169080578056) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 112711552868493) (lf 3162439) (lf 134153572876356) (lf 112711552868493)) (node (lf 11611234443) (lf 819740903752515600) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 8265042151815214858270) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6376054863) (lf 7231862344203410636812) (lf 6376054863) (lf 6376054863))) (node (node (lf 12013707411) (lf 107212048023568) (lf 12013707411) (lf 12013707411)) (node (lf 26941055115281) (lf 954842291477528592) (lf 26941055115281) (lf 26941055115281)) (node (lf 8560262142083443769540) (lf 918828887218683948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 7674638246268285353998) (lf 7047274535) (lf 7047274535))) (node (node (lf 48932092846101) (lf 123155772080195) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957927) (lf 918817892102406168) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 900825483825446976) (lf 14430150867) (lf 14430150867)) (node (lf 16040730801) (lf 108862791794726) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 6789194543922755797030) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 900825483422752832) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548469) (lf 963886878959517780) (lf 1548469) (lf 1548469)) (node (lf 5973286937) (lf 107761266884616) (lf 5973286937) (lf 5973286937))) (node (node (lf 43432789794827) (lf 3539285) (lf 135254426697816) (lf 43432789794827)) (node (lf 97318390292621) (lf 711647911196475408) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023060679) (lf 7084333443002902364200) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401323098192) (lf 8560172032700990390284) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 99516339658901) (lf 819738699561877528) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 6346391613663047041048) (lf 12953460909) (lf 12953460909)) (node (lf 59928551661581) (lf 819750794927980590) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047028777) (lf 8560226076996030562318) (lf 7047028777) (lf 7047028777))) (node (node (lf 972861642219094152) (lf 918821190502998046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076626847213796245654) (lf 86871888216094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530437) (lf 7896161336625625464904) (lf 119311307530437) (lf 119311307530437)) (node (lf 1108019665060905138) (lf 134152230699056) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1204363) (lf 7852597337) (lf 118760544075846) (lf 1204363)) (node (lf 122058542669966) (lf 963862690173468712) (lf 122058542669966) (lf 122058542669966)) (node (lf 4362543145) (lf 963864888726962220) (lf 4362543145) (lf 4362543145)) (node (lf 65426915254295) (lf 78074452492296) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 110512261177481) (lf 3457327) (lf 8560172052492199690288) (lf 110512261177481)) (node (lf 57728186064937) (lf 112155421147203) (lf 57728186064937) (lf 57728186064937)) (node (lf 1564831) (lf 7895981169550786134046) (lf 1564831) (lf 1564831)) (node (lf 778315) (lf 6493893502061884063756) (lf 778315) (lf 778315))) (node (node (lf 26939175854089) (lf 3211625) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060943) (lf 6715398548333900709904) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535120437257) (lf 8265096200508301541416) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 7969669057857863204878) (lf 1990891) (lf 1990891))) (node (node (lf 84023517546404981246148614) (lf 94568469520428) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93089501971846011145191444) (lf 6641611576436974796824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028197523471) (lf 7379562419573154644020) (lf 61028197523471) (lf 61028197523471)) (node (lf 1639370194458083372) (lf 90170020102166) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 10000343173) (lf 15973728446) (lf 130857453863016) (lf 10000343173)) (node (lf 99517413531813) (lf 1008900880973979692) (lf 99517413531813) (lf 99517413531813)) (node (lf 864792845495992472) (lf 954862087518715956) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804116164807) (lf 96766150443016) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 42334217707533) (lf 3506491) (lf 127555697705016) (lf 42334217707533)) (node (lf 101716705222793) (lf 6420151563962208682000) (lf 101716705222793) (lf 101716705222793)) (node (lf 581699) (lf 7379517371482252951582) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 101164465455116) (lf 1843421) (lf 1843421))) (node (node (lf 114910844559503) (lf 89620667826192) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781442908838841073806) (lf 8264961079325340647440) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668906183) (lf 7379517379178834346028) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241477) (lf 8560027918612425900046) (lf 15638241477) (lf 15638241477))) (node (node (lf 6715326495144419672198) (lf 109964250284104) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 819738700300075032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 7822284278442500816950) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503516619794991923246) (lf 91270471270436) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 2617434119) (lf 3440913) (lf 96768029491236) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 864790095440904244) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1466539) (lf 918844285615964232) (lf 1466539) (lf 1466539)) (node (lf 53332287348761) (lf 6789194527430081380360) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 6346382602072256233604) (lf 3391821) (lf 8560262136579375169606) (lf 6346382602072256233604)) (node (lf 15771984011) (lf 85771571281936) (lf 15771984011) (lf 15771984011)) (node (lf 117111478853765) (lf 8265060166213724373022) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 6494001588452941152268) (lf 1843423) (lf 1843423))) (node (node (lf 945853788350218387) (lf 89620667891736) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 106114751783085) (lf 8265105194513416765456) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560262142083443769480) (lf 963864884029276204) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798631) (lf 96766553096206) (lf 7986798631) (lf 7986798631))) (node (node (lf 10330573028832560988168) (lf 774708756708950046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015777091735) (lf 1008889885857792024) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 918839882334961728) (lf 14430134419) (lf 14430134419)) (node (lf 15638077617) (lf 129753513033766) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 40133315338247) (lf 3227941) (lf 8707800042780114944038) (lf 40133315338247)) (node (lf 26940786663461) (lf 918841539252813888) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 6420223629252828135454) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 108860778528776) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 96216999387275) (lf 3473751) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318390243469) (lf 6346436645261274316816) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035937878814244998) (lf 7895990182247599030312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1013431976714764496) (lf 108861046964236) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117110136316053) (lf 900803493190197272) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460881) (lf 7084261376612771282968) (lf 12953460881) (lf 12953460881)) (node (lf 100344827939107644646129676) (lf 864786791201767470) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638241481) (lf 8781623034677966864398) (lf 15638241481) (lf 15638241481))) (node (node (lf 972878684850651272) (lf 954849988058832926) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953558581) (lf 774711505353801768) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007239381) (lf 963882476215320652) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662517) (lf 108863999754296) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1597587) (lf 1693418338862694456) (lf 1622086) (lf 1597587)) (node (lf 1351843) (lf 878297596391964716) (lf 1351843) (lf 1351843)) (node (lf 106115288719541) (lf 864786796436258862) (lf 106115288719541) (lf 106115288719541)) (node (lf 103366625961301253300994070) (lf 7231763262812585050120) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 7379454313395251101828) (lf 3391797) (lf 108863462883376) (lf 7379454313395251101828)) (node (lf 89464347826477860678565896) (lf 1008918477656555596) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1441187619047702584) (lf 7084333437505344225310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810643) (lf 7969633027961332547596) (lf 1810643) (lf 1810643))) (node (node (lf 44531361882121) (lf 3342701) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957880799342247591950) (lf 783705505234534416) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57730333810761) (lf 7527055302971760164908) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 96766553096206) (lf 1990819) (lf 1990819))) (node (node (lf 87421443301511) (lf 107214061928494) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973740197) (lf 783709903281045528) (lf 101716973740197) (lf 101716973740197)) (node (lf 100949364644900102929432590) (lf 7896071253637961613364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726093) (lf 107762206408726) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 1933420) (lf 11074117765)) (node (lf 125906229469349) (lf 878301994572759086) (lf 125906229469349) (lf 125906229469349)) (node (lf 516157) (lf 900819991501799478) (lf 516157) (lf 516157)) (node (lf 9076798002144061571270) (lf 114358336749576) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 112709673787531) (lf 3440961) (lf 108864805060676) (lf 112709673787531)) (node (lf 6789194545579406164104) (lf 7526956208386795044880) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 118756651761676) (lf 14832803997) (lf 14832803997))) (node (node (lf 114910844559497) (lf 774708755769425936) (lf 114910844559497) (lf 114910844559497)) (node (lf 1450033) (lf 7822284257551779889168) (lf 1450033) (lf 1450033)) (node (lf 128107132035269) (lf 7379562415175108132908) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 6789149494732342476814) (lf 15906676901) (lf 15906676901))) (node (node (lf 7896026205551489900678) (lf 10469621827) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 864774696573861912) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 8265042165009354391606) (lf 14027432081) (lf 14027432081)) (node (lf 16040911023) (lf 114360215797796) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10134560903) (lf 3277077) (lf 8707836070477622345764) (lf 10134560903)) (node (lf 100617059377319) (lf 963869287243235380) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575917) (lf 1008916278163537992) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332425) (lf 7969786148149640167432) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 7527046286980775231620) (lf 3539277) (lf 130855172161606) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 6198817656675055681552) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412634141899923931268) (lf 8265096195010743402526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826975) (lf 91268860657676) (lf 1826975) (lf 1826975))) (node (node (lf 46732801122309) (lf 878288798956634136) (lf 46732801122309) (lf 46732801122309)) (node (lf 97318524493969) (lf 810733705034629144) (lf 97318524493969) (lf 97318524493969)) (node (lf 13758980235) (lf 8265105209906579554348) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 7674728318260832927758) (lf 15638257831) (lf 15638257831))) (node (node (lf 119307280507029) (lf 810737553727979550) (lf 119307280507029) (lf 119307280507029)) (node (lf 135802102669463) (lf 756691609286148126) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972254741) (lf 954868679756595264) (lf 48933972254741) (lf 48933972254741)) (node (lf 130857723101360) (lf 101166881374256) (lf 130857723101360) (lf 130857723101360)))) (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 118758396592166) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 954868685058244672) (lf 31339370061863) (lf 31339370061863)) (node (lf 4228309039) (lf 756691604051656734) (lf 4228309039) (lf 4228309039)) (node (lf 123709622493337) (lf 8560262102494514708488) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 96217938911371) (lf 3391835) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812884109) (lf 8264898028930557345808) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453701) (lf 819747496393097256) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709823844560) (lf 8707836057283482812428) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 6641530511650192507012) (lf 954846689523949592) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 8264852997332330070040) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323589) (lf 8265042160611307880494) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 130851414065166) (lf 7449976939) (lf 7449976939))) (node (node (lf 120958896808084) (lf 774711505823563816) (lf 120958896808084) (lf 120958896808084)) (node (lf 35737953558569) (lf 918826693429919784) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771093) (lf 8265105227498765598796) (lf 134704738771093) (lf 134704738771093)) (node (lf 1103514964915290292) (lf 129754720993336) (lf 1103514964915290292) (lf 1103514964915290292)))))) (node (node (node (node (node (lf 1204357) (lf 16577781975) (lf 114362363281476) (lf 1204357)) (node (lf 1288081172555022350) (lf 864783498371137576) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 35737953542185) (lf 810742501396086828) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002018649834406036) (lf 6493884492663606050824) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 92919001325703) (lf 3457321) (lf 134151559610406) (lf 92919001325703)) (node (lf 57727112241161) (lf 1008911880586788928) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575583) (lf 6641602572536254922782) (lf 12953575583) (lf 12953575583)) (node (lf 977398781112287384) (lf 8781695088973470040072) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 783713206245908618) (lf 3408225) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8707709974640019669132) (lf 7379472327789397770256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 7896071247040891846696) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 130851279847436) (lf 1990885) (lf 1990885))) (node (node (lf 1237015) (lf 89620802142238) (lf 1237015) (lf 1237015)) (node (lf 16308920467) (lf 6420241640352802766872) (lf 16308920467) (lf 16308920467)) (node (lf 8707800064226900869260) (lf 1008901980485697582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630585349) (lf 16376496316) (lf 135253889826896) (lf 4630585349)) (node (lf 29140078370853) (lf 900814494413422636) (lf 29140078370853) (lf 29140078370853)) (node (lf 101717107875993) (lf 963865988238589998) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311441748167) (lf 8707502788712033533960) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11476770955) (lf 3408183) (lf 134152230699056) (lf 11476770955)) (node (lf 128104984289447) (lf 963886874261880899) (lf 128104984289447) (lf 128104984289447)) (node (lf 869299194305118384) (lf 8264925058224903012382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 122060556353738) (lf 7231790286609372577804) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 10035389090457605750796) (lf 3424633) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524477583) (lf 7527082309176361648144) (lf 97318524477583) (lf 97318524477583)) (node (lf 99135164195684672269221896) (lf 7379508371979579588652) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 118756785979406) (lf 7047258149) (lf 7047258149))) (node (node (lf 118209782161559) (lf 107214598799414) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025317) (lf 7084360455804573614104) (lf 134702591025317) (lf 134702591025317)) (node (lf 44535523155985) (lf 8265060178308352278580) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941677) (lf 135249997512726) (lf 1941677) (lf 1941677)))) (node (node (node (lf 1105927) (lf 3383707) (lf 6789149506826970382372) (lf 1105927)) (node (lf 8412526040113757855906) (lf 95668451000366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 417835) (lf 1008906382558887990) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 1114120) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 112709673787525) (lf 3178821) (lf 8707836088069808390212) (lf 112709673787525)) (node (lf 8560118009301034107016) (lf 774704907478728720) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734412128261) (lf 7896071241543333707806) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338135) (lf 135249326424076) (lf 6510338135) (lf 6510338135))) (node (node (lf 936845489248239752) (lf 918813493921603600) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 26941189333009) (lf 918813494055895056) (lf 26941189333009) (lf 26941189333009)) (node (lf 119311039013001) (lf 8265006130714777223212) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 8781397854696597929998) (lf 7449944167) (lf 7449944167))) (node (node (lf 31337759301641) (lf 117658684194902) (lf 31337759301641) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 7822320290746845429784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728595) (lf 1008906378532208694) (lf 1728595) (lf 1728595)) (node (lf 16040960177) (lf 1343524) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 129753378816036) (lf 13355835527)) (node (lf 127005875364007) (lf 963870381587324982) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581245) (lf 116558702215246) (lf 1581245) (lf 1581245)) (node (lf 5973385241) (lf 7674728314962298044424) (lf 5973385241) (lf 5973385241))) (node (node (lf 25840603766799) (lf 3391829) (lf 127557845188696) (lf 25840603766799)) (node (lf 90673421238059478307651596) (lf 7084261372214724771856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47833655336967) (lf 7895981175048344272936) (lf 47833655336967) (lf 47833655336967)) (node (lf 1585320401457348696) (lf 96766418878476) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 99516339626131) (lf 810737553325326360) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390276241) (lf 85772108152856) (lf 97318390276241) (lf 97318390276241)) (node (lf 59928820162629) (lf 7896017207143898185774) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 8560181040999756775438) (lf 16577781927) (lf 16577781927))) (node (node (lf 119307280490633) (lf 864777994370547742) (lf 119307280490633) (lf 119307280490633)) (node (lf 7010591510958326464662) (lf 864778000343236638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974708232082422267924) (lf 8265105220901695832128) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662515) (lf 127555160834096) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1204359) (lf 7986913369) (lf 135253084520516) (lf 1204359)) (node (lf 104464276177038) (lf 918841537642201128) (lf 104464276177038) (lf 104464276177038)) (node (lf 3825639465) (lf 918828892453175340) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 7969624018563054534664) (lf 1761367) (lf 1761367))) (node (node (lf 110511187370117) (lf 3457325) (lf 101166881374256) (lf 110511187370117)) (node (lf 57728185999397) (lf 109964249645128) (lf 57728185999397) (lf 57728185999397)) (node (lf 1564855) (lf 7527046288075924013086) (lf 1564855) (lf 1564855)) (node (lf 761939) (lf 130851011411976) (lf 761939) (lf 761939))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189349391) (lf 7895981161854204739600) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259986953) (lf 8265060171711282511912) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 6789077437138304417806) (lf 1990887) (lf 1990887))) (node (node (lf 47832447000599) (lf 92369446264872) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638464533) (lf 7527046284777389129752) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806791) (lf 7379517383576880857140) (lf 61028331806791) (lf 61028331806791)) (node (lf 1639370194860933164) (lf 1212436) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 4630683653) (lf 16510730462) (lf 134154915053656) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 963864884028997667) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115288604825) (lf 900818891990171700) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804250415303) (lf 82472499068936) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 13624500363) (lf 3277113) (lf 8560181064089500958776) (lf 13624500363)) (node (lf 97318121808009) (lf 702645114417381392) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115624272048) (lf 7896017198347805163550) (lf 106115624272048) (lf 106115624272048)) (node (lf 6241820749) (lf 90169349013516) (lf 6241820749) (lf 6241820749))) (node (node (lf 97316511015053) (lf 3219847) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384938639) (lf 7379517363785671557136) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311039013063) (lf 7896017206044386557996) (lf 119311039013063) (lf 119311039013063)) (node (lf 6778560549) (lf 135249460641806) (lf 6778560549) (lf 6778560549))) (node (node (lf 100615985488007) (lf 107215269888064) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702322458773) (lf 7084369463003828371480) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 8265105214304626065460) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906480301) (lf 7231952421693516349462) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 4764803079) (lf 3326217) (lf 6789194542823244169252) (lf 4764803079)) (node (lf 1368103) (lf 1008901980485607470) (lf 1368103) (lf 1368103)) (node (lf 1548459) (lf 954868684588482624) (lf 1548459) (lf 1548459)) (node (lf 5973401685) (lf 7969741112153366380552) (lf 5973401685) (lf 5973401685))) (node (node (lf 95118293049477) (lf 3342663) (lf 7969930297422576746566) (lf 95118293049477)) (node (lf 15772000427) (lf 864776900026302480) (lf 15772000427) (lf 15772000427)) (node (lf 117111747322053) (lf 918821190637289502) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 7969732107153134878732) (lf 6376054815) (lf 6376054815))) (node (node (lf 14161191059) (lf 954842291477438480) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 963849490866487312) (lf 35737416605713) (lf 35737416605713)) (node (lf 7969930299079227113608) (lf 7822338316140471222316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927751) (lf 7969786151448175050766) (lf 7449927751) (lf 7449927751))) (node (node (lf 48932092846089) (lf 123158389817440) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107957911) (lf 7896125281440327368728) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309199059) (lf 7822320312737077985344) (lf 16309199059) (lf 16309199059)) (node (lf 15906709713) (lf 114360350015526) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1122313) (lf 3522847) (lf 8560081975002093977638) (lf 1122313)) (node (lf 8486322021408760414342) (lf 900827140743299136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12684992669) (lf 1008922875233304660) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509781) (lf 7674737322161552801800) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 43432789794823) (lf 3359063) (lf 130857722298476) (lf 43432789794823)) (node (lf 130304007577771) (lf 7822131135164449013776) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 7527055300772736909352) (lf 118210990497927) (lf 118210990497927)) (node (lf 123710025179345) (lf 8707745985290935238668) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 117108525703317) (lf 864780748853870616) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686289) (lf 6420178589958019465240) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114947140) (lf 8264961095818015064110) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 114358739402766) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 972878684850667668) (lf 89620801503262) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651826838) (lf 954849992890810398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771155) (lf 8265096218100487585864) (lf 134704738771155) (lf 134704738771155)) (node (lf 2007157) (lf 135251742343216) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335435) (lf 7852597305) (lf 127556637229126) (lf 1335435)) (node (lf 999903581552427150) (lf 1008898686447255592) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362543129) (lf 1008900885000749100) (lf 4362543129) (lf 4362543129)) (node (lf 47834326425623) (lf 6051171642093026263048) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 110512261243017) (lf 3506479) (lf 107763951239216) (lf 110512261243017)) (node (lf 57727649128457) (lf 112163272900684) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 680011) (lf 7231763265011608305676) (lf 680011) (lf 680011))) (node (node (lf 44531361898505) (lf 3309929) (lf 44531361898505) (lf 44531361898505)) (node (lf 25841409253391) (lf 7084333429808762830864) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 6641611587432091074604) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 8559964868217642598414) (lf 1925315) (lf 1925315))) (node (node (lf 87421443301523) (lf 107213927710764) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593337380) (lf 6715398552731947221016) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929465414) (lf 7527136372163099492404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941739) (lf 91269531746326) (lf 1941739) (lf 1941739)))) (node (node (node (lf 11074084997) (lf 135255903944894) (lf 134155988795496) (lf 11074084997)) (node (lf 95119098552453) (lf 1008913530458210348) (lf 95119098552453) (lf 95119098552453)) (node (lf 833265998702641304) (lf 963869286773473332) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116164759) (lf 101164197019656) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 9887652990688889487364) (lf 3350935) (lf 7674737355146901635140) (lf 9887652990688889487364)) (node (lf 128105521225897) (lf 6641512492847125954576) (lf 128105521225897) (lf 128105521225897)) (node (lf 614467) (lf 7527091324072197799966) (lf 614467) (lf 614467)) (node (lf 15101304989) (lf 107761535320076) (lf 15101304989) (lf 15101304989))) (node (node (lf 97316510998665) (lf 85771571191824) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959783715651726) (lf 7379562399781945344016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119310502125705) (lf 7527091331768779194412) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 8707601871202370748430) (lf 15638241445) (lf 15638241445))) (node (node (lf 7895918115861830975622) (lf 112161126056012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 8264961083723387158552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027432137) (lf 7896071254737473241142) (lf 14027432137) (lf 14027432137)) (node (lf 1958123) (lf 96768029491236) (lf 1958123) (lf 1958123)))) (node (node (node (lf 4764917767) (lf 3457297) (lf 7231952429390097743908) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 878307492533633076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104466222563498) (lf 109961632399432) (lf 104466222563498) (lf 104466222563498)) (node (lf 5973401673) (lf 7231916385199915925512) (lf 5973401673) (lf 5973401673))) (node (node (lf 7526974222789667537028) (lf 3440973) (lf 8707836089169320017990) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 954848892573876240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 963857187447881758) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321375) (lf 7305658327697637818380) (lf 15101321375) (lf 15101321375))) (node (node (lf 1220629) (lf 85772108062744) (lf 1220629) (lf 1220629)) (node (lf 97318524526737) (lf 711654513232298008) (lf 97318524526737) (lf 97318524526737)) (node (lf 8560262142083443753096) (lf 1008900880974069804) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 7305739393590442262542) (lf 6912794663) (lf 6912794663))) (node (node (lf 10330573028832560971784) (lf 783715955963707422) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802505339063) (lf 7896161310237346398232) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929188018558074372242) (lf 7822338327135587500096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130857723298000) (lf 130853024677926) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 22541666230281) (lf 3260709) (lf 8781587019075087368230) (lf 22541666230281)) (node (lf 31338833174565) (lf 105564055650368) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592311) (lf 6715371534432717832222) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509721) (lf 7969930263337716285448) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 87420906365063) (lf 3490135) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915728511117) (lf 6420223621556246741008) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466154191170060422) (lf 8264925063722461151272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958095064) (lf 7969930265536739541004) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 99516339626117) (lf 918823944382414872) (lf 99516339626117) (lf 99516339626117)) (node (lf 7084346957107568115856) (lf 7526983234382605828120) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 114912724082885) (lf 7822284274044454305838) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241449) (lf 118756785979406) (lf 15638241449) (lf 15638241449))) (node (node (lf 103914386137229) (lf 963857187447791646) (lf 103914386137229) (lf 103914386137229)) (node (lf 31339772813353) (lf 783718704608559144) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510599237781) (lf 1008918473160114252) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443547861) (lf 114361557975096) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 7158066364012550996100) (lf 1693418338057388088) (lf 118761215164496) (lf 7158066364012550996100)) (node (lf 1368227) (lf 810742501865848876) (lf 1368227) (lf 1368227)) (node (lf 101717107974313) (lf 900815593455288366) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151126) (lf 7305550239107557474312) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 7379454317793767399558) (lf 3424565) (lf 114361021104176) (lf 7379454317793767399558)) (node (lf 101716168335525) (lf 1008918473160097859) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187619047702576) (lf 7379481342685233922078) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810635) (lf 8707502790911056789516) (lf 1810635) (lf 1810635))) (node (node (lf 44533509398541) (lf 3285391) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957943850287122169870) (lf 7895990169053459496976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933703852041) (lf 7822203208151649861676) (lf 48933703852041) (lf 48933703852041)) (node (lf 1597603) (lf 101164599672846) (lf 1597603) (lf 1597603))) (node (node (lf 100615985504407) (lf 98966986522676) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740181) (lf 7822203197156533583896) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364644899552838074382) (lf 8265006135112823734324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726061) (lf 108861718052886) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 1949806) (lf 13221601413)) (node (lf 125905424130181) (lf 864786796906020910) (lf 125905424130181) (lf 125905424130181)) (node (lf 499763) (lf 918834390011314230) (lf 499763) (lf 499763)) (node (lf 8191327264458147414166) (lf 118756383326216) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 95118293049483) (lf 3473729) (lf 7969930296323065118788) (lf 95118293049483)) (node (lf 8560118009301034123428) (lf 684626313432203280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663171) (lf 7379562407478526738462) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 127552744914956) (lf 1810637) (lf 1810637))) (node (node (lf 936828446616682632) (lf 783715955024183312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 26941189365801) (lf 7896071233846752313360) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912455598217) (lf 7527136367765052981292) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 7305658328797149446158) (lf 16443547845) (lf 16443547845))) (node (node (lf 1253401) (lf 13087506510) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 7822284261949826400280) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 918834384776822838) (lf 15101206729) (lf 15101206729)) (node (lf 1958063) (lf 118758262374436) (lf 1958063) (lf 1958063)))) (node (node (node (lf 11208302727) (lf 3162391) (lf 118758262374436) (lf 11208302727)) (node (lf 96218610196615) (lf 1008905279020490804) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094074925) (lf 112160655654988) (lf 4094074925) (lf 4094074925)) (node (lf 6510288981) (lf 8560081958509419560968) (lf 6510288981) (lf 6510288981))) (node (node (lf 7527046286980976582788) (lf 3359055) (lf 8560262142076933308496) (lf 7527046286980976582788)) (node (lf 59926672416781) (lf 6346391609265000529936) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 8265105202209998159902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 6789194529629104635916) (lf 1843297) (lf 1843297))) (node (node (lf 83418980840614172431630340) (lf 756694357796782104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702697) (lf 819740904289386520) (lf 11879702697) (lf 11879702697)) (node (lf 15772246155) (lf 6715425586424339398702) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 7969876223440722624526) (lf 16577847527) (lf 16577847527))) (node (node (lf 101715094462601) (lf 819741998096760862) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 774706007795662878) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 963875879145553984) (lf 64327135043605) (lf 64327135043605)) (node (lf 130857454665904) (lf 107763951239216) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 79791760605864921497911300) (lf 3260711) (lf 8707908129171172032550) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 954868679756505152) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309023) (lf 7822176178857304195102) (lf 4228309023) (lf 4228309023)) (node (lf 119311307448473) (lf 8707836055084459556872) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 96217938911367) (lf 3440987) (lf 96217938911367) (lf 96217938911367)) (node (lf 6936768500368374268044) (lf 6420241635954756255760) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 8264961092519480180776) (lf 48933166964805) (lf 48933166964805)) (node (lf 876645) (lf 8781623033578455236620) (lf 876645) (lf 876645))) (node (node (lf 7822122132367603810436) (lf 963853888912908312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 6641584554839210524696) (lf 12148170899) (lf 12148170899)) (node (lf 114912724033677) (lf 7822338317239982850094) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 82473304375316) (lf 16040960235) (lf 16040960235))) (node (node (lf 120958896808076) (lf 878296496611885096) (lf 120958896808076) (lf 120958896808076)) (node (lf 35737953558553) (lf 92369446354984) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510330671253) (lf 1008923970718318670) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 130854232637496) (lf 2023543) (lf 2023543)))))))
set_option maxRecDepth 524288 in
private def p30156 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21321f7c76500c213da1f6c3ed08a20fba8fdc033025a47428fcc003036d13c625e84f0a3ef0aec2a5809e8777019c27a43b7877611341db46f58d621b4c37a48ef80da23ba8fac16f0d7a181a8f9c69b23e3123c41941bd8066026400680d8837306f400781b8a3df47bc8f88fc1051a3fea8f8c29105323ee28f7ce411c6e0a3c7185041a0823f1c1c98f8ea3db087401e8244a3d711ec3658860a3d3106420a8ba6a3cf052c0be51e58d6a16fc37c51e3889620d2447c923111d4786164831ea3bf1d0c12651dd87ca0f7415f45f38be61a9a8edc0a501a9476622583d78dae08521e8c3d707a2115a8ebc48b07cd475660b80b518c908be10c802905c208ba8e9c0a50201474605280d8a39f1f8c3fe42718ece09c28e6c105059a029418351cb88c6472624484aca38f114c41946fd889e114c1b284ac8df71bf434d86fa915324a445451c586020c2416680d6a387029406b51c18b9e1fb28dfc0a5020546f611082cd003d0f0e1e18258a377121425351b980221c828dbc75709d312d42744873804a21ca8dac21f0ec61c82424c87b109146ce0a986290bad21ce10c850904f20134117807f10e624be497884aa36317b435351af90f6244a474c92911d146b625d85410072137a8d5c7210fd21a9a8d4c405082e36c28d3c4790935249e48386e6907f20fc49344c989661322753c02900623a9a466c92d1199468e8d191a71fa609d47e051a7851646961408fb4a3473edc8d0cfe704f63f228cfc219045d467602e809aa33712cc3928513099146663f286a6a32f0b2c0558100a32b465408f81111e49465674881191d75464e3fd8828a3231254109518f8ab21ab42b8518d83421b6c10b40df8dba125441a40db81b6001406f518b8b66049a888c48d2221218643086e6a30b1ae42678584a2f31b644058832a2af20c41ed8338a04f11fc0c582089fdf1204078820a9fa31fdc3f98720923f1ba4430c49f107b243448788c09077122436a88330ebe119c35a882b0efe0612409c6d50ed3122441a44f98c3e12c68a78868895f1afc4154185905220ac3f187390e4106060c0800703090286258844b095d027e0508003013d13ce02184da864f212c000883d10750a9e3c2856080eb01ac03a41099252218203ac4bd0c761d9427c4073892620da025c73509b10126025804d009e0124023811b00e63c8c7cf8fe11f9a0c9c10f9185202e01d43b3901b10263fd415183d904d101d68c29017043e3fbc1388ff507ca204c80d407382360434025804d0092011c25e80731e163e5c7cc83270ed2042427c91570db612341094073823604740268049008e01cc7f18f251f9e0c9c3b4918522ae3fbc81083e51fee204c8134073823601cc0388075021a01340248047123e13cc3b48fd11fde0a9c8c6918522f23ca2153c7691fde3f4419382a722f33c9c40d8f1e9fdf087c8c54fd1897a45e248fc4bd1f921da47f742a7843e1da41938f290a620a9c48f8fd0a31b455c3b484bd021206cc27c518b85460f64137491f923e09ba8c4c48f1061461e2fe86848c5f18bc27b5185843e1d74153826ca2fb0e1422b4fd98d7216227e8c4bd0a621d6c27b4b8386fa0fa248fc1a7170522be48f88ae89e7011c2798fd91fa113ce25e84f29fb3011c8be8fd3097a461427c87651fb14616023917d1fa618ec7ecc8111fb13fbe8be917309f23f9c297863b1fca20447f751838e86011426e48cb9206232a8c0c92f10e545fe3f1880c89e718c429784f2a2fb14c48bdc75b22e545e6318852f09ed45de0568102a2eb12f42795173897a13d28b5c4bd22d5211643786e9108a24428b2c6cb0da2355a432d16510c945c62cc916f908221aa8b6c2710ec61d9c41b516b8ed213d28b4c21f04e1459e0a581b4a1f31adc87c5165926624128b1c17902d2007a8b0c16502e6007a8afc2cb066d128e35e84a2a2bb1ae4302515b897a13e28acc4bd0ed213e28abc21f0ed209c28aac4650959249623384ac91bf24cc46f485d923e217248dc9251235228e42288a2a2a711b44155151925e2322477c76904dd238e49988ee90832104471488b9262222a47bc90f11ed453e41f88f2a29b1b048a5c46503fd43ee36090faa29306840f950378d8640da8a3c8c9125e245281bc47303fd20661658332902b206440a88171ff120667fd8819205540be800902f103640da8a2c42f094d450e110822308ad45061658304a27f11c43d7882ca27b016c04e8005020544ee23b9112a273038489bc84110ae049a42cc8c1024e210e4218858a26b10d47ee5133846a11a417f5131873244be45d889d92622272896c4bf09821a9a895c3fb22530dec1cc51278c9e17242f251258b92187a891c39d223d44861be911f859611a422b511d82ae074a88dc3dd106d4466235816d03f9211e42388ef0c3d445e0ff81fb08d6060a88ac31f088e0f2a889c37b079544460cf8212a21f1cfc26f510d90e221ee496887aa217039c78e4107820e003408448c3908a230a44cc845113144262138087034607ca44ac9231129224e4998892a20f052c00f51058b9a181a881c8b9220324cc432486d921e21b287fc461094d43f62348300a1f7034c87cc46f03fd43de36486e8894705bc0fe44a1894610f425050f58d9611ec10450f3812e07d2376c55b0b051bae376868d0dd543c61ff84770941) (ReplayFast.packedGroup 6 0x91a953c6b722954a9635b81fe80d701ac8ba52a389061094255518b816a039c1a1820b23164a8642b886a957f2afc55a80f11561451e29c9146a20f018c883529f8eae095a913c7fd06fa489a3c3c78708ad48960329224a53b1d3494dc7270edd4a6636a8832a52f019c890492d80ca24b23a1c03d049108b61c7822c8c571d0c31552958006092a949c7e707114a463a1804509c14a3e05482a6a51b1d2c287802525171c9c17b47878f0e0b5a944c7150e0a1ff2943c2ad074e092a315c04509bd00860108747023a0bde17b807e8c4f18ac31386a682bf057c11849178bf613ca274c7470b1e13a229ec7350a7a23ea486c043122d23ee01f890c90bb15cc46c88fa8c8b1d4432245318eb614c22adc55b0f11057e42e815e8a6314c41dd528585d6115a8cec1e12339498693084c8a50700bc1c78230a50323a434c527f8e82092a93ec69b0c8149ee3819172a4f311a48a052778336055293ac199237949ce2ee84caa4c3454493052718b4a2afa937c26f04da092c45b8248a4db1d0c125526b88a60c12934c0390a7e0272933c7430491499602e81df0131498e01b8244a4c324543b742a580be0a9404c48ef80c214e404e487780c223ba42ec85d10ed497e01c8543013949760b6846b0b1b1b040fe45878b0e1a7c2c646358eae016443d863504ad489619790458ec645a2496c32f125917de82990448be317dc2f8405780ae489292dc425094d0bc617887838f06492a92cc6e724af22cc483525586fa0ec2929c385238149461698720a49f1804270524d8f0e492e05382d691ff09f447f5249890e12b2923c48f08ad491645b8438a4871ad441243cf879e06ea900c46f040113a690084e8a483125491fc6dd042948f60e68fbea08b00ac822523b8622095a91cc039246f1cd426e521b8eb21dea8d6c46503f9466e243820ea0b30aac02f809c852b0a5482c90470502413a8c7c6c103f545b636e8210a2b31b5c10849178c02245a8abc06122e9451e03081c4a2773c640898eaea0a7451c9144bc98ca619ac5e450498ec213da822c569233540be39d84dc926702e400f49318d6e07ea14ac29520a609f48244295850a0a54822492d8ec609b20e2c75b09ed06560e28194925344b48ac4923891e455a487c21f22d9205640a902e921b12ec91b462d83d218b2480c4bb235923fe02c921a907720ec40948c58b4a463a119c219046508b610c822c8463086411844cd8966133212dc3f52275086e10d825a84a7086c12944eb896a13aa12bc21b04ad095610d8254915b2314456486f918a21ba431c8c510c5216e462885a91fb243c48648db921e236a46cc92311b1234e49188d2910f248c44348579246215a468c92911a1227e494889e910b24a444248b3926222ca41cc9311071235649888d4916b24cc45a48a592662292000c92d00011a6647f869891f7240434c48b591f61a62459c8fd0d31112645a8448907322cc22440019072000237ac66f0de947de0f591f6a40b016490243ef897a0fba1ddc4bd0775477e10e91de845f1cac11751b3898246ca8dbc059236d478e36a91e29d4f00b475342a7897e0a9a7f7c6d11fdd13ce25d84f2809712ec02542d784420b5a136c21f04d909ae10f826a8ac312fc2b0424d843a0932125c21d0495091e10e8246849308741244269843e09a226dc4bb09b5138625d84e089ef12f427b438984460e222ebc4c10bad091610e824489bb12ec26e44d989761362490c76512410bbe11082eea2f3123c8bc51838976460a89fc6bf227d48de2bf84dca46b115422983e88613065c00f43038606113c18452338a5a45ca918c06122b548be03091218ec245ca317c73b0c5d22de2459120910322dc44043cd879a115a8d7d1af0edd48b604c800502094806900876e87b7087c1ed522b920e239e49888e6a44b12d49125159a3321a9c0a985d68bff01b48ac45f38bfe17ca265c4b30995096610d8258a4531c943b742ef8f060bba913c46d08ad09c6034821f07ca09c2912c61309d5191610d864491e71a64479892911fd488e05486a6a443019c8ad43db8ece0f6a90fc8c9010114d631c85348be317c43534921897a01ac31d84f68f231ae430344f5897a018427a472985be1ca42b687908f6b1ed444088b71241487636a86f8916324cc4588448a4370f0490248ef897a1d6c29c84f48c1b087c47746098c121a7430644df8976137a90cc6bd03f5482e24183e7089a129a42fc5432415065601785dd0292132c0ca88c7125a217a90bc3dd037518be25d803f0c5d48561d485fd0ff90e7e1d1839f08ad1e463be8790a4271fac22b52118f96037a907c3cf08ad18d618581048c5f160426e45358c6a1a9a191c4bd0eb214d431742ef86460bbc05582d683b7076c21b43e38fce115a1f0c3e107c6115a137c21f04dd48363ad852b24171cd43bd4755814a04bc08243c3843601343aa83c2a413124c22b43db87b609ba903c4b3004e132a497c2d308ad232649788c8a40b086c3ab8258a407125436e88328ea712d43a9861109d5246624a884f8dba084a17bc84f116e24643b742ed85ee0bb422b462d8bfa0ea40c146298c5a18a43535201919a244a322c31304ad190e32186a10c8945ae036916aa3ff19cc8fec5cd0c8146b63f1873f0e41443e39f85f92359245e25d910e9207245c040884d9206)) (q (ReplayFast.packedGroup 6 0x2032a15c5770d4d50a624393aea837124ca0d5345a68a0b8aa13c6d70cfa1bdaa12d1830c5e0bfaa11c1ff27860362a10c1fd03fe02948b1541f84ba475a8f8c6d523e11ace35985bb0de5507622e834f093143e623790f8a83709843de8818a833105c25044f989f20822a0bc45308960d9c180541584164a8409454138d9e0634104541186d612b2a07c64b22494aae24592aaa81b067c24683e6a813115422682350601034e24480d31ba61ad42448495197e124c6b88dcd1fde21ac42088570da2041c0698dd30daa2cdc073848f1b62112c37b86f90b424d1c6e585590b36500ca04812706263c6c1388f0b0326062c6e886771771502605881ff1891034ea048495091232fc23a84931ae22cdc07386cb04164404482886b10ae1b7c22581071b9a034c2d6940b0b8a3c92a05c6c103fd50262448c48a80f1ebc25740d38162374c59b8d711b9a16b409383431a7a034c6e586ad0dd1501624987bf1061500e3688833105e11d43d8916f04150efe2238477077e1262224c47706820b2424c8449077f0efc18d48f58d9a172447a861c829b0534949524f8086493a8d7cf331e7609e470d44e980b213a212bd1af04ad5006018872f233d46e600991b8a5071cbc94153ff9596056c55753fd82b608c29fdc1d901314a1e3a0928682bf1cb41c9815ea7f300ec06a4751827200cc04e407f84f201fa2fbc7510a2609ec2fb53f78d0219dc27853f5821a041a9f9c06502154fc67f793efa2061272010c5210e4e0a4401053ed89324fae44788be8acb159445a53dd8e7600e429f93dca7d310b415e53bd80824ef29f3c00b0e414a36027928ca7cb1dfc8da53e3897612f42a953e184820bfa9efc73b0a764f762be84dc839f0a0c0e78080a7b7443411742f7809e1c8c14b850f0e960bda9ecc6cb27414f5e3ae826ca7ab02543bc85509093212403f53d388f61272295c52d0a560b029e8c18d040d464e35d846d23254f3e12e842705894f3639d87390c054f2e45488bca7931e1435353c78442087c19853c58d7a02b435353c3a06e00ec9be53c1835606c400f44ed8b6e1e9435f85cd0ce2133c27686030dda3f429dfc5cd0ce218129dec3af27254eee1688336a7731ab499153b78f421e5c39053b58fea1fe439053b3891a1b6c0d98212a7631c3c38187fc91eb166442088f4a75f1b6c0d08212a75b12340d7820ea7571e942c553a981d216b410593a790ca1baa9d2c6eb2747049c42dc85b122113b63b884ed0a994e8610582e990ca1b9a172c2e908820b929cfc35f27394e1e3399386a1a3430473c850321a14e7612e8334a7371e042b04085810a0d740a2539988e620a29cbc5c90ca217929c8d28f0d4d4df6361937ca0c311741a093909c97392c830828720954e560488373028d4cc63619330a7271d0412643398d864462131c42704c60af219ac33908a60cd29adc46b26b54e4616482e6a71f1e942c1538d84ba0fb29c5c7bf27094e2635b921ca6c3202c9b04d8f881610046c7538782de181291ac25d246a0cca973c40b25cd4e162498834a7071adc88c5381819640da9bfc6b524394df623981fca6f71ad498b537991b221aa9bbc48926c94dd61bd820ca6e71ad441553718ece09aa9b7c46723914db61b891c8a6d717540aa533f885e4cfa9b4c46725454d9e233882aa6cb118421584aaa6c701941345361834e0faa9afc6d90ed14d7622f8227081e0e6a9adc16d03f1226618f88990b354d663f485d6a6af118425553558d6e119440991c90f9a48729a9c7b110254d3e9a7831ea6a31cf412348a79072229c1e3534f90da225a9a6c25106354d2e232934986ea47229a3c5bb0d66487295dc6b1257515ce2b986950dc54d162238396a6870974199534191260c7a99fc37101414cf6355865f0dc54cee12393398e821cf441653378f4a12ba99ac48506c212b2999c65f0bc94cc6239882aa65f11cc251532d88ba4c7c45d849b088a110c995c2e707324ca644f888ca63f222c44e931ea64f110c1cc532582ae178a991c5590ae54c862e4864f0c3d4c7e173844707314c762fe8686a6371adc98b5319900a20243cdc7a30f361c8298bc5c324394c5620391a6a4b7120c92d53138846129a988c36d01414c3e24484a6a6170314985530d846a0ec2985c0bb003d4c263518588a60f200412d53058d6a4c02981c0cd028d15be2ac856ea1f31adc87c53018daa1bda97ec47125f943e687c81fd007602fc0b0801e841b11fc3678193100208341e592ff915221a297ec6b525b14bee39f84dca5f31d8c13552bd8daa4af297bc7bf09260ccc0328336a5eb230c49552f388c60db425652f18912118c25692efa06e1b0c17c882aa5db08d41d952eb8b9a18fa974c0c9206d4b9e3f8881c879309441e452e58b861bea971c6d30cee1bda970c08302154b7e2ac859aa5bb05d41da52db88c60db48e452d98f4e20aa8b7d16f0b354b5e36b9110a5ab194c37552d38eca13c2968c82b0f1615ca967c6d1032613948b8820ca59b173430152cb82f607f2964c48909554b1e2f786a6a58b1adc8d652c3831e0f2a960c37b11614aee36992baa57f19f495ec6b10ded4aee33786f6a57303ec19b52b78eba09aa44cc89911c94ad63b284f4a5671d0412352b18ac21a9a957c0c903fd43fe241841d21fd4ab60208244a557097419852a98e6e) (ReplayFast.packedGroup 6 0xbfaa89c4690959535e234845729ae05c48de52f9a5f24dc4418551184ce0ccaa87c05f04dd54362018fcaaa170d9405055099dc639740878f4eaa0f003406b504580be4112892c651224954160c583caaa071ec418f5501a37a0c02a29c0790cda075a744c6bd28a53936726827b1d1153fe2d58128a9fb11dc1ff849ca9f710e480154f9806a0ec2a38d4b328e12e165c2841307fe33fa5c2cbb707fa2e12a7bd4bf28e1243e36e8495121d052e1bf814b0761445636e80df2406084c10a87b10ffe061c0709114a9eb202c41b547586be09843b9947506691e561d383008f27117460b46ff8f2a1bfc3c954cf8f4e533a3ccc4410931156e3cc855aa9e708d41b48302a9e31f0403954ef8f160b9aa6fc7a9060552de36c880ca90f03a489b5475a3f60b12891c3392245515e9f59060a89344b40c252b789261f04199876728a946e63fd9456a247448c21091b909161efca029385100a202434d846d1056450c4e793b6a31b03a47485123a9de4634216912307e61efca72938529261a6ca7888b91176440446a94b708da4cdc8c9882b18de51243c580b50d5e4c8c6355123821a448a8c6d4ef085a0434a31918d06ee0434236933701b64754759518da9de10b4234810d0f4e209c1d3918d1806311c61494df04a2041ca4392b71e3546e6a77837d237211b40869475091e067c06f845722da52663db945aa37353bc1be810d08d21e9c99b882b104e53cc3fa87f923721a6c234848f23e620d48a187b728a251c420a8a18a373067ca06848d08ae0fac3b382cf237209b2899c10d06b20b2ca7287bf29324bdc899915ea9e711b41b482350f4e4714a0481710761510ea3894f101be1ec4a2154f1a83a305aa21c8b9112630a46359443182d51c60869470a31b11a4086849501be480c8a187b70f761e9c41387f50ff24632a77d4ef188d510e1649442a9df100480154ed8f621ffca2a41e383c6084a891c3590f7e53b4891915ea9db12441ac82cb0f7e4bdca2a83db103153ae23d9458a9d306942778642a96f325c8b294b6a9cf088ca50549986b20b2c24987bf280a52643b38818a9cb1efc06f54e384ce2062855c56d21554c2634d930886130b3c22b419d833a0c22a70c05b0139537e5f980e7185153762729012a9b71ffc90154d9892a038491f54d788d2115c1d88241237944de89b886a8c4b535427286970c4953562d594d389ca1662a68c1071e3951f6452889304a20ff4a3e51f58ce617348fa429d80f61db414e54cf86d25022a66c4810415447e1bf911ea94b03fca52544b81ce1204a2554cb9e3e4d8c7e55471820e51c478f547d8792111c18d518d901a51f48c654c9899e4efaa63c215014a51aaa62c6dd2221530e0b38177003d512666a8df70da25122a60c6d1204d52fe20b8401176d52f63f7881ca977440c24f54b988f6105c9f79412a8933354a248df6a96f325ca248d56a96b440c10554b3882a105c5c25133a37e44caa58d3c1042552be2ae946a921f243c032923ea95b09441fe906ca957100465e54a988aa113c92854a797b6064c5be54a581fa007aa51cbb71b92063465e438187021fb2a50c37f003d4d3e7f78481269d51464049450a93f48c4001803922b61552a4ec351069e33a2a4dc84311815266199948f066d525e8108fbd04f63f3aa4acf1b1e3209ec7945251a286494422b549388f611dc65e549186920d3c691511ba236084aa40c4792901512623d9448a91f0194137548d83fe07f401d91d0a91735ec68483471e3a34246bd8db926c6522612883471f913d2e2b68f4aa90f3c64794829104f63854a2e8f1aa90b46547598fe302263c72a41d19723a644caa40c4771add51fe08e8eb2a8fb46e439080190209457e249915ea247041c24982cb22464bdc8df547b8702115a408cf291e5e2044793547983260812a3bc7070e062032a3ac10728e23cc21cec469073951ce034890ea8e351c46c380e9194d51c607380eb19b151be9f79026a8db0b34082546b842608540318104a8d3440c24c51cd80b64732a33c03f09c1519600a81baa8c70d441a48cf6a8c3016c8b6545f9c6a51747e452318aae48c42a6545d80be09a2891c2cb08d2448c17f545b81560b5aa2cc0e90da2082aa2bc4cf0cfe18221cec301073a115aa2ac6dd092a20daa29c17b040151464028720a89f1de416154218d7a5082991c5a726455136118910d04b11f6e3df877906be1f6aa25c6cf04155126074820aa88f230c24f5445891a115aa21c0eb063d4b2e23592caa883064c3678208877311a411a836928120ee211ec23d058d50fe1af87b90fb150f618f8893117150ee23581fca87308d4163543785960c023dcc7b90f7a1c82967c47f259d462e240918aa85b50a4a16542b8d7e50aa274c50709d14ea636493a8839f01340e753338d564ccaa1ac4872821503e363940ea6c3123c9b04263810e098a9c3c5cd270d021607c8084a77316949dc53d18d9e4f429d5c6bf27554bbe23892eea5db11a4976422d805a08b2946c291251949ce0179272879f05441e74bc98cd22f2291dc0512475506e1a9941aa53f016494f543388ce4b22957c46f255d4b2e35e92caa863121c1eb542f88ca128a0a6c3a10299493e39f924ea4cf0114933537388ce4dca9ccc6c3273148e62a19238a3bf01148ef542d8dba037c90191110ebe))) (q (q (ReplayFast.packedGroup 6 0x37aa5fd4bf29f15436235816d0e024d6aa83d5070cda199c6f7550797b2198c5e5550188c24cd41d054bfa97e545aa7cd4bf1b713dde0748f76a9ef5274a458d46a9e7063c0c58cde8e2b1c54386880ca9af19c42e6915d899e4572495c8ad1255522e1a68d08a8af4e1441886d90ece20329e3c103278d1ae61308334835f173433886b9099e180a0d4c1af0352007a72dc47f28b11d8e19b83310ec609ba1d0c14b0742043472d8ee0a6f3000c08252c38dba51aa770d03708da052c99b91d51d91396e23683b9266e036a1dcc3b92731386e72d8e1b021e045c7704e018cce38028e6d45715391e76361933129121dfc06f44af8d7e12bc3ce9488a247473404d4aa190024b0a317c5cd0c16181c338862e953b117424f424fa202224c102831b030e093c1f3491b90d204240e94783a7661a123a1ca9d1542007a380d4d70e860ec21d0c91b26621b0c23587970e02522c9bc9123123611ac9cc933102964df481b83a10f06115c24794f6a6f3246c998879708d64cdc3c591930d86522c0a58a871af6351c6f28ddb29121abc05a8cc91bc23fbc9bc9322a9af0ec43a083b4a9a34fac173549191aa239c2b886970bc151161be9444a8875244a218d7aa967055c9be548b923611ac96453ad8d9e19449d6547181624532a2fc2bf058e017c8b4545d8f06115a950d2a102454dc635f9370a8870d241a18d46a6e31e9441652ef80c606d2922c2c905c548b602d80989237052c48d8c531852448ca48847916d6105ca2151d3a3a6000c8ed51c5901a5152899c47d063d41be24091011126082c18f86c52a31187e40085c90c9e064c30f432786fa4d82040c32701013fb61b8930e9fd70a3c8374f0f8e721ccc3eb491b89124d5a43ac7b70ab51e569778ff08f1f105c4c24701892a450ca4446ff8dba44b227cc5a7078b03ac093414b8f4e4cc40a543b987524df20a5c7a709f244fc086814b046a11a41b483b9078a53ca27cc7a708d2501c27c45df90ea246c37f44f982961fe43fa810d046a11a41b494f30602471411082cf001600cc9da8773058246d43ec43c58076471217cc8010b9208ce36784f88297052c11982f90f4e0f1217cc46926fa0ea417c43c588d2209c3ca814b078a1fe421c837d08d220ac24791f322860c244e79450878b1e541ced12318a508ce119839d02961e5492242338f4e08ca1d3ce950066541a119c14b08d208cc361937d075220b2119c79528c60e740a583f308d20f14119882d1fda1aec25088bd0212300c6378b6b0cce01dc7f28e3503ae1a2c2a085df1fbd08ce3ca946302960e7421c83bd1fd211a416c838b021a0ea43fa87f9074e3e147db802d0e5608cc438887510f6246c7f48fb70e560c04167830305b21bfc3c785630e021df48e28feb001600cc8da8e351f9209e40268258878b1e54629439d8f4e1e54891814b08420e746bd945f29150e7616584930739052e0a5835907890be6361903705f220b2726c47f28290f160a5879508d20b641c587a7078a3934916837d08ae0bb478782eb076610647fe91331d6948b6726879520062e165c2945d1a1144ce7dc80290e5608cc43a891b0dfe158c2b6924f1fe539363ca91230672314a1e2c495078938ce13d8fca878b1e541e29471021a34245e18d7b1c6633221e2c795224634246bd8e4d19920f14246922d1b7139363ca91231af6039c2478d7b1a124dc46dc48b780b6017c198414b829622dc899814b8f2a518c726814b1fba448ca595489a406037c36e875f289139363ca94631fba393420cd4b31a1210645e14e4d8f2a518c7ee8e4d091a04348918d7b1992039ca684e4d9c9a448c5c24e4da8c634246bd8db91c9a5222a31d4631a120d1c6bd479586da1e54a8954cb9cc241c413c90548f2b50cc22987a708d21e544135483801600740bf5461890e12aa787c4691e1d51762018419176d1eb623487f90f5a209a9b8c2510806532a1e2cd09049e35ec2468db904d64dc49b1826928ba1d7403483c528bf03ac6f053ad8b9213e2737c5011cdd4a161be83e6a4eb01e433681d4a39b0174a3051978426018c10a51479f923c7418c8fea9d2b00cc04c4e1b9c363a5408e8f4c9cb7386c70381131cb53cbe3b9872087d7465c8e983048297052c23484a71af62a2c0868d09068e3f74726837d08ae3cbc1f5876704da01949d68f1d01ce3322797cfdd1c9a0df4034826d0eba3f9c14782991f6e38d4120927529f13936127826b28be1d7414c8fe6829711a42538d7b150e2a2c7268235057e052c6dc837d07d24bb43ac87e30e660c24390414b88d2129c6bd8e4d046a0afc15e810d02962f0c2028fdd1f960c441898f1f1ffe1f0c3bc805b29e6394e019809a829711a42538d7b1c9a08d415f82bd151604340468087012e374c7298cc92906039c78e8f1b1e3e0c4c1e08f2d1e161f0c0a595009ca735ec08693af1bce451c6f080eb0b56139479190130f9e4732726c469094e2a2c0868d09068e52247ee8fc91b720a0c1be83e71c6a0174a7c819929ad384e7268e52878b384ca6583c51e5d38ce073807708323c7c71b805b01320014080428d9c660a341418fb49c6738cc13b8e30a45b0944a864f1780b648b2787d2850761384e7098f0f05323c5aa7cc46900ba53e404c551b851e3ed2a7cc24129f154663d88834aa2f10145e155158066) (ReplayFast.packedGroup 6 0x3f54819827b1f8504060028003020117d62fa92c6a167515424a89210425232646481cea15742ac85955c7843e0af2ae2cfb905c23ff2a33c73b09b131de39d94668807100c20a840118ed553624788052a99570e08a81111c09570678f8ff702263ad2aded5bd2b82570c75d4bd78cd62f5aae1c10f1c79570608981171c0956fe4328208ab7b3c94748811d1c29540678e95011fc556ee36582e9041156e656195b7816a2faaadac47b29692f5e329865f17ad56ce1be9246874b07b41d281f2ab6318cc1094ce3ab42338aad7d5af1d76046c71e55af823e0484702547f9fc651fc71a55ad8ca6197c6f155ab89ee1c3e38785d6a50b068433c863e80cb018c0329284ab530d3c639559384ee3eda58dcb1b06822c22670c3431af12bd657a8ce0ab17440481354a188d633b68a194a108ad14a63b68528862b0c541888fd699c7322c64e834315cd3386670958b2b26338a670cd1919da0d3458b4af599c22bd2a5ec3f32979569e3b68820a7d308d49f455a5ab4e56941a4835118e9569e5708ae7068a2b72ad2cc9d068e31e2ad1c0cb28155686ad08c8506922b7aad0c341069e2b82828cee305c24142acfc6cb08f6567637488650415566e63c8c8b069a2b9aac8c66b2b2156669f7820aab2f12049ec440398f2100c65955958cd2197c6e743c988fa0f22ac9c33f06862be2ac8c65f177d4e86365847b27412bd657a8aff06962bda670c34f06920d44670558f86920d3c5c3558d8d8e186aa32c00d28c92bd61a0834515e9562e1a3833f16094abe35e92ae862f120418b55898e361c243fe44af892a12baa08c48908c65042a53d26726a247b42c35249890612b21e3c6bb1fa220a20a8c15124910c5e88088a51162081418b83c6a55b47b495681f8a6534ca41ca54a3a94e528aac3c465239151263619448aac310140ea53878d7a4e1aa79c6bd03fd4b2623292c8a5df46ac97754a7a9e6529a3c3c01507061e1a8ead1d519fe33ec1fa8d08aa6b125423991430f3905ae067816b03f10bb61ee843484b754d4ab08d9e83b711dc12d4151a4061194a3084950dba084c1ee924101be054422b832d06ca0bb40ed81f8a7cf3acc71a810f1e3949fe93f824b0e7a209a9bcc00526f14a1e0028003020546ae00a800f02013b9689691aa9dab473c41947e7843a1f9c943874127cd0e261c484569c0f3b5470382871dc905460a895848ca336b45d686511b5d56163f58388a5ff11fc97f5583844e3422a85c42f2a1552660cc9498a6af10a49ab54b18db652c2380c42b02da4d6c9b284510e0156060739414aaff3f1cabed2b326a2209aabdc0b1206d55e61138fb6aac3125cab0557788b60e62abac45b08ba34c2ab9cd6907ea35ba9ddd0372786508c8e893baaae3056c1cc5519aa32394aab7c30d078d55b63ff881ca95f1a8ca57539782b64e5aab5c2c908be20e2924c465249154161bd83f92a0955a621780a0aacf001400a8182aacb4df49e18182a8bb4cc49cc8473090e518481b937d095a108c0a6835b06ca5172ab1c483084612aaa03c471280d5586a9a84171759557e1fa9468a78f005c00893c6aabb102c2139002aab711c422b55598816128212dc3f504b5555e39f87fc9e5f1ddc7975555802e004408055539002193c40e479f892a450c3cf882aaaa300540078104923b220448e548987f20f2a3cfc79f29114b0623e92c0a3ff202c8ff554f8f4e0e84413552baa9e54ac6cf554f88160fec6dc554d870a0fa2aa5c37b072d55261a9825d09162062aa3c5330135551679881151c8d0e1e1c38456aa87005400380d6815702ac182554182b631baa9fc21d043e0afaa9ec5590b4e166aa9dc03301ad45162439144aa731e944125537831a074a42cc8590941545e3df8332a75712ec25f9517275553de15f94f7058954d62058411178554ce07493d0895f450c257536d88ce4db2a98c40b283953d624794f4a627120c989552f8fe20e62a96c64f25cd54ae2008d92aa53102c24c5527a5561154a0f552588161272a4cc383283d0cb61969498aa43108c05054f7806e4e4a905c19f24150f7e1ef8330a96f0e0c22b43218e6e092a18ec321088a0c72a3ac7370605096ea3a825aa91f1d74a475475a7961262a20c477093949b623f9440808b011493652ff83261b3c1e592ff041146ee1b091baa3ab47546c984071b7147561fb83fd1b3d24be003800f01310e861828301007a49fa1cec0170012035a0a5c10d02960e84236839d06fa122c8ea86c326fa115c1689423125e0ea49b8492f829611b48ea83a1073a122c1be845705a224bc8a194b7283e0974a3a83e926fa059c9e183390d8611b49cc93bd29ee2a2c3c79002a9ef061400f875900ba0b0aa5bc14b08da475481b8339286653dc20c95249c6738cc7fd547586b643fa8eac14b08da4cdc8ea810d1dc3036c76443b988da0ee4255439d9dc254841ce846d0742052c3df940507724e6499b93850fea51d4a5b5501822e38d21ced501073a11b40a594f7170a548421c95259fba4f0c0869331266e1f4c0de91d11fee38dc08b8f1eaa4712141b08924873b0ce49bb839caa43052c08680db2a3f11b499b4ef79ed63bdc0878e76aa3b0cdc1998065237d5466006800301b1545e00c800b01a9544e23687fb0d7620b2a7cd241092253e4256511b8dba1efc88d54f98656)) (q (ReplayFast.packedGroup 6 0x26c4968f010de218d2496d27300ae3aa40ec8eac8c6b016c3a580590ede095c489830b0c6a041c002919d0426112c415460780b60a5c49642f785ba467a14bd1830072137426d9269052e026c39f86b1057e0794a58860680a70a7c2df922f0b8616ec06d804f0f8a0bdc029492d9dea140477842f7a45e3bd4280850b1d6e00e426e84db0e0a1ac478086ef052e17b4353800d0ac1014e2e185bb01b616fc029872715f60bdc4968e9e95f73b6c496c2dd1819014e2dd85bf00a63b6c74f8ed105ee460c3928eee80a71c8c0298ed71d320bde02882f680a73a8439180531dba0bde140831104ad0a7e2df922f0b8616ec06d804f0f8a0bdc14f8ed301b6303416e8f04853f0a7c2858ef4853f3bd4280829f1e01243616e8ece85ef017c01b82a101390a7e14f80391de10a7e02f809b0cfa136c77842978072026c33e84da809f1f3477340238b8616ec06d87cd1dce008c2e185bb01b61f243e285bf053e013c17b890d052e2b447608eb10e46095c1a18c0c921b16ec2e187c901b63c0a17bc50f1e050a7e2e185bb01b61f242df829f1dea1d8489084f1001a000c36982a7121a24b477d851905ee3bb2486c51b0a462434496c6f10c4d24363698eeb05ef136c26e85f30e7e1bb214fc5c30b76036c2df8ad1022a3ae494b8e908047170c2dd80db0b7e45ac77a85bb0b861f3406d8ee70b7e16ec2e187cd0f8a1f2406d96111e06143c0118115053e30341a783431d221f342df832f014235c214fcec1022a143c60682f7053e24b474842f7869e0b741a18e93244a0cbc49684231ae1008e287928d15f6584c14f8ed105ee009c0118ecd1d4a1ad44868824ac2701bc16391831e0a0bdc0138ef0ac233c0c14b8eb2ac1f11940fc42578e9a095ab06ce1305220a1c7da431788f6116c1bd8499062e22e21efc45507bd576604895d8ac1711ec365891eac1303a42d6959eac0f1004a2056058dae121c1094e758316409c1fc891a9cdb39b4b028e74a1a70b8418c8a1a8c7318e496950c3a186434c85e851121b1581685e851921b139b67368e830a064322736c4ff0a1a39b2861d0c3219213f487050c389c6141486156038196161ab00c05b013501fe012807ea187430c27f90d2abff3ee47e582791c6d57f61708e42abf7089c206904ea9e71194a7955f980be09b2af2c4c51a1552c635086f6a70b119c41352dd890e52c2882c18b08fe56ea376c6b10cde4412305c37d08424b721dad5e50c1657e456786ab15ae1fec565840b08b61fdc3f99385126a24e41da849d08f22b243dc80de876b0ed446088fd0dda1baa9c2c6ab15ae57943548ad50f4a20943fb95f9159e2b0c23d83b50d562b5c49a89390fe61fec565845b0816127445c88c1220223f47f792d515922b643dc86d9270957e6af295f788ce4cda9fcc3f5093542b624988308ee31d6c27846ed8d562b5c49a89392bca19a43298ad109da2b62352d3b31599182e3549538876b1aac56b89351272579435485a10ee22b542d48ad10f4a133c1da85870dda1a942ae8fd10c1644fc9fc4771abca1e9485685a10d562b5caf28ad50b522b442678771076a15442c3855d0066501c06a50ad95aa16843558ad7126a24e4af286a90b522b443d284ed099e161c37695f70ec23f448ad913f215957de3d28587266e11c4856915b0eb61f5aaf7d5ef25a91eae3d587f7105957d622d9524a2df03c48b755f38d8e194c373529584d609a4381929484df091412380030e0609baae5c8c30941482e212920a8f3b11cc3ce461f8d9e187a8dcc175237151e623f9478a933109ca4c55c988ca5182a13c6b1284d50d623194348893225c224534588be4d1298fc45f263d06562598194ab17562c48255c39cd2144c73e55bf801a000c06e55978cbe2fba1bfc16306fd542639f84e0aa03039cacb54cd88f6504a9f3d5cb15c142be07394cc9c1b386c08a81110232383208fc121023e380a856c00d0006035284ad5bf0dd13a769f395c31c2a046c7484e23aa1231deaf98e2302363a722c0c58118ed0b56a8095c91c2a0484792429985aa1e22149c293052e0a6428d9088852742b414990950a06426a856d0ad0a0642baad4d0d51cd256a473e55f38222045470755f18dd657be41e84a0abdb005400380d89d7715b475d55eb829e05faaf1c21d2bc557a6361882c8aab19fc2aa5291a5221542af3c5b30b6a3152744c46b1d1157963568ad2a17f146c85f559b8f4e544a86ad59b218a140c86a55e384420c02ad4c5011ce1566e287851b2171470635686ab1bad35fe35686ab1afd2b76acd8add06a2470256ed5a915b918ae315858686ff17541bf4d1d86923472af0d5e118160d2460255e1869e0d0c60e49b58cd226d2aefc66918a9577635686ab16915236361948c978b19ac5e255db96362ce20bbc17709b5539e8818a9ca9871ab43558c6099b7194c32f8cda82ef11ac0bb803f03f151fead7947e876b1afc2c143b388d6539c1da83b3043a530aaecc3730289575e10e821f0585571e10e95c6abab1b2c4228206927f574c49f83411279574e1a78349143557463348dd0818f031c00f55cf86fa49de24783e686ff0dfc93b42e98d960ba410355cd88f6127aae5cb1524da2c7a1d7d183075d5726a808115023238f28e0cadf0696566a719c4512381180e7198fb8875f18141d78602a58f) (ReplayFast.packedGroup 6 0x462c4358a0f10ae049ca38899086370d841b6833d063603a450c81291c9a50544298481220228f48bc8a2d12ca4f445264a2d884a435250ccf1b04f20a1c7de87d51e690c6e5248a2d01ce1204164918b1432505454b886b00f62254547831b0b6e287613c8fbc925b0064009810313f624b45248a13068e442a496c0130032040c074801313f6122497991c91e3a1194496899093f712243df94052c2a0cd41ed844f261d24b61a683471439161625f8aab0032004c08181a1128a252453d8a0913d203a42c28a430f7e24b44fd915f144a0d3478e49fb8c922824009800b067a0d6451289fb14ea39d404e8a6f00f6385273ac5b71e4927ee35680b527461b92496c9491412161452180e91cda403453789fb067a0d64512892d10ae44b436c8a851216194c3728f6b0d5a16dc53a492d9cda29bc094812700de02d44968a7493f740343df8a0922be2894896834d0db23d3c3298a848b0b03a425e84bb068e3fbc240886b2202505442b890500de01dc03d812712e629bc2c2892d27c6153c4fd8a750faa3d2c7a945858c9219fc37286ab150112fe24a86dd003241da0d0c9451292004c00c81a106e20d7c1b48a7b020a290c51284bf248227a225fc0eb0d920cf425f84bb1fde462c4358a7510ae049c4d780b10d8216120d0c9451292004c00c936f14f641ac5378669034227a408193a71ce9429e3d29330834329bc73686df0dfe068435d868a8343125436e8019222251ac10987bf034141ae00c9087129225149b7906b0ef2025c9f1867f15021aac3248a7b0d92004c00c89e90206219473a506b803241ac843c6dd092a41dea72946aa0d725244a2936f12e619ac53d86c9002600644f4810301d239d479291010b6e241453a86ad0dc939d67f78e5b148629943df939c95571b2436589f2951703aca9e49cf82b639d24a2c945139e24e24a6d06b214e09d4843486590ca1b921eec48f0dba084c90183dd014125264a495f714f616b4b0d894492932a2c244894d152e16b44a4837522aa26ea4a6ca8b091216cc2d2894d15270dd44924a8ba0ee29d2530c6ad137529462448456946f1204ac049818cd6194c4c04a19841651640738a4893f712f425d854f0f9e4f8a4e7d3310f4e57dc361847300324d24a1149858f8e037a3cec7f1224d0e6e1cd8019139e1e3e361847326624cdc2c5471f88e24b621cdc9cf2c3e26149c7933127321e9c3f78a370e3e298422f934b151610243c7833d06e60d8c50c8a51044e11e41cd912f09311e3e9be871f14c2587c4c2934b1516102499887a700161c241268a37273200740c185fd1cda2a4c6c78a1908761d0e113834b209d1c7e9cc86c30e3e2a2c8d683750752028238fd61f0f1e1d0c99887a7146e117438f93d30f3a27ea3a1d61f0f1e002c00e8019002658643a1919315561abc4c2866727321fbc9c784bd097622ec45e88e7021220fc2f581d7098a01bc54985c10aa258863b58820ac3f273c36184732232128cac49398ac3b501c9d5561b8b7a1afc7d3458b8f4e508a186c30d116116162c587d30b094d3e16480f1269d586625f84bb0d8216f40658584ac2f1e9c9b356158f7e0cdaa1bc7a7286d45161b89144ac2710ac230848906ea129ab08c6c101960802ab6c473040152c624a93aea8031fbcab64d8f8b82363a807d0050c32403a9fdce371fe6140c7fa53d586f60fec40092fea71f055c9be89cea50b1b6c9425335812607d2976c6bb0c094a36361912ca4f35024976527388e21e9c413523b92b2272c0c6898aa43f391c13c8fdaa38b1f3406f51a9851a57fa875d2c913154356964899ca18716cc3745095830e43d283bc5a514f5406e0829240a01b1b0c4d74e11897a12ec2e08e109f4f12fc25d938e9e8f16fc37d4f418566092a57dc6b515f516567a385950b1e3d027a3d0770b223d1a7d1c0eb1d213c0e3088fa29deb1b4c31f4ef186ea0282736ce6d097a12ec80e84ff20213bbe36b86b70ded0bde39582f69cdb12f425d90c31dde39b477a82b320be3bc480d8059201a3bbc77a8f0304e612ec86490e91f4e21c443d86450f9243aa80dce6d1dde3bd4155907ca01b3bbc7368ef5057242927d3c2dd28011ed616e80528e9f1d3c3da4f058d3607f2781c7cf1deb439c778850109764322778c4bd20293bbe25e901509f61c44384877b097640ac28090089dcf0b6c77e4edba1aa1434291851921753b5e36c86a69da313fc2858e6a9d9f145c7394e6d897a12ec7364ecd8d9226fa756c6cb08fe42520d0c7110e3606848e247b580b20c4c3da86449cdf146c7374ea586b249e274fc49104253a4e1b3823506053846049854e9b1f12f425d93d4977312541ba846109592ec62b5900c95f71b54896492d897a12ec2db854e87a71f3c18143cd87a60f3230ac4652669182e3fd860a8c2318447cf86152035184630986111f4d220601884ca8c6b01749fd4631925e060a1e1c13d013d0a0e14183c28437220410d46078e4a146c903429fa3522ec42008bb8852f363c6d883fb1b290a0690f920680d718c403540538eae09d491d910d2801013e2338828804716ec2e187c901b63c0c01185c30b76036c70885c30b76036c02787c90f8a1f342df922f053e014c78280db0c0e016c14b87231dea3b74778874b00b20a0412b876f061624544898105020e454446680050dae)))) (q (q (q (ReplayFast.packedGroup 6 0x422e9f782088d2f15c434b85e2a0ef11ec1a494bb215d156e36685ab09ca1672169c2d30ab541cea2c85ad290d41ae35685b32c15411e0c686552b75407e33184c50d5e17aa80cd1031fdd40361a091a68aeb1abc26285749fd7216c0944a858caa1b9a3bfc77f1065085610a919715093f4636383aa835717540d586409f4f201c40187209ea720f437349cb8c961724372922b0bc90cde165833706ae0cc48a089cb05fd3d4636c882e923711ec48d82089e9f11b44144f4ba2023fba7a0c6d50d6a20cc3bf88349e7745bc7f74f338d6e4c02047c18d275902260478089003d002e052803b00153cbe10a8ecd889607fa765c6b50dae11cc0fe92a527860f5c10980a500151dfe3af882b0efe061275dc67d26093ab621d8fdc910300b48a8918127fa22022eec72f0bba220273ac58723be3ef21d5c6ab0dcd0bee01e82fb07564e4a736c7250e8e15b49304e4d82624742724d5b31019384601f858109c21cfc41647818f02363e05485608017002c8834cf980164b721d9c00b076533b60058cec9703002ca5043c780160f1a0d4c00b03510676005819c96ff002ca524afb80164942555c00b29512a5e0059450951f002c98c4a8580165082540c00b21f11e6e005879a8f73002c3dc4a7b801650fa53ac00b278129be005916094cb002c9db44ed801613b2530c00b2769295e0059162949b002c9854a49801646f2521c00b236928f60058fd09077002c41d418580160612390c00b0e41007e005801e945b22fc24d4a2586c60cd250cc0612465284e01b8f40941f00e426d4a098e460142501c72700a127fe00595c71e5d27ee3ae82ab2a1d01fe026807e84af026c01a820080a30c64028825693e755ac45d43c3856a0f0a4f4c1391ca5278601a805d03b2026a25fc5ad21ed0b9620484be818f089c17240bd801602f406349338016030c49941c19f3638dc0e08f8693b7276c5c0840b16fd276e208841719f1274e2c095571059272e005873d27c9271600391f8937f24444618bdd17ce26ee203834b094126d60b6930c935f10544d3c3510941268e30c9014933b0d3c54e49978816004a4c0c2cb1301264647488d6866f0b2c1ab83369317116c204849c9303124495c49738daa20ba4b2d37d263a4e624aec48f10690c56070831492b3078ca3049498dba1da24a2c48127510c5618a91469273121c979441d83163ab21e7c41d28650e6e90f8fc6852b0f3c22b4289852a0e6c144828b04ea41ca1cdc39b04ee3faa496cec31f8a0b8481d49239d723eec170901891a7122441848cf8cd61b9a432d3670d361da238dc5070a42399238bd047209e09fc724439ba0da09ec845400b80162bec1cd4711a8d25332384d055234a418a37fc09b1d3918fe1a682271d95159e2b485671d81185e9cc85fd26f9176e23c849e8b0b401c75d90228437086c4674529a26e082a253c465094d130607d9240897f533488193d2897b143c73343898ab2185c92c400b80164a3436c847327321b0c1c48981273212ee36f937d230e40c21c4d1190946562218dc7bf273d0a4e16582498926585200cc34b1539004e41e849c8017092400989cb0526244446189070d8e0c6c00c800b071226ec4df85a50ab212ec22d88b3134617248c989c48977581c4d384bb298a262a25dd607134e11ec105820927a63fbcb0580e1030e0fcc20a899d067a549c4c84389ac365872124c6a914c2586c3d293ab08e220aa009c31b0032002c36c8013118223f425d86eb04920e2225dc4bd098219244da863f250a061c87a898a87133b34373431b8032002c88088b9120a0a4c00989ca852757cc96a82498d5229842d08fa680271c4400986d922f24e2c4d3899d22d2581c200845b08ba12844d18997067a0d241a28939132202449f4401d8b4a1ba200cc01d0026006437f912d0db206dc91d8fa88033256433584bb20221aa435f86bb1376520c4e28f8f137e176c364855924b1002e00c800b03431224549400b8032002c2e086df034229bc7368669063627a4149824923261b6434142938032002c2e08a6f0b7a29d425d8a5705262a04ac484c50fe24332149c9490032002c2e081a114f61b2418d89e9071229bc7368673150a006400585c114de29ec2728a57063627a433485bd14ea156436481a112921c2425e84bb0dca4f54482890b14ca440446f88d31fde165c2cc8a430f6203841b19405273e248c90d8a09052614a21c4ca6f0cd239b436f89730d1245e4372958b14c9002e005848915260062005c00b13d20c6e80686fe8497210448586e4801700640d0800b12921b7c8c98a8104961924124869b0db21a1488c89ae8497197c80f41a18d5a586c53a400b94ae00644a4800b1cda29bc6c78e11141225cc21d840f0cd642c2005c9490032295c53d870900161924124869b0db206846c78a0904963ef4113871f1449092653d86c912924e2c52188651fdd068653784bd29ba2a1200cc9490e221c24009800b003225140d084bf0206161412489f313a60c6c4fd826d13b60d1c0758f4d1e7609444f090ff04963ccc8d7827b013a15247a8431b93a61c5c009800b00320db41b082d713b603ac18d809912ba01dc70a431b8912007438d898b21d6119421584250711092655580190026040c3888709001624b419e836d06c20924136831b1426280c4ff80e91fde) (ReplayFast.packedGroup 6 0xa3c08689fd0052107c2118a1f1446116c247817504a6275423d84e91172126427bc33d278d13a623d910684a7123c88d417580a20a3c4fe80290846288c247841f143e116c0868017143624fc23c8499117244049618a23143611e47e489d4805301440868175143600a424689d52aaa039c78f4029843e01447e5821d1f720a3c4fe8223077a0fa41f39143005221c48c0887b122a48147fa892109f61de494e8ffa805300a4117919f1ffa1cb4411900082eb08740288fb9043e3f2c14789fd04460ef4185848b283e0fa40ba887d230208bc2748ffc82eb481412a82531fea1d3402489211ff614e471b4051851e0fcc02889fd09ee05d424584e9843e08841af953f0f860cca0bac05107e6087c111817513aa4ecc246940d07d2258420b8a2312461c4c110871d08c239220bac05109d225840ba8483228611944c944e980a2286c073810d0406555427b828f13fa0fcc05885f712ee13a451184830c4b119c8a144e9843a3c6410f8f1b021a24fc78e87d30f8e1f4479295bd1e5a3ca404b83ef0e4e13a479145f7843e088c2fb44f787e6087c11184f70bef123c1f444f780a20fcc10f85f7051e27f410e84f7012e513a27bc05107e6087c2fb897714621c4c0088a2709ee18947e684e5145518961f980510bee087c111940d13aa18940748a2a8c4b0fcc111828f00a227f41de821f0bee5034008871312ee13dc4cf941f030e289c4ea8a310d9e1ffc103886b10d221048a786251455267e4ea810d043a286caaa80e71e563c8c78c93db240925de11193608bef014414789fd12c217dc241841126ae287a491c411143d17de4b08175882e288a028c3f3051e02c410f80090442006c111821d016a05d402883e907ce17dc4918a0305c2115c4bb85b71f7a161c08e84cf1c62267c0bf854112aa48f47c04a0381620024110801b0446115c4bb85b72046161c08e84cf1c86267c0bf854112aa3e340e6902c924708744e380b1021a0024008809b1242248c50182e11c86047481187d51411280e10e8e31023a3ef43ea95d714063f02504d5d72066280e2878a0a938f26c47e182db1fd126c617082df1f6d267e004801b0d82445a4bbc9b712ee11ac2328a59081229c22fbc0b5016208263d2913a82271f4cade4051816a0a3c086844b0412044c088810f0a5a087c0048011043a01447db8fb51c623ef415c809b0fa61f347e084fb1f8628247e2405185c20142296c0b1131a502c5064051843e0024008821d00a2026cae3915b0585014610f84fb0ef254fc2968fd52066408c39380510f9a40ea296c7d30f8e3f3c8108a0320490826246848b2aaa120c10f80090022087478c8f1b05c20b6c7958f1d06ee26c43e987c72bae3ca47928f2d01361c9c2fb84e91e4214b4791417587e6087cabd899f2b9e0a3c4c6821f044650344c3810d043a061c0d389c70d9e08241d8817503b22704ae382c31c8a0b848ad810f040e21a48a789b107d21ffc99049b1891655543e88f2a841311844d5847b069e539c104499f851e55ec4c6821d133e43e404b89b122be07640d381e1138e195c7df838f1f15457e1f9821f044649da87cc28f2af6263410e821f07e60b0cae38223281a391417090f922b71f4472150f9823a1f443ea90e29c8b0434008821d002e38c408781031e31162610f82230d82463c0ff81d908960f9a147c28f0b11388624184652285162608683bd22b60d342c480550a9116260868589143a53147104a1d84e6087c0048011044608747224589a2b643e405a80b1043e087471084210b12457c08e8a1d0faa1f4cb06903305c23f0250ec21f043a28747e7458984e604340048011013a07942c4913ba06e26da2c4c10d002208742db918f133e1e9435f82270b123ef48bb913aa2bf087c10e8e131c621f44afe515b8162065447789d521f244b4710c4a51c4244da252c483094a450a89bc273087544b619e8421084a287c511847b08b6126445c9107a2023f26a2c8a2a9c8b57fca06809891df4ecca628273021a1c4c10f80090022087404c896100ee384c3ea87cb22b628ac71e8e450b1e38ea0cac273021a087c0048221002208741de91a30a9201541a88347220e288c50d848d24160ccc04c87c928fd015610f8fc9043a3edc10f91a304e6002400882791c6a49948fb809d013223bc92f8f991fca13ec0f28fe11fbe01543098f850e5e0652883c10d06a20d1c5118a1b090a4f1a2a4c21f043a3ee47e582751fb90a3e139810d043e00240088223043a0fcc1468099281a09cc08680090022087410f828d013a02c400b910704e604340048011043a087c146809d002e09dc1478fd30a923f3c08981031e35444e10f821d2b263f22883cfb5050a3f042a48fbd020644ea87cc2730162043410f80090022087400b86032bfe02742a481032b8138867108273021a002400880991c8d3886058821f043a01bc03b828d2bfe10844aa896108d607fc05a86c112ed1a8e1bd94888d3f1e5c34f88350d361a8c415844f0f111a7e225845310561a7c3c44e1b952e4622706c8071ea120de3df88368eb71d6c910411f9c36383408f8e2102363a6a87bc12910b61ba2875caed0b4a2baa86ac14b168939967688e64a19b003400180d685df121c36b91972c0a50c42339373124a12ac1778294a163064c1fd880108fe444a17cc64f05f1)) (q (ReplayFast.packedGroup 6 0x93eb068e131fa609e47e042318122571a116c6cf031a246a0cac6d1032907664c980b5136d073e004801701aa501c1ce41cb87ee101c53141958ab2217202ac05507f20fd44b7405592ce0ffc52a405186b250da014c10d043e00240088223043a005c014805100aa072c3f781cf091e0f9c0ca83b3076e03540ec8eb501361de440b8ebe832b087c02a8223091e08b40e7806f00a200a408680090022287c0ca940d0136259ca6c823114720d0c0918857117e1de4a9f837114aa117423c8417093108c60288055045a123c111821f0052073c0378a1f032a5034086800900220c8c04d4195843e088c1f3818707d227740ca824f046203a452d4231a54208c2127c10d09ed08c610386cf101629720cac9dd044628e40ca82c909020d0c091824f10a508b60e781cb0fde01540288029021a002400d821d002e0e2c1188097051e035406c86c105060e340fb844b045a060c26792cc871b087c004801b044619c40c1822d08960fa431983e68507043402a801b0022073c0288231012e0a0c0db82b906470d7c3bc953e8573004400b901a8507043402a81cb043a087c11183e723ae1234141428f9d5e0e4475a4231839e0154086821f0012004411180170136503408180550446087c0e581cf021a0024008809b281a0a3c8ce823109161fbc028822106620ae440a4231843a0434aaa8231051b248c14689d6851f015410f8223039e04340048011013650340e5821d23ae0a0eaaa82310506039c146c0e9148d0a0e10e80550396043410f822323ae5554118858913ad08c678f83911e31073e02a821f044649dc10e8051043e015416181cb04e600a400883bd051a3abc7588eb51c0a1cb41c88025046221c443c887b109a48141418eb91d8e0c8c4908ebd09f6073a146c10d00a201540e58009002e035406c86c1043a087c16182bd0fde1f4441241cb891e072a116c009002e03542c680d8839b0c6452341cb83960154028827300520434385821f0012088438e8223043a005c1de83e907ce07dc06a8eaf1d623ad491385d9039a17f42fc8ea31d6e3a9c397928310e221e443d88cb240a132c75c84fb12410736014810d0012005c0e581f701aa088438e870b077a014402a8223043e0fa41f38457244e3ad4758821d1d5e09cc75e828d1d460e3c0e6828f034e43cc0fa83ef1d72481443e887f103646044578ebf045a106c15c834f1d650a3e3fd8966851b17641d6860123ce3adc0ec80310e5e381428c88c9240d07de110822308e6115a0e5c10d0012005c0148ec501aa03642399370832b27740738a38813324fc1888a3e80ab04340048017077a00a4028841f0846109c02a80d508e60262089cf5309410266247914280ab40dc10e8eaf0012006c0be8ea3005a264c04c805512a9026610f8eb1043a3abc1398a55069e3acc15b82b51d7e3814393874d009a513202ac21f1d620874757827304560e4c0ad8ec5135627041a78eb3056e0ad475f8e050e9a01340e5807904b23af443e85f911023ada028c029021a087c0048011043a005c02889fd02260fcc02a80d51d5e3ac40ca827911de38144ea912d01310156086802900a2044c1f989fd001208840088017077a3884511835100aa23bc1bb89d5091644b45c09136822727f410f80090442004410e8017021e035406c86c10226180caff8549143a38843ea925f0fa20ddc2c1848b0f9645dc19d41138012005c06a80d913fa087c008821d051a388474a8a2324ba101c50f40518442088c0898051140e120c233845680a300a402881f71d6a044c08687130e161c741118497069e3acc1bb848b15f611b41c641f78226014408687130e16002438e8223002e03540fb828f1c420ddc245847315f50a3e7ee834f140e120c25341f7821a002400b80d502260144389870b0442004438e8223043a3884503834f051e3edc31a88b1094a122c57d8b8103ee28141c78f84916300241108011002e12340cf8b8112be102450244a5940204342524635821a087c11183e723ae123450084a5aaaa442c4e8428f8012005c06a8e21140e0ddc147846b071b102c502428f8916450a089c051005204340048017069a043c06a82531c42044a129d1130a91044e10f822306ee475c004801701aa087c10e9003051a18d49be410f843e08747578eb104ee3ad2028c0291d920434004801701aa11cc0868009002e035471087130e161c7411183bd00a20d3402a810f06ed014602887130e161c741118a01021f122c57d40518052043400482210446005c185834300a20354087848308ca115a087c10d0012005c014830b0686014406a82c907e6088411183bd06ee0154503845d08f2507445c88b1248e08747db81f708d63e141c68a0480a33acc2528376805302c41478029206e2632014c25300520144086848f2286043c4cc8465147e245492089d708f6507445c910128b2291a087c05104a600a405a810d043a0d0c48a9241021e044c491c0e70b1303ac4f74113816214b478e82b50225043e920848f0162087c008801b04460fa41f38f1f1016043c07381b71c6e261c2c489ea922b004400b810484a7122c10f82212a2e45e41af82528bef0634785452d9e320b847954253851e00a405a8253067a01445068a15140e28449a38a1709d316b4af7425386b62634232852c82eb56d4250402980a2) (ReplayFast.packedGroup 6 0x28a42c88587126a4372472c0d506de0d8c10f88e5027a04cc09b893f11de3dbc77c90d320f123be06a813d026624fc09b878b06de08744778ea10a5a15ac5158a290b1e161c49a8f6891df03541b7821f0b2607344778a2a927f087c10e8fbd209a3ce40e6c0d506c6073249ec21f21c643bc7bd9083039b164c0e6410f88b6043a2b3c5671d6d24d63898a18924716142b38bb09243087c10e8fc7207209ec7ed491b843e0874841906704f23a3213bc2772101245610f821d210a41a413c8e8e91df0b8476e48e5843e08741cd46f38d6216fc33d86f291971f347b748c98dae18d4a354319843e08747e18fd51e5609ec18c90330f9640ea06ac01701aa1e3c49a48b18e161c7419c932f0ffa4e62457d26700821822440cf05042521fe1c1936a90fb4df49cc85fd260921e61ac914090e711ccaf4457b8e661cc4412428189ba137c2bd85772361009e0138280909f17ec2c041bb800e000c0dd484d86ce4c0a41bc0450b0d0a4e1ab8292866f122c165833104ca11c419b94b714990cde238848b059645f419b47af8816004a3c0c6d90f011eae3d285bd2c0512961a084a4873b11f41ce42f988fe0be2172c45b05c91e7e2868ed08f2b144c73743df88a20f7a3c0c1a723fd1dfe365918a80530dbc01441ab8db606aa39bc1f71d951cae24988368c1711b430547278d7e1eaa348c453155515e62bc87808bbf1cdc50945338a6648ba2c5c47d222911264608448877f10fc1df45498926515a252c47923990e761a2947c83b7116c0ed4393880a2a821c8c6cd29a90c8e36e90b282ef4b2c0bb430d88fe5412169c4710f3d01ce36c807305a63e9a183c6d91f4e20ca17bc48312490ae636c828f88ce1224146c77f0ed109d620595ee846311ec4ce41cb88f21a34348859b1132239422094468027004c373407f88e2072a014c0cd29bd0086010833d051e1e9c010c33d076e288c01089fd068a00a2010c2310042400a014c22f14350086118833d076e288c11082751442107c0148549127a0084955839301c22754515847b27a61b44a5a4021867a09d45108a1b005224f410f8011043a005c2478fdb00420c4481f8f31021601fc42791dd240509d613a8961076e087c008801b002e0ef421a828d14360ae44ea81b503163e5c188810b1e150ae623684a484eb0edc5118427085a28842a48a1f067a0edc511960711720dec23b821f045e286c1868fda84630cf41db8a2307e6100415c8a2112c200a4118893c80ff087c7ed821d1f8e09d419e810d0f861f2481e902905ba01fc723812d060627f49ca82bb12c2400c15cc417076e288a03fc72b05ba09d4012887305ee407443c9297109a13ec03f4021843e3f6c10e8fc706260c647f88f3106de0dcc099812f026a391c764902904f2013401089fd20720b843e8903c84131ebc4b141d9843e0e448d0827505164202087c47b2abe49b206ac0d503ee123c1db810f01aa07dc1048a5503b2219c24a847513ca516453b4209876e043c5318209150e035419c92cb12de564453e86ab083644144f241d9913a07643f7810f076e298c1bd80d526fa055c15c90fb1446117c1fd83988573035423986c3021a005ca1182238f4e4cc20ecc0d508e61b0c0868017105a4dc42c541cf87ea0decabb410f821e0cf406a847303ee072c24995d283971e9caf1410f81aa11cc361810d002e043c3ca9422821f429c06ac3b7021a00241108223043a005c0e7805101aa072c0ec828d1d660d7c087846d2411072e0e781cb051b0cf4117c21f04421c9a0e5c1cf043e0884393822f0f4a073c1af951f043a073c02883b7131a00a40e5821d086657144c9422f821a002400b821d039e014406a87a50d7e0edc759835f22a6043e0868009002e0354014898d0866043a028c47100a1073e0e7810d0571073e086821d2aaa073c1398323060e0e740ec85630f4a0a3478c8f2b0a5a177c117439d821a073c1919555051a3a42191c009002e03541ce83690645073e08681cf021a55541db8009002221f4183837703b2521474e85b701390c1e110821d08e21e9c183487d821a5554748887d043a3abcaaa8e91043e3ac44eb89d12b4a0c6413d8eb31d861f2c75f487d81ce26621e2c5ad0789217622e907690371f4499841cb839629541fe8a528413043400b86b5041211cc97e933728451ebe4eb818b14751c661d484348dff17b48d94209876e4bf43d7821d00521c6437f881b00aa10d475a89932b8a02d410446ff8d6a112c415810d0012004400b937f0c6a16fc3e981050dfd1c6635a871900361c7400b9347260a1b542b086770cfa175c353481b80120884008801708da33b240ac7c50fa60cd23d7c10d039d1cbe07381748e5b087c10e8fd71f8a09ec81a47278926545a38bd0950c811c2620b840112d51b0619e849e86575154195916c8c6b1b549c546258cea1bea300c9c71d8226c475782dd1d65163632d880110390be60c982f88b131afca9c45838cbe0eaa116c65b04590e4e10f822109220e4a2a4c45b08ba287a27bc6610755132e40e92f50941129624a9142883712540fb43e98d8655b202ac05514a6298c204896a87cf1b2c85743b7891218921d9c21f043a25321d6cff105ba3f1a1c9c0fb06610e4610f821d0e110e3e2899260871b1c5c72a827920d90c8e3d7828f88e2578a141c7d30df5))) (q (q (ReplayFast.packedGroup 6 0x1a343578a9b139211cc2f58a832b46254418a9407092628cc42e8a4a8bd712cc9b992c52296213c80845e78cea179c36886cf1545179e47888670c92164481389c914ce17762398595891e0c522c9c649096612e42f1815726fa27222c8c4b9096a063430e457d8db64baa2b5c5e70d1e17aa11cc36904721ddc16341cb81d611e42d686c90396247c25f8441268224122b3c66b2be1152e165844d07060c0443c803d003d14e625b84b9116514b6245923489db11cc36193ba89d7100420283fb174d071603381c48893248c2b3441b82c20b721a9c35325550f8e36b81a904250f5635a83d510562094225846d0e7e473c94c43d58afa519a1e3c47329190a3624484670d7e0a321dbd0d51b410e8e8c483a28767124c1ab8818875303ec19a421b80b2086c8db43a3a8aa3d440dc40d5827200cc02d91c301aa27a219bc645123a1ca2004c009066d0a36004828c851f002414742b980120ae2183c009060d01ce00480728017002400543918012386a044c00901110c660048fa6862b00247a042158012085216ec009126502f600480bc85b7002467c42bf80123b9215ec009078d09ee0049448835300240d4419d80120672129c00916fd08be0048a9684430024547421f80121e6a10ec0090f7108260048a7a83ef002453a41d9801229ba0dac00914c9061600484ec827f002453041378012295a096c009149903560048a80819700244804099801228f204ac009107501fe004818480af0024390401f8012007a02ac3e31051008622688230fd9006e2ac83908023089c9a24009876e004400480d500420d2c19f822f147d0046004827301aa1c4c385821f0442087400880570036015421d843907460764a6583d1073e1dec2a5853907aa190a02bc011001209cc06a87130e16087c110871d043a006c02a843b07520e8c0ec94cb076639243bd90a90a96203c85240558022002406a821f043a0794a65401b80120354129401181aa3e44004821f01aa0874a65825303b241c482a82730e261c2c008801b0ef6217c27d854b0a72425c852909d0bba01643ab88c7119a015c27587531f5a183c85481df242d005e2f886868013005c20d8008802f04dc00483b701aa087c008801b043a0b6c03f801703ee40dc9be8493091e4cc49cc81b50e323e6415f82bd04121f0c0969146802f0b6c09b800900fe005c02a87cf04f5015606a821d043e0044160809513d240da00bc2db026e002400b80d52a7e0edc0fb937d2732123c38c401785b604dc004809900fe025415d83b704f603541178011002e1f0c02a80cb0216050a02ac011247207dc81b937d091e04b48b382dd00aa1c24965813e85bb087c7e58f1f1f360c44104409981aa01fc0088017028a08bc085407f81aa01fc1db80d5045e555404c42db9162002204cc0d5043e3fc47ed80991e610a1e2dc814684f7035410e903d1fe23f1c16e8020827f035410f8a7d14e229ac51f84c5062a3c8206ec0e71d21002606a807f0012087400b8ff11f8e008416d82dd1d9240f43d280dc827b1ac4343413b8dae04ca09bc137076e281a09bc13b01aa04dc010413b81aa3fc209bc341045e2802099c6b50b861be206ac0d5027604cc920813701aa0dcc09d813306c6280450889d101e23cc209dc0d506e60d8c09b8a011422043410f8011043a005c09d87d30fa204f450b813f0216274414380f11e3238547928f291e361ecc012804d0b524a2a09fc985027504f609d87d30f1603541b98375026e281c1b18a0106de27f45088011002e09ec08589d1027e02c48308f4b111104ee06a836302761ec41b98375026e281c500847906de27f4164833d050e4904070831f112a22fc09e428781aa0dcc1b18137140228441b789fd067a4d3c4e8413b81aa0dcc1ba8137140e0d8c500847906de27f422e8a11021a0cf410f8011043a005c06f810b13a21b440788287142e14b49a78f191e363854105813b0f660094026886d1e4a11242d4884904b10a1e06a85c30b261f5a09ec13701aa0dcc1ba8a0706c6280423c836f13fa1174360413781aa15ac09b81331242246a09bc0d506de0d8c09b8a1b145615ac09e85c10e5904f606a836f026e0d8c50d856b0632004406a836f06c604dc50d8a2b24822754078821f0ad61c4c8b98595050e04f42c845959e8a3cfc3e987c70b290a1e472821d126a0a1c13c87d11e6923962b5821f043a389c70b8e190fa61f443e38914826f248409b427b8fa61b5c0e6c6b50df104de09b856b01aa4904099921111dd04de2b580d506c6004410e80170216248449f813d129a04dc79b827b1ef21f2c49e4137929a035449f8137027a24842b5821d11ca408c3e581cd12592536490856b043e3f5249fc92101aa0d8c0088017021615ac10f8fd5126b15ac47787cb0faa24d449f82791c4e0734745493f843e08748258f37039a4192477c21f043a23ba49ac21f043a41d47de82791cf5245613d891492431f44490491584f23a1c73c81cd1c4923962b588e491df392c477907f04f23a12477c29104f63942472c21f043a4b1a396c3190b231f443e385908b2703541b987130e161c7497286b50ef620ac412867b08da1ff22c8c21f043a1cb4a4b8593292914b62968e908ad723942b587cb124115ae3c580d506de08748348915027a04cc09b90e51efa3c1c170856b1456) (ReplayFast.packedGroup 6 0x12e425b8aa9153e4df435781570e5908f625c84b504790f2e1a7810e8497067448c4117822e255c03a898304961ab48538978849701d44c186c7097212d412587ff2b1a453c48480750dce260a125c07513061b1c25c84b52a6a256c125848f047a25b2125c47300ea260c41887b112f6092c03a89830b4a4cdc4bc424b896a12dc1258596842b24644c44117822e063410a860513110a2622d845d13420a244ca4215822e063410a86c70c0a11cc1df86ad266e27b21dfc4b9096e49620e9c3bf0795045e10a84b509721b1c30e914f12121b9c356852503a6045c853953513d917aea9a89f483a7045c4e186c7096a12e430e81d3135a1aec4c488f91186105c25094e505a6266c1a0899483a712d425c86c70c3a453c48481d30dcd164635d828e83a7262435689b902fb1b741464117896a12e4363861d229e242447c886310de1ca40be86a90d5a045c4d695f71371045e10381170bd646b40ab81d303a30fcca19411781d229e48d6815703a2045c37542158a4a01d44e68aa9042a27e439486cf031a164454488f111f221bc3858953040e03a4552470b8d7a46b40ab914b0162119424480752596297c9578a3528664e6441584ad07e61fbc3c5833d263d085636e849508e60852376c1372431186e3df954889c311cc3618e1107d2010c92784e10e7621ca2b5c14b12a514962928075097212d42b589cd0c362622346c37522a9193624a86dd1772531cb07461b8d8e0eac48288e30c3a18160c389188ad712cc25c86c308e6149c36386ab0e42239c493452780ea54d44fc452580ea12e425b87290d9e16448a786990d561abc4e68a89153e119499b43af85922262057c8e70ad501d604a80af14f202bc03a89e726fe16842924075815e4dfc2d083af0a4e2a0c03a8a6d0c9a12d425b89192482061c07088f514f10ebe057809514f202bc04a8a7f0d620ebc98b8942875f02bc04a8a7f0c0a279c1d78ebb12e118160578075012a29b42d5852715061b3425c84b5096e2464920818701c21664470914f0cae18721d7c527015e025454186cf00ea29b432c859111f221bca098481075d149e04a85268a7315c44c885e28a4f149c2d086d30399149e0578a79015e149c4f39305123218cc9014527815e149619183af8c6a2902191c4810e1505f625c84b50a7102be9a380af26f6251c1d780750c6a29141a48a95096a05f42d589ed0646037c7f087cd20250c8e920929706450ebe03a80af268e2a32153c46d0b290a263fd913e847b064c93684b10c3905f62d5880e815f186c29280750a4e125477793af136605f405786f482fb149477787b90d1902be901880701be1edc4018057092a4ebc36a938b22f2243c9728eef0ac601d435885cd0d4e0a9c0028015015e448c0be860501961bb20bec6b10f921f342b1807502fa0e7c1d7823d0512263a293c5251e661b549c5852500ea149a30dc6d52716149403a861b0e2a149e97285268e2b149479945f189e24b4c38a45278a4e26cc40b85b1131217c44de48178a4e24ec4a589410b461c2a30dc8170daa4e2c292807524063bbc06f87ff25a64b944e484b9096a12dc4d98823129e252c357864d0d9a23cc30d4823896a16c44e1899b0c9a0d2486787cd2131205e29292bc901f11ec2f847b98cda255a3d9c6b50ded1a36292856300ea12cc25a90c921b2136c26c800324f517c6074868c8a4f11e423d89d88a4b4bf435a86d5271617c4293864900ea12dc4e489b31336265423c8341059214944ab87291312037c98b89bd0f6224dc2d186cd01d62262292c5f10daa4e2c4cd92fd132a0d0422e847900ea26cc32484b3097212d425b867d13861abc09989370b6202d42b888d711ba234447488c30a4a178440b849a8e2b1eec4b945f18a4e158c3d986b70daa01d42f887bb09e21c542fd85ed2722486238ac4b3096a42f22f8c6b70daa25cc41a844b091e07f40ff87151b1e17c23d9c0750a4e1a1c9c187538d6e487436a9399266240dc9d887390f2e1f142bc82bf12e5149e2b186770cde149c3cd89568a4f1d4c369864927161ecc49b80751366266c2d883490a4e4bf405a89948f6719bc2b186770f371adc369939926621ce43cb831912e61eec0da813f233215e42b0956707d11d4e369917927164c6c4d2899b08ee100497e813b132a262422e8341093222e48808fef13791cb694085e28a4f01e425984b50256149c46888548e531b3c2c884b129991c2e078868c8b27124c18a40758b2624649018075096a40722c9c70b0b264c6c4c44721a64a07f238ec18f03b51c2e2df870a8e2713549df470b8df6164c385893b0e1224da385c6810cf619d4324870b0b2612e425a8713131227dc4ad841708e6165418a89df08ea124c0c7880113b218841a488f9118622b424c8719887e0e4a389c4b32712270c4ab8417092a1ad418a82d308b211b44ca89a1069e1fc40ad856b11da230c4519327093114e629c88f10c391c2e04a89ad0b2602544f38709892a1cda360c6d70d6e1be2346c4b5096e1b448b8820a8c8b1e2c439400986ae00222c9c5931e8d177640586428b2719d433d86810b2625fc4be82f912da17744ab45e78ffe47c22c9c67b0cea19242f388e70b261b3c2c888f910de533404a89ad0d9e164447c886f08e60c5423a94128bd729cc4a193811359164e55386b50b26)) (q (ReplayFast.packedGroup 6 0x15343b2923087c30b2c1ac84910dba1cac3df92b708ae20643f583e110191a663bc87de8c9b1e6418f4647869211e4164943d283919063648c688c7716b41cf43c986f60f22317c6c917a518762d685b31be9182ea3d8e488c0b34441138da88bd70ffca3745e98d92335a2f0c477197516061a78ce08ad70d34abc456781ce120403b8347282914d624a8467129250b41969213240501a69b1826900d2466a269d32f0ea512e636b87b323ca25921f1c7b323ca1a1a1ebc6b7254a07f401d848d07c602941eb44b5843e152a253c4830846129a259c86710d220e4454956e87e31a1481842ef8dae121c23382ef12b21eca1cfc4170acd08f656c823d2a6a2bc2147c4170025054623292410dba125496d87692b920544a7c832d073e193211ec23d04462b6211ecb0f15b20a3c59f8473047a1b2c1f8423d95b211cc1478b3f161e08f41f8cb550b264cc458f878b07e108f656c8b0f051e2cfc22e90a726622d2c3c587a10f2e08f458f83f1aaf6129211ec6ad0f7e0e445a78b33047a0072193c40100250a3e56c8489051e2c7c1b09154851f2d3c101830b01e20a260838f30848b091495988ae847b20f4b0342178db2173435d882510561fdc2258307279220d210ac22f23e506be2438a9282f7119c15e417986ea1dd43f041178d76026441240c18b7a213205ec7b70d3d01d6a2a85cd0dba45b4147864080db01d405e811702f62aa43278aad139a1b0c15c8a890cce260c0bc8a5f08b61fc4a5889f908f60c9c32484b3097240dc9be815702c206bc24e88bb113a239c0e795770bd229a41bc8605091e069c1f880c100da190a0d7c075017a045c0bd8aa90cce260c4e6937d02c24f0c81b864f155a1b0c0bc84730cc62a4425984b51006274c80284ef0a6a02a400f417b80ea02f44e6811702f62ab432d81ae82f701d405e89cd265e45e403a80bd139a1af415c80bd00ea27349be8075017a260c10a89f914d210140c581170cda2a4436c89cd0d7a17343538649096612d40bd8435042e04dc2778ff4842f1b64006855f22ce47f47d784d30631085605e8075022e260c3368a910db2273435e85cd0d4e085c11e8005015a085210bc6d9232106be997898282f301d405e89cd022e19240bc856a82e702c40ab83e882d30234a4c8087003d034636d81f7042d02f606880bd0d56270c35689b9022e1aa40b486690ca626cc4e494c9237206bc0ab89a10fde05cc4d6828908161e044d284b7a8820dfe89781ce82e7034405e81170ca627240b2c6a9057102f606889bd02d2034408b864906fe16842d685a50b5224dc4dc89b3012612dc4e4865f13861734267915d0a9e05cc0b284ef003e02f42ae9184896f194c08b437f8d9212e425b92570dd10c8e22d960682d3034408b866b12ad03460b4903726621604259901081830304068801e82d3045c9978168847b1af40d881f7026e1c4a082d16d0afa019c0568253020905a633592cb0d7a19244b4937d206e19a4329897512fe173436c82b902d21a9c4b8895b01520c8c22d86cb08f604dc84584ef030e4baa0bcc16d06fe4d6c16e81a5010607b20b4c6db0b9a05a40bc8215278a07dc00f84ef0af9085636d85cd0d7a0844797922303ed05f61b98262822f05f408b8075042a08f4556459f884e4d82293c3e90d8618bc439432780ea0fcc200840b082e29a452f8327130508f603a86c305722a2436c8473096612e499b822309524e2c3028a35273245e45548a4f0fde29a41a085e10802572c476421582fa08f42398215266e1c2a10ac17d042a12a699893990f2e02641dfc7bb1c190c8e205841712d10a3e3238671252d08f61df86c90d9627c4a9a817c842b045c0be84732a6a27dc36583bf0d5a4cdc54d41a390161caa0c2c349039505f608b89c900ea273425984b9096e1b640be89890d9606144d68489034645e42c889a5138644144ab869911d217849b287f11341068e354828e830b05f44c4811713921b649c5899b137a01d44e68117139203c419193a10b4a16a435589b9030a26ca0bec9bd0346045c4e4849500ea273436485a50b5226e44d993af12ae05f427b8185830a270a0bec1171392125403a89cd0d9212d425b890511be08543d8859f01c205f48b642158db220d20d1c075139a1bac48288df248203844de84b5096e1b242cc417da40618cc31d90d8822f068c08b8075139a1b1c1df411780ea068c4e686c7022e12e425a817d135a08540c3861d11f221bc46190f51312067c4d28075139a1aac4e186ad13720a24b034215834601d44e684b9096a149cac688f9118608540d1817d047a26b20bec0750346273408b84b9096a05f4254958c82fb068c03a89cd08ce045c35689b911f222b4244817d26ca4a8c4c489a121622692254c4670d521ffc40089a50912234c212882b0f8e12a2293c7ff034601d44e686ab13861ab44dc8801266e16244d2844d0896113c3fb87f310620fc443a8a42847b068c03a89cd0d56270c35689b905121b1c08b823d08f626943059525134114963c593308347045c9978524833306640d182dc8a4b429c29286050a4e17ac9be903702ae02c425984b90bc623ac46c953513da23144f8460580ea1c2c55486af153d149685385250c0a1c2e35586ad1531181685385250d9e181448286e68c0b1b3c25c84b71169149636780750966) (q (ReplayFast.packedGroup 6 0x1b2c23d86ab125b197c009492398662f8cb0486ad280e30c2271c80b29ea138c32140aba9ca02aa2cec6bb05a5138e3d884e30b391a961118923159e088c49186a515a216a456a46a58446248c1da86a50d9611ec3748911118657d456546a58446248c1da8acb15862b4456a845b081619a4364801308ee1a92491c223124616b42da8c5683471b640d149238dbe248a493d5f51865248ea0385c5205124863558c4e923b140480e491b81ce35d248ac6bb0e3d2406229946a91f318cc48c48f5886a13ac80148f3a76630ea478c7f1159523be01585171cd923b69ff8ad691d72c5c7f78b3a91cb11ecafa48e1886a13ac7fc48dd88de07f245ac6cb2b391e163c280ad0ac122c68bc88d109d722d427588b091af197c6bb48b589d622d2468d179119b10d480148c7846a0da487e48b5882e102c5d248b1975e10446c648af882a0d1425048ad8cd62af2454cb490b4a2d32451d271157921be437938690eb1a7493e486fa5f647d2190c321008a154a25ed0d10f2a12f485b40cf817e033a0fbc6eb10b604aa067c0cf03ed218e10f887290bf00140c183e8909316ccacf41a59222230cafa419b834a066a422c7a710f1205e22d89970dd10e0e1c1955a90230184aa3480f8b662f322c9c2cb0b25026e04d919d00b608423fdc5ad0b6637523f4c65f19891c2e35586ad19a11b1633c94e88c6316b42d98cce8337066c00f461d89de153a302ca4908ad17f636485a5267917d62d28b3a8b270d6417f458188de26d2192d2db00c90536032858127321b0c9b38739285e44643fe87e326fa119c951814d2296164c24284ad00aa0c94469459385e229422c0d5350d860194233823d22964df4a9195f72c2e1e3c1e393672732029c3d093bd0b02120cab1917d095a12ac0de92150fa20f441e6824f102232040738cf48b031b0c032937d2732452c3c780a708ce134e0a68a50897308bca0244918f8a3d3223ac00f0006060a1f1c0350c6109ee5eb8e0117b50196032934700ca08f497e827b11310bce97e86b500461f4c8f1882a84f7019413d82e1a706134a13dc23d00ca4bf431a858109220bcc08384730b2a1b5423a93310f2e4e641f182e1086a3d243e387d3105e1bec13d93b10bea17f42bc83e887c74e643fd80650daa0f8a248d2fd1dde12e49be83c703ba456223ac06508e64bf411e8dd91a8a02d46ef9535198e11d42c9858088eb03a436885a70a5211d418a43df8cc61fc441042e1882e102c5d541cb81d205d2032c0651bce08f40e58dff05c2337c23d9459220222e40a58daf280e54c46ae42e19bfe0b84a728d8a85c303aca038d5d029636bc154c0df0f62102c32341cb80ca379c11e8dfd18e237fc2d3953519be11ec11186d101d235741a780b50a510196437806507be18740e587a5047a4cdc2c4903d0896113c2368875092250143df87e305c20cf41a7835106661f6467382a9055627fa170cc151fe20d7c9598fc705c218145f8847b20e5072e30e83df00ca21bc11e93370b12539490180df08b216043f187b10f761edc04c805728ee1a7c0cf916d01c2072c3628479184d1b1624f88b91126478461341cb9a42072c6aa469f97ae0fc230ed0a700c9129632f8d5887bf501c032c3df10de08f4032889900ca08f430e84a52a6a1a7c1a78d51192a205c424469f8c3a1b0c239938b0f7e20a499886c50d3e1ce41c8870b0d5a37d46698dc301d210040ba470b8bc21ba448f890508ba440464a8d551cb634e2252c61d0b0254d42528d511b0237d4669845d0d9241da252c6ad10c6325465280b5094a4cc2032c4710f4e088c385823d0446211411e82230fd2187403282d3240649cc35d87ff0fde31b432f880f09950196acd8c6d0cbe1bac48888c30942100424a806518891fa63f485b318c51fa642f87e891031aac3568df88e5f0d2439743df847a0f7c440889981b61d947644881847a0f7c99895350c3a40a481b83c70f1e1f4c79880a704920bca1efc23d08e21e9c30e822307be1244385c05106b20b2c43c803d23860922248c70b04790f7e3d38471015601441ac82cb10f2124401e84572386035c10783df28c902ae3d384710dba1254920902901be51aca6387cd015521be6288473266e08f46ec82231a8a02d42d986ad2a6a4cc4663878b0d961ba448388d52772377a3f4cc270fd22fc2433c25d2b9d218eacf960b01ce117469047e981ce567a0a9c7e902a6175a42fc6ad18c5217648888c32ab1213e5eb8685214921363f8815b2aed2126356959e907b122c9a145818b0220f2422cc510692309a41ecd210692351241dc19702c2220241cc3e72202241436586ad2185208e86691be902f32540748d548ae313142b84011881e00420b4c77706be05a49e7480f881630da0b5c46f02d501960cf916d08d21084a22806528d917a636585e88f734d6435347998f7e124c1ac82cb2a3a3a92385c1071e620bce3858ca501d6335a175c2eb05e6115a3b2cc63016a3052326c6cb108a0f9a0e9c1d3040a1ffc435910112e6225445c87b10c99074e23d83ff0316081443588692202225445488b903a51cb60aa801e8bc311ec2f044a58f161292394c00110e11c8603c94fe810308bc901406d80da0202000c06d0001161623d847919491126224858485cf0b241a182e68e2b35e47f78dde8e17039c0748d848a9b) (ReplayFast.packedGroup 6 0x21e405f84b508ae0cc407f854a8a5f40c481486890d0a14bc29d85470a8a13ec2ec901d2022391c81c874b00ee414c30345658aca178a44cc23d064a22624b8c6552a6d1076663841d1b6d25be3f7815e92db2054998496b8b4a308a4b4c5c10d11259e240904692cb117422d8d2892c711dc23d8cb692ab1174607494d8d764f3410b47bd88ba116c580473f880a117c1bd815b2a5d1cee0548ed68ddb1cec39f93848d730d3c2b7c45d20d509861af87bd0d71016e1b08485013209843de877305820cd4199805b23f60b443764261a32605ec1338261086d03b656680b5181102de1b1848b08de0b2c06491410e7a45f410f821d29c500ae07a80f9003d000635680ed277215bc0158001016d2506064872491b70c8c5f248cf88ba2f7a465c43b2006276c20691e8915b1ab44674165836605922b9c6ad11fa236c2b9485ba772328a3fdc5a10fc11da633486e28dcb16cc364885a82f31b243724165928205940bc46db8d860ae20bcc1790db62e6c4a091791ad619ac8828c2102a2328236dc94102ca25940bc89410db6255455e864d16ee05445b246db928205e44b288ad1196054433586db00e61fec36486e7120a224c56980eb181e0b241a1876922f21ec48998c3e919701cc0838ccf15d6323c07583430b5a1b643b488cb1ea922b64b281790902258c4a685ad01e222b49ec496582f225044b2934b184125964a08165035e25040bc896706ea1b649a5876912362fac3d0896492cf05944b347fb8db6121c5e6866b0ff5259e4a68cce92cb1204078896327b216842d487e10eea2f124a6cbcd0cd644144a649638d96120445a86e901e224145e69101204e25323fdc7fb1065129e1b884a692c302d45ef495f92be3b22121c12d043e0c1418182cf1492090c02b495f959202d460247138d761c4a4adc6c9003905e64a086df0db216440bc868b206219ac334865f178d05e636c8941091220cc40182b90d861da43af895b0b4216942d9891b036a05e456a495b92821b643b4848908ce40a43e684ac86d70dac10f80a1297a4e123fdd5b12061157e3fd855e909b105c42640d581aa47ea464c49511910076356801c916f1b1c4ad42c586e20b12422c5a5116d160621685808eaf192c7e8421b8eae086a392c47110890c96039832486a70b2c1a9458b892a162a18bc3f5062d0e3e392838e92b71aac4e5458d88f6422a0afc4050b1900b6016815e92b311e423d8ca0870302f41c0495788f60a3a330c661220925064a080bd11621eec1c0c46d12a604fc34e88270f4206d418c8380851f19ac1474955979a16b455e495388da04fc41449518d5a30824a7d6210fb125368bc8dbe840344741004941817a3d447068803063206d44a048518802128205bc851016d252e36486cb198519c62408670928f3dbc83c8311213d216e372885b1279250e23c83411539250649d88b0927f306c1918c18927b02d41a184f8927711b43fc8826926f1174806493591164cc43c590608beb10045cb455f8bea2ce214cc55f053124ce08d8e3680830934020803d07d11d1611f874500720b0225ac2cb09690b1604b8779058901ce96d8072924706047c74605ab0a18121b2c36508c64c4a48ed183284a0c021c3c387043d246e3db82fe916f1b2496f46fd8eee015a17fc489060d0ac615886fd05fd21fe41588270d764ec2162c42f058912d61328457070a099c25a45dd81d631f20d3c1a70bb91cc62e692ec88ab1cc4a3a415588aa055452446038db253d213fce3d1fc609fc7e74285815a4e6a0d6c05d00c24baa068c1ad10fd005600a80072aa2034213bc60304ee0a14a8d427784ee418a0e3c1c71c590b6e9bc84870db6084c16d80ad0c5100de16588b7013a00dca8a48f3a19a394a0c1c0e701d62de2080d1ab0202060a39ec3050e7a0bfa410c0bd0632015c3dd8f508f03148c28b8e668e4f156407894028d4b247481c467181e222d22cec32b1e61138e0788b3a86570cac48d8cc2865703a40758c9c83671b649c5407380e649cc05e83bf027d06ae23b84791ad9022632f8c6680e7088c0398acf122a0222055c6c90ab216942cc408984461a940398ad50d9202ac22d83b515ae23c4271840b0b06004c48389091222110c23d847708f2227441f88c3109a2b0c5668ac9072e20842508aaf0dba4904a7a880b03660cac07e832f044a0a2c3b58679035602241608ac489c7197c56b40ab80e6088c56540738d4a088c03980ab0b3a313436485ad0ce22f9c07484e30d5a501c625459d8b3a02ae05580730d4a088c3938c4d0b5a1e0432486790dd624144839101113a2f9ca2c843d0886313c5b087f1082255c23c0c6c90b5a313c5f386ab01d2138e25f88b52baa241423f81870db2237c2718c3a8e4f088c03980ab189a1b242d68c4f267a197c484883f0db623cc24a87f107f620743ff8832815701cc1118c2c80e7088c03985ad0b6602aa2edc3490bb502aea038c5e80e71a9411180ab124601cc22d840b126e24cc45c88bb1182440444e88fd097e1bac356866b29d62fac5ab913f29ae1e043f78157039e2f92039c45b1266102c5f686cb20ee4f4c61188c108e223f437486ad18be44fc39387f3043a01ca499c45b081624cc49a893786464f4c24e89a717ca11e45ee861b17c124d636488b91182440447e858329d62fba499cbed18ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5941f884570dba05ea1eccc3f07b23182297c52f2a6a1b74018800102ca05ec1f8cc63186230fc1bd8c4b08ee0c8c1f888b88a5f115c9a5800100620594275852f0caa10f42a38d91195a08cc34791048a8f151c4b182e5131632dc45c837b07e1151e66093d51b6514be6e18cd31b4a37640c586cb08b6163222bc03102ca000422b4525887a3ea222bcc6317d630c49ea8c3e887b063c0c68cb6809f029c06c40318062013c361838f817a254c145c703087900c602784730002059436f80bd04464cc49cc8739045e0e4402087bb0f8a1f0c3e382bd0cd61384342884f21ce432487690e120be1d241458031071d013e0278457017a037c90187bb0977201411781b51275115e02786dd000205940bd8c631862312c363845b017a539406f9203045e30843dd87a108f2045ca61828e82f700040b286df0b2219ac34281811f2630c40ad8c60809f00040b286df009e02dc631404f800205946318beb18620b9462581af017a30844b386a92986013c0bd87f7087b1eec1c841138cd6105c089423388fe2004119441d8b5a37ca07dd2f101f50f963308df887b3063c89243d18812116c24c43c7912647821a9d103126d0a56a1a82948263037c3dd87b724060dbc3d392730526045c3f187fd0e661d043f083030262490216bc80d01be1edca729203092a1f8c3f5927308ae0b5ca2d8352877306e49a5839e87530e443dd8787057a06d48be924d10be0b5a1cfc4eb086a3e6a1cdc0bd0f7e4e2c1b184b90d361e842bd87d886d70cfc92241af88ce4e2c34d818881f711cc3618487035e5724a2e83b9078e508c81b84372336029c90740bf86b2123423782cb017d00763638a84800303eca9a80fb08e61b0c00e86ad02ca000436386550dce241448489112202229441f88c3299a0dac20b839b073e32244a18c9b10525004a02439f803a059407d80010caa0dac36f848f08e61b0c05e818910561e841c887bb0f8a0af40da84e10d0a45f486490e1249a15a4780436b844603ea000c4730d861ab42f4836b0002117414785850bc2062605e84b90f4220aa000c6ad0bd219ac373890711aa125c032810d1aaa28bc64a85a508f64e84add80ef03121494000436b892e4ba403240fb86d60074356816501f61b1c32a86e7120e244447388c3073e11744a194fd075202f4a7280df2406306c3dd8805045e06d449d81171832181c61243a981f60e7c35686c70caa1b9c4829101299a244446186df17da105c2d284a1069e2b0c818896920510e7e35686c70caa1b9c4829101299a2f7c6088559073e5394602439f8d8e195437389111186241c23c898b180e22cc8c985c9182503ee24b86ad00ca3054634866b082e117436485a500260ea41cf847908ee0cf461380fb18890ea65f886cb12ad03ee36e872b0f7e03ec1d483e522d90dae0b2836a873711dc38c960686d71c7c35d805a86b703d43cc421586de08521aac7ef0c8a4ee21a9d46522d90cb608681650dbe05343b2859101b62f5c3428f00803b1b7c00e810d04e219542d981650a5d09c60b2814d1131087e36f821e82bf063c0c68ae4816f195410f401d803a464c0b2805b8dbe1a7a00ec2712a6a0074138816508e61b0c41486550975007605b827100b605943618473017a4e6441587391bbe331c36586ad0b4a007420e8905097244047f78d7880b70544356934b26621b0c027873900821fbc2328165017a057c8dd9405097201fc21b805b2761057e05e823d0d8e19543738909107e241c473832d15c6057c3038ae515de0e443dd817a865b08f436386550dce241c44e89052202411c4b3843d08862bfc58993e70822558c1cb822715ed09c605b86ad02ca09c411e80db159e1b1c32a86e7120a241c473832d0dba16440c088ed15ae3aa42e48564865b1ab40b2823d0caa119c561818d12ce44149b794331f522b24566835b07b227149328ac52afa0e6a138c0b702ca0d4c1968c510d5a1b1c32a86e7120a237c47186c729ca02f460e920301be31343ff875f0f6215642d288450b2e0384272916d1892061c13885c1224a251c62787c7022d0cb60b282958dba12548cb89192482119c4a49433065a0a521a9c16503421b7c3568c510caa152c81887bf06c61a2446585c10d310a4e93980bd2406037c3af813e81eb0d5c249911f059611a412492f701ea04b49f08cec83a3169433840b7816e059496d822303a108563df898083a3314435686c70caa1b9c61d8909107e25bc93940b7816e02f43d682150e3d02de356816503a20a4c237835506d61b1c32a86e7120a24248808109016e2c8c1f0846f15ce4f44070835315f210344b8815702b607f435e8b3c86d7059405b823c86ab11bc1658354852707440b2836b18a22b3c35686550d8e1b9c48291010526038407d93d117cd0dae0e882cb08c60d561aa87bf261e0f4485641d184460dac0e8841118590dae111816506d6151c2f1836a8c0f1fc49cb45e38d5a1b1c32a86e7121220fc23887a7104e50049014547847a50d4628436b8d5a151c2a5836b1586259c564454b97ce259c60e436b8caa118c35686c70dce242441f96170f4e49cc8f9887f0fc60daa2a3c5470bd222b22a3c90522022fc46138fef18d10dae3ff836a8a8b1d7c30543f1914a0e4a10fd19307e102fe05f917d0f46087c10e9510817f0d64165848d08de) (ReplayFast.packedGroup 6 0x1e9c1b7917923e631c411780cb0c9e1ccc3a087e10606170409c8c5d0d0613c4ad445a386960e2c3a191ed1dbd164617c8d5a83fb03ec2c885a303fa162a2f0d4e51961162e2c583630bea11b419c81b30f7e50142d88c7118d61d643b385590fbe28942d085c101c2317496785e08beb30e42f1d32f08e64e649d885b083fb07f469d94e50366325c9ea8d5c84c30984124844f0b6302f4a02938b0d3601fa0fec38b2a5616c42f0825f086607f22f0d4e517e516c61c5952b06c6083421981fd180606cca0282478696089ca3b8247209d07f61b186c3265e11cc27081fd206e106c04180f9028a17047ee8ff30696579468a420d86c6083412fc6c308e607f481b841b01f2021412f896c841b311c1bd81b3017a5014638938b041a1a6c070824904c2113c03f45a3873616422cbc3630d8611cc0fe90370836020c07c826512da05122c8c35701f5162e62383391b2516161138cfe8aeb073c2b8c89d117624da2a2c0bd0b16208418383190fe638ca25dcbf3188e31bc17c8c70813302f408b80990f4215c40da44b797e630e41cecc6b08160d4e1a98fee86af0d5c1ce8ca72a6a30a21d9c0bd0d7651dc15f439d86ae0ecc05e839d0f2612dc23683810a4a325ca5584ba8a4b490424a920301be516c2a244bb86822fcc2928c46896f0ecc1ab839d0f2612dc6588d311b260d04a958524896f0ecc1ab839d0f26305c1a08bf3188e0efe1fa8524873b1b0ca9a833908e64cc40fe9399206e325c65e8cb10f16055c3f780b107ea0efa1abc3b306ae30a4691845d1ade1b0c19c847303fa4e64ab98d6902ae1fbc25b435787660e741ab8c16873b02f481b937d265e0ce499893990162055c20d878b0f421fbca9584bb073a34c225dc3bf1a76356c6ab81cf0ab203c444d88a122022364a3c85751aba352c18c86c4877f0d049964381877e0e021abc34106ad0ece1d9848f298a0e0c5f943b3891e0ecc1c18c2887670e3c247838306ae0d041a28d312aba33a21c7c0bd071e47cc40484ba870740dc997833908e64cc49cc82f122fa0d763d087fc86af1e4c23d849f117244047f78c6a84870d742c24171a162379a0b1c3f52a9500262498357059611c400480f9070645f412182670f820eca00fc16302e2007a24dc3450935162e33985cd129916162139526893b4f4c24e8479194d15c6117925285b750c436995230d6a0b6a0c1c183173a03a45b74565828e56fc052810a802f18d400b454ba40623e4972449b882a126a292d1a71172224c452858a87fb1abc89343c78d5e15642d18570873b41849f58936862b11b418a42dd89ca3eaa0b3c16701f22892087c6d105b903ee087809501f50b6e16d87b285074cc430b8282865b0dd417b42d786a20b5a087c0fb25fa043a179c39d117211e41a282d685bb1ec479d42d787fa1262087c0fb0c6a043a14ac44f05a2508a0ffd2872c0107ee0da882a82cf11aca1d816705ba07fa087c0fb0a4a043c5cd8bbb171e2d94a9a80b70ad22ddc5d9814d0a96440445c8401126d043e0878b8d17322aec05a8343052a2aec1a180b50daa54d405b84730ad22dd45d78315029a120407386cf0a5216c417c80d30de62efa087c10f170e2ad4ac780b503f60a5606d82f283f72ad4a9a80b70ad22dbc5cb814d08f649b488088b905ae5072087c10f01be1ec400b8b59068211e45578b67127a03ac1e38852802f037c90184950daa1adc3608eef0b7e531c48c924103f618cc3c28016821f0cb45b68ab306920a5405b85691716053408782f91712464c5c8432d86820cb414ac0db052a0bce75982f326fd0cb62b293890b4216fc19680650ad312a43cd432d8a9621ac8808841117224dc05b86cf065a0a7c2ac80f129a515961a0845d08f22ac405b9331016a2dcc3c5840127da41822a5d26d289602dc55c452f91ee225a292d37b01f714bc5be852501f62daa297c5250a5e2eb40a581a1158114be2978bb727aa2f6c36d8b6a8a8f11e41fa837b13e624da292c54729ca151c2a58bc316fa14945be87bf0916159416583592a3a1c922b2c47b1582052c5d6840b1726507445c910128b22f522a5c54729ca151c5be854b0a4b2edc0d9852517b5152e1cd85478a8e54d45b5454796fa151c5c9822316d5151e5d18bc3068214bca5f84a1117244047f78bd48a5f02dc5b54525a7aa0be45d6919317b1115e0c388bf227245b221ec471105a544c1d043e5a182437c28c8e7887070b2c245838287b356a476d8e6487531d848b58334865b2ed42008bbc85af17d45cc4295955e02d45ac411385f2375a064c1b9073d02de99887a104461b0c05e8473091e0e3c0c483a880630b5c901401d87e2044c00e80310002059436f80b71b8601946ec953508ee19ac66986cb220a17ac440845d1d1203246a8411388ae0a5436383e5003a0fc40008c4b08ee044c1498c0f12aa0d0414794e512a1044e400818f0caa1b1c878811311721a3c423429580020594631401d87e200c400081650dbe464c00e9535269619ac34281b9029a10f47d9401d87e2464c018800129860f9490187ff052a1b1c00e890511c60f6214ac16507ca0a5436e823d064a0cb222bc001006230fa1f2c3f12326530c018800102ca1b7c0dc8c3f07ca195421e86851f650f961f28cd287e30594297817b006200040a69535037214920bdc0310002)) (q (ReplayFast.packedGroup 6 0x39aa120d5c31ced08fea4f9508846b325c3388cb08193416c85a8277052209b402f8e6280130324a03800882cf04bc920400980125044064400982ce06fc11f8009170a53ea004c0c9001209043d68367046a11c441588272812505c34d87f5061220d4419875f00ad09063d380c8847f0e3c00440f98376479a004c0c92822032407c8167037e2504004825b048103e613d823f1b3e36e407c816707f206fc120c4350192059c38f86bb048108fe11f80f918710c161bd8660847f032448a8167019209ec97481bf086a102411f427b84f6032430380f902ce06fc04c9541124509ee13d80f918a509ee07c827b01920dbc0b380f9037e096c18286170406116c24e8c6a860b080c6fb8da70c16360a120c1bf047e30e2107c0830b8219e430e415581261a0a00fc303060a090422982cd033a084c10786a101ee007c0aa42cf86de1e9c4638091085a0b3c93c43838d7610f20b3c16701924ba496d8c5283fb0c0c182874108a63b520b3c0c908e24cdc06492e9092e31942fa871f0d364e2a07cd2e901930324236933701f2059c06481bf071e0e0401891931a7635742c88c9682cf03e46a980c901f6584c0fe8d4681f3068407c4031871e00c207cc383037e03240b380f9006311b406f83810f7600c21c1c167019203ec123c46d017a5394a58852482cf059c07c8db91992032423683812326379c6f284b101c237840788d7b06c60836a0287bf0b621d9c19a41458b8205120b3c167037e07f466a80f9070607f40649193070237ec17c8dfc82cf032407c816723260e0425d416781f203ec10686c30192091c9cc87f90fea08742a48166848f329c6b783812326362c17c8d88841b52fc064919327321fe43fa88212946524c49b88b92202238c32a8cbd19b2337466f86cd1002449207cc38f0193068407c80c9037e08349c08c16841b351c0fe8d5281f3068407c820d065a367c06481bf03fa369a106c1a10192091c10680f9058e151436e920301be49043dd87850765091e12380c901f24cbc6294247819203e41068247065b16f412fc7a5017a4cdc08b844b0f7620c43ac87d6848f06fc1c181fd19aa4f542a28dfc841b026407c41a9875245ca07cc1a104be03e46c98dad035235a40d985e105f236ba0d4d52b1b3e0d046c98477019206a465894b12406037c92089191b5e36ac3ff87b101c2061c36691e10a5e4c820d4cd9f065a24da07cc0f918a603240d4825f01f206fc05e94b12406037ca3b87bb00ae1f8c2c481fd18c906a607c8c530352097c07c952b01922fcc614820d06c606cca028433048e300a0d4c0f90351097e07c80c904be367ca62839b096e35a212fc25f01f209ea1abc6631ba509ee1cd8c2884bf03e406494c503530e7462941719e1e0e42065d3090b0e032c41940f9a69603249c081a901f2367c6d3858b06ad03e607c80c9037e4e040d4838306f6117ca959037017202c49be81570d8602f4a9a9399266215843f793b10f160e640da889b11421f94452888f1dae05c40fe90611b0505c60b8869881f3032402081a92a5640dc9be841b010602c49c084e1037e0d8c12f80f9028a10cc13d85c10b46089c6e98de51bb6131482b43839b7207f46e241a98352032213dcd0903fa343a0d4c5970273123c1c140c98342032409c8c16819304e461c80c90272314a064c0c9027206a413d42c78f4a08b213dcc470a8e5394614422d817a480c06f875f022d032609c8c53035203240d9822c847f0604aa08f86845b06a43228139827254d40d4827a827304e40d495351a7634c45c98d47192e4f5430f84a922ca356c33389ce827306a4a9a827b027206a421a94bf008211cc1d1823f058e08b46bd8d09067e57ea116c743045a151c67f43a3827206a46cf8cfb1ad232c4a40845d09360cb645c91011fde36aa163d399035210d4a5f8473017a4cdc998881b0fa61f1c16384a929460ee2163c4730d864ec4270807f07463d4434294a32462541c7d84139835254d409c827b83660326a5180c8847f4cdc07d4139835210d41b9823f27324cc43fb87f30f2e015c3b982c729ee41143ef8139206d08fe02081a9086a0dcc9cc93b128be1de4a83868b11c106a619681a8813302f41458098845b35a43a18cf6835302dc0d4843b083202f48bc828b013206043428f871ff2194413d864f2a822f620d4c39b06e602f48bc80b7051602640d48c5317e608fc5d18d69045a362a11fcb6b047e0d046988d5d045b5504116423f83021b14aa08f8483530dcc9208919240603cc11781a90eee08fc8ee4719812619fc0fa45358a6a4902362c6850ca23f9234cccc926962fca2f5c4770bd519c61138c828c3f187c6d7439d873a2fca116c41704591986204913107a11956a098654858f10d402082c6887f10fc97f46559b9253046ff46459852151c623461f9b1637242a38d5c808311cc36193390081181e098838f196117d60fe85f50c0d185e3d380bd091e45e41c7871f24e636bc6b48dab0d3647cc3678559106a08bc3d887330ff63cea167d439059e1fd44ff4607a5d230e4614860725d2566c6378c6b01e20e3c62384b1070231c2258c61f096251e22fac1fd0bea4ba40988c6b071654ac5f98c290c17116c24ed019093917d62fa81fc8c0f04c45f945f5a5d20e2c23887a70e3e49cc43f86bb25121c7c35d8c6f24e6) (ReplayFast.packedGroup 6 0x5ac1038ac7159211e44a183411172224c8f087b128aa23c43ff840b0cbe132a024c64f009214d460540498a6a53940b5864f0c8a1aac1df8065183a5784363864b0eae241c485890911ce215c41f879d0c56055c0ac815d1876067c8b680e1135206fc36f8c4d127a0f140bc8c4b016601bc024826d04e6109c03681f109f61a0a315c7f10c551946a72816a8c9f0efc24b80650eae2444461864529ca05acaf095588c8b125436e83bf047a1d5c48288e30426061ca6d940e84db313425f890b10ae16b4605820717f60d3411390f7024e01ec0588c490b6e09b22cdc42727190efe2cd8c13077e190629a8c4e877f130461294c518860efc0b5459b8a6a52c4260816b298a166c6138c15188a0efc628459b8d5652c4260820702ce166a30fc40b12590efe22f83be8b37187c48c818724820384a6286410c8a166c29a8c4c8c8b14d462546419232061c92080e102d6116c320859b182231041df8c228b37192c2d285590dc6241446f88e30b3653b4a07464182d6116c6108c0f187e0efe1a083be8c7725ac610462f892a246436e86bf29ca1624a5789288c570fecaa9461f8d8e1902305c6910f1110662da85af15d50fc648888c312862f9a103d193040d0c9e1198c08840f0e2c19380010d8e183c0b58207043e106466d860b06720e8c5f38bdf08f20d041f8441987160c9c103821f0c160ce420c86ab1242304c4a188b9220218767f78c6688330e2c19380010c1e087c19c84190c16081c24086c727b21b9c0788911118618744a18c4c8c3b0e2c19380010c1e087c19c8419040e12049ec80f11821185e93691031285064e24093d92b7603c40c98b308b2f30ec1198c50864f464c19344618ca6165c0c48dc0864f087c19c94e5064e2f7c23083270366129632984a488c30c9c0d9838f182a165c6044327a9ca185c1d1959729ca087c2308be708ba087c2308be703660e3c2888be508ee0c9a30bc6170366106230bc61d03660e3c30b461d8c3e117423686ab0c39187e10f8461189e06cc1c78c5105f230ea30ed1eb27420cf4070820c8c2f31b42cb8c428c174ddc10f46078fa64cc2302c65f182517d61a791ea8bd31b245f645918b2211fc62144b38cbe12ca2f0c351069e2fd22d1c9612b6e323a2cbc47f032609c434795ba8b2316b407488b48b1b064c2c6458b83c224622c3c35f049115be36e872a8a93197c6eb452f8cbe350a230c461085646ea10fd1932a3e05945eb821e8a4b51dc90d451f88b24cda288c6c70bd10ca6194854887b31ab45b241c7ab520f6476d879f1d9d070e0e181c68977228c40785ad1145060e0c18abe846749b40c99101120a4b54af9868f0dc208ca25bc0012326183c02d44b38cd23522005c00b03e505ee230817a80030e04a8f80af02d612cc00084b706721ab40e88c68896f0ce45f840018d5a00045bd81d117a512ce1c0951f18c60ce4258c01d179d10f62d9864c885b0b2419f934c850f16f4066836f050e10f2214c65f19250fc6467886087471aac5f7428d8cbe313a0c2c01d178102be10380af030a4ba460c40af840e306410380af1ac24d2c0c240af840e345c22e816b193211ec05781850d964e04020932f26fa40dc6b28d7f0836197c00988610802105419e8d5f04c633aa0c2c20716260a3468b81851ac24bc460c4185840e2c4c1468d17064a194c0b58c9908f60612146c2071832081c1468d6102d63264057942f1aca0e8c17c93691abd0e8e103828d1ac21b0c15c8d66851b05ac1038c99046222e488094eb1ac50a1e0498286840f02bc0b58381040e02bc1c7919306720a3461343898d563092146cc2505f2306a138c1930465081e19c8be0815f02bc5ca8c19214e0fc20c2d3a91ac502be0b580af051a2d6c9a583a30d9657dc00e8271156a2e6c0c286ad0dce241488088df03062e74103838901550e8e5b7828dabee00720bdc4291fd902be0b5828d015e547c0b2801d17422dbc5cd818508f61ab4add8193071e2e5a057cb990cd63274365817b08da1e949b895130fde35dc60e83ab2c221eac4838157098602ba146c16b051a0c940c28073043d0a36a8f817b003a2dbc55a8b871736563c2b741858c1e10b20bdcb99000235ca0b5c28d25b60e8c146817b02d60614616416b8dba12540b5846f107644448cb860524050a361d1817b2a6a061429a8c2c82f754d436e8185074630b45ae828d02f512769bc96008773194cae841798b5a03ac7f58178875f1b242d48768830b0ee423c8247030a49040708167093a1b24a9a81311862037c60385a50ab21ec41d7449daa6a30ca24dc5bd019a4e541ce43af86820eba0b3c0df24061d7c35f84950b7a02f42c4825f0f4a032c3f181670ffa15ec3f0443d819a1ea43158028885b19ac3298ba0848f091c01844198ca6197c63642938b4a1b8a123c293048d0f6e363862e803f033423487a906de007a0c2c18507730e8ca9a8c18830b0e8c0c29535159506161d19535186606141d9c7b101bd0e8e149846d017a0e0429243118c76319a187c6df17921a2481841798b5a05e2102c18b09660814188830f114d0e762de80cd0f5220dc014436788f61c42184d0b11256554a13dc5bd294d09de3df90ad09263bc48e4844f25ee0f6c199408b81160794396426d9f7a4d4473a42418482096e12d878107c9096e288851d0a3e))) (q (q (ReplayFast.packedGroup 6 0x1ab40f98065043205520f9c0470d5a11740ae81f30456098e329834a8457117432980af068247aa0f9c0470d5a07cc0ae422988ba0d2a0f9c45d0ca608a2023c15d08f61b2c22e80cb040e011c4408da503e61eba023c0890196138423d86cb08ba194c1158047093e218445c86ab1afe44047f78df2808f081c044804101960d0403e8047015d08ae32984730d8608ac355846084571174114d3a123d60384183407d869e576a023d3990fde06fc086937d206e40447e38157083608ac1148227008e020c723807d1096454426684c90a2a22da0aec0cb01120124103870b19b60bec0ae80490112032c66d870b0d8e1b9c483891111ce230c02482070d860104239826305520c8c20584a12b420d3c0c48ae48553250c22e80af2c0e06246544263928611749be903702ae106c15489bb0646102c3ce84a118fe32e419e8262855302bcb03839b19510576657937d206e055c05880bd0a22335c998815d0f161e8465d84b90b4a0aa217dccdb0e1611746568cd30d8e102c00986c308e625640c48962857f11dc9fc42a98dc615cc483889111aa418442d429d8ca61eba10cc6490432197c3348dec843340dc9be841b010617042a7855700ce206c0a241f38cbe37e20aac6df03e6055481841f388f61b7c9d091eb2b76004c070833d030e0fcc0a2868303e506ae1a6840f0539069648888c3040e321c22d83230bb632246428473031104be103812e833f57d4695402f805e086439492828197429c044c19f011201240658acf17ce302c0839287189a476c2d68acf0dbe06cc8148ec900ca165c05a86530132312c81885b70d05032e024819f17ce022407080cb1896313435685a503a222d460e847f073630ea065c19f040e022460585bd019504be2c18d2c8197097c2de87a5017a4cdc2c4844b2762032c09782fb075a40f20cfc08901c20124103819f034a0aa4365847b0416440445c81ab158e303c35688488553036c130c261158506960cf8089034a1b2c070847b0416440448288b9040e0aa44ad89268553081cafa8c30834b067c0248bdf17d60d545f5820717c62fb44ad89110736230c46d419f81120384103819f034a1b2c23d820b220222e415481ab88ba08c49e9840b15950696024819f0112081c5ef8be3020e2b0c1a7840b03662fb42748064833f022407081a50d9611ec10591011172147c0cf95f5040e06ac603419f9172127c19e85bd033d0aa6afa8c06834b01242f485bd00922f7c0d28be11286230447e858304be2fba0d2c5bd0551067e3df87a50fb9022602481a50112067c06d8acf18162f9c6268c4b016a46320cfc089034a067a130c5a31d91067e103819f04c20e8c62f8c331822116c1a7906a84c3081c1da87bd15aa2b4c0e885a515920c1cb05419f80922b0c5f68bdf04c211740cf4089809206940448acf17ce0e8c6264089834a081c28f82bf0d960c6c83b83a31822308c11884930f7e230447e8089266e162404c820d089e1fcc194833a874703a4798431b88f61b2c1da8acb06362b5c20580130ca61514032431b876a0ba623d86cb0c3d0afe28f8049034a081c5618bed17be2f8c1a785ad033e0e8c2a2827500c9067e2d686c917be0d3c1038be3097e247c488847908ee230c5f08be50636067a044cc6701120eaa0d2c3c505d20694626832d18961ab40e882bf18390ba61e282bf05d206941f886ad0d96081c20e81d11866304422d834123d615143298c68883b1ab4103863b0dd224444618099127d0fc66078c21128622e48808fef18bd0f1615f82e900922f7c5f5835597c20fc41aa43bf8d5a0742174c32d034906463348c2e81df03bc0c882e883b3024c26785b929ae153c27781d884c31ab45f541a5834a0984627428d890203c42d488b484c3197c0d282610d962484146426180922f9a0d2c1a504c10d2e23d86cb0f5d090e1fa858c8357250c05741a5835611ec3658c130d56069430286e6834b081c0d28c068357090c23d834b0356440415f861d18490d2e3658583048609b623d81a484871b2c1038c3504da44041218c3284db24142c142438d96081c87a8fef030e02bc2c1845d08f624444618a9d06962fe4121960718550986136804917d6081c5f1826106ab256c5f6426d84da0124acb426d809209b40f8428d8dce241488082bf05190c1e19e820c84c32f7c1f889bf17c20dcc13042bf86c60836124844f04190a4e3648292828b024c0a242a98f4a0d8c3df87dc851b30747f78c4c84db16f41d18bdf17da1b24373891111860c8c0cf89430f4a02f42c48be506e62f843f08733097107c6024820717c506ae45c95f4833f2f7c4dd8bdc809349040cf86dd00921aec05e822d01be480c3d0875f0f0a0afa0cfc2c7009354d402441798b6610720aec5a50dc6241c44e88d506aa073a059c2c90682116c1fa8571126e073c45d87ef111653bc439404980921904a728049077e49040708ad7182605ac1548c24809301241df9429016653941038c2d051a2b3caf08c1d1816490407086ab092a31349bc86c90dca05e48ed8c4b00de09b435f87a5017a162406f9179060e4ec40659393244a15ec8e282c081670efc02494292482038435594e502d602ccaf0885d097e3044a72816b077e0124a14924101c202ccaf091790d56102c25088bb118223f425f8c23035631041bd956a8167) (ReplayFast.packedGroup 6 0x3082072c0cb004e0044afb86ab15a62b540e895231591032e01380112bee036c02480cb2b6e3b22065c02700922b0a042cac52afa0212061d37d206e548c059d33127324a8c17884d281171b6c0a64089abee2fa4a918c1f2bce1932042c22720bd020e5658be3087a30c203ec0ed187d01b6036905105be2432036d05d1dce428a005c00b03e9011e049800b266900fe04985c10aca0512013c1a10023011c01f80490022322c0658d3f0d5a01b40138b05087a06cc68c406d807e00446a180491916032c69f86ad040e34940448d45033e34cc3618473004e2c1421e81891a31009e01f80110a5e350c0658d3f0d5a009c473890705263502013c03f0196004469f86ad040e3494044937d206e055c058879d00fa35140598d3c803716cc375890b10ae241c46a890511be02d435680e901de4c8c462801b274a04943c6834d004d006e074801a808f4cbc044401181124cbc023803f019601248e080112b5a1fa42a4865f167a10f40d988d680230214041803f0196470402380890092081c4a586e7120e235409780b502b2020c1038049011200fc02380cb238202144a580c3025e02d4373890b10ae241c46a81130b6602d427d88e7113a222c0df8cab0fe2022ca4884c7002209cc0d989e319c63274095812701c60394036401198f22b74008412f92961b9c482910115ce06cc47540c38dce241c46a80c3016a04bc0acc113198904be2d980b511aa044c6558cbf0fe21314a4840c391ce2c8c59e8b370fe216bc262901f02e65242045c7f10b9605649994085807e032c8e0804901161b9c48388d5120a440402380650106022410386c308e6021493680c3016a044e21e847326624e643c593b1277216c46ba40c3965a0624475408581161b9c484883f00ca32ac5738cc50c5632cc0c48c9d0dca330a041c089019600fc02380491982020c3658dd70b06241c473808908e61b0c065803f1bae081c6cb87f123824df481b942302ae02a40f64083a3822ce4a808d7308e61b0c0328113031236ca023c03f019602241038047010a05bc90c80c3010606641dc4085808e022401f80cb2b5a02ccaca4083810621ba023c089265e07bc01f80cb23820224024820700824df481b81570162106c04280b3008e1b2c3738907113a04bc6cd845f034a36d40be8d05044e3f1a097c07d1b2a117c3f8935d1a0205f46d8829722510216044937d206e106c06584730d8607bc01f91c10092081c04586e7120a241c880889d11ce04bc2e080851bc633146ee823303a236d40c48d76810b4df40ab819b0f3a1fc4663935d0e2a0214683412fa6fa055c0978d951ba21e746e741ef811200fc0658049040e33046cb8dd70d96117c3f88583120e01049be9037113a055c20d935d1a0605f48958db283db17942e38ed683331704049816f243219fc38c81ed033210cc1b987790aaa155c8ef85ff0a5506961fd837b02720e620cfc7f107f60c220cdc6ad1b3a36642fe890711ce449c09cc7ef273104be04586ad077216bc3718905114a1b0c239932f26fa40dc0ab80b100fa011c6f18d9b216236d40c4813881171b1c3658cc6808f331403e8cbe807f067c04580470d9600fc356812f04da066a097c6ad0116011c01f812e833f022c023847b007e032c1038b091a5257d445c910128b235320cdc95b0dd216cc585412f840e2c04b048d2a81170224023847b0d9600fc065932f03361ab4045845b025e02cc25987ae825f116c23d86cb094a1eba045c0cb007e011c044932f03361ab49be90370162055c23d86cb040e04bc696808b120e244405988d511ce230c69791270fde21cc3c593b9033d066e10389651a52353c05cc6ab05d1022e1038d2d00fa349a023c03f0092032c647804715be16cc04486c30116019405c84290cd205bc2e68c8d07d21c4c10c40b9834a1baa045c1a525a9011e01f8049008e325404480cb0092323c997937d206e02cc6498157016201f4646408382de4e1c041921909aa02e40cd4047807e01240658c8f01121ab40248207190e4cbc9be8c9302ae1e7447389070bfa324201fc03f01161ae4356845d0d9608ac02380cb040e07bc47288c111fa1ba42a282e9115107be35c81ef118223f44ad8b2883df250c0d980ae811708ac01f86ad008e022402482070d8611cc04581ef069e02d42d9820e83df07bc4a181b315c1083eaac88bb1182235447e86e90d2a4b420f7c8c111fa256c576408b88e61b0c57180b5055206cc45d8935015d020e0b786730b9a128c90c81ef03da113405c8083011500661cb8443003102ce9be903708364cbc270820e80fb1ab42d784c50cba01f448386e30d2a1a4c29c407d91aa239c34b403f808e032c04486c3045600fc11580b30d96011c0658089040e0a7403e86ab2bba102c1a7827502e901f6103829d08f6117411486490db202f40d99331273201f43d0849f0ffa0c6445c87e522021c5a14ec45d1b462c9c355865f0be909d60748df28457081c04486c3008e032c997903701721b6405e856126624e648cc835c807f05bc2e6938707d200fc10cc73b01b102ce0658049040e32b40448047265e4df481b8cd102ae02c420587f1043232842b880b326ba55dc65b8c7b06f2167a10cc1b3008d07ce1bf82be82bb1b1c14e4155869e16cc13a404781124cbc0ae86cb08ba032c04484e1008e)) (q (ReplayFast.packedGroup 6 0x6840008089003a03045cc8159008e0e6c1198bae8183000400e80891776011c1df8bbc811303bc0608001043e011c00e8089019a11745c440ef8182011c000821f08b6033623d86cb00020e6c1b184eb041a0384acc40c18002011c0b2801d01822e8407783bf17a503060448001043e011c0b2801d018a03040578b890c2e2e92060c00102ca011c06286cb003a116c06082431765031604c805a8183116c05d8046811300040b2836f01120c3a05dc6ad04c5011e05d934b000200745ab84c10176054405d8001003a011c10f816525b6032448c80df240606ec07c87bb22fe4104a3b824c81770004060801d16ee1ab45ba816516f602ec10f8b7108b602dc5b9847702b90306a9a80bb8176000400e8b5681775394000801d008e00740008b61018201f422d80c5015602ea062c47902ca00741ed8816818300745ad40bb82ca00745e985a501dd011e023816b16e102ae23c815c8113170400f402b8d9611ec015406788e21e9c43f85b08003004497480008057102cacc401f88e21e9c05e871f104e1f743f0869b0e661eec3bc813f00ae0e843f191c6800300441b780010b82024c0a380bb018a03340a280e1003e317c36492db0496312c5f5847b0416440445c89052bea160c618959b18c1007e008836f000217040498147018a051400f82cb01ea00ac01f84930596506c3ed82fd070d007e008836f000217040498147018a02ec12592db019a051407093f30216019c00f808917f631342d2827e81131ab404485a50c762fb45ff86cb082a0d140ba4089ab3e09fc5ee401f8ef20b042aa929080030044000808918aa1ea4066849b1d26007a044c01125b60004624836f0286315c2d286ad0ac62fa40bc959f05960384124400180224b6c0008089012203cc0608beb18be577c625847b0b521bac48289112202230c7f795f5184203d461840898002004496d801f18be577c62585a902862fac375847b120a244488088c31fde57d43d38c2106b630c2000c011011203cc96d836f01ee0004a0d84710b61000635686690b5e252c3718909107e241446f8c4d17ce307407880ab108a13943d8800118a230b43018c3b07f611c43d38167129d03de3348011011203cc2d786ad01ee1b2c23d959f0dc6038448888c32bea04b41df80af0596161a096c011059e30ca07bc6ad00220dbc5f683af120e235407b82cf17c503de1c584710f4e20ac413869b0d762fbc0fe80b1078d03ce048836f042a490448c86dd092a531407b80f3032e0674a39812d046e4e541e982c081131ab400892db06de05bc6268bfb075e1db4484883f026205cc16580f5185a103c1ef8089189d05ce5f386ad189a0ebc484883f120a237c3b68c1d01e202ac272800118a230b420783df189e1e9c10b416f80220dbc0a1816f059603d401f416f8cd216bc356816f0d9611ec3718911118657d405788af02e505be3568bdd17da2f841d78911118622ba0a1c131002102263d383828053116c1a29314803f0dbc3d4802901120a1c06685bd02de3f6400f8143028e15749704179983e315c5f483bf18a905ce5ff828d17b905be3d480290112033475241678fde1fc441686bb189d058e1d290fc82c3089c0d5415982ca061200bd31b002d04be3688f3a824f429c2b4412588b6058a089c45b057d03be0b284b081db11f421640e5aa3e059a065c64904b503261ba83dc81130e7413d4085897603ea03ec01d07b101ee386828a809302bc6b44047871612da000c38b000100760df801c807f11c4aa7402790fa1d4a00dc53b0501004606486bb002250bc00d82b9182a00440648027285e006c04c8326804f0324008942f00922f7c00dc047007e0044064942f01b6009c33f80cb0bb206fc10384670d7620a49b387f30fee1e5c02b82ff01321eec4698767058a091403d801b00fa1d940778c0080fb036c329823300fa3c0200dcc31186630dc329801a80f7081c565823d0ca60212023d5f7002100fe06480270cfe0044a17804901260dd42e08145028e0294023842f00f609dc01f407b812619fc26781d90a9e1d6c2ab4027804e0044064942f009201ec56895f718aa1ab4044407b80f64cfc008407b804e0044064942f040e57dc07285b501da2fe40c88c3100f60d3405a81f681db03942da80c90d76004423388290fde50bc06586690dd6548c4828909220220fc1f380ed17ed03be1138ed281cb004410380c9285e2b2c562822708ce55fa065c0270022032c24480c901ca19fca178049040e119cafb8545017a036cadc82bd1e021eec4188767058a091476982270ca63202072c0112bee012400880c9285e009c5f486df01b656e420c85c51df1032e00880c9285e07c2064c0cb009203246498027161a0044afb8d4f0d5a10f468f848506c2455460940c98022119c0618011004e0324065865f2a461aac563950118090326077801108ca01240658207190e01049be933f26624e64a9180e5254631cc3e893b1081e09ac06481e5049d03be02480cb17bd03b620795a681cb4dbc00840cb8022032c23282070d864df481b9523105605849cc92a305e24a4c52840cb819600440248bef01ca57dca6181790c9a319c61281af0b2103960138ad70197009c008846701964df481b878f014f4e6495180a709a5032e01380cb01ca197c00895f701b61aaca80952312be) (q (ReplayFast.packedGroup 6 0x116c0f9404f8672013a044c6811e8d00662058227003102163df849306be0974213852d2a9a0ccc40482d102d21a42039c6c327324cc49d885790109013e2f1802785c20004013804f009202ac590404faa6a009c039804f00020224a1783391b5902260538339011102ae000814a811300045958d93196254ac400843f00f901ce0138089009f088c0138147014e01cc235816d06fa56cc210925524ba54349ad823b009d01ce0008d31165632c422e8072814f000419c8d9e81130224052c00102962bcc17c8b34811300046c982f9196102168cc81b4810724649208f33119207740528930804f54d4013405b91724404a754055868634fa023c001008d00ae00080e901ce361a013c05b004e01540158001194e4f546b78223214e348c6c181071b0e0d3c2d380e90285009e00080550716009c590407d869211e4a34944a80ab015402dc38b004d01560158055000201f411190a7192e33549cc9331016a1fbc3c59061111a23a4000932f26fa016c66e407d869211e422d807c80ab00ac11180bd00024e6499887390fde2c4423986c307164cbc81b80ef0ffa492c59a848f00a901f6a259101117254a2039c6cf20ed011e2c28d3a8057429c1c5802b008e119481b80b326f9016e0ab83fc808f40dc99780b1004e00046648ddb168237942d385c90d5e4cc43c581948057088c0158465206e4df49e180a701b100ae1c58027003b00046f0401382ce10ac9884011aa9204fc008951d04ca099c00285930e7a49ba008c359091612d409f400180260044103821f08d20004039801d07c205aa00ec011040e00743d3835a803b0044a8f8011040e021410f8001064a004c057801d08f2011c1a4802b00fa016caf7840108062f94a67858080fb194c41c8233275236fa023c011040e087c00083250ca6004c057802b2326088ca618193158500ae1c78010803b0044042821f000200aa008c0130ca20044000808511620222008c01d010a00440d980c511e9007600980af00fa007485381071e6205cc023401d803a05e2008c01100fb004c111871f280e019c3548083015d016e31890ea808f2b0c0ba8be08057041c798832b0259004e009804700b6004c01582c7003900ae02d8013058e02ac22d802b00b602140b280650172004403e815d08ee066205cc91500b502ae02d8013058e016c0098085045a157c06f87c52051016e009805b003a039402d84110cd606fc009838b010a1b7c0158181015602e407a815b11da304c1a7831081733e1c7c58783086902aea03801c80b7004c02d804781ca011a02dc0130716021402d840b017602e402d802b00261b7c30794e50156004434f40ab88b61c7ca0386a9015618ea05cc05b0816004c1c58085017202ee032832500224ecc46640b980b600ac009865325aa2424488883f118657d423c94e524061ffc9738c2480b700ac02d8085030a11c499b855e80b70214015805b064a061202dc02b0026021436392d5120a237c567818508e24cdca7280df0f62312c60e8a8b189900aea9a80138056007402d832d005602e405d80c10bd210443358bef02b61fc400940c188b61b2c172847b0bd60a3c3558c6d22f2310a009c6ab08b613dc009890708862274abb405b805610440df838b010a016c04c88cc80b700ac066805b010a06fc208838b02aa03044688064818303045f7415588b6021436582e511ca11ec2f5806511720a3c88086ab076a0f9c62181a3071103360158085017202ec5f3866b010a2b3c62693a908fe026461d40bb8172021401581bf071603d449140b98056016e853801c805700ac00080b900b62d5c22d804707161b2c47288b91182440447e8583065a000404280cd17a23fbc5cf405b80b600aa05cc02b000202145b0805ba14e011a015c02b214e016c042816500ca02e400880bb02e22db40aa8b7682e3194c22d847b02ba4ea43568bcc8177116c55880bb1579016e042805b02ca019405c801116ea08cc0628bae8173088c015405ba14e00ae1c5808502fa116c015816500ca02e40b894c300b602ac0ae806708f62f820b8c6bb0e3e066a05cc08500560594032817d08b60e2c1da80ab02ba11ec558818915c100ae0be845b005605c4039801116ae02e45b4417180561afc38f805b8022016a015c17d08b606440b8807300222d5c01580e916cd05c6042817d03220e2c032817100ce066e0088b5916ae0f2c0ccc09916bd05c635f871f0022563c42e817104bd06460c8832500222aba0c8c3b508b6057423d8ac282cb0594039801082fb05f41c5808500ce06120c4c067002105f6042817d00e606160088b6082fb0214032865302fa0ed45f38c1d128a31320bec107010a0194af98905220216744758ae682f3081c0088b8917522dc43bf8ab682eb03ac5f64145828a4dba0b8c5a10b6e2f243754085abee011c00e8171010a4dbc0a2902882e703c40738b2882e34b6c008416f81d2062c10d4167a5e6542c1b68453007d056602e81b6828f109496441458fa61f34432414380f602f43618473266201fc8c487c7092104fe1ac88188263116c2038351093104b658b84e315cd042e22d931481f31e1435340f7800a136a07ac15b189d03ce24780bd106a05c41c8869b0f422092077c3f526fa055c2ba40c18d8e13dc35587f124564e5a044c0470b7a000412f805a808f) (ReplayFast.packedGroup 6 0xb6406d80b50fe2074c122816105c6221c2228a2c8033043403983250396117c063888d1116227c45d8018848b2234442810d00e6158c16c80db016a058608680730396089c16c816103da19fc1228ed2818f0434039832d064a072c113834f08be02d406382e30f16111409888bb113a4d143f881d30d760cca192c10d06490cce3f78824865b0434178432983a20c9e05a81dc862f0b6418b8c54863f0a94625431b9de6435c2b690b8862f0a9456842f38ee61bf216bc22902f2102412042a5816a024214ec33900e509c616f828f05520d140db419b8486066ca56827e82170f249e5810a841709040ba827b05e606aa102c53722ad07a60f484bd0f2a1c6a0f8c6272b5507a625e81e90a2a13f473941e99cd6142485d41cd88ee0b5a0e2c20503fd05be35a8f4e826b121ca1886d7124a04d40e6415b8ada3c02048c1f1012a024209dc54b0b8604f2048c09117be07c40ad813b158d056e60581f10c6a301423c809117be037c3d884951822056c5ac86d72bc203ac20b84a1117222ec45f8893113a215c18f8721088e30343798c13109a0c54603415b81222f7c24a81f10dae465c96b8c09275e1004982937f284e037c34081e30b160f5482493fb181902460488c15025a1b3c1058ac68123024460381e91816056c5ac81f10cee4b94472829d158d0246048919302b62d640b78c1303e2056c5ac867725ca2b1c36986b3181e080c6068663098a432426d8c11250e3dda048cc1502b62d640f882a5158e170c37d867d182617243248089181a07a4605902904e230242109003082a2fd4aec80911c8e1424290901d038a40e2152c6cf041707a460581f10c6a301483b872f08b21004105429d91724404a758c108417165460441ff83160c5a0adc1bf182207c45ac820b182a4aec609829d158e07a4605820329d603a4435886910ae04240ff8675181a105ca29872124ea056c2f095e1030e062c6038c09083e219a0ffcac716b207c437d85bf181a01e43328e3f03fe3c9a105c29d04162b1a14ed37b03e1082e608953310d204240c681f103d2302c20b9275181a1b548f241e9812a07c20b7c08903e100d61b080348093072c0a881f6806b0dd41b8836d0332119401a870103324b240cc837106da032a01ac19902a20a5c154836d053a07a4232837104160a4c03b80ab00924ab4113840d1d5e3ee47188e95013e00d493282a5245a018427d8f951f6a3c640b78fba850746a49eb91ee83d302c405a914d033507260e08e2f03923dfa065c4652bee07a4065831b285e0a0c924843681974df4afb84650d8620a4927832710561e5c0f48041278640dcaf6924b037a10dc3168483079a249440d87d30aae032a193c1e900e50c6e23286c310524b14952803b2bda5594316804f0dee1b4c0a641e98d86002434691ad25ca120c0f48436843f087ca9182a8843f087c9b681b6843f40dc058937d02ae0ae411a837b07ee0c6c978821e8637117c164833f044e4ca41714035806a00ccb074319841603ac0d043118322093c078804885e30c44178831b04910bc6178838f064e01cc18c4327864e0c9603981ee85e30bc4192832781560a3a192c2f1080202ac15c431b833a102c05582328633102c0ec4311882e06fc1748411071e08c2187c5430072137a184c6d3257d0c1e8158613202d0006000954081f7000407d42ff80020eda17ec00129450bee00091d485e30004a9542e9800252fa16fc00128c50b3e0009492858b0004a4042c180022df215fc00117250ae60008b3485530004590429d8002348a14bc001194d0a4e0008ba2851f00045a0428d800237da145c0011add0a1e0008c46850300046c9427f8002371213dc0011b7909de0008db884eb00046f7426d80022d4a135c0011be1099e0008c7084cb0004666426380022fca12fc00119a9096e0008cbc849f0004658424d80023322125c00115e509260008bc2848700046ed42418002374a11dc0011a6108de0008da6846b0004595423380022eb2118c0011b3d08b60008bb6845700045b5422980022f2a10fc0011621086e0008d3a8433000464b42178002354a10ac0011a8d083e0008cfa8417000467b4207800233a20fbc001190507d60008cfe83e7000468441f18002305a0f7c00118a507b60008c5c83bb000463241d9800230e20e9c00118dd07460008ada8397000460141bb8002343a0dbc00115f906ae0008d0a834f000463541a58002371a0d0c0011a25067e0008b50833b0004560419b8002360a0ccc001185106560008d7a8327000466c4191800236aa0c4c0011bd506160008de882fb00045a24179800236820bac0011af905ce0008d4a82e30ffc0c5847b0692039c0e9413d8daa1bec09e86f882db43343a8416b900e53c20b4cbf5016a2ff20b3cfdd12663ad20b2c44b24d50576a7293788013000400441558c22268c821412d80024dec00440cb819604b202dc05b0461052e3018533034d050e36881ca825b00041278d0a80e740dc0278073029903d600083571bc903be906921b0c850396000949c8197090406580e507ca145486240e58a4242fa039c6d9095201ca06cc0011a8e560c6cf40b9817203360009442818b000411a40c1800255d205dc0011a8e522c5a040b980022d045888341164102ce0008dd3168a0d246be40af809e053433b8f32814f))))) (q (q (q (ReplayFast.packedGroup 6 0x52c492089192406037ca1393470f0a065c9ac86b50d4d066e33b867d033504ce31a8c1f0daa315c099934718a904ce7f7886b10ae04ca0cdcc5905f2316a099c13325fa2b4449e809081cb09ec35a931701ca36c404a827a825f1564097411385b60bba072c27b01ca4bf469a40e5965e0d3c61e849701ca0a7c597827b2662044c65a86c10fa63fc2089c4a111724404a758dba81cb02bc13d40cd815605f2053c1d9050e4f54131405188ce12aa026d4c50025011e3ac8b82807b0ef418584fb04e61de412e8ebf1d621d3412a887b12264a6c9148eaf23be3ada018d4eb034d004e01880e5002603eca8f80fb2bee09241168233007a0d3c1a482bf052644fc02887ef044a033201ec0fb2bee0924119822d0f4a08ac43987ef2966029a009c0e502260134023801301ca044c02680ab008e088c06e803d03de0d440e540dd83b2116c0f7403d81ca044c02680ab008e088c0ec80e50226013402380ab0446072c01e82fb06b206640f78287039a042c45c87ff220207bc0d394eb2406098a01ec11301ca013405582fb021a011c11187a7007a0c0c39280dd008a4a54219908d211215b40cd403d85f61e9c23890cd007a01441808269059a54ec219838c807b11c401e927e81bb10cc76f40478156043402380dd036601cc05d806901b60294048863f24c64aa41378e068367011c05581b3011602420d9c0ab008e022c08680dd069a09da06ec0470156081c0dd80190396022e30a80cb0141011e055810d008e081c0dd80190396013c04540478156036402382fb086607d2034c237003208ea023c0ab01b2029408680db08ce0d8401a957d1d5e01a40238eb080d301a49b180dd018903660868072808f09440238280809b0394089804d0d7e57dc08680ab05f64cdc2c4871f0866116495980bb1f723f7406c80c506ee0b3c24c81b311720194880926d0649064e083802b1e3d04960fb94eb0341044e0728113004a013699b810d08964ebc163862e804b039408681132bee02ac03987a5004a0d7c178804d01c24a1c2c4940723b64e4c30081b30436086411d937500c90336092912f064501361af820c804b044c35f871f022657dc07280cd021a041c0158f1d04e600c41788f1f056e0ab415a82a31e523c6470a8f1b0e9a013401285211e4a13ecafb80e5021a0bc40668107005600c499b844b051500ae0158193052d0a2e1398f1d1e3e0adc15682b505461f347948f191c2a3c6c41a88310e9a013431c80250a1e3c8a089c0e5053a044a0c9c0eb0325044e0728113021a4cfc162828b06be1c9413b81ef05d30d3c048428b815607f4086810701560294748802b06220a2c12d82190a8e0a5a162c0e50226043486691bf058a3cc40158262858b039408680db0156019a0fec4710f4e0da438f92730d361aec0fe429d821a0a72012c02512064a6a052c10d014907d608680db03e90af675a8ffb1ff23ffc7fe88ef1fe507d60528eb4822703940fa810d058a0e2c03981ef03ba037c3dd94e50dba02f41c5811301620a9423887a724e60da415e81fc82270a1c90187ff03b6044c173c5a7034d076e1a481988227044c22b81da858b0434055807303b107d62339144839f1ffc2b7413982ca0cc2072c009011f00c40ce8009053a00240e84031811e0024018824b00120306a9a81d0806300c404781f50182088ca9a813901c903060fa8031011e02ac0e781d9050e07bc004809104c6030400082c7081206fc05580db04ee0c9c75a82c5086103060488113117622741bd8477081202ac06080090cc20e543f782270396162413b82c586be0b9a0e7c1ef01560764055840905d20d6416283d111762274939871f0fde1aec1438001039d0ba60df913483eb00c404782e903de0d240fa826285d3088c174834f2a6a0862174d53504990b9e2a3819885170074075819481cb0864126825b059e11749be80ab02ae0c1412740bb81ca02ea13bc0db1d6602961528329042d00c604781bf0012029405580310495029604780a525e224e413140a5811e06dc052825b02a20a1a0dbc21902a20242052c08f04da06dcafb8009043e0292136c24f02a2076210fc329016a054412f40a5811e06dc0528487043e0b24136421f82a2117c1fc837b043e1e2c9c293670fde1aec000839911364b040fa421f890e117c10f82e704db00d4492421fabee05440ee88911086069c49e81f5a9ca0662052c1b72bee548c05241b78012069610f81d0814b0864131824f04b6097c14b82c9068602d422f933127324df41bd83f90f161fbc0ab932a811f023c004952326da0294afb8203037e122408392f9034a10140fa82a9036e067c12880f11e7a3c3421b8381037107d605584372865069615c827f051607d40d2802b090201dc1a386d10b4e5052052d5f7040606fc0c582fd26de09fc36d935f12360db43e687c701b61bb4224408f801209dc0c5847f037e023c13680a5051d09b6174820301560e7c21a92ef00563c7a052c1bf05d211fc10182a9014a08d41bd81c588b60712052d193070209b40528064811f06fc10181b3280a01940dc87ff073e023c8c980ab04d909de13b81bf057202ac140840911990c96a7581a48583063c9834245a20222e44724161875213d2063c24f03ee10341604019821a01cc0ec8019021a01cc19683250396089c1a7845f0ac6) (ReplayFast.packedGroup 6 0x9c0448c5f037a19dc37d81e58f9a204a0dec37503be055407381d501fa204c2f887cd1ec5009e35b80270379077e1b0803526aa30820ded2e3029905f60df807702a706f470a414b8ee2407207cc91901be480c920815301f1007600e81eb26021ad400e413b83ca405c81581a32015024e049801d03be07ac0be915725ca1bec03285bb02761b5498086b1141e07940a5921b0f922574a3b41e583ca070c0f4900483cb40540d2900882fb024c00e81df03d64c0434e8875256a3bd2092cf271e46068c79040f581d2039607e8f22812700740f58f4680e735dc59e83471a0900760ef891907e6077c0098421084a007404980f500e6037403e81250462093c1a8847b01ca1262092c0130842109400e809300e604940f7414b860e3e92092c0130842109400e809300e601f40ef80f50083098c018847b2202010207ac07d041e07cc48c81f7048a049200ec01304164ecc00e81f7001201f40f581a1227a0754074814b1e4900760098421084a002403e807304164ecc0ef81eb03ca05f489e801d135e03be45c910100610076126801d01d23c9c79480f504021ccc07787308417004c212800900ca1084039807d03d607bc0e481cb02fa0d448158fe50faa1f2c07942018c1217343c89238806300c413141ff89f61dba00ac519002907b628d801483d3145c00a41d58b5600520e8c5150029073e2898014839b196400a41c98cae00520e3c50f0029071628680148387142c00a41c18a0e00520d8c505002906ae2818014834b140400a41a389fe00520cfc4fd0029067627380148323148c00a41898a4200520c2c51d002905f63b6801482f30b2c14a417582662c6a05dc10d0175049e1708126804f0c2c0134173821a02ba0a9c63702a505c639a830e82d70c540874155812a01920a3d36700c904ee0aa8f02826f04dc2ee8c74826f039c0748cf080f301e400a41358ab60052099c34f1a3904c61a683511a7d044ea6688690212196c20b81d4821f00240654105802a1a9480840ff85ba005207ec4e50029039645c910129d60642069c0990025033e2a881e9002903360e38014819702ac03e408f898a005203ec07d071e023a060c6230d261882059c37b08f610240e2407d816601f4147823503a201cc0ce840908b6030412582e527a6019445c88a50db20744039819d046a1cac0d187ff061a0ae2060d4e501670aa40cf80c100fa0a3c23c823503a201cc0ce840908b64fc4125407d80fa074405b81a481070a6c1b5888b110501461e784a700a206bc14b40518616120c065805080fb07440a381a480eb19b400ac0150265005e09a8112802b0054afb8016802b00541209347002f005c00a80751b9601f46b880b3166e37342d385590daa034c0418835021e32fa059d31b002d01f631a801680eb4d5400bc01504824d2c00a8241002e00d403a4017802a09040a88265030a005c0be82ff01ce01f419e837106da06ac0b98227016a117c16482e300262224241906e80fb005c00a824100eb119403a817300261b0c98981c080eb005496d8240802f00549a58240802b00549a38015016604cc05780fb00fa005c20b8083199601d464f8349002a4bf49988c8d0f16117416480b529a224da03ec017092e00540598133015e03ec20b807508f6033403294cd220222e4a0e813b299a21ac44a80150daa11ec1a480e702e201f407284412a062572066c1270029005e24b8015016604cc05780fb082e01d458c801715d203340678b2508b607fc1b380e522f20192067c0b3092e005409980af002e2ba49658127016e2d0c03282f901c9033603a80b3163200541a092fd160d02ce00a85c326fe005203ac6350029010645c8130802b04cc00482ff02f203941bd8477092e05f4055807305ae08a422d94fd117222ec45e88a5113a20fc4268275038600540e7837b072609ac36c816b0d46061c8b680ff01fa0eec09b857d0c9220743f78526802b002417f817901ca0dec23b849702fa02ac09980730452116ca7e88b9114a0e4c13580cd0386062424a88bb113a213413a86bd0db2173435388bd107e042444982d702ea02cc487801501d601d43ff8803100e1a8c105818722da4de424e81050c92207c265876b0fde0b0c431804080eb1af42e686d928aa01d43d881870362478489081730c7a11bc06786490401070e880800902fa07241324179801205f4055813300e602da066c0cd02fa0fcc0e1826502f2116c9e988b922020726a7581888387125c066807312320bb490141c188ce0bfc1c5817d05b206ac99d856a8107020c00b41b38b462b0a0cdc1c1038607220cbc19708261034118419783e610241074001800207620b7c23f246104ee97e8d1a826707b40998095189104ce0f681330802102c07282a7185d04ce0f69305092e04cc5f49003027645e48f8848f0b2a316c3ff831508b230bc9e994b9117a2d8c41f867d2a5a316209dc1ed260a04cc5f480e5033610d40b791930ff21fd44108686826707b40998b6303da04ec0898c49082e1b5c35a86f7032e039424693b304261a1c8c9920305da400a0cbc1ed0dae1ad437b813b02262d8c6248ad1032e31648c9866f185e316c40082d305d21c720cbc1ed16c6312497e8477080a04ec5688091283a22ec44e873f185e11b425780db062e3b2209dc1ed027604ce36a813317d2)) (q (ReplayFast.packedGroup 6 0x9f41e08cfc81c7038c0a08f6d03623d9a0a0c18503863d8a071cf6b1eca07047b8407380e6023c6b9835119dd02a60718025014e05cc016804d021a0cf405490cd0b760b52054c11f022a0cf40d480a9067a0b5209bc635023d02a608685bb01b602a471f81219c76068c71c411f826e0d4419540e3804a05cc016810d1c2a048407185bb219a047c0a08015038a06447ad917b1ec105067af81ed03563dc48bd8f64823f14f447d870322e6047c7b881c71ec9047e0e281911ecd038e7b58015038a06447ae8f63241a3db2054c2cb0afe2474866844b0ec5029e19e9569014e009419e804d021a028400e80af239602a2053c33d090a2492012c013067a0bdc012408581220d340e54025804a0b7c026810d01960364016833d0172076c086824d032a039c00984710f4e442421382f107d63c7a012c10d0196029c0428024814f019c05d402d809a043401686810cf203440718065019604640f780a7069e0d44048861b039504660ed81ee81c700b419e868101af0bdc009402d805a0cf49b740d1809e0532051d02103da401a046c11f014500b6046802d009a18d408681072a8902a608680a90b76036c0838e9c81530434a3f91d305a90236046810d005e00b417880a9084e004a054c33d047238dc0b38121022a3fdc78f88fb1fe606ac0f68ff50a623fea051ce391c82069471d408d805e043405c8085002500fe05580d8805f043419e802f04e202ec06582cb007d00be08692fd005d021e9438e9c806f0434017c63515e900b6017802d021a00dc97e8af4806f18d4017c02d021a0cf413880bb08e2124c01b402d821a00bc04382f10059021e0f581e103ce0094068880b011a021c086833d0b360fb405c82a108e21e9c5248300804b0134012402d83d6079c7c381e11f360524017810d019606fc03280a30d06176413983ef1fea02a47fd82b30eb23ee401690010fc6026440640a9834a3fcc8879001005a3ee48c1913f23bd028e821861922ae00bc08681eb05e23fd2017c08d010e07ac0f081e7021a19f433b817300ca03e408c86f10dde05040a1802f02963b2406b954301524074ad586a6805f04340d28153022200bc75f8fa501ae550c30c80a90f72410a017c11104e6043482c82b3005e3aac7cb8f9501b60b64029402f833a1f3c0178ffd1f961ed47dc402f82223f1c0178f8d0f6a3e0a017c149021a00bc94180a301c621c4a9d887b253e3ac20a9c1a504e63c2c7848f1f1e5241641598f1b1e3223fc8869282828716ec08c4141810e03e408c86ef0de2043433b806502e619f404681e10282050c0a5c1111e61050e808857f1d9105060868a0f1e423e740888eb701ae550c05486a703e24d64807411983c203e40a1833d290a043433b806502e619f4046808704e607ac0f39175268e283c06b80a30282067408c8ff71f12401c0a481a5005e40841598fbc823304640cf8f2082873e8408c8f0a8283404c08c8f2281f3013431a93f4809b01342c5814080e70434039834906a233ca026c14101f2013436b849503c5050602686d70f6503e6026833d014204340a080650dae53940449347092a509c07c94c728fe1bc40e48122828319dc8a441239c7e046c75e411f823e402c0d59016823f071c0f690048203047c0a0807c81db1b4c0d640c790f6244c0ff40c58006137a061d0292022073c0cf814b2071020e024822303b901260248c8f092a085c39b80908093030c20b821700922c2404180c48187030c200840b1a6e0e3c69440c380922c2410b80830186323c062c1431a99030e07d84970092085c06188b9114a125496b94b1123234dc0328187260e05ac69440c3842e012458480830942105c20080fb1a6e05cc96b89552b9a323a041c63502e901269bd8216802f0dd400b8035812a01f2013c375002e01f436a8375002e479403e4017abee009c00b836d06ea0a94770402786ea4d54065803508ca054400b836d06c20dc419e92ad0092169c0758027020e12043688f191e4a28dc29487d5016a3ca414882068093119402480c301f501261ba9355019600d41b08371067a06fc02480e70106031403b81a0818b0544091812901621684b0794f307c60404ade4083806a12041ba88532202504c0a68051a2f2004a024c1bf06ea4d54065803502a20db41b8833d036e014410f8049018e09b4062825b00ee117c1288082804f05440288012802f05f41ba8361002e054408381df01d6009c07d836d06e20cf40ac807702a6085c076825e82a7054c95340ed804e03ec19e837106da077c0be801702a2056403b80eb06ea1b447f7934f0ace21ac43487b10b1e215c44a914f024603b405892a704fe12248bc8831029a1ffc0c6865b0181056667281bd18f5005e0be81df06da0dc419e815919ca06ec0de801718f506f60dd9353269d05661ba837106da077c013817d01d603ec03b81dd037a0d8408381e50b461b442b385a103aa03ec70a8625125e05540ac85f683cb06f40be837506c2041c1b680db1f46077a0dec01703b905f601380fb03be0db41b0837106ea0a3462f8d0d02a24a9c0838ccf01ce05f2013c027051a0db40138217015608dc1b881bb044e077c1b0837501d606f40a88465255a041c78c41bd83ba009e00b836d06ea077c01380db01120d8408381bd199e06cc07581d503ca3a6a0dec37503be) (ReplayFast.packedGroup 6 0x4044814804b141e40e40c48e4680533fd47f981a51ff5006607e85988023002401481ef0022098c03e80ab03b203bc4724011803201f401780910156490400881fd02ba470a00cc02f280e0242008c02d050e00a40f7807d015607640e58407134e22f441f88b911be490407086dd091e45e403d895d1066057413392210f6200443ff81a7026a54b4018801909a21dd42a681d3019e19fc916402f805207bc01e819929ca098c096802f00f900f601481ef001201f401e802d050e00a40f7800900fa490436e82f101c2191c3d8895c807b098c017c05b034d00b61de80128053004c01492db005e032403e80850122072ca62822b00ee005c87f802d2af20762017d4c50456032403e842306ca005c0bd94e503b20164208908e8053002496d81af00fa098c0d380e90122005c0cc810706863d52013ce5d0356424a012c1c50346395a00fc0010b89006601381ef0196009c017807d007a077400c82f1004a00040e581d90122010401480450396076400c8091004a000400f83591fc5007e0208013091a069c0cc803f000202f43d3801f002649cc03d90ab0fce0baa014cfbd03b2069c0e58067033200a407588b9117e224c42b812904f20ecc18e403d80fa0b9c0ee402f804e01f400080fb0196065c017843b1fee07d41ac819300fa03ec06581970876125436e9241298e3c5c75a811d1c6d00be01380fb00fa032c0cb802f1d59009e01380d68067119c92d402da4c63982000c0330b7e4b6c2e080cb004e00b4000807d0b6e09dc96d808a806700b42df85c1019616dc018807d01b203ec0cb80011d5a181c018c5bf0b6e07742e085bf000200b401e803303de024c1f980cb00fa00640e5809103b201740588063033200a445c91010062125436e9203238a078c3ff810b050e4904110880910164de418192210641018e2df85c100fa000401680cb007a07bc00c809100ba02c4392405d83b2069c0e5803f00ce0662019c5bf03de16fc2db85c100660ca404185bf0b8201f401681cb0196037400081d9080e0174131803108f651a202ec5bf0b6e170403e802d0066032c00080130396076420380a5016247149018221211a0c0c2b68045211100ce01e85bf0b82032c016807d0b6e00cc02f805d03760064103405f842a0064121405d8b7e170406585b7005a00f403e803300d2101c0fa40338b7e1704065802d000201f42db81cb006607bc0d381dd03b2066401fc4f9293600a2019c5c10b7e00ca01ec5bf0b82032c016800100fa16dc07d8197007a07d47ee83590fa63ff401f8eb5074e433417a875505060c6478f403f833203ec03e81cb00ee38dc29f8f171fe63c7c2b680eb051900f601685bf0b82032c21d402d800217042df807d0b6e09cc3bc803d005a00fc06d80a500260bc41de805d01f609dc75f81f50f9a1f4c15a82a31d863b047028eb10e8e1c8c03880c704b101762df85c10b6e00f4016803f00260bc403e842703e900fe2e085bf00fa004c01f80b6805b009ca90802c807b0da40008ff080231edc0404001805a17042df807d00ba00bc2e085bf0b6e0004016801100ba017c03e80cb2a92036c052803c80bf046403e405d867a0bda008c02d067a0bdc2e085bf0b6e00b4065800100fa0cf4012805d00be004405d883d273e113c1688179250e040c72686bd08ea07e2008c48b08de0b2c008405f80fa041c0158f3080bb17042df85b7000200b419e805d091a02fc276405d844602e202cc151040606641a181b680031f142db85c10b7e01f401280fb0f761edc03e80250196045c998818100023e3a01bc0370175013603c8e468067032c033402d8b7e004a005c00b01120092005c033005a002c026810d227a4652019c00b2b5e00b6019804d005a009405381730016017c031810d067a16ec04387c90f9e027402e811100e602a4083948f024239c47348e4f1d0239fc02c856d066e04c40b2813e80e70cf43068531066a38a470e8e19062601ca02ec09d067a01743068531066a047c701409d8236045404e8015024a14c474b409d823631dc775853101f1021e02f80870236048c076809c824700540c88eec810f017c08681230c6a041c08f8086824b046c00a81c51dd103e60d58ef281db046c0f68eea813b3bec08d8e7c810f38740f48e2480670434026913d005a009405381730016017c19e808715ea00cc0b08124810f4bf4012405f821a021c89e805e810f00dc04e85bb067a04341818087205d017e086833d27ba49a402f8033060602762dd91828067043419e8af5066a16ec01981690045018e031800b005a027407680a98152045407c40ed81da0274016812593f604ea07cc33d1c4602a40e2811b1d3103b604e8063001600940538173009a0cf40768111023e0cd40118815059604e2076c02d024902a619e8e2300ba044470f81a31c39027601283090be1018e07c802480bb382470581a31c1d00ce1a68090801700940b9804d021a0174411810d00ba0134943805d021a00b4019800b00ba0134086802d004a00cc8df8107067a029c0b991db0596018c21987a902c500ce01994e080bb00940538173005a013408680a9003a00cc04e90cd0b7604dc02e805f01da3dac7a18f591e2a07540a040ed80c2038c02e805f021a050c7898f630346184c7ae806501da05c20a1c1b103aa3c4479f8f570283))) (q (q (ReplayFast.packedGroup 6 0x9cc0e48091005a1dc43ea87c90f9e1dac03e82d9060602f4033806300b2404486c905f00a641f202ccf7501963d0c020c77d01fa1d3a01fc091004a1dc400f403d812200b401287710faa019a019cfe100d23f92012c09101660092015c0cd2865009609d802d004a01f40158a0e804b00b403e8009004a00cc843802b01ed00ce0168009012200f40198065002e029c02c4033839200cc048802d001203440098bec807b02440168009047a004c57681c9006703f486c402f999e03ac650402d800e01ea011c75d2bf21dec1ac8454802301b4019400f9dee1f547114007804602040438011000e02948ba800f005e1c34006808f00ea01f49584007807a130c0408087012e00b40408006807b020401e802380220204043803f011e01d403e80cf040a008c41a844b10561f3c0824023807e04b400880d10026162c028807d0366008a01fc0110102021c04b80cf018500be0408011018a1dc4017803f008100e601c809a8087025404380850086027c04e808d010a022c059409d80b6022c0428083013a1f2405c895d0a4900fe0178189007d025604a808f0bda17e4041942b018e03249ef4043801202fa00dc075011e245c02185fb0afe15dc00d86a70e0e038c0a780110bad001e03e8011010e001a070c075011e1a9c07086ff0e0e1362071c043029e445caf540c58022021c05291750e060312007d17509e2003c38740cf8a82283a02fc05f028d016602c80ce81c3020c04791b081bb436c86581a321d1036626d808c81af3c8c0d28f2880b3035c0e2805881af39640e18e5e800f136426d87070e0a001c2eb808f00ea001495840d58bde24a205fc07b012b021c0428095017d034e2e886868193001406440cfa14239740e39098808b01b41818044819b10bc00e40918122004405d405780ae087430540cb9ee221dc7b240c9a7361a9a015cebb0055031e921802a8113022401540c182aa00aa05fc13d005502f606a802a81771ecc01540b992e600aa059c5f1005502be093802a8157509c0154023804600aa054d2c5005502969fb802a81474dfc015409da43a00aa04cd2a70055025e9a3802a812b1bd40154093a3b200aa048c6d30055023e377802a811719bc01540878cfa00aa042c67b0055020e358802a81031a04015407f8dae00aa03ec5bb005501ee37d802a80ef1bdc01540758de200aa038c6b70055017e35a802a80b71b5401540278c6a00aa012c553019900560138015004a424200ac027004a005472c40598322426a008c6770ce60042018c4f309ba00c42f94035806a2bac009937f00f900d603e870915a500ce048807d00b600cc01a8b04806700cc580807d08da01642ca8b0280b300cc5808059048e2b7a02cc801080201f43678091015e2acc21f85ea806701640198ab280b3116c03e809100b20b04581847307ae52e456f4059812222ac43694cd2a6a2b7a019c07d015e024200cc46305620282009c0190c6a004c00c86350132004200cc009000200ac2dd86d500661adc9aa80af01f60064799805916762c7405b8b4701f6080c598818b00be02cc59492cb02ee2d340478f9c80bf06e43198629105e20cc9478ecc80b3002401580330406041c9aa859d000200ac2dd8009006602bc07d807900b245e40a6818d02250166019802b1e6616ec00480af01f64d540008059024e1a1a02cc0af04064b2c95d814d037206341cf40198066080c004802b020e000400c80e900b217c4072814c80b300ac093803280ab01d4ab040198012006423d805910d2453c0df8033001200ac000812700aa053200cc02b00664d542dd8009000216844758b17167221ac420801900b7049c11e4059a82653047f7823d22f22c5202ac2030c1e07340c680fd0be23e7c06085e7037100ce0278203001200ac0838001006601542f8806501ea00ac2dd8c5f0056013c019800900aa01946268c2308f61b3c2d080e70692016c29440558066013c01585bb0b4245e402a8c4d18be308c620805900b74bf4152405988020d24073885880ab00ac8bc80330b760154a75910111720164610834910a230fa02cc03300aa00ac36a80e90b421564a018807100653ac43588410da254f43d8883508961ad40fd4055809e307407486d1009e00ac2dd85a10902016497e8055063e14a202cc02b0daa168409787270f62201c41a844b0d6a0162019c02b0daa00cc3d8895d25fa016a00cc6cf01e2156400c405b809e00245678ac900122b540488acd08020d4a019c5a1001200ac2dd803280b302f403f4051a5fa00aa027c095005500ce5698ac9025e2b52015c0d3002100262e180088043394c12b401f80b6432402c8e828023007c1118010803f007c0098009009e123c03d807d00a201c408780bd01e61efc083802b0102020c03b87a50f4206d43e3822f070a20cc35080210fda45f40b7924d0d0a0404019809700bd020e278868301c502063e18077a662004200fc009003e429c008404f8026014424b801100ca013c05b4073802e561a038d535002101a60e281c3034638d47f392391fbd0156099805480cf425c84e81a32149018e863905d21ae3dcc029907a80bb01d40c1405b8242071400a90bc80b306ac86c4027804e4262022c0491a7d010671c81cf1c8100fe0e8900a807b391c80881ab203900c638284d70ac100be0518e3c805b) (ReplayFast.packedGroup 5 0x3ec00487c90f9e0044007801380861a1c8d993b31d3e10e49bc817f0335003e002800d00fe1dcc3bb800f05e61e2414c8900801b174c006400f80fe0014007401180fe001404f849d0ee61ddc007ce9f00ae18a4006c5cf0d0d002e0018009248202b484340078baa034a001c0270006002400a801300a2338a001c0030002001403e80fb002201e40048107000e027c7154007801e005419e8465095a114c04c80a90076028400880030002001403e80fb00f20024083807d000200140048e2b2a320aec408891d0015000e00a833d0002001403e80fb002201e4007800900ba000c04c80a9014200ec8188e471022006c04f82bb0209000e0008009000a004400a801300fa03ec03c800f19c65694003800108de01c403e80050012016c723900300420aec006800300c223740188104802b013c000800500fa03ec009801900220cac00a8079001e00242d0812910a6215446f8109003a32cc02a818f015e030200cc01500260004002807d01f6004403c800f0012168400c802f01d6001c02e84a100e222fc45e8857021204ac0eb80b1016a055c9008c84803b016c000800922f2257406087b10269006603e80110002001407d80790b42006200ac0131946330c23c8011000a01f407d8ccf000201e42d0801900a2005464840198252215c45f9418802b02d40958857000e22fca0e40118012003c009801100e62b9a008c013092e0024576800f000a01f407d800100a2181c05b80af19c6030405981b902be03fa007c01300122b0c0078013002e01f400080050012004404f88f300320982008c001000a01f402680fa801f0004002807d01f601e47238009000a01f400088f31d92003c002807d01f6001c19581111fe200140048001013e01f43e983c3055e0da4ae282a50091003e00482888017035c7904007882e0caa002c089000e00b40048091004a1f3c02f802d004a1f543e7807d0012002c8c1853d000a07240084005805a009403e800b246e0014004804b0156000c081853d247216840e4800e8017024401680250ee21f5403e80330016007c00a8041005a00943ea87cf01220024068807d006e00fc0b6801d0046115418181650ef6011c2ef400b803e0104005803c802b024401680250ee21f5401580a70029007e02081c9012200b401287710f9e0024068807d006a002400f90c901ba05b40ad40418082072404880250ee2007c016807d001200943ea87cf01220344159801100a2036a008c3030021010699f82730392024401680250ee21f543e487cf0012034403e803f05660aac02980db008a0a9418d8ee31dfa3bfc0208ed880a7009401f82ab0566)) (q (ReplayFast.packedGroup 3 0x1f343e980171c8e027c1e182af06be127400780050012000404f827300fa23cc001807f00ee084491f809301062784228848d141e0ec427582bc801f000c03f80050002002401c8211247e024c03589e108a212341d884eb0051001e003800d800601fc05d400b80061f2406f40078006490400387c501be000a003c14500ea000c03f800100161a9c008800f000a003400387d900263a7c1048253065e18a406a8744802700040a2800b001e1f6494b800500ea000c03f86a700fa002424e937901b217b40464011800a00040068007000601fc03e80fb0012027c009400f800a000403a800300fe1a9c006800700fa) (q (ReplayFast.packedGroup 1 0x1fc109806b00fa001403780068013002c000800d000601fc109806b247e01f4002806f0fb21e14003c0e10119001600195350002001400480070faa) (ReplayFast.packedGroup 0 0xa3000647140018495000601f491f8009050a0034001800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30156 : (runProg 6 (evenMask 217) (s30156,get4 s30156 0) p30156).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h62 h64 h80 h103 h120 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u61 := (R (R (R (R Z6347 u16 16) u64 64) u80 80) u128 128)
  have good : Claims4 f s30156 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3009 60),(R (R Z7441 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z722 u77 77),Z4258,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u60 Z1420 60),(R Z5082 u14 14),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2182,Z5838,Z2182,Z2182⟩⟩,⟨⟨Z165,Z3506,(R (R Z7622 u64 64) u128 128),Z165⟩,⟨Z996,Z4528,Z996,Z996⟩,⟨(R u29 Z1567 29),Z5202,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2286,Z6865,Z2286,Z2286⟩⟩,⟨⟨Z347,Z3738,Z347,Z347⟩,⟨Z1143,Z4800,Z1143,Z1143⟩,⟨Z1821,Z5363,Z1821,Z1821⟩,⟨(R u49 Z2495 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z508,Z4100,Z508,Z508⟩,⟨(R u93 Z1287 93),Z4941,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z5553,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R u60 Z3078 60) u64 64),(R (R Z7462 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4322,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1442,(R Z5106 u14 14),Z1442,Z1442⟩,⟨Z2213,Z6740,Z2213,Z2213⟩⟩,⟨⟨Z193,Z3568,Z7667,Z193⟩,⟨Z1018,Z4604,Z1018,Z1018⟩,⟨(R (R Z1631 u16 16) u64 64),Z5226,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u109 Z2318 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z372,Z3825,Z372,Z372⟩,⟨Z1173,Z4821,Z1173,Z1173⟩,⟨Z1837,Z5425,Z1837,Z1837⟩,⟨(R u113 Z2521 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z545,(R Z4139 u14 14),Z545,Z545⟩,⟨Z1343,Z4973,Z1343,Z1343⟩,⟨Z2030,Z5612,Z2030,Z2030⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7299 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),(R u65 Z69 65)⟩,⟨Z926,Z4379,Z926,Z926⟩,⟨(R u29 Z1470 29),(R (R Z5130 u14 14) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2238,(R (R Z6787 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨Z282,Z3618,Z7742,Z282⟩,⟨Z1038,Z4746,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5259,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2364 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z402,Z3995,Z402,Z402⟩,⟨Z1203,Z4854,Z1203,Z1203⟩,⟨Z1859,(R Z5456 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z7099,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z567,(R Z4162 u14 14),Z567,Z567⟩,⟨Z1368,Z5006,Z1368,Z1368⟩,⟨(R u120 Z2075 120),Z5673,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u127 Z2831 127),(R (R Z7405 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z7552,(R u65 Z118 65)⟩,⟨Z969,Z4452,Z969,Z969⟩,⟨(R u93 Z1527 93),(R Z5158 u14 14),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2255,(R (R Z6828 u64 64) u128 128),Z2255,Z2255⟩⟩,⟨⟨Z300,Z3683,(R (R Z7802 u64 64) u128 128),Z300⟩,⟨Z1114,Z4770,Z1114,Z1114⟩,⟨Z1763,Z5313,Z1763,Z1763⟩,⟨Z2446,Z6974,Z2446,Z2446⟩⟩,⟨⟨Z486,Z4062,Z486,Z486⟩,⟨(R u120 Z1236 120),(R Z4910 u14 14),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z1920 u103 103),Z5510,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z7131,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z600,Z4208,Z600,Z600⟩,⟨Z1401,(R Z5059 u14 14),Z1401,Z1401⟩,⟨Z2157,(R Z5727 u103 103),Z2157,Z2157⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7425 u16 16) u80 80),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3043 127),(R (R Z7446 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z4272,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1425,(R Z5090 u14 14),Z1425,Z1425⟩,⟨Z2186,Z6721,Z2186,Z2186⟩⟩,⟨⟨Z176,Z3527,Z7633,Z176⟩,⟨Z1000,Z4535,Z1000,Z1000⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5210,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2293 u124 124),(R (R Z6873 u64 64) u128 128),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z351 u103 103),Z3760,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1147,Z4804,Z1147,Z1147⟩,⟨Z1825,Z5368,Z1825,Z1825⟩,⟨(R u113 Z2509 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z513,(R Z4123 u14 14),Z513,Z513⟩,⟨Z1304,Z4953,Z1304,Z1304⟩,⟨Z1974,Z5567,Z1974,Z1974⟩,⟨(R Z2731 u125 125),(R (R Z7194 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),(R u1 Z41 1)⟩,⟨Z900,Z4334,Z900,Z900⟩,⟨Z1450,(R Z5110 u14 14),Z1450,Z1450⟩,⟨Z2219,Z6744,Z2219,Z2219⟩⟩,⟨⟨(R u65 Z227 65),Z3575,(R (R Z7687 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1024,Z4655,Z1024,Z1024⟩,⟨(R Z1654 u128 128),Z5235,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2329,(R (R Z6916 u64 64) u128 128),Z2329,Z2329⟩⟩,⟨⟨(R Z378 u16 16),Z3861,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1181,(R Z4830 u103 103),Z1181,Z1181⟩,⟨Z1843,Z5434,Z1843,Z1843⟩,⟨(R u49 Z2528 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z550,(R Z4145 u14 14),Z550,Z550⟩,⟨Z1349,Z4982,Z1349,Z1349⟩,⟨Z2035,(R Z5626 u103 103),Z2035,Z2035⟩,⟨(R u120 Z2776 120),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,Z7495,(R u1 Z89 1)⟩,⟨Z932,(R Z4392 u103 103),Z932,Z932⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5138 u14 14),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2242,Z6795,Z2242,Z2242⟩⟩,⟨⟨Z287,Z3633,(R (R Z7753 u64 64) u128 128),Z287⟩,⟨(R u29 Z1044 29),(R Z4754 u14 14),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,Z5263,Z1735,Z1735⟩,⟨(R u45 Z2384 45),(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u1 Z408 1),Z4016,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1209,Z4869,Z1209,Z1209⟩,⟨Z1863,Z5466,Z1863,Z1863⟩,⟨(R u49 Z2577 49),Z7107,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z579,(R Z4167 u14 14),Z579,Z579⟩,⟨Z1382,Z5015,Z1382,Z1382⟩,⟨(R u45 Z2084 45),Z5693,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2872 120),(R (R Z7411 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R (R Z7563 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z983,Z4495,Z983,Z983⟩,⟨(R u93 Z1531 93),(R (R Z5166 u14 14) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2259 60),Z6841,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z309,Z3710,(R (R Z7826 u64 64) u128 128),Z309⟩,⟨Z1121,Z4774,Z1121,Z1121⟩,⟨Z1788,Z5322,Z1788,Z1788⟩,⟨(R (R Z2459 u16 16) u64 64),Z6992,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z492,Z4071,Z492,Z492⟩,⟨(R u120 Z1240 120),(R Z4914 u14 14),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1937,Z5516,Z1937,Z1937⟩,⟨(R u113 Z2617 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z607,Z4212,Z607,Z607⟩,⟨Z1408,(R Z5063 u14 14),Z1408,Z1408⟩,⟨Z2161,Z5756,Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 Z3060 60),(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),(R u65 Z26 65)⟩,⟨(R (R Z772 u77 77) u80 80),(R Z4282 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u60 Z1429 60),(R (R Z5094 u14 14) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2197,(R (R Z6730 u64 64) u128 128),Z2197,Z2197⟩⟩,⟨⟨Z184,Z3533,Z7643,Z184⟩,⟨Z1005,Z4571,Z1005,Z1005⟩,⟨(R u93 Z1593 93),(R Z5214 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2299 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z356,Z3764,Z356,Z356⟩,⟨Z1154,Z4808,Z1154,Z1154⟩,⟨Z1829,(R Z5391 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2513 113),Z7059,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z530,(R Z4128 u14 14),Z530,Z530⟩,⟨Z1322,Z4959,Z1322,Z1322⟩,⟨Z1984,Z5589,Z1984,Z1984⟩,⟨(R Z2757 u56 56),(R (R Z7237 u64 64) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u128 128),(R u1 Z45 1)⟩,⟨Z907,Z4346,Z907,Z907⟩,⟨Z1460,(R Z5118 u14 14),Z1460,Z1460⟩,⟨Z2224,(R (R Z6779 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨Z247,Z3589,Z7705,Z247⟩,⟨Z1029,Z4734,Z1029,Z1029⟩,⟨(R (R Z1658 u80 80) u128 128),Z5242,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2356 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z383,Z3875,Z383,Z383⟩,⟨Z1195,(R Z4841 u103 103),Z1195,Z1195⟩,⟨Z1850,Z5438,Z1850,Z1850⟩,⟨(R u113 Z2549 113),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z556,(R Z4150 u14 14),Z556,Z556⟩,⟨Z1354,Z4992,Z1354,Z1354⟩,⟨Z2043,Z5653,Z2043,Z2043⟩,⟨Z2787,Z7346,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z7505,(R u1 Z100 1)⟩,⟨Z941,Z4404,Z941,Z941⟩,⟨(R u93 Z1489 93),(R Z5142 u14 14),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2246,Z6813,Z2246,Z2246⟩⟩,⟨⟨Z291,Z3654,Z7770,Z291⟩,⟨(R u93 Z1082 93),(R Z4758 u14 14),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1750,Z5278,Z1750,Z1750⟩,⟨(R u45 Z2397 45),Z6954,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z446 65),Z4027,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1218,(R Z4878 u103 103),Z1218,Z1218⟩,⟨Z1867,Z5475,Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z7112,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4190,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1390,(R Z5029 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2116 109),Z5711,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2879 120),(R (R Z7416 u16 16) u80 80),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨Z146,Z3488,(R (R Z7577 u64 64) u128 128),Z146⟩,⟨Z988,Z4518,Z988,Z988⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5178 u14 14),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2270,Z6849,Z2270,Z2270⟩⟩,⟨⟨Z320,Z3718,Z320,Z320⟩,⟨Z1131,Z4778,Z1131,Z1131⟩,⟨(R Z1812 u103 103),(R Z5332 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2472,(R (R Z7000 u64 64) u128 128),Z2472,Z2472⟩⟩,⟨⟨Z499,Z4079,Z499,Z499⟩,⟨(R u120 Z1245 120),Z4924,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1946,Z5532,Z1946,Z1946⟩,⟨(R u120 Z2660 120),Z7152,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z615,(R Z4223 u103 103),Z615,Z615⟩,⟨Z1412,(R Z5067 u14 14),Z1412,Z1412⟩,⟨Z2166,Z5774,Z2166,Z2166⟩,⟨(R u60 Z2962 60),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u128 128),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u60 Z3068 60),(R (R Z7456 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4296,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u60 Z1433 60),(R Z5102 u14 14),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2209,Z6735,Z2209,Z2209⟩⟩,⟨⟨Z188,Z3543,Z7653,Z188⟩,⟨Z1009,Z4595,Z1009,Z1009⟩,⟨(R Z1627 u16 16),Z5222,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6892,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z363,Z3800,Z363,Z363⟩,⟨Z1167,Z4816,Z1167,Z1167⟩,⟨Z1833,Z5420,Z1833,Z1833⟩,⟨(R u113 Z2517 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z541,(R Z4134 u14 14),Z541,Z541⟩,⟨Z1330,Z4968,Z1330,Z1330⟩,⟨Z1999,(R Z5600 u103 103),Z1999,Z1999⟩,⟨(R u120 Z2763 120),(R (R Z7295 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),(R u65 Z65 65)⟩,⟨Z922,Z4370,Z922,Z922⟩,⟨(R Z1464 u124 124),(R Z5122 u14 14),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2232,(R (R Z6783 u16 16) u80 80),Z2232,Z2232⟩⟩,⟨⟨Z275,Z3614,Z7734,Z275⟩,⟨Z1034,Z4739,Z1034,Z1034⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5251,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z392,(R Z3980 u14 14),Z392,Z392⟩,⟨Z1199,Z4850,Z1199,Z1199⟩,⟨Z1854,Z5448,Z1854,Z1854⟩,⟨(R u113 Z2553 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z561,(R Z4155 u14 14),Z561,Z561⟩,⟨Z1358,Z5002,Z1358,Z1358⟩,⟨Z2069,Z5658,Z2069,Z2069⟩,⟨(R u120 Z2817 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3397,Z7516,(R u1 Z104 1)⟩,⟨Z960,Z4434,Z960,Z960⟩,⟨Z1500,(R Z5150 u14 14),Z1500,Z1500⟩,⟨Z2251,Z6820,Z2251,Z2251⟩⟩,⟨⟨Z296,Z3675,(R (R Z7781 u64 64) u128 128),Z296⟩,⟨Z1095,(R Z4762 u14 14),Z1095,Z1095⟩,⟨Z1759,(R Z5287 u103 103),Z1759,Z1759⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6964,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z469,(R Z4052 u14 14),Z469,Z469⟩,⟨(R u120 Z1231 120),(R Z4906 u14 14),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u45 Z1873 45),Z5488,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2603 113),Z7121,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z593,Z4199,Z593,Z593⟩,⟨Z1394,Z5037,Z1394,Z1394⟩,⟨Z2136,Z5719,Z2136,Z2136⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7421 u16 16) u80 80),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3495,(R (R Z7611 u64 64) u128 128),Z159⟩,⟨Z992,(R Z4523 u103 103),Z992,Z992⟩,⟨(R u29 Z1555 29),Z5197,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2277,Z6857,Z2277,Z2277⟩⟩,⟨⟨Z332,Z3724,Z332,Z332⟩,⟨Z1137,Z4788,Z1137,Z1137⟩,⟨(R Z1817 u103 103),Z5341,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z503,Z4087,Z503,Z503⟩,⟨Z1254,(R Z4929 u103 103),Z1254,Z1254⟩,⟨Z1960,Z5536,Z1960,Z1960⟩,⟨(R u120 Z2673 120),Z7158,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4235,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1416,(R Z5075 u14 14),Z1416,Z1416⟩,⟨Z2176,Z5796,Z2176,Z2176⟩,⟨(R u126 Z2990 126),(R (R Z7437 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3037 127),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),(R u65 Z19 65)⟩,⟨Z724,Z4260,Z724,Z724⟩,⟨(R u60 Z1422 60),(R Z5083 u14 14),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2183,Z6713,Z2183,Z2183⟩⟩,⟨⟨Z172,Z3509,(R (R Z7626 u64 64) u128 128),Z172⟩,⟨Z997,Z4531,Z997,Z997⟩,⟨(R u93 Z1580 93),Z5203,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2289 u124 124),(R (R Z6868 u64 64) u128 128),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R Z348 u103 103),Z3756,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1144,Z4801,Z1144,Z1144⟩,⟨Z1822,Z5364,Z1822,Z1822⟩,⟨(R u113 Z2506 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z509,Z4103,Z509,Z509⟩,⟨(R u93 Z1292 93),Z4942,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,Z5554,Z1971,Z1971⟩,⟨(R u113 Z2714 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z3202 126),(R (R Z7463 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4326,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1444,(R (R Z5107 u14 14) u103 103),Z1444,Z1444⟩,⟨Z2214,Z6741,Z2214,Z2214⟩⟩,⟨⟨Z194,Z3570,Z7668,Z194⟩,⟨Z1020,(R Z4627 u103 103),Z1020,Z1020⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5227 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u109 Z2319 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z374 u16 16),Z3830,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1177,Z4827,Z1177,Z1177⟩,⟨Z1838,Z5426,Z1838,Z1838⟩,⟨(R u49 Z2523 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z546,(R Z4140 u14 14),Z546,Z546⟩,⟨Z1345,Z4974,Z1345,Z1345⟩,⟨Z2031,Z5618,Z2031,Z2031⟩,⟨(R u120 Z2773 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),(R u65 Z70 65)⟩,⟨Z928,Z4380,Z928,Z928⟩,⟨(R u29 Z1473 29),(R Z5131 u14 14),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,(R (R Z6788 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z284,Z3619,(R (R Z7747 u64 64) u128 128),Z284⟩,⟨Z1039,(R Z4751 u14 14),Z1039,Z1039⟩,⟨Z1712,(R Z5260 u103 103),Z1712,Z1712⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6942 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4007,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1204,Z4861,Z1204,Z1204⟩,⟨Z1860,Z5457,Z1860,Z1860⟩,⟨(R u113 Z2558 113),Z7100,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z568,(R Z4163 u14 14),Z568,Z568⟩,⟨Z1369,Z5007,Z1369,Z1369⟩,⟨(R u120 Z2076 120),Z5674,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2867 120),(R (R Z7406 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3439,(R (R Z7556 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z970,Z4470,Z970,Z970⟩,⟨(R u93 Z1528 93),(R Z5159 u14 14),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2256 60),(R (R Z6838 u64 64) u128 128),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z303,Z3684,(R (R Z7811 u64 64) u128 128),Z303⟩,⟨Z1116,Z4771,Z1116,Z1116⟩,⟨Z1765,Z5316,Z1765,Z1765⟩,⟨(R Z2456 u64 64),Z6975,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z488,Z4066,Z488,Z488⟩,⟨(R u120 Z1237 120),(R Z4911 u14 14),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1924,(R Z5513 u103 103),Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z7137,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z601,Z4209,Z601,Z601⟩,⟨Z1404,(R Z5060 u14 14),Z1404,Z1404⟩,⟨Z2158,Z5732,Z2158,Z2158⟩,⟨(R u113 Z2921 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3044 127),(R (R Z7447 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z4274,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u60 Z1426 60),(R Z5091 u14 14),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2187,Z6722,Z2187,Z2187⟩⟩,⟨⟨Z178,Z3528,Z7637,Z178⟩,⟨Z1002,Z4536,Z1002,Z1002⟩,⟨(R u93 Z1590 93),Z5211,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2294 u124 124),Z6874,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z3761,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1148,(R Z4805 u103 103),Z1148,Z1148⟩,⟨Z1826,Z5377,Z1826,Z1826⟩,⟨(R u113 Z2510 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z518,(R Z4124 u14 14),Z518,Z518⟩,⟨Z1307,Z4954,Z1307,Z1307⟩,⟨Z1975,Z5572,Z1975,Z1975⟩,⟨Z2734,(R (R Z7195 u16 16) u80 80),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7468 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z901,(R Z4338 u103 103),Z901,Z901⟩,⟨Z1451,(R Z5115 u14 14),Z1451,Z1451⟩,⟨Z2220,(R (R Z6747 u64 64) u128 128),Z2220,Z2220⟩⟩,⟨⟨(R u65 Z232 65),Z3578,Z7689,(R u65 Z232 65)⟩,⟨Z1025,Z4656,Z1025,Z1025⟩,⟨(R (R Z1655 u80 80) u128 128),Z5236,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2330 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3864,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1184,Z4833,Z1184,Z1184⟩,⟨Z1847,(R Z5435 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2529 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z551,(R Z4146 u14 14),Z551,Z551⟩,⟨Z1351,Z4985,Z1351,Z1351⟩,⟨Z2037,(R Z5627 u103 103),Z2037,Z2037⟩,⟨(R u126 Z2777 126),Z7334,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z7496,(R u1 Z90 1)⟩,⟨Z933,Z4399,Z933,Z933⟩,⟨(R u93 Z1484 93),(R Z5139 u14 14),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,Z6801,Z2243,Z2243⟩⟩,⟨⟨Z288,Z3639,(R (R Z7762 u64 64) u128 128),Z288⟩,⟨(R u93 Z1070 93),(R Z4755 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1736,Z5268,Z1736,Z1736⟩,⟨(R u45 Z2386 45),Z6947,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4019 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1212,Z4870,Z1212,Z1212⟩,⟨Z1864,Z5468,Z1864,Z1864⟩,⟨(R u49 Z2578 49),Z7108,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z580,(R Z4168 u14 14),Z580,Z580⟩,⟨Z1383,Z5016,Z1383,Z1383⟩,⟨(R u45 Z2090 45),Z5708,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2873 120),(R (R Z7412 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,(R (R Z7565 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z984,Z4514,Z984,Z984⟩,⟨(R u93 Z1532 93),(R (R Z5167 u14 14) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u60 Z2261 60),Z6842,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z310,Z3712,(R (R Z7829 u64 64) u128 128),Z310⟩,⟨Z1122,Z4775,Z1122,Z1122⟩,⟨Z1789,Z5327,Z1789,Z1789⟩,⟨(R (R Z2460 u16 16) u64 64),Z6994,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z496,Z4074,Z496,Z496⟩,⟨Z1241,(R Z4916 u14 14),Z1241,Z1241⟩,⟨Z1940,Z5523,Z1940,Z1940⟩,⟨Z2628,Z7145,Z2628,Z2628⟩⟩,⟨⟨Z611,Z4218,Z611,Z611⟩,⟨Z1409,(R Z5064 u14 14),Z1409,Z1409⟩,⟨Z2162,(R Z5763 u103 103),Z2162,Z2162⟩,⟨(R u113 Z2934 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 Z3061 60),(R (R Z7453 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z773 u77 77) u80 80),(R Z4284 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1430,(R Z5095 u14 14),Z1430,Z1430⟩,⟨Z2198,Z6732,Z2198,Z2198⟩⟩,⟨⟨Z185,Z3536,Z7645,Z185⟩,⟨Z1006,Z4572,Z1006,Z1006⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5215,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2302 45),Z6887,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z357,Z3793,Z357,Z357⟩,⟨Z1155,Z4813,Z1155,Z1155⟩,⟨Z1830,(R Z5392 u103 103),Z1830,Z1830⟩,⟨(R u113 Z2514 113),Z7060,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z531,(R Z4130 u14 14),Z531,Z531⟩,⟨Z1327,Z4961,Z1327,Z1327⟩,⟨Z1987,Z5593,Z1987,Z1987⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7277 u64 64) u128 128),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7474 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z908,Z4347,Z908,Z908⟩,⟨(R Z1461 u124 124),(R (R Z5119 u14 14) u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2225,(R (R Z6780 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨Z250,Z3591,Z7707,Z250⟩,⟨Z1031,Z4736,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5247,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),(R (R Z6934 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z385,Z3881,Z385,Z385⟩,⟨Z1196,Z4843,Z1196,Z1196⟩,⟨Z1851,Z5443,Z1851,Z1851⟩,⟨(R u113 Z2550 113),Z7083,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z557,(R Z4151 u14 14),Z557,Z557⟩,⟨Z1355,Z4993,Z1355,Z1355⟩,⟨Z2045,Z5654,Z2045,Z2045⟩,⟨Z2806,(R (R Z7382 u64 64) u128 128),Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3392,Z7506,(R u1 Z101 1)⟩,⟨Z957,Z4422,Z957,Z957⟩,⟨(R u93 Z1490 93),(R Z5143 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2248 60),(R (R Z6817 u64 64) u128 128),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z293,Z3656,(R (R Z7775 u64 64) u128 128),Z293⟩,⟨(R u93 Z1083 93),(R Z4759 u14 14),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1752,Z5279,Z1752,Z1752⟩,⟨(R u109 Z2409 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z447 65),Z4031,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1228,Z4884,Z1228,Z1228⟩,⟨Z1868,Z5476,Z1868,Z1868⟩,⟨(R u49 Z2589 49),Z7113,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4192,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1391,(R Z5030 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2121 109),Z5712,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2882 120),(R (R Z7417 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨Z147,Z3489,Z7582,Z147⟩,⟨Z989,Z4519,Z989,Z989⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5193,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2272,Z6850,Z2272,Z2272⟩⟩,⟨⟨Z328,Z3719,Z328,Z328⟩,⟨Z1132,Z4779,Z1132,Z1132⟩,⟨(R Z1813 u103 103),Z5333,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2482 u128 128),Z7002,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z500,Z4080,Z500,Z500⟩,⟨(R u120 Z1246 120),Z4925,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1948,Z5533,Z1948,Z1948⟩,⟨(R u120 Z2661 120),Z7153,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4224 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1413,(R Z5068 u14 14),Z1413,Z1413⟩,⟨Z2171,(R Z5789 u103 103),Z2171,Z2171⟩,⟨(R u126 Z2978 126),(R (R Z7434 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u60 Z3072 60),(R (R Z7459 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4314,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1434,(R Z5103 u14 14),Z1434,Z1434⟩,⟨Z2210,Z6736,Z2210,Z2210⟩⟩,⟨⟨Z189,Z3563,Z7654,Z189⟩,⟨Z1010,Z4599,Z1010,Z1010⟩,⟨(R Z1628 u64 64),Z5223,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2313 109),Z6893,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z365,Z3813,Z365,Z365⟩,⟨Z1169,Z4817,Z1169,Z1169⟩,⟨Z1834,Z5421,Z1834,Z1834⟩,⟨(R u113 Z2518 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z542,(R Z4135 u14 14),Z542,Z542⟩,⟨Z1333,Z4970,Z1333,Z1333⟩,⟨Z2001,Z5601,Z2001,Z2001⟩,⟨(R u120 Z2764 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3319,(R (R Z7479 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z923,Z4374,Z923,Z923⟩,⟨(R Z1465 u124 124),(R Z5127 u14 14),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2235,(R (R Z6784 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z276,Z3615,Z7735,Z276⟩,⟨Z1035,Z4740,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5252,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6938 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z395,Z3983,Z395,Z395⟩,⟨Z1200,(R Z4851 u103 103),Z1200,Z1200⟩,⟨Z1855,Z5449,Z1855,Z1855⟩,⟨(R u113 Z2554 113),Z7095,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z562,(R Z4156 u14 14),Z562,Z562⟩,⟨Z1359,Z5003,Z1359,Z1359⟩,⟨(R u120 Z2070 120),(R Z5664 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u127 (R u120 Z2818 120) 127),(R (R Z7402 u16 16) u80 80),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3399,(R (R Z7521 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z962,(R Z4438 u103 103),Z962,Z962⟩,⟨(R u29 Z1501 29),(R Z5151 u14 14),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2252 60),Z6821,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z297,Z3677,(R (R Z7790 u64 64) u128 128),Z297⟩,⟨Z1107,(R Z4763 u14 14),Z1107,Z1107⟩,⟨Z1760,Z5292,Z1760,Z1760⟩,⟨(R u109 Z2421 109),Z6966,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z475,Z4055,Z475,Z475⟩,⟨Z1232,(R Z4907 u14 14),Z1232,Z1232⟩,⟨(R u109 Z1905 109),Z5489,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z7128,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z594,Z4200,Z594,Z594⟩,⟨Z1395,Z5042,Z1395,Z1395⟩,⟨Z2145,Z5720,Z2145,Z2145⟩,⟨(R u120 Z2889 120),(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨Z160,Z3498,Z7613,Z160⟩,⟨Z993,(R Z4524 u103 103),Z993,Z993⟩,⟨(R u29 Z1556 29),Z5199,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2279,Z6858,Z2279,Z2279⟩⟩,⟨⟨Z334,Z3733,Z334,Z334⟩,⟨Z1138,Z4789,Z1138,Z1138⟩,⟨Z1818,Z5347,Z1818,Z1818⟩,⟨(R (R Z2486 u80 80) u128 128),Z7016,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z504,(R Z4091 u103 103),Z504,Z504⟩,⟨(R u29 Z1255 29),Z4931,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5537,Z1961,Z1961⟩,⟨(R Z2678 u124 124),(R (R Z7166 u64 64) u128 128),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4236,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u60 Z1417 60),(R Z5077 u14 14),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2177,Z5797,Z2177,Z2177⟩,⟨(R u126 Z2991 126),(R (R Z7438 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3038 127),(R (R Z7444 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4262,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u60 Z1423 60),(R Z5088 u14 14),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2184,(R (R Z6716 u16 16) u80 80),Z2184,Z2184⟩⟩,⟨⟨Z173,Z3510,(R (R Z7629 u64 64) u128 128),Z173⟩,⟨Z998,Z4532,Z998,Z998⟩,⟨(R u93 Z1581 93),Z5208,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2291 u124 124),Z6869,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z349 u103 103),Z3758,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1145,Z4802,Z1145,Z1145⟩,⟨Z1823,Z5366,Z1823,Z1823⟩,⟨(R u113 Z2507 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z511,Z4104,Z511,Z511⟩,⟨(R u93 Z1293 93),Z4947,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,(R Z5560 u103 103),Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7464 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z883,Z4328,Z883,Z883⟩,⟨Z1445,(R Z5108 u14 14),Z1445,Z1445⟩,⟨Z2215,Z6742,Z2215,Z2215⟩⟩,⟨⟨(R u65 Z221 65),Z3572,(R (R Z7672 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1021,(R Z4631 u103 103),Z1021,Z1021⟩,⟨Z1643,Z5229,Z1643,Z1643⟩,⟨(R u109 Z2322 109),Z6903,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3854,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1178,Z4828,Z1178,Z1178⟩,⟨Z1839,Z5432,Z1839,Z1839⟩,⟨(R u49 Z2525 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z547,(R Z4143 u14 14),Z547,Z547⟩,⟨Z1347,Z4979,Z1347,Z1347⟩,⟨Z2032,Z5619,Z2032,Z2032⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R Z7301 u16 16) u80 80),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,Z7489,(R u65 Z71 65)⟩,⟨Z930,Z4387,Z930,Z930⟩,⟨(R u29 Z1474 29),(R Z5132 u14 14),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,(R (R Z6789 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨Z285,Z3620,Z7748,Z285⟩,⟨Z1040,(R Z4752 u14 14),Z1040,Z1040⟩,⟨Z1723,Z5261,Z1723,Z1723⟩,⟨Z2382,(R (R Z6943 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z404 u80 80),Z4008,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1206,Z4863,Z1206,Z1206⟩,⟨Z1861,Z5458,Z1861,Z1861⟩,⟨Z2574,Z7102,Z2574,Z2574⟩⟩,⟨⟨Z569,(R Z4164 u14 14),Z569,Z569⟩,⟨Z1370,Z5012,Z1370,Z1370⟩,⟨(R Z2078 u103 103),Z5675,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2869 120),(R (R Z7407 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,Z7557,(R u65 Z126 65)⟩,⟨Z979,Z4472,Z979,Z979⟩,⟨(R u93 Z1529 93),(R Z5160 u14 14),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2257,Z6839,Z2257,Z2257⟩⟩,⟨⟨Z306,Z3688,(R (R Z7814 u64 64) u128 128),Z306⟩,⟨Z1118,Z4772,Z1118,Z1118⟩,⟨Z1770,Z5318,Z1770,Z1770⟩,⟨(R Z2457 u16 16),Z6976,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z489,Z4068,Z489,Z489⟩,⟨Z1238,(R Z4912 u14 14),Z1238,Z1238⟩,⟨Z1931,Z5514,Z1931,Z1931⟩,⟨(R u113 Z2615 113),Z7138,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z605,Z4210,Z605,Z605⟩,⟨Z1406,(R Z5061 u14 14),Z1406,Z1406⟩,⟨Z2159,Z5733,Z2159,Z2159⟩,⟨(R u113 Z2927 113),(R (R Z7427 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3049 u124 124),(R (R Z7448 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z750 u13 13),Z4278,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1427,(R Z5092 u14 14),Z1427,Z1427⟩,⟨Z2188,Z6723,Z2188,Z2188⟩⟩,⟨⟨Z181,Z3530,Z7638,Z181⟩,⟨Z1003,Z4555,Z1003,Z1003⟩,⟨(R u93 Z1591 93),Z5212,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2297 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨Z1149,Z4806,Z1149,Z1149⟩,⟨Z1827,(R Z5382 u103 103),Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z7055,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z519,(R Z4126 u14 14),Z519,Z519⟩,⟨Z1315,Z4955,Z1315,Z1315⟩,⟨Z1976,Z5587,Z1976,Z1976⟩,⟨Z2753,(R (R Z7197 u16 16) u80 80),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R Z3209 u125 125) 126),(R (R Z7469 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z904,(R Z4340 u103 103),Z904,Z904⟩,⟨Z1453,(R Z5116 u14 14),Z1453,Z1453⟩,⟨Z2222,(R (R Z6749 u16 16) u80 80),Z2222,Z2222⟩⟩,⟨⟨(R u65 Z233 65),Z3579,Z7691,(R u65 Z233 65)⟩,⟨Z1026,Z4675,Z1026,Z1026⟩,⟨(R (R Z1656 u80 80) u128 128),Z5238,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2331 45),(R (R Z6931 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨Z1190,Z4838,Z1190,Z1190⟩,⟨Z1848,Z5436,Z1848,Z1848⟩,⟨(R u49 Z2531 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z554,(R Z4147 u14 14),Z554,Z554⟩,⟨Z1352,Z4986,Z1352,Z1352⟩,⟨Z2039,Z5633,Z2039,Z2039⟩,⟨(R u126 Z2778 126),(R (R Z7342 u64 64) u128 128),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,(R (R Z7500 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z934,Z4400,Z934,Z934⟩,⟨(R u93 Z1485 93),(R (R Z5140 u14 14) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,(R (R Z6805 u64 64) u128 128),Z2244,Z2244⟩⟩,⟨⟨Z289,Z3642,(R (R Z7767 u64 64) u128 128),Z289⟩,⟨(R u93 Z1076 93),(R Z4756 u14 14),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1737,Z5272,Z1737,Z1737⟩,⟨(R u45 Z2393 45),Z6949,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4020 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1213,(R Z4876 u103 103),Z1213,Z1213⟩,⟨Z1865,(R Z5473 u103 103),Z1865,Z1865⟩,⟨(R u49 Z2579 49),Z7110,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z581,(R Z4171 u14 14),Z581,Z581⟩,⟨Z1388,(R Z5021 u103 103),Z1388,Z1388⟩,⟨(R u109 Z2110 109),(R Z5709 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2876 120),(R (R Z7414 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,Z7567,(R u65 Z130 65)⟩,⟨Z985,Z4515,Z985,Z985⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5172 u14 14),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u60 Z2262 60),(R (R Z6847 u64 64) u128 128),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z315,Z3715,(R (R Z7832 u64 64) u128 128),Z315⟩,⟨Z1124,(R Z4776 u103 103),Z1124,Z1124⟩,⟨Z1799,Z5329,Z1799,Z1799⟩,⟨(R (R Z2461 u16 16) u64 64),Z6995,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z497,Z4075,Z497,Z497⟩,⟨(R u120 Z1242 120),Z4922,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1943,(R Z5524 u103 103),Z1943,Z1943⟩,⟨(R u60 Z2648 60),Z7146,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z613 u80 80),Z4219,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1410,(R (R Z5065 u14 14) u103 103),Z1410,Z1410⟩,⟨Z2164,Z5768,Z2164,Z2164⟩,⟨(R Z2942 u125 125),(R (R Z7431 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 Z3066 60),(R (R Z7454 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4290,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u60 Z1431 60),(R Z5096 u14 14),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2199,(R (R Z6733 u16 16) u80 80),Z2199,Z2199⟩⟩,⟨⟨Z186,Z3540,Z7646,Z186⟩,⟨Z1007,(R Z4591 u103 103),Z1007,Z1007⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5216,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2303 45),Z6889,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z359,Z3794,Z359,Z359⟩,⟨Z1158,Z4814,Z1158,Z1158⟩,⟨Z1831,Z5398,Z1831,Z1831⟩,⟨(R u113 Z2515 113),Z7061,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z536,(R Z4131 u14 14),Z536,Z536⟩,⟨Z1328,Z4966,Z1328,Z1328⟩,⟨Z1996,Z5598,Z1996,Z1996⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7293 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7475 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z920,Z4351,Z920,Z920⟩,⟨(R Z1462 u124 124),(R Z5120 u14 14),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2229,(R (R Z6781 u16 16) u80 80),Z2229,Z2229⟩⟩,⟨⟨Z263,Z3595,(R (R Z7722 u64 64) u128 128),Z263⟩,⟨Z1032,Z4737,Z1032,Z1032⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5248,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6935 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z389,(R Z3978 u14 14),Z389,Z389⟩,⟨Z1197,Z4844,Z1197,Z1197⟩,⟨Z1852,Z5444,Z1852,Z1852⟩,⟨(R u113 Z2551 113),Z7089,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z559,(R Z4152 u14 14),Z559,Z559⟩,⟨Z1356,(R Z4994 u103 103),Z1356,Z1356⟩,⟨Z2048,Z5656,Z2048,Z2048⟩,⟨(R Z2810 u56 56),(R (R Z7398 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3394,(R (R Z7511 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z958,Z4426,Z958,Z958⟩,⟨(R u93 Z1493 93),(R Z5148 u14 14),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2249,Z6818,Z2249,Z2249⟩⟩,⟨⟨Z294,Z3672,Z7776,Z294⟩,⟨(R u93 Z1088 93),(R (R Z4760 u14 14) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1753,Z5280,Z1753,Z1753⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6959,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4050 u14 14),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1229,Z4889,Z1229,Z1229⟩,⟨Z1869,(R Z5482 u103 103),Z1869,Z1869⟩,⟨(R u49 Z2590 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4194,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1392,(R Z5031 u103 103),Z1392,Z1392⟩,⟨(R u109 Z2122 109),(R Z5717 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2885 120),(R (R Z7418 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨Z148,Z3491,Z7607,Z148⟩,⟨Z990,Z4520,Z990,Z990⟩,⟨Z1553,Z5194,Z1553,Z1553⟩,⟨Z2273,(R (R Z6855 u64 64) u128 128),Z2273,Z2273⟩⟩,⟨⟨Z329,Z3721,Z329,Z329⟩,⟨Z1133,Z4784,Z1133,Z1133⟩,⟨(R Z1814 u103 103),Z5334,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2483 u80 80),(R (R Z7008 u64 64) u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z501,Z4083,Z501,Z501⟩,⟨(R u120 Z1247 120),Z4926,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1949,(R Z5534 u103 103),Z1949,Z1949⟩,⟨(R u120 Z2666 120),Z7154,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4227,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1414,(R Z5073 u14 14),Z1414,Z1414⟩,⟨Z2174,(R Z5790 u103 103),Z2174,Z2174⟩,⟨(R u126 Z2979 126),(R (R Z7435 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u60 Z3075 60) u64 64),(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4316,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1440,(R Z5104 u14 14),Z1440,Z1440⟩,⟨Z2211,Z6738,Z2211,Z2211⟩⟩,⟨⟨Z190,Z3564,(R (R Z7659 u64 64) u128 128),Z190⟩,⟨Z1015,Z4602,Z1015,Z1015⟩,⟨(R (R Z1629 u16 16) u64 64),Z5224,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2314 109),Z6894,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z366,Z3817,Z366,Z366⟩,⟨Z1171,(R Z4818 u103 103),Z1171,Z1171⟩,⟨Z1835,Z5422,Z1835,Z1835⟩,⟨(R u113 Z2519 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z543,(R Z4136 u14 14),Z543,Z543⟩,⟨Z1335,(R Z4971 u103 103),Z1335,Z1335⟩,⟨Z2002,Z5602,Z2002,Z2002⟩,⟨(R u126 Z2768 126),(R (R Z7297 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3320,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),(R u65 Z67 65)⟩,⟨Z924,Z4376,Z924,Z924⟩,⟨(R u29 Z1468 29),(R Z5128 u14 14),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2236,(R (R Z6785 u16 16) u80 80),Z2236,Z2236⟩⟩,⟨⟨Z277,Z3616,(R (R Z7740 u64 64) u128 128),Z277⟩,⟨Z1036,Z4742,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5253,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2362 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z398,Z3990,Z398,Z398⟩,⟨Z1201,Z4852,Z1201,Z1201⟩,⟨Z1856,Z5454,Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z7096,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z563,(R (R Z4159 u14 14) u103 103),Z563,Z563⟩,⟨Z1360,(R Z5004 u103 103),Z1360,Z1360⟩,⟨(R u120 Z2072 120),Z5667,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2820 120),(R (R Z7403 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3417,Z7547,(R u65 Z116 65)⟩,⟨Z967,Z4446,Z967,Z967⟩,⟨(R u29 Z1502 29),(R Z5152 u14 14),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2253,Z6822,Z2253,Z2253⟩⟩,⟨⟨Z298,Z3679,(R (R Z7793 u64 64) u128 128),Z298⟩,⟨Z1108,Z4768,Z1108,Z1108⟩,⟨Z1761,Z5293,Z1761,Z1761⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6970 u64 64) u128 128),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z479,Z4056,Z479,Z479⟩,⟨Z1233,(R Z4908 u14 14),Z1233,Z1233⟩,⟨(R u109 Z1906 109),Z5494,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),Z7129,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z595,Z4202,Z595,Z595⟩,⟨Z1396,(R Z5057 u14 14),Z1396,Z1396⟩,⟨Z2151,(R Z5725 u103 103),Z2151,Z2151⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z7423 u16 16) u80 80),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩⟩,⟨⟨⟨Z162,Z3500,(R (R Z7617 u64 64) u128 128),Z162⟩,⟨Z994,Z4526,Z994,Z994⟩,⟨(R u29 Z1564 29),(R Z5200 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2281,Z6863,Z2281,Z2281⟩⟩,⟨⟨Z340,Z3735,Z340,Z340⟩,⟨Z1141,Z4794,Z1141,Z1141⟩,⟨Z1819,(R Z5355 u103 103),Z1819,Z1819⟩,⟨(R (R Z2487 u80 80) u128 128),Z7017,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z506,Z4095,Z506,Z506⟩,⟨(R u93 Z1281 93),Z4932,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1962,Z5546,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4254,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1418,(R Z5079 u14 14),Z1418,Z1418⟩,⟨Z2178,Z5802,Z2178,Z2178⟩,⟨(R Z2996 u124 124),(R (R Z7439 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3042 127),(R (R Z7445 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z4270,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1424,(R Z5089 u14 14),Z1424,Z1424⟩,⟨Z2185,Z6719,Z2185,Z2185⟩⟩,⟨⟨Z175,Z3512,(R (R Z7631 u64 64) u128 128),Z175⟩,⟨Z999,Z4534,Z999,Z999⟩,⟨(R u93 Z1582 93),Z5209,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2292 u124 124),Z6870,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R Z350 u103 103),Z3759,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1146,Z4803,Z1146,Z1146⟩,⟨Z1824,Z5367,Z1824,Z1824⟩,⟨(R u113 Z2508 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z512,(R Z4122 u14 14),Z512,Z512⟩,⟨(R u93 Z1299 93),Z4952,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1973,(R Z5561 u103 103),Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7466 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z894,Z4330,Z894,Z894⟩,⟨Z1447,(R Z5109 u14 14),Z1447,Z1447⟩,⟨Z2217,Z6743,Z2217,Z2217⟩⟩,⟨⟨(R u65 Z226 65),Z3574,(R (R Z7686 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1022,Z4651,Z1022,Z1022⟩,⟨(R Z1653 u80 80),Z5230,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6907,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨(R Z377 u16 16),Z3860,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1180,Z4829,Z1180,Z1180⟩,⟨Z1840,Z5433,Z1840,Z1840⟩,⟨(R u49 Z2526 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z548,(R Z4144 u14 14),Z548,Z548⟩,⟨Z1348,Z4980,Z1348,Z1348⟩,⟨Z2034,Z5620,Z2034,Z2034⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z7305 u16 16) u80 80),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z7490,Z88⟩,⟨Z931,(R Z4390 u103 103),Z931,Z931⟩,⟨(R u29 Z1477 29),(R Z5133 u14 14),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),Z2241,Z2241⟩⟩,⟨⟨Z286,Z3632,Z7749,Z286⟩,⟨Z1041,(R Z4753 u14 14),Z1041,Z1041⟩,⟨Z1730,Z5262,Z1730,Z1730⟩,⟨(R u45 Z2383 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z405 u80 80),Z4015,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1207,(R Z4868 u103 103),Z1207,Z1207⟩,⟨Z1862,Z5459,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z7103,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z573,(R Z4166 u14 14),Z573,Z573⟩,⟨Z1381,Z5014,Z1381,Z1381⟩,⟨Z2083,(R Z5682 u103 103),Z2083,Z2083⟩,⟨(R u120 Z2870 120),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R (R Z7560 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z980,Z4491,Z980,Z980⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5165 u14 14) u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u60 Z2258 60),Z6840,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z308,Z3708,(R (R Z7822 u64 64) u128 128),Z308⟩,⟨Z1119,Z4773,Z1119,Z1119⟩,⟨Z1774,Z5321,Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6981 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z491,Z4070,Z491,Z491⟩,⟨Z1239,(R (R Z4913 u14 14) u103 103),Z1239,Z1239⟩,⟨Z1936,Z5515,Z1936,Z1936⟩,⟨(R u113 Z2616 113),Z7139,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z606,Z4211,Z606,Z606⟩,⟨Z1407,(R Z5062 u14 14),Z1407,Z1407⟩,⟨Z2160,Z5738,Z2160,Z2160⟩,⟨(R u113 Z2928 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3055 60),(R (R Z7451 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4280,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u60 Z1428 60),(R Z5093 u14 14),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2189,Z6724,Z2189,Z2189⟩⟩,⟨⟨Z182,Z3531,(R (R Z7642 u64 64) u128 128),Z182⟩,⟨Z1004,(R Z4560 u103 103),Z1004,Z1004⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5213,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2298 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨Z1151,Z4807,Z1151,Z1151⟩,⟨Z1828,Z5385,Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z7057,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z522,(R Z4127 u14 14),Z522,Z522⟩,⟨Z1321,Z4957,Z1321,Z1321⟩,⟨Z1983,Z5588,Z1983,Z1983⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7471 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z906,Z4345,Z906,Z906⟩,⟨Z1456,(R Z5117 u14 14),Z1456,Z1456⟩,⟨Z2223,(R (R Z6764 u16 16) u80 80),Z2223,Z2223⟩⟩,⟨⟨(R u65 Z239 65),Z3585,Z7699,(R u65 Z239 65)⟩,⟨Z1027,(R Z4733 u14 14),Z1027,Z1027⟩,⟨(R (R Z1657 u80 80) u128 128),Z5241,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2334 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z382,Z3868,Z382,Z382⟩,⟨Z1193,Z4839,Z1193,Z1193⟩,⟨Z1849,Z5437,Z1849,Z1849⟩,⟨(R u49 Z2532 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z555,(R Z4148 u14 14),Z555,Z555⟩,⟨Z1353,Z4991,Z1353,Z1353⟩,⟨Z2041,Z5638,Z2041,Z2041⟩,⟨(R u126 Z2780 126),Z7343,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3359,Z7501,(R u1 Z92 1)⟩,⟨Z936,Z4403,Z936,Z936⟩,⟨(R u93 Z1486 93),(R Z5141 u14 14),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2245 60),Z6811,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z290,Z3651,Z7769,Z290⟩,⟨(R u93 Z1077 93),(R Z4757 u14 14),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1749,(R Z5277 u103 103),Z1749,Z1749⟩,⟨(R u45 Z2395 45),Z6952,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z441 65),Z4023,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1215,(R Z4877 u103 103),Z1215,Z1215⟩,⟨Z1866,Z5474,Z1866,Z1866⟩,⟨(R u49 Z2587 49),Z7111,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z585,(R Z4172 u14 14),Z585,Z585⟩,⟨Z1389,Z5023,Z1389,Z1389⟩,⟨(R u109 Z2115 109),Z5710,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2878 120),(R (R Z7415 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨Z141,Z3467,Z7572,Z141⟩,⟨Z986,Z4516,Z986,Z986⟩,⟨(R u93 Z1534 93),(R Z5173 u14 14),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2269,Z6848,Z2269,Z2269⟩⟩,⟨⟨Z318,Z3716,(R (R Z7845 u64 64) u128 128),Z318⟩,⟨Z1125,Z4777,Z1125,Z1125⟩,⟨Z1800,Z5331,Z1800,Z1800⟩,⟨Z2466,Z6996,Z2466,Z2466⟩⟩,⟨⟨Z498,Z4078,Z498,Z498⟩,⟨(R u120 Z1243 120),Z4923,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1945,Z5527,Z1945,Z1945⟩,⟨(R Z2651 u56 56),(R (R Z7151 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4222 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1411,(R Z5066 u14 14),Z1411,Z1411⟩,⟨Z2165,Z5769,Z2165,Z2165⟩,⟨Z2946,(R (R Z7432 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u60 Z3067 60),(R (R Z7455 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z776 u77 77),Z4294,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u60 Z1432 60),(R Z5097 u14 14),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2204,Z6734,Z2204,Z2204⟩⟩,⟨⟨Z187,Z3542,(R (R Z7651 u64 64) u128 128),Z187⟩,⟨Z1008,(R Z4592 u103 103),Z1008,Z1008⟩,⟨Z1606,Z5217,Z1606,Z1606⟩,⟨(R u45 Z2306 45),Z6891,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z360,Z3799,Z360,Z360⟩,⟨Z1160,Z4815,Z1160,Z1160⟩,⟨Z1832,Z5418,Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z7062,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z539,(R Z4132 u14 14),Z539,Z539⟩,⟨Z1329,Z4967,Z1329,Z1329⟩,⟨Z1998,Z5599,Z1998,Z1998⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7294 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R Z3263 u125 125) 127),(R (R Z7476 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z921,Z4352,Z921,Z921⟩,⟨(R Z1463 u124 124),(R Z5121 u14 14),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2231,(R (R Z6782 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨(R Z268 u14 14),Z3613,Z7733,(R Z268 u14 14)⟩,⟨Z1033,Z4738,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5249,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2359 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z391,(R Z3979 u14 14),Z391,Z391⟩,⟨Z1198,Z4849,Z1198,Z1198⟩,⟨Z1853,Z5445,Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z7090,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z560,(R Z4154 u14 14),Z560,Z560⟩,⟨Z1357,Z4997,Z1357,Z1357⟩,⟨(R u120 Z2068 120),Z5657,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u127 (R u120 Z2815 120) 127),(R (R Z7399 u16 16) u80 80),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,Z7512,(R u1 Z103 1)⟩,⟨Z959,Z4428,Z959,Z959⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5149 u14 14) u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u60 Z2250 60),Z6819,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z295,Z3674,Z7777,Z295⟩,⟨Z1091,(R Z4761 u14 14),Z1091,Z1091⟩,⟨Z1755,(R Z5286 u103 103),Z1755,Z1755⟩,⟨(R u109 Z2412 109),Z6962,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z459,(R Z4051 u14 14),Z459,Z459⟩,⟨Z1230,(R Z4904 u14 14),Z1230,Z1230⟩,⟨Z1870,(R Z5483 u103 103),Z1870,Z1870⟩,⟨(R u49 Z2591 49),Z7119,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z591 u16 16),Z4198,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1393,Z5036,Z1393,Z1393⟩,⟨Z2133,Z5718,Z2133,Z2133⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7419 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨Z158,Z3493,Z7608,Z158⟩,⟨Z991,(R Z4522 u103 103),Z991,Z991⟩,⟨(R u29 Z1554 29),Z5196,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2275,Z6856,Z2275,Z2275⟩⟩,⟨⟨Z331,Z3722,Z331,Z331⟩,⟨Z1135,Z4785,Z1135,Z1135⟩,⟨Z1815,Z5335,Z1815,Z1815⟩,⟨(R (R Z2484 u80 80) u128 128),Z7009,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z502,Z4086,Z502,Z502⟩,⟨Z1248,Z4928,Z1248,Z1248⟩,⟨Z1951,Z5535,Z1951,Z1951⟩,⟨(R u120 Z2667 120),(R (R Z7157 u64 64) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z714,Z4231,Z714,Z714⟩,⟨Z1415,(R Z5074 u14 14),Z1415,Z1415⟩,⟨Z2175,(R Z5791 u103 103),Z2175,Z2175⟩,⟨(R u126 Z2989 126),(R (R Z7436 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R u60 Z3077 60) u64 64),(R (R Z7461 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4318,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1441,(R Z5105 u14 14),Z1441,Z1441⟩,⟨Z2212,Z6739,Z2212,Z2212⟩⟩,⟨⟨Z192,Z3566,(R (R Z7666 u64 64) u128 128),Z192⟩,⟨Z1017,Z4603,Z1017,Z1017⟩,⟨(R (R Z1630 u16 16) u64 64),Z5225,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2315 109),Z6896,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z369,Z3823,Z369,Z369⟩,⟨Z1172,Z4820,Z1172,Z1172⟩,⟨Z1836,Z5424,Z1836,Z1836⟩,⟨(R u113 Z2520 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z544,(R Z4138 u14 14),Z544,Z544⟩,⟨Z1336,Z4972,Z1336,Z1336⟩,⟨Z2003,Z5603,Z2003,Z2003⟩,⟨(R u126 Z2769 126),(R (R Z7298 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),(R u65 Z68 65)⟩,⟨Z925,Z4378,Z925,Z925⟩,⟨(R u29 Z1469 29),(R Z5129 u14 14),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2237,(R (R Z6786 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨Z281,Z3617,Z7741,Z281⟩,⟨Z1037,(R Z4743 u103 103),Z1037,Z1037⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5258,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6940 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z401 u80 80),Z3994,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1202,Z4853,Z1202,Z1202⟩,⟨Z1857,Z5455,Z1857,Z1857⟩,⟨(R u113 Z2556 113),Z7098,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z565,(R (R Z4160 u14 14) u103 103),Z565,Z565⟩,⟨Z1362,Z5005,Z1362,Z1362⟩,⟨(R u120 Z2073 120),(R Z5672 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u127 (R u120 Z2822 120) 127),(R (R Z7404 u16 16) u80 80),(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3422,(R (R Z7551 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z968,Z4451,Z968,Z968⟩,⟨(R u29 Z1505 29),(R (R Z5157 u14 14) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2254 60),Z6823,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z299,Z3680,Z7797,Z299⟩,⟨Z1111,Z4769,Z1111,Z1111⟩,⟨Z1762,Z5298,Z1762,Z1762⟩,⟨Z2435,Z6971,Z2435,Z2435⟩⟩,⟨⟨Z483,Z4058,Z483,Z483⟩,⟨(R u120 Z1234 120),(R Z4909 u14 14),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u109 Z1917 109),Z5509,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z7130,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z599,Z4207,Z599,Z599⟩,⟨Z1400,(R Z5058 u14 14),Z1400,Z1400⟩,⟨Z2156,(R Z5726 u103 103),Z2156,Z2156⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7424 u16 16) u80 80),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩⟩,⟨⟨⟨Z164,Z3503,Z7618,Z164⟩,⟨Z995,Z4527,Z995,Z995⟩,⟨(R u29 Z1565 29),Z5201,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2283,Z6864,Z2283,Z2283⟩⟩,⟨⟨Z343,Z3737,Z343,Z343⟩,⟨Z1142,Z4799,Z1142,Z1142⟩,⟨Z1820,Z5358,Z1820,Z1820⟩,⟨(R u49 Z2491 49),Z7018,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z507,Z4099,Z507,Z507⟩,⟨(R u93 Z1286 93),Z4939,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1963,Z5552,Z1963,Z1963⟩,⟨(R u113 Z2708 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4256,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1419,(R (R Z5080 u14 14) u103 103),Z1419,Z1419⟩,⟨Z2180,(R Z5823 u103 103),Z2180,Z2180⟩,⟨Z2999,(R (R Z7440 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30156 ok30156)
