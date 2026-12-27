import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s29743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244417) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 7896017195049270280216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325151) (lf 1008916274136842312) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 7674638245168773726220) (lf 7449927719) (lf 7449927719))) (node (node (lf 40133315338247) (lf 13087637548) (lf 40133315338247) (lf 40133315338247)) (node (lf 130304007577771) (lf 105563719991326) (lf 130304007577771) (lf 130304007577771)) (node (lf 972888033719779464) (lf 10403037198) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443662549) (lf 972886381095862292) (lf 16443662549) (lf 16443662549))) (node (node (lf 1187857) (lf 1597516) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 117659287601196) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 891803996086911014) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 135253218738246) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301511) (lf 8264952072126085890064) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526455) (lf 7896107282434980642868) (lf 12953526455) (lf 12953526455)) (node (lf 15101321375) (lf 114358336749576) (lf 15101321375) (lf 15101321375)) (lf 3506491))) (node (node (node (lf 1597579) (lf 9664225296) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 1008922871206674508) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 81373390077966) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370117) (lf 1144009971319816227) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 117658348077086) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 747682760227078164) (lf 1712209) (lf 1712209)) (node (lf 17114783987) (lf 10067181590) (lf 17114783987) (lf 17114783987))) (node (node (lf 97316511015049) (lf 1144030862041055299) (lf 97316511015049) (lf 97316511015049)) (node (lf 93091568025198314593337364) (lf 7822239238048180518958) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384969) (lf 891813891691561016) (lf 14564384969) (lf 14564384969)) (node (lf 3375385) (lf 135256305746036) (lf 3375385) (lf 3375385))) (node (node (lf 31337759301653) (lf 109960827043856) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007677) (lf 9371909858729212428340) (lf 1007677) (lf 1007677)) (node (lf 1013431976714764496) (lf 891787501600555016) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375437))) (node (node (node (lf 10000343173) (lf 89620398833688) (lf 10000343173) (lf 10000343173)) (node (lf 828759099600830600) (lf 6420241643651337650206) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 698136016694919176) (lf 1630279) (lf 1630279)) (node (lf 1648386740300103726) (lf 9076734911060837531662) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 42334217707533) (lf 1144013269854871604) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959783715618958) (lf 6715425585324827770924) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309215443) (lf 85222218334230) (lf 16309215443) (lf 16309215443)) (node (lf 16443449529) (lf 96768163708966) (lf 16443449529) (lf 16443449529))) (node (node (lf 14161207443) (lf 6715326490739862650896) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 11677564974) (lf 65424633258007) (lf 65424633258007)) (node (lf 680011) (lf 1107994370387132486) (lf 680011) (lf 680011)) (node (lf 3195173) (lf 891813888269008952) (lf 3195173) (lf 3195173))) (node (node (lf 972878684850667668) (lf 6641539518842936737816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575925) (lf 116560447045686) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 8707529812508821061644) (lf 1925351) (lf 1925351)) (lf 3375457))) (node (node (node (lf 4764852231) (lf 10603749406) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 6715425577628246376478) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 9396248588) (lf 57729796874309) (lf 57729796874309)) (node (lf 130857723101360) (lf 14496727060) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 25840603750407) (lf 954868679756505152) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879702673) (lf 105564659515436) (lf 11879702673) (lf 11879702673)) (node (lf 134705007206597) (lf 16509788278) (lf 134705007206597) (lf 134705007206597)) (node (lf 115457138711704186097745982) (lf 108863999754296) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 954862087250813074) (lf 9371720687753653223440) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7010591510958326464662) (lf 819754093328646196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794717) (lf 9076428662987640897544) (lf 794717) (lf 794717)) (node (lf 3506479) (lf 9076734941847163109446) (lf 3506479) (lf 3506479))) (node (node (lf 855771350710796430) (lf 8264916047727113371672) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 954868679756578880) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 130851279847436) (lf 7852564549) (lf 7852564549)) (lf 3195253)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774708755769425936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 819738700165857304) (lf 15369347237) (lf 15369347237)) (node (lf 11806208975238779568176) (lf 123158724870216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911047) (lf 9076590794773249785868) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760533807327459983364) (lf 1008913530458210348) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 9371810767442782191646) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 882790748645785614) (lf 5167996939) (lf 5167996939)) (node (lf 2007269) (lf 1062968269248233492) (lf 2007269) (lf 2007269))) (node (node (lf 26939175854089) (lf 139651063988300) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308920467) (lf 8265096202707324796972) (lf 16308920467) (lf 16308920467)) (node (lf 122609976533143) (lf 1071947981182058534) (lf 122609976533143) (lf 122609976533143)) (node (lf 3547567) (lf 134154378182736) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 819734302119346192) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526453) (lf 954862082686812212) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 9127854088) (lf 1843297) (lf 1843297)) (lf 3440961))) (node (node (node (lf 1089541) (lf 1144003925214478352) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 954846689524023320) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 1144037459110920268) (lf 1630403) (lf 1630403)) (node (lf 1071986469458493610) (lf 91268994875406) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 13490069641) (lf 864790088998453300) (lf 13490069641) (lf 13490069641)) (node (lf 91276186993368266130636814) (lf 9371900839435329765406) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750363153) (lf 118757658886164) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783959) (lf 10067378198) (lf 17114783959) (lf 17114783959))) (node (node (lf 114910844559501) (lf 6420151563962208682000) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915996881045) (lf 7379562416274619760686) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 118760410406980) (lf 14564368585) (lf 14564368585)) (node (lf 3391773) (lf 891802893152731172) (lf 3391773) (lf 3391773))) (node (node (lf 1261038683667218452) (lf 954842291477512208) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564861) (lf 7822284278442500816950) (lf 1564861) (lf 1564861)) (node (lf 123709823844560) (lf 78074720927756) (lf 123709823844560) (lf 123709823844560)) (lf 3375445))) (node (node (node (lf 11074117765) (lf 10201096216) (lf 11074117765) (lf 11074117765)) (node (lf 101166882275464) (lf 7379472335485979164702) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035945575462789314) (lf 738675560167014408) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17114718439) (lf 6493929535256949604372) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743109) (lf 12215148598) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416622097) (lf 7822230229749414133804) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 11812429872) (lf 1744981) (lf 1744981)) (node (lf 135256306548920) (lf 11140923430) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 3556974613) (lf 7822131135164449013776) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407855638) (lf 1144009971320061998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 14496784488) (lf 1810643) (lf 1810643)) (node (lf 3326245) (lf 891820485338775620) (lf 3326245) (lf 3326245))) (node (node (lf 1302683) (lf 86871619387416) (lf 1302683) (lf 1302683)) (node (lf 499765) (lf 7896161326730020814902) (lf 499765) (lf 499765)) (node (lf 1990891) (lf 82472767504396) (lf 1990891) (lf 1990891)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 783720904101576748) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 7822230222052832739358) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 828747552983023628) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577896691) (lf 135249863294996) (lf 16577896691) (lf 16577896691))) (node (node (lf 96216999387275) (lf 1144019869408149568) (lf 96216999387275) (lf 96216999387275)) (node (lf 106114751766673) (lf 9371810775139363586092) (lf 106114751766673) (lf 106114751766673)) (node (lf 8117540287063797563540) (lf 792723704772952100) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204243140798) (lf 135252279214136) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1237015) (lf 7379481334988652527632) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8264961099116549947444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 1062968273274765392) (lf 3375413) (lf 3375413))) (node (node (lf 8191210140077751713934) (lf 7084333434206809341976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 116561118134336) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 6125057699778824273932) (lf 15906676933) (lf 15906676933)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 810737552788455440) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 8264961083723387158552) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664571351088) (lf 8265105225299742343240) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15503777959) (lf 7674737324360576057356) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143287027277828) (lf 819750800632234030) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8707709976289488486540) (lf 8265042151815214858270) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928820162629) (lf 85221681463310) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443416757) (lf 1062930884510711828) (lf 16443416757) (lf 16443416757))) (node (node (lf 44531361882121) (lf 14362001475) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579221) (lf 9371954890327439704108) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 891809493645049904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 16510550134) (lf 3326217) (lf 3326217))) (node (node (lf 6715326495144419672198) (lf 9371765723749927010320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515701) (lf 116560312827956) (lf 1515701) (lf 1515701)) (node (lf 1585320401457348688) (lf 7305793433487435923464) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 878296495538143256) (lf 4630585349) (lf 4630585349)) (node (lf 11208532105) (lf 117657945423896) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 123159664394326) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726061) (lf 108861181181966) (lf 15906726061) (lf 15906726061))) (node (node (lf 1006739467) (lf 107214463926324) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 6715398563727063498796) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399313) (lf 10067337238) (lf 14027399313) (lf 14027399313)) (node (lf 16577650871) (lf 7674737329858134196246) (lf 16577650871) (lf 16577650871))) (node (node (lf 7674638247921714299016) (lf 7379382255796850196496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002839869819446395028) (lf 7896071250339426730030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564270233) (lf 1107993270875504708) (lf 14564270233) (lf 14564270233)) (node (lf 3522845) (lf 7674737344151785357360) (lf 3522845) (lf 3522845))) (node (node (lf 119307280507017) (lf 117657408552976) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564851) (lf 109963377180726) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 8707502790911056789516) (lf 876647) (lf 876647)) (lf 3359063))) (node (node (node (lf 13221798021) (lf 954870333587488792) (lf 13221798021) (lf 13221798021)) (node (lf 3154468875) (lf 7895981169550786134046) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575395639430) (lf 936833943771676680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773452463) (lf 675621314945531924) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 94567664820362) (lf 1144014371850010678) (lf 94567664820362) (lf 94567664820362)) (node (lf 106114751783085) (lf 819749695282135084) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308438262509879316) (lf 13154607172) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16376496348) (lf 101166881374256) (lf 16376496348) (lf 16376496348))) (node (node (lf 5704687637) (lf 6641602564839673528336) (lf 5704687637) (lf 5704687637)) (node (lf 101717107859607) (lf 139649654702126) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 134150821412968) (lf 1827019) (lf 1827019)) (node (lf 3309863) (lf 936856481612562500) (lf 3309863) (lf 3309863))) (node (node (lf 156136825323532) (lf 6420241640352802766872) (lf 156136825323532) (lf 156136825323532)) (node (lf 1581245) (lf 9371909859828724056118) (lf 1581245) (lf 1581245)) (node (lf 8929278100447367282850) (lf 96766418878476) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211625))) (node (node (node (lf 10134610055) (lf 864785697394393132) (lf 10134610055) (lf 10134610055)) (node (lf 59927477723173) (lf 7379517371482252951582) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614601) (lf 118757658820620) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108019665060905138) (lf 7674728321559367811092) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 96217938911371) (lf 13422362691) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581233) (lf 8265042159511796252716) (lf 1581233) (lf 1581233)) (node (lf 9003002018649834291348) (lf 118758262923300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 211114890608736) (lf 14497120324) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 47830836387863) (lf 7895990169053459496976) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338135) (lf 7674512142180183867400) (lf 6510338135) (lf 6510338135)) (lf 3359031)) (node (node (lf 417827) (lf 7895990173451506008088) (lf 417827) (lf 417827)) (node (lf 12953575599) (lf 7896161332227578953792) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 6494001588452941152268) (lf 15369543845) (lf 15369543845)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 900809545336029200) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 7822284261949826400280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115624304816) (lf 14362001484) (lf 106115624304816) (lf 106115624304816)) (node (lf 1621353597059760200) (lf 9002947933666353479692) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84122371432581) (lf 95668450983982) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189349415) (lf 963857187447865374) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 698140415546802196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023543) (lf 101165136543766) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090457605734408) (lf 15033983072) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864357) (lf 8264952088618760306734) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509781) (lf 1071953478740197424) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326223) (lf 1048680) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551489900678) (lf 7822284257551779889168) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 7896161325630509187124) (lf 12953526425) (lf 12953526425)) (node (lf 1585337444088905808) (lf 882780302345797640) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3211591))) (node (node (node (lf 2483200005) (lf 864774695835664408) (lf 2483200005) (lf 2483200005)) (node (lf 12416589989) (lf 8265096191712208519192) (lf 12416589989) (lf 12416589989)) (node (lf 954873085387358340) (lf 9371954912317672259668) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676909) (lf 135249460641806) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 954862082686738484) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 7822203208151649861676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704933395) (lf 882790749182656534) (lf 5704933395) (lf 5704933395)) (node (lf 9372058511608756486326) (lf 108862657576996) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675923) (lf 9371630615761105649680) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508531) (lf 109962840309806) (lf 65424767508531) (lf 65424767508531)) (node (lf 761931) (lf 108862053875782) (lf 761931) (lf 761931)) (node (lf 3473695) (lf 7305793459875714990136) (lf 3473695) (lf 3473695))) (node (node (lf 119309428007061) (lf 9371900831738748370960) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 954863182198439990) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 7305577262904345001996) (lf 1892581) (lf 1892581)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 864780749256523806) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 95668115193886) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 698136016963354636) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040730801) (lf 101165002326036) (lf 16040730801) (lf 16040730801))) (node (node (lf 25839664226315) (lf 12885426211) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879702673) (lf 8264961094718503436332) (lf 11879702673) (lf 11879702673)) (node (lf 117112149942421) (lf 1269864) (lf 117112149942421) (lf 117112149942421)) (node (lf 134156258083004) (lf 130853695766576) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 117108257235077) (lf 774698305845559312) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 8265105211006091182126) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920077649821850) (lf 76974940848136) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3457325) (lf 1062968272469459012) (lf 3457325) (lf 3457325))) (node (node (lf 1302559) (lf 774702703892070424) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7822320312737077985344) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181)) (lf 3162479))) (node (node (node (lf 13355901063) (lf 94568939356204) (lf 13355901063) (lf 13355901063)) (node (lf 90673421184014633310388236) (lf 8264961087021922041886) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119310502109321) (lf 1107970729880502284) (lf 119310502109321) (lf 119310502109321)) (node (lf 1675403390463148084) (lf 8781532965983954173972) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 783705509597364358) (lf 963880284506996808) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691421747) (lf 963864884029259820) (lf 3691421747) (lf 3691421747)) (node (lf 12617996332616565440534) (lf 1107975678689460260) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3195139) (lf 114362497499206) (lf 3195139) (lf 3195139))) (node (node (lf 47832447049751) (lf 7084360451406527102992) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 9371810779537410097204) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 96766150443016) (lf 6376054815) (lf 6376054815)) (lf 3359035)) (node (node (lf 1466531) (lf 7084360455804573614104) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 9371909865326282195008) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 8707610877302113878028) (lf 7047274567) (lf 7047274567)) (lf 3506559))))) (node (node (node (node (node (lf 90117) (lf 3342721) (lf 90117) (lf 90117)) (node (lf 10773348927598900822020) (lf 8264952076524132401176) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9371810785588483047582) (lf 1144024264971223112) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986798663) (lf 972874285930905612) (lf 7986798663) (lf 7986798663))) (node (node (lf 13745036271621) (lf 954857684640227372) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318390243469) (lf 7822284265248361283614) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819656) (lf 738675560569667598) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16443662517) (lf 891794097059708948) (lf 16443662517) (lf 16443662517))) (node (node (lf 9346855575561) (lf 116553870311491) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 123156845821996) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881991) (lf 936839992360697894) (lf 122610110881991) (lf 122610110881991)) (node (lf 3449251) (lf 13288603718) (lf 3449251) (lf 3449251))) (node (node (lf 100615985504407) (lf 9371756716550672252944) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639129) (lf 8265042163909842763828) (lf 12416639129) (lf 12416639129)) (node (lf 17114587351) (lf 14496628744) (lf 17114587351) (lf 17114587351)) (lf 3350935))) (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 7822320290746845429784) (lf 15503646887) (lf 15503646887)) (node (lf 614467) (lf 1144030862041055308) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 82472901722126) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 1144009973803499566) (lf 13490004101) (lf 13490004101)) (node (lf 25841409253391) (lf 123155906297886) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 882790749048438804) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880279) (lf 130851950936086) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059465) (lf 1144030866671910996) (lf 114908697059465) (lf 114908697059465)) (node (lf 99517816152213) (lf 7896026214343152943150) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 936849887965347896) (lf 14564384921) (lf 14564384921)) (node (lf 3408153) (lf 16375611508) (lf 3408153) (lf 3408153))) (node (node (lf 31337759301641) (lf 7896107262643771342864) (lf 31337759301641) (lf 31337759301641)) (node (lf 516139) (lf 9371954894725486215220) (lf 516139) (lf 516139)) (node (lf 123709958095064) (lf 936823496263729160) (lf 123709958095064) (lf 123709958095064)) (lf 3457357))) (node (node (node (lf 11074084997) (lf 83567984533528) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275492) (lf 6641602572536254922782) (lf 101166882275492) (lf 101166882275492)) (node (lf 12027736542807803314182) (lf 698139315229851656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1648386740300070958) (lf 82473304375316) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 5167751181) (lf 1144021519816441908) (lf 5167751181) (lf 5167751181)) (node (lf 1450033) (lf 7084360466799689891884) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1071941933532561430) (lf 14430134419) (lf 14430134419)) (node (lf 16510779608) (lf 108862791794726) (lf 16510779608) (lf 16510779608))) (node (node (lf 7748434236364146507923) (lf 7084261372214724771856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 954858784151928878) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007699) (lf 118761215713360) (lf 1007699) (lf 1007699)) (node (lf 3227941) (lf 936849884542795832) (lf 3227941) (lf 3227941))) (node (node (lf 7969822186296669536392) (lf 6715326495137909162008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575917) (lf 117659958689846) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 8781316788803793485836) (lf 1990887) (lf 1990887)) (lf 3408225))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131685) (lf 7084360459103108497438) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 738675560435449868) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973613744) (lf 9932963860) (lf 15973613744) (lf 15973613744))) (node (node (lf 81604190059559036492267526) (lf 954870336271843392) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460909) (lf 7822284272944942678060) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 1269888) (lf 121510330671253) (lf 121510330671253)) (node (lf 115457101795695841518534718) (lf 114361557975096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7822230218758660702340) (lf 6641611572038928285712) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 100067638165556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 630578723212591112) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 118760544206918) (lf 3178801) (lf 3178801))) (node (node (lf 999886538786652302) (lf 9371720692151699734552) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 963875879145537600) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 134149814779916) (lf 7852564517) (lf 7852564517)) (lf 3277173)))) (node (node (node (node (lf 1106053) (lf 774698305241579536) (lf 1106053) (lf 1106053)) (node (lf 12148056197) (lf 100065759117336) (lf 12148056197) (lf 12148056197)) (node (lf 11806492703664705601592) (lf 139651399532616) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 7231952416195958210572) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205138888510980100) (lf 1144008874291871788) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 900806791993557022) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128656485138570) (lf 891797947900542990) (lf 128656485138570) (lf 128656485138570)) (node (lf 2007253) (lf 1071975468502990868) (lf 2007253) (lf 2007253))) (node (node (lf 44531361898505) (lf 14228414548) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929043885775664726162) (lf 9371900847131911159852) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 1098969578946330662) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178761) (lf 135253889826896) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 100065222246416) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 963869282075770932) (lf 106115288703129) (lf 106115288703129)) (node (lf 70925010329681) (lf 7231952413996934955016) (lf 70925010329681) (lf 70925010329681)) (lf 3506497))) (node (node (node (lf 872488965) (lf 1144021517400522768) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 963853888912982040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 117661971955796) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 96766553096206) (lf 1941613) (lf 1941613))) (node (node (lf 13490135177) (lf 878307492533633076) (lf 13490135177) (lf 13490135177)) (node (lf 91277957943850287122169870) (lf 8265105202209998159902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256791027728) (lf 85222084116500) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 17114783927) (lf 7305793441184017317910) (lf 17114783927) (lf 17114783927))) (node (node (lf 114910844559497) (lf 6641512492847125954576) (lf 114910844559497) (lf 114910844559497)) (node (lf 6936804533563976614036) (lf 864786791067549742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564368537) (lf 107762542248004) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 7674737338654227218470) (lf 3440925) (lf 3440925))) (node (node (lf 1261038683667202056) (lf 1008885487811264528) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548467) (lf 7896071254737473241142) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 7231763265011608305676) (lf 843877) (lf 843877)) (lf 3391829))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (node (lf 101166882259080) (lf 774706002426953758) (lf 101166882259080) (lf 101166882259080)) (node (lf 963880284776317062) (lf 747682759421771784) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911023) (lf 7231799298206673846292) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 13087719478) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605713) (lf 8264952087519248678956) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 11812167728) (lf 64327135043605) (lf 64327135043605)) (node (lf 16510550200) (lf 130853024677926) (lf 16510550200) (lf 16510550200))) (node (node (lf 5704458261) (lf 8264852992934283558928) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730988573316399126) (lf 116559910174766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 130856380489838) (lf 1810635) (lf 1810635)) (node (lf 3162407) (lf 9076689904751377694788) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 7822131139562495524888) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 8265096208204882935862) (lf 499757) (lf 499757)) (node (lf 1925315) (lf 7231799293808627335180) (lf 1925315) (lf 1925315)) (lf 3539297))) (node (node (node (lf 10134560903) (lf 878297596391964716) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 8264952079822667284510) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 882790748511567884) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443662547) (lf 9933160468) (lf 16443662547) (lf 16443662547))) (node (node (lf 87420906365063) (lf 1144019866924638272) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460909) (lf 900814488574951468) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406036) (lf 828752501791981604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203706269886) (lf 12349079608) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 17044108140563) (lf 783705505100316688) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 9371765743541136310324) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 6124985639985762959368) (lf 1843421) (lf 1843421)) (node (lf 3391797) (lf 1098992666073170000) (lf 3391797) (lf 3391797))) (node (node (lf 303139) (lf 783709903146827800) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 117660629778496) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 7305649320498383061004) (lf 15906676901) (lf 15906676901)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 878300893047848976) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 9371765728147973521432) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 9371909869724328706120) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108016365720617126) (lf 972886380558991372) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9731907719) (lf 864786796906020910) (lf 9731907719) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 9371846796239801221150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1071941932995690510) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547861) (lf 90170020102166) (lf 16443547861) (lf 16443547861))) (node (node (lf 44533509398541) (lf 14362894422) (lf 44533509398541) (lf 44533509398541)) (node (lf 29140480991253) (lf 6715425586424339398702) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 936845489918836784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 1769600) (lf 3244301) (lf 3244301))) (node (node (lf 7895918115861830975622) (lf 7379562399781945344016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 117659824472116) (lf 12416622745) (lf 12416622745)) (node (lf 1585337444088922204) (lf 7674728314962298044424) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3293509))) (node (node (node (lf 1409392645) (lf 783715955561054232) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 123155503644696) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 139652339056726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941733) (lf 114358739402766) (lf 1941733) (lf 1941733))) (node (node (lf 9597722763) (lf 12080930868) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 7084333445201925619756) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206673) (lf 738675561106538518) (lf 15101206673) (lf 15101206673)) (node (lf 140204310421719) (lf 891795196571336726) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 936845489248256140) (lf 684626313297985552) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857884217955877012) (lf 8265006131814288850990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8265118743802991411352) (lf 107762542444612) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3359007) (lf 972886382974910512) (lf 3359007) (lf 3359007))) (node (node (lf 119309428007063) (lf 123154966773776) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564843) (lf 7896107283534492270646) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 5534689831825006821388) (lf 843843) (lf 843843)) (lf 3408215))) (node (node (node (lf 1105927) (lf 1008895936929988632) (lf 1105927) (lf 1105927)) (node (lf 7181033515) (lf 8264916051025648255006) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 118757658787848) (lf 1646665) (lf 1646665)) (node (lf 1144045712696983726) (lf 90169885884436) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 94567463469188) (lf 900827140743299136) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318524526737) (lf 100067101294636) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308434414017740820) (lf 13288824902) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16376496316) (lf 108863462883376) (lf 16376496316) (lf 16376496316))) (node (node (lf 99516071190675) (lf 6715389541134645952528) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 7896161322331974303790) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 135250333057128) (lf 1826971) (lf 1826971)) (node (lf 3326247) (lf 9076734940747651481668) (lf 3326247) (lf 3326247))) (node (node (lf 156136825651220) (lf 6641602569237720039448) (lf 156136825651220) (lf 156136825651220)) (node (lf 12685058221) (lf 9371954895824997842998) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 101164465455116) (lf 1876069) (lf 1876069)) (lf 3228009))) (node (node (node (lf 11208351879) (lf 864785690951942188) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 819741998700740638) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 85221547245580) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007157) (lf 972885281584218132) (lf 2007157) (lf 2007157))) (node (node (lf 96217938911367) (lf 13423370312) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450129) (lf 9371846803936382615596) (lf 1450129) (lf 1450129)) (node (lf 1761367) (lf 90170356203556) (lf 1761367) (lf 1761367)) (node (lf 211114890608704) (lf 13154189380) (lf 211114890608704) (lf 211114890608704))) (node (node (lf 30238247673863) (lf 8264925050528321617936) (lf 30238247673863) (lf 30238247673863)) (node (lf 35737953542169) (lf 7822284277342989189172) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523620447) (lf 666607518621007880) (lf 8523620447) (lf 8523620447)) (lf 3408183)) (node (node (lf 1351843) (lf 8264925054926368129048) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 8265096213702441074752) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 7231871351402665394188) (lf 1892455) (lf 1892455)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 79169938022416) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 7896071238244798824472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624272048) (lf 15033172044) (lf 106115624272048) (lf 106115624272048)) (node (lf 197919140266056) (lf 118756651892748) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 9731907717) (lf 107214061273134) (lf 9731907717) (lf 9731907717)) (node (lf 61026184060971) (lf 1008893184392658974) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827885064449117683724) (lf 10403086356) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826975162423) (lf 108861718052886) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 79724190736521) (lf 17046986878) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 7084369475098456277038) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384981) (lf 1098975076504469552) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 135255768875116) (lf 3408145) (lf 3408145))) (node (node (lf 7896026205551422750854) (lf 8265006115321614434320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515673) (lf 8265096207105371308084) (lf 1515673) (lf 1515673)) (node (lf 123710025179345) (lf 7674737322161552801800) (lf 123710025179345) (lf 123710025179345)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 878307490654584856) (lf 4630683653) (lf 4630683653)) (node (lf 11879620745) (lf 9371900836136794882072) (lf 11879620745) (lf 11879620745)) (node (lf 1026930679425286276) (lf 9371954913417183887446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 9530507278) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 954870335466537012) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 7895990184446622285868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 891797948437413910) (lf 14430150867) (lf 14430150867)) (node (lf 16577896665) (lf 114360215797796) (lf 16577896665) (lf 16577896665))) (node (node (lf 10134659219) (lf 6346391609265000529936) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 7896107279136445759534) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 108859906392134) (lf 1007709) (lf 1007709)) (node (lf 3490079) (lf 7674728341350577111096) (lf 3490079) (lf 3490079))) (node (node (lf 119309428007049) (lf 9371954874934276915216) (lf 119309428007049) (lf 119309428007049)) (node (lf 1400987) (lf 963870381587398710) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 7674512144379207122956) (lf 1925349) (lf 1925349)) (lf 3440987))) (node (node (node (lf 4764803079) (lf 864777994370547742) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 7822203200455068467230) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 698139315498287116) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906513073) (lf 107762072190996) (lf 15906513073) (lf 15906513073))) (node (node (lf 25839664226311) (lf 12886237248) (lf 25839664226311) (lf 25839664226311)) (node (lf 1450159) (lf 9371765739143089799212) (lf 1450159) (lf 1450159)) (node (lf 121510599237829) (lf 15838961772) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 135251742343216) (lf 2089087) (lf 2089087))) (node (node (lf 117110136316053) (lf 94567664025616) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 9371909855430677545006) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 7231754255613330292744) (lf 1810525) (lf 1810525)) (node (lf 3522861) (lf 1107993268392362052) (lf 3522861) (lf 3522861))) (node (node (lf 1288081172555022350) (lf 94568200896536) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362592311) (lf 8265042170506912530496) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 14496661516) (lf 7047258149) (lf 7047258149)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 94563100811308) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 9371765731446508404766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311039013001) (lf 85221547442188) (lf 119311039013001) (lf 119311039013001)) (node (lf 13724904574675183108148) (lf 9076680871163843870740) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 783713206245908618) (lf 1144024269602144328) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3557187603) (lf 1008900880974053420) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672278) (lf 90170356400164) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 14497136710) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546404981246148614) (lf 810727102864588816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 900818886621462580) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523603999) (lf 101164197019656) (lf 8523603999) (lf 8523603999)) (lf 3391803)) (node (node (lf 1351717) (lf 7379508360984463310872) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 9371954901322555981888) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 6789194529629104635916) (lf 7047274535) (lf 7047274535)) (lf 3539327))))) (node (node (node (node (node (lf 286727) (lf 878285499884830736) (lf 286727) (lf 286727)) (node (lf 12148121765) (lf 9371756720948718764056) (lf 12148121765) (lf 12148121765)) (node (lf 1581121) (lf 116561655005256) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 792710507210866700) (lf 6912794663) (lf 6912794663))) (node (node (lf 40133852274697) (lf 1008900880973791267) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577765) (lf 7896071241543333707806) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211803272) (lf 747682759824424974) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16443662549) (lf 936830093333495828) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175854093) (lf 116561319460940) (lf 26939175854093) (lf 26939175854093)) (node (lf 12282388627) (lf 139649520484396) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 118758397141030) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 14497218640) (lf 3482023) (lf 3482023))) (node (node (lf 118208171548823) (lf 7084369458605781860368) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515703) (lf 9371846808334429126708) (lf 1515703) (lf 1515703)) (node (lf 14967038111) (lf 9127657480) (lf 14967038111) (lf 14967038111)) (lf 3375425))) (node (node (node (lf 1597587) (lf 954842291477438480) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 7896107267041817853976) (lf 15503515783) (lf 15503515783)) (node (lf 680003) (lf 1008923970718318668) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 7674521152677973508110) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268844169) (lf 1144009971319988270) (lf 10268844169) (lf 10268844169)) (node (lf 34637770711055) (lf 139648580960286) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388905489) (lf 891797948303196180) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880247) (lf 134150485868566) (lf 16577880247) (lf 16577880247))) (node (node (lf 114910844559503) (lf 5829855753602429288464) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573477) (lf 8264961095818015064110) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272277) (lf 891820488761327684) (lf 15101272277) (lf 15101272277)) (node (lf 3424537) (lf 7305793448880598712356) (lf 3424537) (lf 3424537))) (node (node (lf 31337759285257) (lf 9371846788543219826704) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 864791189114060854) (lf 417835) (lf 417835)) (node (lf 123709958095056) (lf 118756383457288) (lf 123709958095056) (lf 123709958095056)) (lf 3539277))) (node (node (node (lf 13221568645) (lf 107212584878104) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 6715389548831227346974) (lf 96768164659336) (lf 96768164659336)) (node (lf 98531217821732469624815622) (lf 698140414741495816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718443) (lf 6051207677487115059220) (lf 17114718443) (lf 17114718443))) (node (node (lf 81000834017446539126980612) (lf 864791194952532022) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622125) (lf 810742496027377708) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309182611) (lf 11007123492) (lf 16309182611) (lf 16309182611)) (node (lf 16510779576) (lf 114360350015526) (lf 16510779576) (lf 16510779576))) (node (node (lf 1220629) (lf 7379409277394614468624) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 963865983540887598) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765696389844770111562) (lf 114359612014672) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3260709) (lf 7674737355146901635140) (lf 3260709) (lf 3260709))) (node (node (lf 972878684850667656) (lf 7084261376612771282968) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 532541) (lf 123157516910646) (lf 532541) (lf 532541)) (node (lf 1892547) (lf 9076464693983683182604) (lf 1892547) (lf 1892547)) (lf 3473761))) (node (node (node (lf 4764917767) (lf 963857187447791646) (lf 4764917767) (lf 4764917767)) (node (lf 26941055131661) (lf 810734799445983262) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 747682759690207244) (lf 57729259970569) (lf 57729259970569)) (node (lf 15839396016) (lf 130851816718356) (lf 15839396016) (lf 15839396016))) (node (node (lf 9961448974183116652550) (lf 963875879145463872) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879686289) (lf 7896071249239915102252) (lf 11879686289) (lf 11879686289)) (node (lf 134704470204565) (lf 1048699) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204243271902) (lf 14497022008) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 954862087049461892) (lf 6715398548333900709904) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 7822239241346715402292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761941) (lf 78074452492296) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 1107994367903989830) (lf 3211569) (lf 3211569))) (node (node (lf 999903581552459926) (lf 6641611576436974796824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 1008911876090331200) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 135249326424076) (lf 6778560549) (lf 6778560549)) (lf 3162487)))) (node (node (node (node (lf 1138821) (lf 878296495001272336) (lf 1138821) (lf 1138821)) (node (lf 15369412773) (lf 7822239225953552613400) (lf 15369412773) (lf 15369412773)) (node (lf 11806492703664705601584) (lf 7896161336625625464904) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16577781959) (lf 972885281047347212) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205143286557491204) (lf 1144008871808360492) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 109961766567966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 936833944174329870) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007221) (lf 1108004265522020372) (lf 2007221) (lf 2007221))) (node (node (lf 44533509398543) (lf 14227767363) (lf 44533509398543) (lf 44533509398543)) (node (lf 1482805) (lf 8265105209906579554348) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 1107976778201088038) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211529) (lf 13959692368) (lf 3211529) (lf 3211529))) (node (node (lf 100615985488007) (lf 7822239221555506102288) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 1008905279020564532) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 7305739390291907379208) (lf 70925010313297) (lf 70925010313297)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 774708756306296856) (lf 1409359877) (lf 1409359877)) (node (lf 11879637157) (lf 1143997876692156440) (lf 11879637157) (lf 11879637157)) (node (lf 1728707) (lf 123159530176596) (lf 1728707) (lf 1728707)) (node (lf 1941739) (lf 101164599672846) (lf 1941739) (lf 1941739))) (node (node (lf 7379382255801213173892) (lf 900818892459933748) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318524510351) (lf 9371909846634584522782) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206729) (lf 1071941933398343700) (lf 15101206729) (lf 15101206729)) (node (lf 16577781975) (lf 7674728322658879438870) (lf 16577781975) (lf 16577781975))) (node (node (lf 792713258540826760) (lf 6715299469142098378768) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002857885867424759972) (lf 105564793733166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272265) (lf 1071964473856475204) (lf 15101272265) (lf 15101272265)) (node (lf 3473693) (lf 7674728336952530599984) (lf 3473693) (lf 3473693))) (node (node (lf 84122774184073) (lf 1143993478645645328) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 8265006136212335362102) (lf 1548459) (lf 1548459)) (node (lf 942181) (lf 7305550241306580729868) (lf 942181) (lf 942181)) (lf 3424597))) (node (node (node (lf 11074183301) (lf 954852741401444376) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 94568603549726) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 882790748243132424) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718383) (lf 7305586274501646270484) (lf 17114718383) (lf 17114718383))) (node (node (lf 79174300680324) (lf 954863182198366262) (lf 79174300680324) (lf 79174300680324)) (node (lf 1369121227842879504) (lf 9371756731943835041836) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544308438262509879364) (lf 12349300792) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16376332472) (lf 135251071254566) (lf 16376332472) (lf 16376332472))) (node (node (lf 46732801155093) (lf 9371657637358869921808) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957911) (lf 117659421818926) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810587) (lf 14496563323) (lf 1810587) (lf 1810587)) (node (lf 3211559) (lf 891820486949388356) (lf 3211559) (lf 3211559))) (node (node (lf 1269899) (lf 7895918115857467949080) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 9371900852629469298742) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 90169349013516) (lf 1925283) (lf 1925283)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 810742501865848876) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 9371756724247253647390) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 891797947766325260) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577880275) (lf 972878684514353172) (lf 16577880275) (lf 16577880275))) (node (node (lf 96216999387271) (lf 109964249628744) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879686289) (lf 109962706092076) (lf 11879686289) (lf 11879686289)) (node (lf 9002984002601856041108) (lf 882795697320525860) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1148553160883421374) (lf 108864805060676) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 30238247673875) (lf 95667175669776) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558581) (lf 7379562419573154644020) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810645) (lf 7231790284410349322248) (lf 1810645) (lf 1810645)) (node (lf 3424565) (lf 1107999865462128720) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 123158187999296) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 7674584201973245181964) (lf 16443547845) (lf 16443547845)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 864780748316999696) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 864774696439644184) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 9371954905720602493000) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 197919140266084) (lf 8707754992490189996044) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10268778631) (lf 900815593925050414) (lf 10268778631) (lf 10268778631)) (node (lf 8707709976289488437388) (lf 10603823134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162573) (lf 1098963530759962638) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443547829) (lf 91269531746326) (lf 16443547829) (lf 16443547829))) (node (node (lf 44533509398537) (lf 15033720928) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 7084360467899201519662) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 118759068229680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162383) (lf 15972810856) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551489900690) (lf 864770298393133072) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526425) (lf 123157382692916) (lf 12953526425) (lf 12953526425)) (node (lf 12987084341976450695248) (lf 972885280778911752) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3342661))) (node (node (node (lf 2483134469) (lf 810737553325326360) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 139648178307096) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676909) (lf 9530310670) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 12080144436) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 783720898263105580) (lf 131403384971407) (lf 131403384971407)) (node (lf 123159329702032) (lf 747682760361295894) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204310323415) (lf 936831192845123606) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 936845489248256136) (lf 83572547584016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9002857885867424645268) (lf 9371810776238875213870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 936857584546742342) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 936845486496284720) (lf 3408159) (lf 3408159))) (node (node (lf 101715094446217) (lf 139647641436176) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564827) (lf 8265042165009354391606) (lf 1564827) (lf 1564827)) (node (lf 942115) (lf 81373255860236) (lf 942115) (lf 942115)) (lf 3424599))) (node (node (node (lf 1006706695) (lf 1144003925751349272) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 9371720695450234617886) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 1071941932593037320) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960209) (lf 91269397528596) (lf 16040960209) (lf 16040960209))) (node (node (lf 94567664820356) (lf 105558217089088) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879702701) (lf 7822239236948668891180) (lf 11879702701) (lf 11879702701)) (node (lf 12544308438262509764628) (lf 13959913552) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16376365244) (lf 114361021104176) (lf 16376365244) (lf 16376365244))) (node (node (lf 117108257235091) (lf 7084324422609508073488) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418983) (lf 8265096203806836424750) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728667) (lf 1108016360619688046) (lf 1728667) (lf 1728667)) (node (lf 3375405) (lf 936856483223175236) (lf 3375405) (lf 3375405))) (node (node (lf 156136825651212) (lf 6715389545532692463640) (lf 156136825651212) (lf 156136825651212)) (node (lf 1548469) (lf 900825483691229248) (lf 1548469) (lf 1548469)) (node (lf 7315726437) (lf 107761535320076) (lf 7315726437) (lf 7315726437)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 878307491996762156) (lf 13355835527) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 100066161770526) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119311039013061) (lf 1071941932861472780) (lf 119311039013061) (lf 119311039013061)) (node (lf 64329148440629) (lf 882786897804951572) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 6420178585566483398790) (lf 954873085252239432) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460881) (lf 11543347244) (lf 12953460881) (lf 12953460881)) (node (lf 65426780905495) (lf 1071946881670430756) (lf 65426780905495) (lf 65426780905495)) (node (lf 211114890362944) (lf 135253084520516) (lf 211114890362944) (lf 211114890362944))) (node (node (lf 47832447000599) (lf 9371729694952907980816) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405154423445291032) (lf 7896071253637961613364) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510338079) (lf 9076464691784659927048) (lf 6510338079) (lf 6510338079)) (lf 3424567)) (node (node (lf 1368227) (lf 9371729699350954491928) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 9371900858127027437632) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 7305658327697637818380) (lf 7449944167) (lf 7449944167)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 107212048007184) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 8265006119719660945432) (lf 12282355879) (lf 12282355879)) (node (lf 106115490054320) (lf 17046683724) (lf 106115490054320) (lf 106115490054320)) (node (lf 197919140249672) (lf 1062968268711362572) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 110510650499205) (lf 11678277678) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189316623) (lf 1144001175227039774) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 9933119508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826975031351) (lf 114359276273686) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015053) (lf 17046683715) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987297813) (lf 819750794793762862) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441764505) (lf 1107982275759226928) (lf 119311441764505) (lf 119311441764505)) (node (lf 3457297) (lf 15838740588) (lf 3457297) (lf 3457297))) (node (node (lf 1253401) (lf 9371810759746200797200) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 9371900851529957670964) (lf 516157) (lf 516157)) (node (lf 123709890961617) (lf 972886380290555912) (lf 123709890961617) (lf 123709890961617)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 900809545872900120) (lf 4630814725) (lf 4630814725)) (node (lf 12416491657) (lf 9371909843336049639448) (lf 12416491657) (lf 12416491657)) (node (lf 8412670170696942895236) (lf 107762542403652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826438324271) (lf 6125057700878335901710) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3020038157) (lf 1008905283517022260) (lf 3020038157) (lf 3020038157)) (node (lf 8781442908838841073806) (lf 8264925065921484406828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309199059) (lf 936833944711200790) (lf 16309199059) (lf 16309199059)) (node (lf 16577896633) (lf 135250937036836) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161191059) (lf 6420178585559972954128) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 8265042160611307880494) (lf 65424767508519) (lf 65424767508519)) (node (lf 778323) (lf 1071965573368102982) (lf 778323) (lf 778323)) (node (lf 3522847) (lf 882806689014251576) (lf 3522847) (lf 3522847))) (node (node (lf 828746454143238280) (lf 6346391613663047041048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295240175770) (lf 1008906378532192310) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1990885) (lf 972858892767887372) (lf 1990885) (lf 1990885)) (lf 3539291))) (node (node (node (lf 1543626759) (lf 900827138461597726) (lf 1543626759) (lf 1543626759)) (node (lf 15772016811) (lf 7895990176750040891422) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 698140415009931276) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973843152) (lf 108861583835156) (lf 15973843152) (lf 15973843152))) (node (node (lf 25840603766799) (lf 12885450816) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783057) (lf 7379562415175108132908) (lf 106114751783057) (lf 106114751783057)) (node (lf 134704738771141) (lf 15973179502) (lf 134704738771141) (lf 134704738771141)) (node (lf 70927023792239) (lf 11812208688) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 810731505810817156) (lf 7822194185559232315408) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322647) (lf 9371954891426951331886) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321749) (lf 8781280757807751200776) (lf 6510321749) (lf 6510321749)) (node (lf 3359023) (lf 107760730308676) (lf 3359023) (lf 3359023))) (node (node (lf 1288081174635470870) (lf 7822194189957278826520) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362592303) (lf 9371846814931498893376) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 9396092940) (lf 7315693637) (lf 7315693637)) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 107213927055404) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90673421238057828838834188) (lf 7379562407478526738462) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 972891882211819716) (lf 698139315632504846) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1675403389523623988) (lf 882786899415564308) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 783713206245908614) (lf 1335372) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7717953587) (lf 1144008871808434220) (lf 7717953587) (lf 7717953587)) (node (lf 12618104422856248573974) (lf 792724804284579878) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227907) (lf 13288407110) (lf 3227907) (lf 3227907))) (node (node (lf 87421443301523) (lf 98965710602256) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 109963242962996) (lf 12416639157) (lf 12416639157)) (node (lf 15101321431) (lf 107761266884616) (lf 15101321431) (lf 15101321431)) (lf 3440955)) (node (node (lf 29140078338053) (lf 810731500911099928) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 13422395464) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 7231916387398939181068) (lf 7986864231) (lf 7986864231)) (lf 3178881))))) (node (node (node (node (node (lf 548871) (lf 878288798419763216) (lf 548871) (lf 548871)) (node (lf 11611185285) (lf 7084369463003828371480) (lf 11611185285) (lf 11611185285)) (node (lf 70922862534705) (lf 117661166649416) (lf 70922862534705) (lf 70922862534705)) (node (lf 16577847527) (lf 8707655913298387664908) (lf 16577847527) (lf 16577847527))) (node (node (lf 9739988966106397196292) (lf 1008900885470511148) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 8265006123018195828766) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181279307) (lf 792718756098211854) (lf 7181279307) (lf 7181279307)) (node (lf 16443662517) (lf 118757188763668) (lf 16443662517) (lf 16443662517))) (node (node (lf 44531361898509) (lf 139646433067075) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308953267) (lf 7896161321232462676012) (lf 16308953267) (lf 16308953267)) (node (lf 119311441649815) (lf 91269867831334) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 13959495760) (lf 3514795) (lf 3514795))) (node (node (lf 100615582834823) (lf 7379517363785671557136) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 12080218164) (lf 12416639129) (lf 12416639129)) (node (lf 17114587295) (lf 135249057988616) (lf 17114587295) (lf 17114587295)) (lf 3408193))) (node (node (node (lf 7158066364012550996100) (lf 963877532305375248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 10201169944) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 1144031961552699468) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 90169483231246) (lf 16040943787) (lf 16040943787))) (node (node (lf 110511187435657) (lf 819754092724666420) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 7896161313535881281566) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395921) (lf 936833944576983060) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783975) (lf 135249997512726) (lf 17114783975) (lf 17114783975))) (node (node (lf 114908697043081) (lf 6346364587667236257808) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973625493) (lf 9371765740242601426990) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493337) (lf 936856485035114564) (lf 123709622493337) (lf 123709622493337)) (node (lf 3375389) (lf 882795693897973796) (lf 3375389) (lf 3375389))) (node (node (lf 1261021641035644936) (lf 9664299024) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11585104751533025017898) (lf 105565330604086) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123709958062288) (lf 74775381475336) (lf 123709958062288) (lf 123709958062288)) (lf 3178833))) (node (node (node (lf 10000375941) (lf 10939990040) (lf 10000375941) (lf 10000375941)) (node (lf 101166211170440) (lf 7084324430306089467934) (lf 101166211170440) (lf 101166211170440)) (node (lf 127008023060679) (lf 10402988040) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943791) (lf 6124994653782087483412) (lf 16040943791) (lf 16040943791))) (node (node (lf 95117487743115) (lf 864791188510081078) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189365777) (lf 98967589650476) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929188018558074372242) (lf 11141341222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135256306548920) (lf 14496874534) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 5704425491) (lf 86871082516496) (lf 5704425491) (lf 5704425491)) (node (lf 93696104730989123407855654) (lf 1008901980485681198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827037) (lf 1071971070926241872) (lf 1827037) (lf 1827037)) (node (lf 3309861) (lf 972886384317087812) (lf 3309861) (lf 3309861))) (node (node (lf 972878684850651272) (lf 711652309108768792) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094074925) (lf 139650191573046) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 666609719254876172) (lf 1892515) (lf 1892515)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 1144003926154002462) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 98966650126366) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 792718755963994124) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986913395) (lf 134150351650836) (lf 7986913395) (lf 7986913395))) (node (node (lf 87420906365067) (lf 1008911880586788928) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450157) (lf 8265006130714777223212) (lf 1450157) (lf 1450157)) (node (lf 9003002018649834406084) (lf 747687708499165220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204243271870) (lf 12348883000) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 954862087250813060) (lf 7084333429808762830864) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076626847213796245654) (lf 7896026217641687826484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761933) (lf 5534689829625983565832) (lf 761933) (lf 761933)) (node (lf 3244337) (lf 108860241936454) (lf 3244337) (lf 3244337))) (node (node (lf 999903581552459918) (lf 6715398552731947221016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 1144019866924712000) (lf 8523341879) (lf 8523341879)) (node (lf 16443613413) (lf 9396289548) (lf 16443613413) (lf 16443613413)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 783715955024183312) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 7896026202248525037592) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705568816) (lf 9371900862525073948744) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16577781927) (lf 8707745985290935238668) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143287027277830) (lf 810743601377476654) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8707655931444491223180) (lf 7896107270340352737310) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 118757658837006) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547829) (lf 118757188960276) (lf 16443547829) (lf 16443547829))) (node (node (lf 26939175837705) (lf 14228676692) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579237) (lf 9371909854331165917228) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 882802294390292528) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 1769576) (lf 3293449) (lf 3293449))) (node (node (lf 118209782210711) (lf 8264961079325340647440) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 1144013269854945332) (lf 12416622745) (lf 12416622745)) (node (lf 12987084341976450695248) (lf 828737105206640648) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 774702703288090648) (lf 2483101701) (lf 2483101701)) (node (lf 12416508069) (lf 116558433779736) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 139652204838996) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 107761669537806) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 98966985867316) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 9371954882630858309662) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085524113) (lf 10403102742) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 882787997316579350) (lf 16577781943) (lf 16577781943))) (node (node (lf 936828446616682632) (lf 7084234350616960499728) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759956) (lf 7822284274044454305838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272217) (lf 1098986071620747332) (lf 15101272217) (lf 15101272217)) (node (lf 3490077) (lf 972885283463266352) (lf 3490077) (lf 3490077))) (node (node (lf 119307280507029) (lf 116557896908816) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548443) (lf 9371810780636921724982) (lf 1548443) (lf 1548443)) (node (lf 827459) (lf 972855594232954892) (lf 827459) (lf 827459)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 954846689523949592) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 7822194193255813709854) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 891797947497889800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773485231) (lf 7674521155976508391444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 774698310208405636) (lf 954870335600754742) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 7084369473998944649260) (lf 11879702701) (lf 11879702701)) (node (lf 12544200348022960848916) (lf 12349038648) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1040507) (lf 11141120038) (lf 1040507) (lf 1040507))) (node (node (lf 5704425477) (lf 6420241635954756255760) (lf 5704425477) (lf 5704425477)) (node (lf 105015777091751) (lf 123156980039726) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 130852286480488) (lf 1827027) (lf 1827027)) (node (lf 3227943) (lf 972891881875308612) (lf 3227943) (lf 3227943))) (node (node (lf 156134677839884) (lf 9371657641756916432920) (lf 156134677839884) (lf 156134677839884)) (node (lf 12953559213) (lf 8265105215404137693238) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 91268860657676) (lf 1990819) (lf 1990819)) (lf 3178857))) (node (node (node (lf 13355786375) (lf 819749701120606252) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 7084369466302363254814) (lf 59926672416781) (lf 59926672416781)) (node (lf 119311039013063) (lf 936833944040112140) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577880243) (lf 7305793440084505690132) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938927759) (lf 13423108168) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953460881) (lf 7896107278036934131756) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 891802896575283236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70927023611969) (lf 114362363281476) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 30238650343447) (lf 7822203192758487072784) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 864790089602433076) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 352291) (lf 7822203197156533583896) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 139650862661696) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 8707601870102859120652) (lf 16443547813) (lf 16443547813)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 878307490117713936) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 105563317338136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115624304824) (lf 14227767372) (lf 106115624304824) (lf 106115624304824)) (node (lf 1621353597059760200) (lf 972891878117212172) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13490004103) (lf 900827139535339566) (lf 13490004103) (lf 13490004103)) (node (lf 1433647) (lf 954849988058906654) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 1107970730014720014) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443416757) (lf 96767089967126) (lf 16443416757) (lf 16443416757))) (node (node (lf 10035389090457605750796) (lf 15033172035) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638464533) (lf 98967723868206) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 96767425970224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 16509747304) (lf 3244303) (lf 3244303))) (node (node (lf 7896026202252887867526) (lf 105562780467216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581241) (lf 139650057355316) (lf 1581241) (lf 1581241)) (node (lf 1585337444088922192) (lf 882780300735184904) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3162439))) (node (node (node (lf 4630618117) (lf 878300893584719896) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 7896161310237346398232) (lf 12416508041) (lf 12416508041)) (node (lf 1026937276696404162) (lf 9371909876321398472788) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941677) (lf 130851414065166) (lf 1941677) (lf 1941677))) (node (node (lf 11476787339) (lf 954862087988478004) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 792718756635082774) (lf 5839167571) (lf 5839167571)) (node (lf 140204310192311) (lf 96768029491236) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 936845489248239752) (lf 7822104113566684741648) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1499191) (lf 900815588086579246) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 118760544624710) (lf 761939) (lf 761939)) (node (lf 3440927) (lf 118759067811888) (lf 3440927) (lf 3440927))) (node (node (lf 119307280490633) (lf 8265096187314162008080) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 12214435894) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 7231790286609372577804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359067))) (node (node (node (lf 1543577607) (lf 1144021517937393688) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 7084333437505344225310) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 1107970729612066824) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960177) (lf 96766955749396) (lf 16040960177) (lf 16040960177))) (node (node (lf 1171471) (lf 107215269232704) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 7896026213243641315372) (lf 12953460911) (lf 12953460911)) (node (lf 134704470319301) (lf 1769627) (lf 134704470319301) (lf 134704470319301)) (node (lf 15839494332) (lf 14496956464) (lf 15839494332) (lf 15839494332))) (node (node (lf 99516071190661) (lf 7379472327789397770256) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 9371900848231422787630) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 5460866824533992112136) (lf 1663131) (lf 1663131)) (node (lf 3391789) (lf 118760409989188) (lf 3391789) (lf 3391789))) (node (node (lf 1279072875734794252) (lf 7084324427007554584600) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1548461) (lf 109964048269376) (lf 1548461) (lf 1548461)) (node (lf 7852597349) (lf 108861046964236) (lf 7852597349) (lf 7852597349)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 900814494413422636) (lf 11208417415) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 7822239229252087496734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 1098963530625744908) (lf 114912455598217) (lf 114912455598217)) (node (lf 64328208916533) (lf 8707745989688981749780) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 711647915559436422) (lf 963880282359513160) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466419) (lf 954857684640301100) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 1098968479434702884) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 13154385988) (lf 3162371) (lf 3162371))) (node (node (lf 30238650327059) (lf 6715425569931664982032) (lf 30238650327059) (lf 30238650327059)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523604055) (lf 82472499068936) (lf 8523604055) (lf 8523604055)) (lf 3178809)) (node (node (lf 1400995) (lf 6715425574329711493144) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 8265105220901695832128) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 972868788372684812) (lf 7986815079) (lf 7986815079)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 10939924496) (lf 1335435) (lf 1335435)) (node (lf 11745419399) (lf 9371810764144247308312) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 963886874261880908) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 5534689832924518449166) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 13087653934) (lf 10268778629) (lf 10268778629)) (node (lf 61026184060967) (lf 116558836432926) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 738675560972320788) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13798700558169410289718) (lf 14496743446) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 114908697059469) (lf 17047249022) (lf 114908697059469) (lf 114908697059469)) (node (lf 93089501971846011145191444) (lf 100067235512366) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272279) (lf 882806692436803640) (lf 15101272279) (lf 15101272279)) (node (lf 3162391) (lf 135255903092846) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 900799095412162576) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 8265105214304626065460) (lf 499755) (lf 499755)) (node (lf 1013431976714764496) (lf 891787499989942280) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 900827138058944536) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 9371954879332323426328) (lf 12416589961) (lf 12416589961)) (node (lf 1026937276495052932) (lf 698134917183275016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1648378493627318318) (lf 7674737325460087685134) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5167521805) (lf 1144013272338382900) (lf 5167521805) (lf 5167521805)) (node (lf 8781505959783715651726) (lf 9371729710346070769708) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 118757658902550) (lf 14295916691) (lf 14295916691)) (node (lf 16577667257) (lf 11006902308) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013723795) (lf 6641539514444890226704) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 9371846805035894243374) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007711) (lf 1098987171132375110) (lf 1007711) (lf 1007711)) (node (lf 3178789) (lf 7674737348549831868472) (lf 3178789) (lf 3178789))) (node (node (lf 972861642219094152) (lf 6420178589958019465240) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 1144014369366573110) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 666609717644263436) (lf 1876131) (lf 1876131)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 9371729702649489375262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 10403020812) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973843120) (lf 114359142055956) (lf 15973843120) (lf 15973843120))) (node (node (lf 25840603750411) (lf 13087801408) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953460911) (lf 864785691555921964) (lf 12953460911) (lf 12953460911)) (node (lf 119311307415701) (lf 16510050422) (lf 119311307415701) (lf 119311307415701)) (node (lf 115457138711704186634616894) (lf 107764488110136) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 954846693886673028) (lf 8264916043329066860560) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 7084369478396991160372) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 9002641686692668473352) (lf 6510321741) (lf 6510321741)) (node (lf 3457327) (lf 936857581124190278) (lf 3457327) (lf 3457327))) (node (node (lf 1288081174635470862) (lf 7895981166252251250712) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362592287) (lf 12885524544) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 129751768203276) (lf 7315693605) (lf 7315693605)) (lf 3482023))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 864777994974527518) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 936859236700815496) (lf 698140415144149006) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007283) (lf 7674737328758622568468) (lf 2007283) (lf 2007283))) (node (node (lf 783713206178758790) (lf 622659) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282405043) (lf 116559775957036) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 882796796832153638) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293443) (lf 129755660517446) (lf 3293443) (lf 3293443))) (node (node (lf 118207768879251) (lf 7822230214356251344912) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 7822320306140008218676) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114603743) (lf 108860778528776) (lf 17114603743) (lf 17114603743)) (lf 3473723)) (node (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 954873077803089992) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 7305703363693911605260) (lf 7449927751) (lf 7449927751)) (lf 3211649))))))
set_option maxRecDepth 524288 in
private def p29743 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13747ec50338686409a3ebc7830fae18526f6c02f005637b2301c60309ea1112818d01500b61f54046902f8f7e1c3a1b4c60d00de113a1b3c36707620da2816c03f023640123bbc1eb0eed409e0f69026867b07b419e821b1fc6186a3f3c1ed053a0864071874f0e2f1f9c38b502b801e002c0c850298016064a813c5fb00c6086a224c42908910cd603a844c86630cd41d58330a04b06142c28510a047141422450218a8e06661fd86e8832b066400b819489c31aac270501f87be15d474a501d9cc23b940d08e9ea03704ec0ae5019895a14b42d3501787521baa3acc7df0eb11d6e3c7875aa02b17e430c5013849e0aaa808c5f10425136626c855883cf0ebc1d4858103cd08ae1fc83fd0455403e4e289c106da270a806c3f706c1402e3c187d6a01318643cbc7cf0fd61e5c221420183d600d41398200a00f02cc07c50058166033a7cdc1c91f361562801c1f52003183c1154fff85c616a61cb841a8b4f16a42a385a69ffb1fdc3bac7e90ee93fee1cb84129ff302cc0664ff7839a03327fac4bd0ce11f863e887ed0fc13fce05980f684af07dc12b80269fc3016c7f047e387e2104a3edc0190ba11d1630284438842110a33dc67b0e8a1f6c3f14ff183ea182c2e84fef84363fb67c3870a9fd7022c3a0c7410fda1c327f4c7d30ecf1f9c3b34fe78c2e3f9610c8fe39f0e1f3a3b1c7eb0ec51e9e77f87a69fc31084221808b1fbf1e5c3f5870a8f5b1fa43d64fd9884e11e4022843c8cdb174433685589faf0f142054433883e10ca7d3c035007a36da784c73f1dff1fac3cb4ed983d6080276bc06b01593b4e20f85d908c210ca389c7130e8519ae33585588eef0c5c2ed803904050dd61ba874b0fd61dda765cecb022604147194ecb9b5204346ec4ec98d2e1b52762c13b02bd03562c384010dd50346068800d01a93b0e25381169d830fe47c54e959d2a164a35bc5830d6e1ba275cc3e502de0772349c6930d0a174274dc5951d2b103424fc7c70f921e2a0f2c1c903c9126e24d8539093d38de2ae858e9c6b15b434586d89c630fd437544fb89f61076381873682cf1b5436b86690bce17420b0c161001e059a20dc41d0752106a717c04f087138a638686fb80121bec37c4e278c4a122a05ac0b5019d020603c80808e4b1a84374854f0ce111462ca86e105a31fc43e042af85a23e9a07ec7e90e490206214850b0c1a1142003c5f50c35001602b805900b601540408111021e001c77c8e311d363b4c76182af01fa17cc0024caf8bb60802002cefd000a00041168fd881fb014c77e81f5000a0004115822d06be3ae478085db0bee3bfa003c10f0202015c02c805500a610a40038caf1c463a5474b82af0c2203f42288fb70b0a0fe40f2474988521d22003c429021e0444080805900aa014c0038e271daa38cc7628e290c223f7c7db4e27800e043c080805900aa014c7138e291fae014c7f086591c6d38a67178e2905663b2a717c2b1055e38da713ce2b1d823b6415b8fe0800f043c088808100b2015402980050002389c76a8e331d8a0abc7db8f0706a20d7c11685f51dc63aec2ed80070c323bbc3e886fb0e82080c18683170632397c784813b009e13940b181af0d95389e080805900aa014c76b8e271d9238bc7f08e349c5f0abc71a4e279dae020402c80551c5e3f5c08080530c22389c7f0cfb70c2210a47efc0fd031e1142717ced70102016402a8fd7055e18440298e279f8a11a47178007045a389a76bc10f00a6112c76b44e187f61b9a26bc4d709c215627eec30707793f6e34886c89fb33ae42ed8eff8c321f4437d8741040209cc32d8efe9faf014c763844b8852112a7eac42703e601440134fd38bd210da7e8cfcd0c311f663f587d89f9f324c2ac4fcd9f921f427e5c5f100a210ea3c9c7bf0f253f263f687408897141c237844a8e93141c237844e800f17d42ec80050002001c30c80c10fae0804380c7010e913f1e214844a9f8b10a42264fc38c220aea7dfc4291f7d1cf67d58c868e131cf42ca87090f951cce2ba8b0282b305643994fc18c760afa376c22b0c16183c3764fbf8c2211327dec1f5045505663f987c082ab05540ac80269f7710a42284fb9885218442284fb783ea184411547138fce1c4a7dac3d10831001e2fa800690031f9c40047918fda1e423d8c7f30f611ed639487c28eaf1fbc3ab47038e061ed27d9c7930f7e1d1a7d8c76d0fd21caa003c007000217642198faf8c323eb63c887ed0fa13eae0e481cd01ed3ea612a82ba9f4f0f3c2094fa5872a104a7d1c1f703f20ef27d0c25505213e3e1ed8f8e8e0b1c1438e81169f3f1e1c394c7ef0e513e7610283d305153e6e0a081e48ed71fbc3b54f99885610b42ac4f97896e13ea7cac4290c1201e42264f9385fe3e4612a83d307793e3e17c8348838b0e0c0e24f8d82b6071a7c5c1c9030607927c4c73f1f0f1fac3a540fb81f6005407e478d8e121e323afc7df0ebd1d763f9875c9f0b04ec0134f838392079a7c0c4bb09d53dfe10582469efb077c7bdc7851ef31fcc3994f778ff21cee3e4873a8fe31fcc3f84f7587560d8a1c4c389079a104a7b9c7f10fe61e127b8c3dd078a0b1420680bd0f160754383c7070e5d1c6e05e81d50823045c39487ef0e35103e208839d081d16662b083c503a5165e2ba83df03b914d62cc85350b2d3dbe1b883db081d) (q (ReplayFast.packedGroup 6 0x40bc4a250e38bf2117c01790e18bb6140a86fc02b1fc1097e313825ea1bb00c404650db8bb617d47e890c2a0d300ac02a9068a1b3141c23587e6a1af014421e500b805617d40888503a016022a280c5030a02156286ad02f0faa001a869c46920ad434626f8e2e8c8717d480445158c021452320c6010f7916c632085b10c853f7e300802b02063f7a867c5ff005604447f050cd85fe0d92865c60104314326300805902163f7e15382ad81163fb410c4125824a03e2044c055055a3f7c0445073a0e602b2863c45b0c2d3b5e0d88ed69f5f3ebc21950c580d2046c05990aca18700d41358ed8807700ec18b8202a183018c19d9058a17f141c83347b78f5a1eda85ec2ff07ee0d927f4c2cd1fd216aa85dc5470a2105fe0bf81429347184437c49458faa16aa2d0c54f0b4105ae0b586f69263268c4988171128942e61628926a16f1ddc85ac5db1fa142ce7e48202a16300f42ed86170fa23f2476c90af84c240b283cc03d086a080c26490789e4b17ec79250ad8c0a019c7c39047043142ae15b90a98c163ef2794cf291765429e1fc8364a14b1d643bd50a38b261dfc3e1476380c20ab41508762a14309742e844e589ca10fa84fd0971f1d3b4e2488ed2a13b15ac368509b8e5216621a6c34d032d188e0318622a13318247dd4f259e4a40c230dc61b2061425e3e787459dfe1d1230dcf870c35425620090938b0e3e0a848c7cf2029423e30f87ba995f175c30c4bb3806e32ba547c5e1086929c65388a8f02de2eca538c17502e229c2846c1750889422e2ec87c8801300240724717969a05e458f40098e2e002230ec38706cd186e3e785ab8c3a16ac30d5089827200cc05886faa0cf01bc7e350498b0e07a27f1ccef0ab13ca67d68f8e9e4b3f8c7c747ef8fde3ca42308f24a06f3e3c2ec803b0fa21e4421a503180be419a7f3c5fb04313e3e2ec86168f4f182422744ab8bf2110c3d384aa9eeb3dd420a4f2784ca0c4437e4caf89263b4a3f9c6cd0cd21b2a3f7c45b08aa3c9a3a9c0610ea51fae2f4843a8fd316047c1479f8a9e13aa3a9c7450c0a0a743cf875304311f9e308844e82833e640a047df80be1f9a19ec5fb06791f3622f90308e370f2c38d47c98bf63f9a3e3c5ff20911bb60fa86ec8f7f015483347bd80b2412a3ddc427206d0d6e033835a8c07108430147b983d632ba101c1eb04051e3e1b68f8e842f07b410b44458842111210cc1ed04311b8e36786e28dbf1b3c36f46e18d9e1b82398c78f0e611e0e3e487c68e331e0c38c47118f061c4237fc7bf0dfd1e763df879c8f471f7c3d1471d8fbe1c723b6c7e90ed91dfe3f7877e8dfb1fbc37e47818fe61e023b8c7f30ee11bde3f586f68b6f1f342db45458f7a15123dbc7bb0a891e063db85448eff1ee42a243a78f020e9a3bec77d074d1dee3bf83a68dfb1dec1d340098dfa002237bc6f700111bfe37f8008a10f182422442ad80c20ab219ac429066908ae0fa822aa02307cc80842018bbe08023a2c0670e89405e2bf90169f4f00e47d34e278856389a717c4271c5d0abe1f882ae889701e42254fd3884e3f4a3a4c0790e91050e0e5814284bf07dc12f448b8856122a109c1f3042510e62138438887f109c21f444f8852113a185c1f90615131e21684c683c707240f141e9839207a20f0c1c903c110ee213843a886f109c21b450b8c1a142a140c1f705011ade1fd86b69f6f01ec7db4fcb884e3f2a71ec06100ce38f23f6c3b707660d8a3f2c17d004d0a5630786690d71086e2fd81ed20ea086a147c28f075a0a5237cc46d1f891a7e0378fba8b6b1f443e787ed0fd61be43f280090b6a1a7a842c0b101c9420e0ae801d01954206037907f8c123f121b4c473085214141b4507d8bd2415a7c9c3f71f2541ee09f81968e5f1cbc1d387c90f0141e618681628ea71e0c3a94fe583da001c14f8fe49fcf07b414f8fe6a0ef065c00e80f888a315cc22850759fc61862839c00d01f141c62ec85f92011408e3069022a0df1334836c7c30f571fbc3d54fb99f3e1022335c0791f71050633585590282131a271c07b1f71136627184d8886b107c21a505983da086a311c1ed0bf64162140c623050141ae2fc8442a09307b415682a7209141a6081808aa00301dc0fa835f200114560f68514a0cf17ec82550658bb217d430b500b8e22402c30b5063a0161c42830cfed010d142e21480790a16113a226c42900de113238ac7eb0e29417e2bf85a48ef31fcc3bc83a6a09b0fd420c504b83da412a387c4210e221c3c3c187bf0f3e1d442228175209941760db8041015913c6358836689db13b42a484f0a0b71ac4289443d884e10f23cdc4430ec7039438b879a8e971d8c3a5471f8fd61c7a82cc33b0435415e213804b0875415609c817aa0a717142e38026a08f0a5c07c435b88420d0c301904d208e1e72156c5ff08850a061568281016e097a1aac6a10ba102461aa835b0779023e0478001012141463948734a09f09741de504d83da181410d4fef83da068c19d8fef011d412e14e8218a0931e748238218a04f011c76247d78802161c0f243758fae1d4a18dc33b06360dd481350478f7e1d42822c287019d410e2ea8618a0831c443c1879f088540fe30386b90b931724329503d9dfe1f3a28ac29f0431144e289854f0a2940ee03d8fbea07312ec28850378cd217b42e850358bda) (ReplayFast.packedGroup 6 0x32ca6aac429005635543e887d50f2240bc9148bb3000a481c0ce9215197935568328f8f0be617dc90d8d54a44b43544a29224a453072c0e681f31faa009c0268ca71766328a659c1cb039a32cc65e8fd5176632e2912c02b000a41a4045819d00b2015c90a8cb523fa31fa8fac02b04d643ac87d87430e8e015402b8767205e0b340028297033a48548f78c7ea3a7435463891f5244a318c017894523a6022c0ce8057244d48968fa8429039607340f985eb1faa009c6358029009a316c91291d3240e0674913d21518b94896386902f0f221f5454790651f1e31dc63a85f70bf6187c63c8c650cd23fc28fac1cb039a31b491285f900b63f54635803123b1435608a810f18dd335e6238cc919ae43540878c5ea1ab47a432a8cc90aae154c2a6855523ea489486a8fe321b634f286ac02b00b6438c04590d519e948966318c6d21c7016c87151f5a3d219540e581cd1faa48946358c7518da00c4832805b23e948960e681cb1faa489c6968d3d0bf24892913c1cd03963f542fa8cd1244b00ac7c787d5205e4886045805b19a5335e66b91e90caa33242379220a44704240878c58a44307241dd83b5039a3f1430882bb01fe47c459c521f80ce1f2290ec0b1020a1d8a90dc5051f75406e027901aa433187c7f8521783e607d41215215839607242838192a42717642ed8d0f00a233a2107c20f051548462f484750875414e0e581cd20a5483e3888004a41b044c2498958a417255c05f8aeaa41311bc83f520780ae067c043520599a6115c66c5203813625640898cd4a403114c2d551ff80b6175422f85f90a0547f60e681c9056e03fa3b2cfc90ec947ee1a8902aa3f3072c0e4819d034a067c6758cb306a206428fbc575073d47d6831808aa3bb07340e491dca3e70a8408282cca3e347c4150829d1a1147c62ab85530a9a1554642829f1f9d47be0e681c901fd47b667f829d191147ae054847ea3d30ebc2a686d6a3cf07340e480ff1f560a5c08082aca3cb3fb404551e387be102a8f0c1cb039a21fc4408026a3bf048c7d551dd824603d28edc05b0bf247662ec8502a3af3f443dc51d59f921f4430a486b839607344358869004d474e0e681c9011e441408080f718b1076e0b881da9d9315b41ea8ec8a3a3030c0ea4383843a0e0c12451cf8c963f128e6c39b0386013412551cb8bd2179c27351c98b0a1ac40c78510a38f1dd43c451c58ac244f28e1c5730d9e15843bf51c184b60afa8dfc6330c5a17428dec6870d2a17428ddc3f90b0a063c0f251b98ae215cc5fc51b78ac2469a8dac3f9030607828d9c585030a078a8d8c585030a07928d7c561234e46b63da8592a35715848d391a98f6a16521cfc1df04ff05642c9427984fe0e7c13c51a385b6468a8d3c3cb017a07527afc5730aea2a226d1cf511b4611647af51a588c611846d34f559eaa36642338f5ca347087415e51a18c42122a8cfc2d90269467625b84d0a2db0294179916ca3270f0c1629192a3371eb426a51998bde084a8cbc541091a133a8cac3ff05831aa42c186e8857b0b041d982bca327093c13d5191843a0d9a8c6c64d2319463e10e87ed057546361ff86eaa31715ac82f51898a5e45528c3c56b0dad45ce1ca9172a2a70f442b591530da946161cc8416a30703744d051818a9214428bfc3cd0716105a8bec3ed0af61b828bdc3f5082d45e6131831e9f83035c7e05177871a105a8bac6ab0dd11d8639d8760a2e70bc420d517187e20b7c20c516f8c9a13828b6c39b049545ae113900c8c5f18d431785d0a2d30f8436f516785d641328adc3d722b5031e06480c7004d45962f4843ca2c70f5c2b586d49ffb3ff436f516182b613aa8afc57f0b4545763ba8736a2b715ac8a351598c9a0ffc15d8073057d455e3f886e0828712fc0a147af8e621eba8aac4b30b4d454e1fa857f082e1af43745151840a0cb28a7c4bb0a1d45361759148a29715ac89b51498732106a8a3c6370dad45161f783810825450e2c08ec0a2830fbc1c08416a2670f44899512987fa44a289fc60d089144f60a481d2a2770e3420d51398d1a1b5288ec0c3223944de2be851f0b4544d634586d4a2670b741f88418a2631a7436f512f85f21de288ec4312256447424d512da23a1262895c3c70ac6030c0a881d6a24f1494893512981de1fa2893c5690b4544961ca912385de106a890c2ef0b51447e07782bea23b1e8c396444d8c1a113288dc48b0ab144663948722a22f13ac88ac4e72227013c3f5413d809a04f2888c3810835443e0b4910d8d320d92885c21d0571442603c8fc69d87030406e82c703be3b0c38e8738a20f1794861510580aa0424043403b834a00ec3a0808e9f0b01c47c251038c0a0862880d0c3021e3faa87fc073215504f609e815ca1fb176c017870d0e163f247c387b904063f9c1e3824f0ef543ee017810f1fd643aa002c08d000a023a3bdc5fb00b23f9c82c82f907c61d7e155875f0ef543e62ed8616a1ef15fc37450f580ea41fa547c4cb151d1d562f8847520ad0a962fd86188547176c01785fb00aa1c343858fc91f0e1ee410187bf1fce416417c83c705460a943bc875504f5435e2f890d6a1e7178c18e80870e82080a83cc5e520f143c609a80d089ef1ecc27b50ef809610e2876c5d70f9b00b40d287cca1d7176c86150e98be2014421f50e7928a023a872c08b128b))) (q (q (ReplayFast.packedGroup 6 0x1c046a28005013a07d443b87011a4e17646378cc90776072c1d781cd046e08c41458c4d1d76430c7e487d118aa009c2148d3518c7115c62bc5f91f1d315675d8d23075e0ee4020809b194e0cac9018317017e2542380c005013a07d443b8cc90776072c1d783b9039a317c089823704620a2c3808429004e010404d80a3013e0cac62d8c5508c230fc65189270292254262acd2b19e609ac90647018e0234ac6798d39092600dc13585e51db21154629cfb308651c062ab85530a9a15546278c5317663ca43ca85f90e0243ac7f14c539a4a33b42fc8c51a16a43aa627c45b08c23492626cc6f04d63aea61fcc5318d51e4e6718407199902763c9809d187d312e62a8c5e813b1e4c04e8faa8f3711b487a409d8f2633240028c4f075e0eec145809d0f36203c05490f4901f155c2a9854d0aaa31b41358fe28f37026c8f04793875e0eec627828b19aa001466491e9101e1e6c4a7826b15d643ac3a3879318962ecc8f64c4b822617a40228877101202a421d4aeb99220a74683494f99ce0a74641479b901e0ed41dd82b9075e313c145879b10d2030c44c479b99aa33244078113076a0eec15c809d000a072c0e68c4b0f3523f604d894e90ef072c0e68427008a009a407c3b507760ae404e8cd5000a33246368c6518b2043414e84290396073443b9053004e3f14054880e90ef026c4b6409d99aa001466483bb03960ed40e68c4d10ee0ae404e8c6518b2043414e889d0f3725b404d8026813b0ed41dd8877057231341d78c4f051633540028cc923d231446318c57092623f43cd826b15d60274906479b8226339c71e8c830c0a02c414e879a91fb072c0e688fd004d318e1da83bb0572314408981cb039a011401388ef0152207a628c1cb039a115462b804518a2009a62bcced191233fc135829d156d21de62683af0776313c1458cd5000a33248f48c5f18ae21dc22d84551a5521de08988770146026c62dc99f0186255a43bc1cb039a21dc0134c5783960734022802718a221de43b80a91f5521de43b8c5584d63312628c3af0772114c22d916519e6352426e84df04d635446558333063a21b261fc3bb076a30fa626ccd5084e31346358c6508aa181484f8c72989b31441d783bb189e0a2c213801319aa001466481cd039203dc8f08c4d18a709ac6764c4d892611546264c518776109c66a8cc9076a0ae4628889f18a6341c67f85f908b63ca2629c605053a322422a8f29192131466328c59053a227a627ccd5039a072c0f980050086009c6258cc918be07340e581f30086009c7ea8cd10226124c22a881d189b02a44764c4b8852334a624c67f0ce131160458fed0a29310e02c90610a29310633f86d4800b001466c41b98396013419381b902b930fe15d91ee8e2700ac0188c6a8b6b334422c8cd28a0b17fc7f040c58e2603121a1c02f0056318a0b5c45308b241fc69c4005a3d20d0c32a91e90686187c002845319920eec0e583af077215540e688a1084e17a47ea828b02d630fc6248c5104d6116c0898c4f18a6182487a87a70262141440485d1086e1a14338416b875e0eec0e681cb000a22847ea828b0686114c66481c908ce117c86a8d4318de37b475d8d3503d609ac87590f50f4e1cfc3a38131191a141c817880b127602c402a8cbd02d644121a1c005039607341a185b51faa2286450846508ce349a450cc5108c231322dac343000a33240e681c90b6a30fc62a8c4918a209ac87581130e861d9c8f982cd18820a5c09b80f48b6b072c0e6846508ce117c86a8d271a8631bc6f68d471d7634d4213826b21d61d0c3a38767205e0b3414f8d0303ea43640138cbd009e481c6534343800a114c66491e9068616d4232845f114231c46318c6b18da00bc2f49113086e03fc62d84dd2446316463b805521e606740cf92269143335c225c5570aa615342aa8fe3089634f22dac343199230fc62a8c49089717d42ed91d521d50d0e0028453039607347ea88a1187e315462685f508ae313c62980ff188207340e581f30852009c0268c4301623f5462680370bb2107c811844b1f8e3f1462b8c4509e6184402e8139189618541a185b4914b030c4a748a1839a072c7ea81f308a633241dd8553076a119422f8d2918d634b4692802b021e10a4013804d194603fc15f8c890162015415086eb1a6610a4811844b1a6232e436e9207027222944508e2881ff0eec1da81cd039203fc7e183349987324c6568cc30f7e04e40cf8d0902f60cdc7de4d4b9a9641946944fbf80aa015c647874918fd355669492091a49335e7df8244800f11d426e8436800b332462391e919ae43548e9802b000e00145bd85570aa615342aa8fe321f6436c02c805500ae34f46808c8b197642ac659c35104952ffe69290e319d9001601590d5039607347ea847f000a34945bdc5f91fc10016015800523b634d2002c1f30056072c0e68bb309263ca43ca88ed0bf21c44013820b000a01345bd81491949001e62391e91992335c8e9802b039615342aa81cd0852001c6a18cb319e207cc7ea80271a5212140268bb3092613a4654879517fe052c9074cb3a1f6436c02c80551a9634148fe8c8e800f47a46648c4719ae474c86a91f5198a335c8f48cc9188e474c91290d523ea10a40e581cd03e63f54013804d1aaa34b4651800700561f443ea8791205e0014903819d242a) (ReplayFast.packedGroup 6 0x164005802923cd04de0718cdd0bf601647f240e380fa336c0e68d0121c6339c144804901a501f666d8005013a002c02980e300fa01cc09b8225089631946808d090056433c0458d03205e1f5438992111a09112e002807d00e604dc66d80e3044a112c0388053013a17ec38a802b18ce31b462e880918ea487c7f785d718d21af463b47158bf60014029809d01161c2c7c38fe70e2a0a7c7f08d108e2b17ec04e8fe11a79112e0028053013a345c6398d071a9e00ac6224225800a002c22582250f7634e2112c45f0e2904de66d861f000a01f4038807301c6014c005809d0caa226444d8225026e0a5c3f5809d000a014c071807d00e601c41128c5918e6319440485f91fce19a47c38c770f9e32ba62cc00500a60274015808b0e163e1c002807d00e6014c66c8fe7198d226e002807d00e6006400d807f19b617442f582449133336c32a8607113234e46368d01197634d46a0802b08ce4794819489999b6202401588990f76341c660835b1aa5226622f90e4901331cc62e8c6518f2117c1ad413780fa336c32a807f039204da112cd3918da34d4015846721c901f6071822500fa34e46458c6d0e2a2514834471588a611947e58d2480fb0014029809d00fa117c2fc90df0bf2117c62c9041196d180e2ec843280fb0014029800b013a336c68b8c73192200ac3dd808b0e163e1c03e8cc100ee341c1a1c6050f7901f666d8d17192231cc002800b0f7648746a7861f013a014c015808b0e163bfc11285eb01c6006c03f81690c0601f46a9860b1fe20d0c14b86a10ca50d0e66d800b0f76014c015808b0e161c54842422581c60014029809d19b60d0c225808b0e1a3f241128d391a22203c3dc8cee844b02741a18cdb01c6112c5bd800500fe09141128077013a014c1a18cdb01c6112c045870b1dfe1c347e480191a2e33cc6398c911982441c880921d0c0634ac2f18d4f1aa6423c6a8444b800a002c44d844b0fd7117c3ddc7bb08ba3512225cd3918da119c69a865508951eee22f84591a92484469546419136344468b8d190bea3f82071c00500fe01ec0718244837311a43f541319a2e119468740e3800a01d403d807900a6027403f8cdb0492038c32a81b9026234646878cfd190e345c63384651fbd04c6098864119263244642908b1911190665b870b205e3e1c3ea87130f7e19046a747139a0e34248328cfe837311a47e5413188a63f2c38981310f76119444c8cff197206e43df8ca30ea240bc90347bb82621c4c6398cc11a0e2bac64a41319922119464440e380fe001403d8249076a01d41dd82b900f2014c005809d02621eec40480e31922119c64640e388a601fc66d8d1b08ce228465e8c6f1a0645946a1802b01620a7426f80e3194e1c2c9034d1b98e633046838aeb0056325605880e31a921c2c0dc92071955202603a807900f6014c4048c73198232446838aeb1a65202603d80751012006466d861f0bd6006c30485d100ea01e403d80531a36321463f8c590bf600ac045870b205e3e1c3ea90330c2e325c2eb86691929346e03d8cb70e163e1c8188cc6996f41a462f47bb800a01d403d80790032336c67e8c871a2e319c65b8d130bf600ac23390c920d23464386870b205e187c30487911f0e1f545d990331a1e34743dd8caf1a353ca6681829d191938f636086d49c5306240e04717854e1c5c52c43338d1a0cca6f6c7950e22023a699c02b20d202c4071870a9a471d043bb4cfb8bda001a675c04b1fed33561dd83af039a033406880490519334622c8442999b072c0e681f500f6009a65fc5e5007a3fac76c4c7b80b2022a37bc601042f118479440e383da1c547c38219042e038c2d981770ded315623385fb21c1314e8298fc4989b15ec0ef4c4b80ea47ba61fc8a123b2349a47ecf7b081504de09b80fa9137345c22f8d109133119469448978f0e102244ac4670bb6402a404d1f112d91e4e0b88cbe8957116c2554765a1d61d941664413a0c6410a1b4c45d219d086e247878081471aa4286409d800a332462f8105021e32040348c46800b028c002809d1992317c0828792814700141b480a9014633241dd81cb075e073410d802703e60a2c625880884370274002836908e247a443b80ab0152114c66483bb075e201462f8cd119b2334c2ec821b05162254061880c84370ebc1da8231047a331c2098ccd00ce205c1b8821a912b3314668886b807a179462991068f27477c6404369813a47a41d783bb000a0da4021828b0caa21dc66483b518be337443582bf01fe1c043c9486b8086331413591dd1902041415088fc8f27336462f8cc521b633723a5cd291a92115c69b436998be07340e58369004e10a48f48005013a21dc66483af076a1d2c32a886b046e08c420a8793187e203c1358cf319d633ec22b840711a51e4e3c9887490d70eec1da82bb23ba47c443580c311351d2e62f81cd03960da401391e9000a027443b8cc907760ebc1da8261051608c444b874b19fe195415d88951a59225e32a8d0707760ed415d8d4f112b0a7c44f474b88520eec1da8655057647748f8889708ae34046458d3d20621d2c8f94369a3d2001404e887719920eec1d78553076a07cc0fa828b0caa1bac15d91dd23e221ac44a88a3113230fc0618c7318ea31ec22b86dd18da31c41b48c7890ef17a4022847708751c069028cd0813b)) (q (ReplayFast.packedGroup 6 0x353c07f8c91057e015401d808718861c2c683871f0c221f9c7db874909e60cdc82a8cc0807706740cf9215198100a608081091f563242001ccd900fa01fc66d81cd000610a40718137005200c4017802d199a00ec069842f089504de071800300fa336c09b82a3064e19041518429088233340258d551a4d0c9e03e800301c604dc1518429064e333402580470092343c38a810102123eac644432780fa000c07181370546336c0e581cd064e3f542178ebb1a8e344c68185db08850c9e67f843500b2343c6448109064e022a217c5e921a50c9e68791f10aad0a8e66d80bb039a002c029807b00ea034c7fb8713051204040dc8ced011630f467f82a3191104de071800300fa336c0e6842f064e04dc005805300ea1c4c32a8ff701a604041308289011632fc674894f0aad1c4e689873d1a0504de19380e319b604dc320c6551a06016438985fb0c82479c39ecc8d021247943df471399b619546894137864e176421780e3000610a403e807f026e33f402c871300920912389c1cb039a3fdc01380d3020207cc1308cbf19d104de21a91f1026e01542ab861b8212022a2abc70b205e3e1c3ea8fe70e2504de6428137088701643e4443580fe035c7d581370202047c2fa8d0300b230fa193c0e3000610a403e807b199a011c21a8101199204241938fab18f90c9e2ab810108523334024861100f617640848137088617d43e887d5206e3f24817873d011a3eac193455780f647f42ab8d13021232322abd209191e042468a443580fa000c2148ccd0092011c2ec80e319b61d0421a8ca720ca19546564435800610a4666807d008e01242ec874100f6038c03f85570e1a1c2c3c88fc91f0e1c7c21a861b23fa190475d87b904c243c2320c65519b5186e03d8429199a01242ec804700fe0eec1da861b057e3edc12583510c8233a40a882028c831844193807b085e41946a58d47198611bc27987e68c37035c22145578852333402380490bb21d04308807b0116015419391fd0887419409b432780aa3efc64641378aae154c2a685551f9e04dc6a340e3800601f407183270016012c02380490886186c32091fd0e2a17642d5874180161f443ea87911f9240bc21a808b011e015c0ce873d19324854654473d8e7a47e238ac1c919da328c2ed8d2d0bea185c3e887d51f9240bc3bb808f240e347c0ce91fb19711906005804b0c360124023842919b61c546768ca31912176c02a808b0e1a40bc7e487d50406185c18e85f70bea34bc69886411a591c56005861b0092011c250842900fe336c3a0813501a209843b1870d205e3f243ea87b920ca3e3c64f85f7151e1c523b1c08b00aa32023a0c1c90f2a1e4438887d10116023c7c7805500ae06742fb8c7f192e0d7c815473d829a080a38accf519f233dc320c61f0cd2179c7f8461b8392040408a810b1fe6321a221c3270016110c080811502161cf2221c3270016038c00184430116023c02c8057033a32d490a8d04888701f41938049008e012c00880e3000640bc3ea84430c36016462a461ba05e1f5438687910852336c67f87131942187c3048a8f1f1e342c2fb85e71a1a19a42e8444399da339c152c5d905490c9e0018429199a01f403f8cdb039a089606982890489038e001842900fa336c0e68029005e0894666811501a609841448ce70c363fa438a8297189500ee6768ca30bd60a2410983270491000e03e807f19b6000c071803b005200c4017802d088612840e680d3051233b464f85e920fa10fc26f84828887336c0e680d305123aec676921119e100ee0e6803b088604040664443888600ec5bd8cdb039a34d47fb811f01a6322c130828900aa33bc04587410f71110e01d811508861c349104443822a336c2ab85530a9a15540e68fc901a6098414487b916f63f8a01dc4430075111608a90e288870124023800b04c203242218fc90f723312221c44303960724386879901160234084819d19a617e422284f31f56064c63e819f18fd110e0e681c900b6016402a8d0119160adc07a403b8092011c02581c901a20404221870d0116023c02d805900ae06746928ca519de340465d85d9007647ec690444397fe1e442ec8b7b194a33bc01d8a8f1a4234fc3608d3681c7336c0e68d1100b6038c112808b0e1a40bc7e487d50886034c90990148887336c13082890f7233a2112c1cd0449038e02d81cd0202038c01480cc81c704040e680cd0202110a001c07d000604040718d1100b63fdc01484438bf2012467480d104c2110a071c1010aae154c2a685550212038c3208fcf1fee002c7d544438f723c2422146418bf219047fb80d10052012c024826119da176c8eb46418bf2016c3cb906481c734f47fb8ceb01a200a40248d2504c233bc8328fcd0f71000e03e81cb0392038c0fa864100062dec69e85f50ec641942ec87d10faa1e4481784350116023c264805300ae067465d819106a234840d2902719491d8e66d81cb039a3494213804b004e1f1c02990e088970a2475d400383ea336c0e581cd0052000c018802f0f761f1c3b1871500e6009c213844b17fd1f1e2ab85530a9a15540e6844b1fc51eee0e6844b19e91c560e6844b1905190603e8cdb039a1904112c0290e2904de08f8faa81c701f466d81cd01c601642fd81371a2234643e38c87044a3f8438ac02f19d2112e14480d2844b) (ReplayFast.packedGroup 6 0x1a3439686cd0f4614c46734cb9872632e2662c3d5227132e6764810119b632e40688cbd0e5a1e8c34683b90c560b6c3668531198a339a34ac2db1ba11a1e1ea86d30d0e1a545474cb999b63b2465e872d0f461a341dc86cd0c5614c467380bd199a2d545a38cb91679339e57d8b0915e202fc65c4cdd8c560ee266dc637077133667dc81ce82b71a440ad833099af14c43664cd387aa1a3436a85472319334635590210da9333605e8ec9077232f43158c98841b1a3c106833084570354322822a9993325c1aa4cc79f32059a662c0bd1ba1330e105833099830f141658762997f02ac25a4cbd878a314c1aa871515f532ee1e2835489d3012c27441b38366079265cc4a50862126a65bcf7703b932d63a4910f03b932b639482cb1955050e0ad8301028532ae3c3840c995307e463f4ca7a2fa3f046264ca584b20ef262ac57b18a91f960c087e48e73100406b90928e0b1c1439c414382fa050a651c3e903bd32860e583011f21323e0798c8e987b03741f48c3c993f01cc07c4c99a326320e3ac872c98fb161c760408787f60bfc64184e10d5631f436586b70c8a1924220836306ca14c40438ff1004a064a64bcf9f081932567bd840c8ddb1bb40399092992705d40d44c4388821aac6214c77876e0eb41dd8c7699230edc1d6832c991f03c40134c8d83ca3e6c0cb4c8b94222f3c0b88a78990f0bfc6434c89860619c2643c21d06c5321656c837113c1320e18186830e493206102833098ff0c040134c7d8d1e1b1263cc69f001601147dd848298ef3e8c85083bc98eb0f7c1ed8a7898df0b241658abc98d30f746344c6d9d96374476a81071c5531a61ed8b2498cb04446e84c5d86060ef262cc427085211f262ac0dd03bd314e1aa8c20989f07947c1807101f1312e7bd8408988b012c21f4c438b0e100422081e51f061aa40389076987f00740cb469f890a1a7c23e46518ca2174261ec57903bd2ffe32682d50cbd2dee1fc83bc967305e42bc81dc95d7056c2764a8f85b6253c32f46af8d4a1abc2e842ab85561d743c2497185fe429a108c3d305aa08444b4c2550519253e323864b0ba124c61f48ec288a31b3c228409388b6024a255c10d095523be2fd90428a7314e48cb464388b6190a450c5f9218d226e2308f249133115c83844e587e613922f1c5711f2d025e2f18096901f016c668480987a246120edc57903b51fae01692068fd30f2489e434d87a6454209fc13f06991f9e02590448fb7017c825431b83420c6a3cac2cf0f291e4e1e587928e9315ec3a4473d87ce1cf221ac52b08690ee61ea83b88f8f019c88147bf87a245ea03cc07921b11ef61f987e883db17ac0f641318bda04c23ddc3d1230d01ee03d87e68f330144808479787e646c23cac3ff0ca208847d447938ace47423b1c5671f7247423a5c56708163e7c8e8474987da1b7a3a0c21d20191cf62bb9130833315fc0cc471f87860b2c20447158aca469a19fc57b1ef21fc40ee833f0dbd0d562b383548e271bbc2b985928e0305bc2cb46418ae215842c945578c9a035227dc4fb03b915562bc817103b9139617484188897164c168c2d10dbd110e1fb910a8883161c20086e8886b151c2a7869122c110be0c183f906c10ee634686d2876b0f441f9918486ab02fc0ea432787fe193437342a38d4e0d52115c4010b0e0354374864906a90896200904883db01241448212839b179c90c417b845607920b5c0591fcd04de3c88fc920f104c602784e4812f0c7410140078bd2001a049c0670c85014e83a82188007000c623809700a6336c098809308a608940029053026e41f47e28d371a5211546a14131812e089404980a90399025e11280971fee001204bc09700a634540298131000a02741da806d077601a415c816b00de154c2aa806b0a1e336c0e48aeb02f607b404a893083db32d414e8c7e82f71d2c43b817b08b634da0b5c06f0aa61554035850f039225c449e80950f2624a203ec5e500f904c61128ff680a704c4029806f08e6089462940e3815a06ec12140538006311c66c816b19b608940718053000a41f40f681cd8396073447788f3004d07b66278d3508ae349a029c0e3044a33640b58cdb075e0ee403680690546014c6808d35191640c414e810d0e9e0c9c3b38c4f059a17a481a8fd920fa098440784df042608f4197405380d232040b58cd901c60a8c036806b00a608940e681ed064e024c066809c83db108466d845708b6349c6818cbd0bd23f6483e81ed2062137c637874d2112329a193c09313410a8e1da806d077601a415c81c91a22344c643845b16722a34049918281c708940b58cdb07760ed443b813701c60014036806905720c9c1518cc8864f01a464042a380da1c04663829d012625a2112c00b007e001203ec03d00f905ae0018c4702d6025c002417b9e52344a0b5c03f01523fda09bc1271fed04c60018c4681ff00f42f28ed881c704047fb809c810f006c3ed407d88663ecc76c403b82a2052c49540298e7e1c7c0bd400380fe336c03e800308a641f4098802908be11944508d250076002c0248cd6807710a466d81cd199a3fdc0698cff023e098414485fb191233b43de802f1f121ee2014c00300fa336c229907d026201fc0e68d2b08b234e42148029199a0892014cd4908c6351422c8d390062114c1dd83b50016011c014816b1956)))) (q (q (q (ReplayFast.packedGroup 6 0x291c52b82c7128524f649e8a41059224ea49ec2c5059624f2878c57507be43862ca815903bd437e059803f019d436e1ed8346a1b30fa48fb4b378952129c59b439f8aea0f7c1cf50d585920b2c4e84c3f802a30fa869cd41219f414459c50c98f263e7c6974fab8ada3eaa792c1511e4a3502863c52b02aa071a404c1511012350285ac2f920c9322e111824895572aac64550ab870a08743f68442a15317ac1094d21802e3482106c39104191d7e127875ea14f100431a82c1032d35561ed8d549c5737446bc81031c5534c60068d30803b003400580f6802f007400b80f48cdb3e6433650a582962e6a850c639213f1a24369509385f21f8e1f287e28e7315b4273430f861e1ce40eb508f8c7606361f3818c98ab0fac62a508b879e450281cc5852071329e1fb8ca6a113052c735508585f219e2841c3d11f811d061e083c315950c161828740a0f30f04206487790ee091283bc299068941d62528118a0e305348ce5065849e0f1c37e45c98b8617223a0c3850e811d5e1b7832084ef1d5c37e831504ed2aae5558a3298830f5c620506186da312a104c209051541561eb83bc9aab0db46aa4cd38176334a829c2090485412e1cd82488cf30f2433c8d40a093007c00c80f49fcf1aa47f3504586de0d22821c3cf22cd1dbe1f1912e8ed30f243b4876f0ef21c1c815c53b0fd11df60a483c9204e0c7c29d877ca04f0f240a488090fd1408e1b68bc4a02314c425a44c5898a19c2805c01d001e03327fdc36f063d0b3e1678ffa831b15dc0c64cc9878a33227fbc7291a813fce1b98d0d0fd1081e103809f04953fbe29186b10d9519e60a886789fdb05840a58e589fd703e40f44fe9807e03327d2c3f31f493f9617183f31fc93f9e28d90389fcb0f3c20c4fe387b60f845e941178e5a1c7408b4fdf870a0d8a7eac7350e52073a7e7c1511b693c261218f09049132163458c849f9b035415990949f633ec40e74fc38d121b427e0c56d22693efe1d583649e531a2c7944fb3896e133a7d5c68b0da134661fc8d188e730c5c18890a504e90c3e1e3830e822f1ce408b477d8eda1df27cdc39707a234027c8c52b09cd34ae69584429eeb0fbc3558f749f130bc42d44d2b876e1d02217cd2b0e550aa612783dd05521bf410a82f7085d3dde02390829e5314ac36642b587b61c7a05bc2b5016d3c96393872b0ef21db48bc430f8e4e1cb43bc8759061d3c260219198861f0e9418782749d97098c1d34ec3860a0ef265ac3070d031a047fa4ca79ef21fc465a83b7194d35566aa878e9b37010c0e14d55a38e10226a0c3c90aca05440e94d3d87b6102a653c3ed194d2ce61f28b3899a709341484c858a561b1a641c72903a52026395876d063d1f8e0bc8579069245740ee468785be1f8a33ccfb106410a1600f80110199097e4048c8304be3b2417f83d50d1a0df4197832d0e82082c762425f8cf2366c14286871a82097c51fc3911ba51a1e3438679990628fc1fe867898a741443c94a3f9906334c6cd8c83050a097c34a8d9b050a097c6f38ec91aaa20241618d3d0722374c6428407147e2a1c5d68cbd20a2314a6cdc101050a03426aacc831aa70fc433c4d51829635a26a7c3f10cfb0b7c7da467987aa45da2d6c67d0b5a19e2404c687190619461f888088c9f193c32842798c5609e2026c32f009a0cb26a5c2bf057601cc7f94d49802a002c067433f87ce0cfc3934d478af60fb40ee4d4587aa1a5c2b686d89a870fb419f4c4d87da313251fca3f17a535065e28bed06e228ca687c531090928fe5fd8a3f0596343a69fc3db081134f650e82cb13c12aae0ba816f155534e610a8169068934de11082bc9a6b14c4241418d8d3a1b8a0c5c18d0316009a699c07705710d061f3857b0e920d040ee4d31801603e212fc0bd017e2bea05bc0b704bd32166428ae69a5f0f0c2064d2d8e6e34ae07e81a8999b0fe46664cb58af60fb47bc87f1196934a61fd91749a2f0fe41b14b7b85fe2dea637cc6f1a2e2cca693c22d065934963fc86e29a2f0b241638ae699070f543468ec90da618ac5a78d17079602f4163824f18a609ee641827a9987055c6614d2180e2064268fc51b1f0134762c281e89a370fd48bf4d198b0a063c0f44c5387961c546294d17850a2c0a68acc8304e9179e2f3865c9a27093c3974d118e4e0fac7bc8c549a1f0dc476842859d92343c31886390d1a0a141c88205069a0cc40fc83030602340c0af85d10082091c30786c49a1f1a3414283d30db215b41c8820507a60d341988c9106020a4c023815e9a1b3e7c2054d0b896e13ee2bc84fa9a1344640d54d058aca3412142c2850d0f1a1c5f64d078aca0f14682c14b03a5061e0c3916a864b0edc192828c850b0e341424d03802600940af4d0187e6105a142c41b07a6105c1d883d30d1a0ee4142832c99ff18dc32f4c8989821a8c3418c88996f0fb42bd8cb722f9144e291851299fb115c6cd4cf983ca01c47c14cf7807e02b267ac7f50e7933ce2bc83ed0e7a05e465b432386460ef2678c7710e4d2226444806b80d6065a677c6990dc533b6125824319d701b48014ce980da42a2673c22306c51c863b887208c6b1aac22042118c6a0842666c6b1031e0d9265ec57b1d7132e61ed837108151bb62c384010dd92226180813b06551a1e66d8cb9059631bc4448887071e3b243438cbd0c56) (ReplayFast.packedGroup 6 0x44b270ac429084e02ac2404e13885210b42b885731226247c29080a29c1f10a421391ea9c171cac6fec7ad099d37e61f0840a9bef338c2cd859d1f3137d602a810b08ce022a6f9cf871dfe423482c4dab8b02168a435c49310d500de2ee80368fc33c3c782845b1df5177e2ef8daa836b15ac0da45ad8fc216b26d8c5fb022a36c26f7c05900a531ce14f816a855b043c02c82ac98af3b4c7d68c56806f00dc6394deb8f9e3bfc2fc880e9bd3016c01681a50119377e02b81a318e137560188ed29b63185c8318c7a850701241418d59823a4012015c02b0222022a639c497086531c623290dc8f8f40f463145d38baa1852293c5072211136623990be836b0f4436a406198e6136425980d11ab212cc0688c710caa196425690810a4e018403481b50ba636c470a8df91c1e17643e38dca9b6336c46e5c0d11bb536c62ea80d10ba636c46eb87c780d217e430b87cf215a00343e34db180d203446f58de900861f1e29780ac8ba701a40da85d30f8e37d422b8df28f8f10e43e38dd69b5f010c12147c78bf6175422b83750f8d36ae1368ed88f8f17ec03487c7052e03e400680ad1dae06ec6e590c11c1510e670984571c1906d67e58045087610e46ef80ad0bda15a412181b523e213aa2e9ce1508ae383c6ef8e1c80c3149c256908109660344638865500c236ac6d88045087636bc2e98e151bf217e46d64db19bae115c6ea4daf8baa42046d78df50bf636b26d7c5f908ae37546d88df71b5b0dd48184dab9b5a115c6d58daf1b630114292843880c312cc06884ad00c2176c6f58c671bfa36c26f5cdfd1bf1018625680611bf236c46f78c671f96176470740618baa01846fa8dad18cf017c63340619b5217540308dcf18cf0a740294527895a420425980d118e2195463382310a4e37ac6e685f901a2176c30b87cf1dfe2bb41368db11c0f01848354deb846238546f58dfd84da2bb2293cdd708ae149c7068045087617b411b86cc8a4f149c0228dd48a4f01b40568527087237526efc045015a149c21c4c718cb23742633c06d21fe0adc07d914320e5136625980d10caa1964256900909b238146f88e0718ce117c2328dff1bfa380c304907f08921464005843898cf319c6388dff0c1241fc22480151c4e31ac7014c71a12e23ba26cd0090966034432a84ad09b2016c6388c731342377c6e785d500a60b1c5764c73896603446ee4c7188be377226cc4b301a212b490d8dd70c1241fc22480150016389c26c8c731c3631ae2ce850089b3119426c859d0a3210e4635850089b315f47068c71087210ec26c85ed1f01486e25980d1095a26840848dd721ea36a2804c4b301a212b481d8dd7096619540688ddd08be17e402d8ddf0baa40228b4c6ef22d1014e2fd80529a4b1cec69252158dde1c4c24f8d3c8833052c2178d0485d70f3c1758418a25f0294897521387be15d474d513987aa15ac89c520f87ea1ba2906c58107e60792903c16f1d720dbc696520580d202b2901c02f011547f602b808c8ebf0f8c3af4c97992e166252bca5722d1142e1d483ab0a1601ec1b045a18ad216842735175879a45d420a42d18ae60b428fac56923e947ee0e891f98f6a16428fac4e723e3153c2d1519d87a21b4a836c55d0ae246748368590a3df05bc1f2827e9f0315a428c8f80a3db0e6466b51e98fd241442aa51e787fe1b9a8f2c3c903a547161f5844a99ff0bac67f50a18736335a043c37d010d12ae03084aa99870f5c850438f871e330a04bc039012d13961e784e4898b0f248e24309861213121ddc3bb000618ac1d78290a083019c820476387961d8a8e6c09f239947861f38b1aa3a30f148e851578ae6455c2c951df87c20f741ed8b26a3bb0f2c0ea51db8a62148c227415b8726056a8ecc0150016034a8e9c793159d474668681d482ff054c0bf51c78ae615d42b88aaca32f17b421f50d981ba43628c3c5730aea25328c2c3df0aa93f5e1ef8fd69e8f2c6c59a8cf31661328e06e8ca29e831b3c37e4e2b9c6616526c6c5750e4e1ca47bc87c303be04342ca4d819c5636046b2810f1b51362e6c584571b193cf679e84591e8136567a38d949b4b15cc74d4d9d878a3a6a6cacd951b3a36928c1c3cb03a5295e52b87f885a30b442ca5157a2ae1f028bfc2c715d145ee16482cb157d45d61d883a9065945860f9916088a30f84228516b9f6e09228b3c9eb1ee227625bdc1c916f51d2e1e5874aa2cb18dc6a24f6381763d5e1e281d49e8f3d1c7ab84591ec545860fb828c9b3b115c6ce4f4788be11947a3515d8abe15745a149a5935a128c4d244c380b622620bfc4c302fd3ff62af855d135138be7e584371c5e17b4198495992b226521a5c3e71ffa0d2a8a8cbe7017e267289ec96112ea0b144ce513587d22c9a192c3d3064935e62af855d1209112e2b9844a98cb35e463251318c6610fa897c2f30269446653f910f8f26291a0bfc30102fd442e006800b01e92f562538bd49dc7034c0994e2d8e521e4a622c5e91889360608481051ab129067168ee3020e374a081ca41221637640818d80a217041c0858d589c6705640ee4a419c6636a40888d6484ff15d413f81dc927b24f45204ed582e23a7a6bccd791bb2043c6c04d79822604546ac4c659daa31946bc495992d60b144ac5103858e2cc2879cf791d7131fe7d18c7f0779295e3c185949483)) (q (ReplayFast.packedGroup 6 0x237c20a80f4800b00147cc4415882a0bac48c84b3113e23ca20ac2eb103903d617589190026008406680f5082a208c05f89008207242405f882a81eb167441184a10042004c06682eb12321c6400d88130b522424326852d1fd603d405681028b530bac48c87190a5a16a2409c2eb1232201e29787188b531294479459d85d6246438c83e10b521674215852f0a3e44e44038805104e47a4409459d85d6246438c852f05d6246438c859d108a129490d459d85d6205c0108013019a0bac48c8719003614b429280ad11da340c48280850b3a355a40bc3c50d9e246438c84a506aa1c9c39587ad103a147c29288f9102e23d243ac4b70296203240ec9190a5a1c6240bc14b0aee12dc406c5390f0116a60108013019a0bac48c84150b3a2074061915b101916761758919017e02f48ad887c882b1c646ec859d0b36317c7cc42eb8c76105477c82eb0b5221d440b8021002603342b08c591daa235a40bc81d102e157c62c48758146172c2e28d4f0ca516a677c857305d63cd42d486ef2242158446b883b085a48dc47188ab215a336c06188748b530bac2d44f358146172c2e2865305c23cd415b8f3b814a412a79ac415225d3cb684688d298b31bbc22842eb882a3cd479d8f3f0b8a172c051865301de0ff47968ef90c76316429482eb11be0f846bc91569e7f240425188f29e773cb477c863b10c60fb48ab855f12013cd641184a712013cb677c80a30dde3cb47c48f319b4e129c46b4f2d9df21bbc89088de9d230e2c8914e1398964612461cf431e76115c79f48b19e6a3cb422b8f308b533c3420ac0a3123e10542b085a9094218ec22888de882b10541e680a30b9617148b88652882b196420a912d0b521954250863b1f563e442b084510ac2128405184271212230c49181511a8239f439484310f86384c47d44158b521284051863b082a22c42b084511f5a230a458c84510ae157c22844158caa15847c88fab0b5212840518427082a230c45888bb106e15cc0a590ad1cfa125c7484fada3e2131220ac6550ac23e442d486590942028c2e585c50ca610547d6900982923a3a7d6cd4f1075105648f8573246e20ec8ce83d107e21b0420a45a9814616a446f86ef123d3d562b088d711c620ec05f90ac9b4f205c377882a8b5319642d44da18ae648da6cccd991b4e3682783c0ef1f593be6051891e9b4f115c6d34eef87ba103276ac0bf1bb1383e8d28f548b6b051405d81d0885310a421385b49b27052c7474d098e0a077a489c0ef2129243e2b0923691970e148c8489fa01210a42138eef1df2115c783484b8ac20f149094481a3f235021f7c42723f63bda0c8c45f1b25028e0c880a307de212c48943ef89020fba425c57103221204853886307be212c83f852b1046243c254855d0b221f047bc922d1672193427088ca9097212c8f54881817e376a425c53111e5064624090a71fd622044318feb0042006c07b8191004a064c4258823248a388c06e889f0c9a0c9c27086bf11960dc474c4881832212047f580250036064c431884b1daa244a240c429084e120483f922111e513be682814b1a111206240819109de1624707853289df1204216c0250026109c216856d0d1613ba240c4810a561ce2240c4810146158447989011226243c25184310ae212dc2c887c30e521eac3c984cd1102492633991468147148c05147c58f461f12923c1592309491648981711095490e32691a2a44b0ffc9125241893e102a8cfce2d0f85311e25880a7233d16d62da8c46a47f0f1491ec5910f6a3412771c40105810bae17a801300420bac771523b8a8e3312853d0a705e2237a853c5a911bd3fae012801b0042161c2ab8401214e3faa1f7c02107dd48e60a69206a46f16443da84c482b305642c84fbf87f60e043558fbf228948d61f491e8a46705d420c5231829206a2917c6bb0a42064c1b3522d83be037444f5221896211f2575c6910a562baa1f7c58707dd13be764815d09dd451e1eb86370da53cf61eb91468f5f35043d784d09b1f10c472d4191858210040c84d8b9b163cf46c74517815248820c8c429004a006c21686b70b061aa40c88516a4570a643bc522985ea44ea70ac5311c293e460128013084e10b40b2815d0d1615b47c8522785fe3e7a912c64d057d25a631b8968a44710048d85221896211fa7cfc68d1e730f541974d8b9b16117c2328f389b0b11646c243ef8aae100462743779f3e074a1b0c2ff06ee0fbc1b0521d87e645da90dc52d107d47ee2148f0308ae3c62640c391190147c63da8534920b24140a58844a3d741fc70a88f2a2d3129c2ca51438ae645a2856c14b23f510ae2b5842b085a42b2896d14911bd42b60e490ac8fbb02fc6f34719a0fe169c25688f281cb1f7438c80e4a2130e6c05650dd84da03fa85fc7d30c2942b62c08558a12f0ff48d8508d91ae10c44714ef19de23c3a83fcf0f084e41fc778c4571de141fe2148efa9e5f115c79747398d16109c21687388147160c05144818852109c29880a7090141ce29190249c5715d41f28e2aa0c705c47214e0f8962383a7d6c3fd1f0537de7d68df71e254026214842720123bb422d8ef2a01311542308efc9f5b10a42138ef708aa3c0a782c14b1cc133f62328cfc83e307bc0f886fc9bef37dc786428f85ca081414740a3885210b40514e138b2a15bc7094e27817e) (ReplayFast.packedGroup 6 0x12be00880230b4e12bc3cf816518fd36361b580110032008c1d48fc102ca452c0e0819b06ba1b2a278c18909e1347e3458d1e912f1bf444b496987923fca348c5831fcd0cae008802303f207cc196832b0d22057a44ec2d512d1033e0fc81f3070a363433980cf07aa0cb2067c8b31b1a0e146bc8101002207cc00f80cf1b9a0c646e9485f90be037444e4d8d870a07d40f982471b1e35e41c28d8d0202004400f8da7019e376a6d3c1f500221aec76b83669b1f0e146c68d8f07f207d400c80231b4e02ac91781f51d8e0cdc6bc8d8f07f20fdc08084532092004400f8f0f0bf616ac3e78f8720b2017c0678da89b4f07d40f982469b1f36341c28d79020207d400881f9003e0d8c0658d8e9b230b2c6e84d8f8d76376a6c6c1010022007c6bc80cf1bc520b64368149105930d62ba857b186935e605e887e84df09cc1378eb69ab30be48224d2d8d4e1a844678faa9a070db484946eb8c5a340c37585470aa21b5c1d686289a070ea41d986d715d7152c31447bd86da4212066c2bf11c60ae200ac0150016033220bc6b121550a061f9858119f248343de81c907a21eec7da8417050204fa47ec8fd03b9056e5758fcb02b51e7e2b4868b0da21e7c88991f49a0315d4487454185fe0dec19744998ace052c0e884310e5a1cac3d187ad093215042674cf787ba0b148644c9587be0b2464a8ca2996f05c413f41e187fa03bc0f045638862158c26a4cad8c7632da35ac4311ded181e30386e88d671ad435985d099571584389406b80d6003c76b4ca9817a09ec8db4c77878a02f465691dc8c7f1bbc42b428b8dde31da081c25510ba0b4c15c8fa102060a2a072c0e50c7d0dde1e2837710f9139e275901b09cd10b62c186e4809f15ac2be859f1f561a2c7c0842d229e013c0dc4c8f87be34b40ee4c7f814a071a63bc3e108951ebe2b281510f5d17760b88d0a8a9b1b542a3854d0dd23e8c15145138d62062428944338bba118c6f68432800b02cc023800498bf05244564c4180d2046c82e4a8f87ae310466186d70c621742303c6070dae187c0b341998d560662342c6850399253e01c8617206e1f440a690b28c37015430d413b833e04ea491c0751f8d247e30f86090ba1042e7858e390216361a48ccfc11f560eac1d487250dce192446749098aba164a3cfd1270a4a1e7a482c5751c661642480c11f200900160028f8491f7001465448f9800a431a47ac00518fd062e002818a8fcb00143f2464f800a193a479c005191d23b60028c768457001411542a3800a0a8a471c0052431073600281cc8c5f001431748df800a253a469c005151d1abe00286ae82ab00140aa48cf800a46fa465c0052379031e00280c684af001412b48bb800a3fc2349c0050d25059e00281668ba300142e84027800a009a143c2871ab114267e285c10915135e7e28fc70b82142421d8fd3001a122c26b486380b243f4403483b8b061aa437246f980de1be241bc10b1fc120c608a90e6827700bc8fe4137827606b4020813690470db469e481d9592030c5c4480780b2480a3f7c2a700be014a3b2d0650f0d1c662fc90f88bd7177401e826d23ad16a60938cf68a330414215449587be0f142b081d50e523634655442d8976146427341d182960742215c26b0ec90fbe3f78eba85d73a646bd819f1cb1040e00285eb243103de00790288147028c07b8e170922383207bc495092e3d3a051cf691c3a124c7ac401381863f3a002c0131232028c002402586f642f2010c36b194d00160028e1511e6004c48c90a7123e1bbc1f7401b81de46d2009c807000b3e2400285a9003624640518da7085a004c2b986ef1e623d52009c00500362464051802100260334012842d02be0bac0818db480371c6400280250036004c010842b103a166c2be80f70326208c431924522b63a7471180cf020e372240ec56b1f3216941d786d70c56196c00145a98b5224646fb88f30b52207224fc5610e26127c43e4805817e36d22d4cf89004a004c216815f0b5220ec84488e28b530094009842d02be028c2d482eb1cd516a60128013085a057c2b080050ae61c4c3e187cb0e521e342d4887d06d622ec4028837235e1a341988205106122ee1b583c51a0a0dc445d9227119d227e84d87c290bb095416982be90af0f041b9840a907f0ff488f47398d62232a213c39f203e0a848ab40f58b0a3c1a002c42d01ea114c7c480250026109c0af80051076238c0a58f2d1cb50016012801302be001448c80a301ea109c39c86ef124624241758d8e8e730fbc07a42eb90ae052c491400581ea41fc2b580050b36227a002c01b05d61694093812b000903d67c480f5004a006c39c89190e3214b428f852511a620fc47c88f5096e10ac42e819307be05c427d8ea30d323aa436e88fb0afe1b9239cd0a7014623cc39c891e91af1f0c455c7291a0d1ce61f086ef01ea1ce425886370cb91ce639c80130042034c21384b10896455c77b8f0d1e32379c2fe82168e7335e4294873890fb0f146fc41b383663402428c5871c6121161718fa490573b3478f82a71c71209e2588662902f15cc8b44813828a074a2e5c2f507e63ed22e2c3cb1a0916a62628d4110a116761f6855488530bc41cb824a827f04fc1de441588b6119c6c842eb88523e6207ac2eb123203d42e585c50f760f4432b9171209a194a07ac9010ace))) (q (q (ReplayFast.packedGroup 6 0x39a40d68ea6806b00d478080711b0e031477a8f1701fe38e43cd8f1f053e038c080811b08563792071c0c51dea01c46c380351e020114236806f058607ec10a80e31e2103fe0388d87006a3c040628ef51e2e03fc785846d053a40c428c810d0e9e37943b3907d059a09b478d40ff9e2e17ec2ed80ff1b5a38e207fc0711b0e00d478080c51dea0114236806f058607ec10a81232212090a062c0711b0e031471c84d91e16048c07f44d9818a38e40388d87006a3c0426c8f1f21ea114c4358f171bca17ec85844d9818a38e40388d870c0213644358de521623c5a26cc4611e2d03fe0628e39007a01c46c380351e02345c78b80ff0f721cfc7c3885f09273a9c26c8f1081ff098413590df1bc903160628f0b11363c5a062c0711b0e03146f2805f006a3c0468b81271e3e14543a68fc901fe098406840c580be17940388d87006a3c041359107020a02c439f80c51f0e124c28a8f0b0bd7345c78f40719e2e01c477a85e5005e01642fd84650bd61f246d883439e363c7c0b5c6551e1501c60178059006a3c0478b85db0bf601c428a90311e3e38e487a845308d236c47854071805e1d347c38fc91b4a43ac2ef84531bca41f478d403580ce3c5c2ed803502d6361c0178db1122a01c4785416b9e2e00d43358f0b02d643ac3a2873e806b3c5c30282c303f60854229845f08b6115c6c38f0b1dea3c4401a816b008a038c87580690e7e38e47c387da82d73c5c16181fb042a3794038845308be361c7888035007e005407140719bca18140338d8f1b0e00bc6d28f87068605ac71c8297023e02cc07c80711d4e37cc820808c9b4b176c3e786169b1f176c84887539f0e43148188e388cd718143a98e391e2e176c4508c510f9e43146f240358c0a049c0918de51c7209ac01a87db0e9a3f243dc8f168a0b3b5c78845038bea045423385050a063c0402b8ea70cd6141c78841379cd204dc3e84005800a39a26c6c68b0d8535e616a8fa0801f003c00581968397072c06383ba844f23dc262410387ee095415c822707ae040c06381cb1d85040e1eb83f704aa0eec7ee81029aab0f1474a4d2d86da0dda48ccd2d0d1624621dbc3f7076e0c1c06641d18aca07426a8c3cd243933f62308cfc8ba717d42e949318aea24c2278c38709e1347e2b68d1e91db116c70343b3876623b268bc47121010aa616282a89a270f2c7924277878e09da187c3cb061d323667c8c8c92370f046aa4915806a4402473c3871fdd1ba61c08f748d67160c35986e88c0f0f441fa86071c6123261fa82c0913b49042c9410787ae041a43fc113085521e61ff83bc90e33134150917c818b00d40628ed890bf018c28a8f1f20663c5241ac56723a1207e1ef90611671006600c881e820f18dc8b040cb878a0f7c2ba884b081a041c7be40199f1201f4080801103e6007c00c82850196217c6bc8695058607dc41a82cb11b520d643c88711116159c2538cbb0dde15cc8d441f783ea07dc41a485f8202004400f80cb11ce221c149c2cb017a1a52142c3d711390066080828510be3e2403e8293019e006406b9095122a236c43f88c912360f6c2b086ef18ed34361b6876280330a4c0808019003e35e407c8da890bf040414282931af20404142904910be36a2149c1f703e60f5c31b82928e0b02fc3824c97878a325a64dc2c90e0931fe1f08c7e990f0f241aa4c7f8dde3692451c3e107ba228a62fc8c507c6224a03ed13900f91c1640880dd0e09242e1e2856703a520d61ff883491ef1ca445bc7c30c810fee35583fa916712dc3d7437986f2321a456c7850f0e1de4394826723b915fe2bf918c86570cac448c39b242d0cae008802303e6007c195815d1d7e3b74735882d04d6034c6f3432b87220f54195426f84de37341368dd087f707d40fc83fb1fbd219e2ba8eb8909b0b142044847878a3434683483d858a1d8a41ac64d057517360fa81f707fa173240cc7071d9516fe40c85bf109920660a58149116d1b863f8877905361b82408c57519451f8e0b78ea88e1f1cbc89545cf85f2344a2e6c0ef0571171e2308fae8b7f054441a44c79d1e3a3436e8e8a832707d400c802303f2064c68b8196895f1a743f1443d87b60f74448419b895a198a0b2c69d1ab1058e1ef83e110cd01f60b2852f108e059429785250a3e14b40cd807d095e16fc008843d0b9e008c26381630ad6052c00c85c7089e173400f8e5b1cba326c22a8e5f0b36446a257c1010022008c0b181f3115a20f447b814d096e12bc1e487af1ca60c6427745538af205c464744af91ee12dc41e88ad0032171c22780110046058c1e4814d03ea07cc3d78e531caa397418c880700b21814387841880fb059429285bf002214b421e80230a5e058c0f98285095e20f462f88191cb636d472980bf017a01f2257c1650a5e008c292852d00220064056819b0b8e147c22785bf087a058c257883502a2154a257c4af029a154e2a98e5d08b2396a2a9cd6f1ada115c6b944af902202146a8419b82ca1494485416591660044011816502ba12bc0cd884d02923982257c1511cc1066e2b585bf00221a2c27584ed0a9e10ec256859e82cb15ac6d5819b02ca0e1c77241658ad644dc6d5915f073605920cdc36b1b1a12bc2b581f703f244dc8af85a30aa60ef41eb8165019e207a0b2c5c70022006401185cf03361ae40e08c8502c9) (ReplayFast.packedGroup 6 0x201c0628f0b00e2042a04bc5fb0052114c04b8006818b11d478840b5800e3c4426f90e8812f40bc09887d5195e3c82047c04b1e0217e4014808f1e3e0ac41168ebd005e3c4423a8f0b012638e487181010222401c6f2408f80963c04788805b0052001c26f84751e16190c1b485d51bca311478d404b805211ac788402d84623af2014c00721a23c42003c04b1e02025c0148ea7011e001c774802d1db63c5c73480b51e421f3418d80391b0d02d604b804b1e02001c7748f111e2e39a481a84dd1b0e435c22f8de91a463af204bc04b1e02001c7748f111e2e39a422984791b0e25146f440298052023e7888f170bb6175c75e81211e4100a60258f01000e3ba47888f171cd2023c75e87770e8e40bc0148f21206a361c22f8de88053001c7748f171cd2023c75e87771f921f440258f0100523c440168edb0f9a32bc6c3845b008a3b5c0958f0a811f012c78080071dd200b476d8f171cd21f3411d8d868097001c7748f11005a3b6c78b8e6908d6012c75e822d21ae3b3426e8f21063601e62938ea6809700a40038ee91e2e39a42ed91d50eed00e611a8ecc8053001c7748f11005a3b6c78b8e690bf217ec2fa8f011d9a3c7c235822d00f201ec11a82b11d7a3a9c2798d871f6e1ddc02b819f02720cdc0144007805a3b6c78b8089005a3b6c02a8e69011e3af400380391b0e016405a800d0016012c6f280c51e42025c39f87471f0e40bc10c880720d20a5c08080f91c7103163608f10816b023c75e8f17000e176c73480b51e423f4404b40b59e2217b426e843e807300b411f8eda800f023c75e802d1db6001c11f8d86800f114c78b82151e2200b476d805908be119c7808f0b00720034005804b24123794003873f1f0e086414b81251055001e7888e69012e080479080071e3500e6788802d1db6337c0dc8f1b007209841398de520ae04a42dc90ef1a9202d426d8501089d00e678b8e69007208540168edb0f721cfc7c382190cb220ac08e85b90875023e01682391db502262fd805584663b32028d03b1d9900b60168f1101123af423c8fca805b022475e80551c7239a46c3802d011e014478080c508a63f2a062cecd1b0e3c5c062811d0212182478f40c59b0e3b3402c80c51e2d01466c3808f1d9a016478b8e69005a117c02880c59e16045487240519e2e39a401680891d7a014478d91ff021e0312028c05101c504262fd805900a20a7c3e482ad0baa379478d82891201023e78b8e69005a022475e810d1e36023c78091ff022a043c78580c59bca1d54788408f9e2e031478f85f5021a3c6c2ea80891d7a015471c8e690c22042408e86171e161f54817808e818b043478d8f1701123af402a8e391cd2182c1178ee9034a04ec7808109023a031209dc45f0bf2104c6f4411d88d20cd2086cf1701123af4086902f0faa0472090c4dd21ad04769008fca821b3c5c0448ebd00a239a40478f0b01c74844788408f88ce045404781a5045e3ba2044c0551c723c5c7348039006a176c76680891b0e047478d85e901c61f447e490eb0f72025c6f282611e42012c62289010d0a3c2c2818f1e81c7361c78b810d01c63c02086c0351d9a3c5c0fd82c30c220424086861100e607d487f82b70c3e092c1a78fbb0d66194a08ecd87006a3b3478b803903f60b0c2ef87471f9240bc3e880e31e02184408490f9027617d47538f1f196643fa084c4530669038e22f8718811300d47668f1701123f243e880e302423c02071c0731345022687587b9215e379202acf1701123af42ed80e300aa361c23684771e023c2c476903d11410156071845301123af401a8ecd1e2e39a401c80550212186c87d811d0e1a40bc6f28f1b1f921f5462280971e421a14086cf1f0bea43e2071c0891d7a00d47668e690072038c78d85df1f921f4478b810d0243176c2fc8614823b3c5c0448ebd1cd200e42ef8747205e00d476687eb21c63a9c78080791e21038e0448ebd006a3b3478b8e690072038c1508f1f0c160a5c16185e920fa379408290eb0e8e40bc21d800b008a3ef46c3824b0fd60d4475340e3806a3b3428c8de501c6043681d8f0081c717e42ed907d1e3647542ef408981ae3c5c73485f1011200cc0168de51b0e08c4766829d20621d447c3879d0f9e038c78088ed1e1611dc82b40898112361c11880891b0e035c78b8ecd053a40c43a88f870f3a1f3c0718f0111da3c2c23b8fca81c73c5c76685fb0be20b0c66f86f900de11b43048f1f057a08f407186150ba6175c78d84d71e41038e7748ecd1e2e39a4753836703420cec18d89e71e4240d40e040898be2014478b8e69021202240d28ee9045e3b348188751205e31ec229843a81133f2c22980891e0211a4062c8311e1502267e58453220a1c2c77f810923fe022447683428127117441b4071806a3b6c0718de5009604740498d8700e2114c788823f206a3b5c62080c51dd101c603480351db6047402585fb0bb6185c3e887cf1f923e1c8628f0108da02b411f8ee90eee4304038409381c6379401a8edb023a02cc3f38f1b0bb6035c670802f08ce23bc6f787d10f9e0a5c7e48f870f72080c13882690ef6024c7808075200d038e06b803519c2038c6c3805908ce044444a886281c700d476d80690242038c07fc4791e21038e02280351db608fc7748f11206a3b5c82e80c59e423a9c18d8e6880e3)) (q (ReplayFast.packedGroup 6 0x1f4008802303f207cc00f83d51d92057c199401f80a2041c008802302ba007c2df882d00ae052442986ef10aa3eac0fb862b108200f4419405780a222f437788bf1f5607dc31588af007a223a00fc051020e0f140fa81f31cae32747298e55003e36d4135888710da1bbc2cc888b0e4e0fec0fb886f10d20be4915401f80a2041c008801f01a501560288890803301540288f8900ae016400c83db07c207dc46840199f12016446283e507ce216400c88e880b310f462f40579f12033c1fd80568033244c00c405780a2015c1f0816311461734414405780a2205447483ed07d621642e6889280ab014408340538b0215ac25985a480a30bcc00c404b8e2e373a023ceb91ef63dba021c3c1103d00f60618c990f2500e62ba8c94806f02f46f3403587fa4152016c6630c3e1992015c0f301e2009c0c5830480530b6c004cdaf0491001e1ac83530779001602e80b10011000678b80071dea000422b8f0108a601942ec83751e2e001c77a800108ca361c2308f0b08ae3c040028ebd04763b6c68b8f110052141c753885f009500a678b80071dea00042328d8708ae3c042299066800b00a4774800108a6001c77a8f1708ae3c040328f1108ca361c00281b1036e3a9c73487770e7e3e1c8608050800b00a4774800108a6001c77a8f1708c23c2c22b8f0100ca11946c3806f1e2216a46f280051db640ec0958ecd20ba39a43bb873f1f0e430403c40059e2e001c77a800108ca361c2308f0b08ae3c0468b8f1f08a6176400240299e2e001c77a800108ca361c2308f0b08ae3c0468b8f1f00de3c4422985d9037608fc2d48edb1bca08f475e8005a18600d413587431d9a1d9c30891f3066a38e2000cf17128a001c0008029005a121423f8f0b1dea361c0188f171bea38e403a800500b23b343088052800b00a40038001005a11fc2428d87006e3ba477a8f171bbe3a9c28380311e1637d471c808d005606740d28de50326001201bc007000200b478580371db63bd46c380311e2e017c02a80390fa21f543c8902f1baa2ecc0458f1b1bca011c0854039800e00dc76d805f1dea3e3c78b402d8002361c0168f0100b6018a016c02d005100de01e8ecd0002361c0038ef50062010c3ea902f0c3638e40398029006e3c2c23f8485022a184402b40378002361c0038ef50062010c3ea902f0c3638e43e887911f9200e401b90dd1bca3af408f80491ff100e60008d87000e3bd40218f170f9e3bfc0148f1b0caa3c7c2fa880f0071015e045805380ae3eec2838ea6808716ac78b403d8002361c0038ef500623c5c2ec8db11e1600a403880399e0200b62378f10800300a404480011e3600e476d802d1d9a00d475e8f170bf6001c77a82171136379471c82892059000678b802d1d9a17ec01c8edb0052001c77a85d90c2e319c3e887cf1c721e4403480371bca431408d80b31e0211c47858ed30002411c029402d9e2e00a401685f91e0211cc788402d805a00a40038ef51e2e176430b8faf0f9e3bfc0218f0b0922085c78d8de51e2211cc78088ed1c7242c481682891d7900b60038ef5007a00b201cc0071dea3c5c2ec808f1e36010c78584910072171c01e823b1d7900e678b85fb0071023e04786571e3d023e0038ef504763af478b85d90bea010c78582171bca42c471c87ef0071010e021802881133c2c021c47b1e2100a604480931e02023c0038ef50086361c0188f170bb21f443ea8791205e025c6f280291e163b4c6fa8f1b1c7243d478f85f5008e3b6c6d885031d99011e0038ef51e2e176402a8283050e31c475e8047129e39a2014c0431b0e024c78080971bca02d476d8129011e015406287cf1f0e196481d8028818b337c03a80b31f8e12d42848c6b1e2102d63ea902f0f9e3e1c0498f01000e3bd40218d8700623c5c30d8e3921ea0cd478f861118e63b3204bcf17000e3bd40218d870fa21e443ea902f0f9e3e1c0498f01006e2ecc8348f1b1e1638e487a83351e3e18447668c730cb63b6a049c0071dea010c6c384c31e2d023e77480071dea010c6c38f1701121f546f58f01205e377c75385270d9502260038ef51e2e176480a86191e02019678b85fb00a1015602c805480bf022478b40439e2e017c78085f900863b340038ef5046208dc75e8ee900ca318c85b813680cb3a9c03280639e2e001c44c8ef480bf0144021c0431e363c5c0038ef50bb2023c75e823b1db6017c780921f1e3e05ac78b85fb000e3bd42ec88a10f9e085c3a98de480bf023c75e823b1db6017c0318e3880bf001c77a8f170bb2226c02f8f0b0f9217aa031c08f1d7a08ec76d8f17000e3bd42ec90f51e3e1f2403184928087023c75e80431e2e17ec0038ef50bb2185c3e887cf0f223e1c01b8de5047608f476d8ee92062188c71c8ea702361412047cf1701261f4404740939e2e001c77a803d1f921ee413087910c0600d476d8093006a3b6c78b85fb000e3bd42ec86570cb63c7c78586f70fde37948588e3881273c5c0038ef51e363b4c24b8f0b1bca04ac068408f800e0a9477a4071800e3bd478b87c71e2e019c835406b836201aa014cecd1e3e20ac86540078052001c07f8d86809708c476640079e2e00a4062804b005201fc0038f0b090601c426f90e91d7901c60388ecd00963c042fc802f012638e4039808f088a3b6a038c0970052114c03f80b51d7a) (ReplayFast.packedGroup 6 0x2ffc37386a100dd0dd61cd87f30d9a0dd436544d78c1e1ae21a7c34f09ad025610f8095209513665fc82c916b511be2378bea89af2aec1648ae489ab0f240ea44d3894e1c12261c7b5197512761e78844893303ec2128da889271f642d8441f87c2107a23fc46908d511e62ba8aa088ef0b9c8294425884a2a82238c0bf017a2be2237c2cb160111b61f083db17a101d61f083df1559001603a800488d701d42db446980ea1bfa229c0750df5113e1ef83dd14b9111629686cc887b05240a58b98887702fc25284988857021483a442581ba2d32211c47d0c1a1a7a210cc7f1865107e1ee8b5a85570b241ee824f05561c7a20ec2cb0215104e6508f93032d0fee1f08c7687eb129c60c43759e12183c10e86b8819712540658105022643c21a7c2cb22050d061fa9176867f29441638a5c867715ac083433587ea3ed2196c62b00790a0639a87370dfa1dd483b427da27208741c282431e1200a4854909c843318ac19681fb04f906ce2c083f307a20a040d98218856309541ff864d05aa0c9c7d48d4b0cde183c0378d78853f03ec71d429d87da1b3c7bc87f106821de2117c68d22e9085e2b383ed106a0cfc7ab407580ea247407c833a840308148b641c187ae10dc7e985ed0da506e605281c280eb06e42b980750ac2109421186cf21450496174914880eb0494841807503821cc419a81b90ac2109421186cf0ae615120e0c125210606e42b081c112061e4c4418cdb11721fa4643884f224a20920e0c0751a82070446083b9120e1e4c31b888c838304940dc8561084610942b986cf0f021ea48e187c3083e164410084cd029619cc8a381c1108621ec89291a7103507060dc8793094e20bc892880a824b01d40e081b90ac2109421188eb0d9e15cc3c08727024a239414e88e1045e085c34e88c6853b15b479e88d50f2621ca117c1b90ac2108c21287810f521c9c20f82011a8213340a2814b115219cc41c83d50a8104960dc8561084610943c08727024a23841008d41029622a41a88838824b06e42b08ec91a3e22a40a291e480eb07040dc80750ae215d414f885b1192219203ac0750382232407c834f11c101d60e0829d00ea2444117886080eb1b6c77184410d4e01d41ba829f0372158409287b308821a64212842105610dd62d985af08421bcc40087d30c2a34ea03acfbb010201d4112429d83820a721b4c0550d890d6665a8026853b0d4c46390830686233414e88a686a71aac694854f060e408427086490c8a016c7e18026860f0c1c62443518a4632241dc868d0726016c35686c6869f0d0c14e88b4838307040dc86ef066a0cee19d88b5068733141dc83d50d1a15242a386330c5a153403883b10ce21b94324805a8677243414ec1b91a82054439587ad05390cd6490833b111a0cd4483433b884a451c66d86730f5e230219ac1b90ac2107c21180c30f261cb439587a30f5a127414e862b02a20ee446041c183721bbc2b0841f084603e42b68fab1e7a18ac483888d01861e4c0e0872c86673eac28d8d8d0c6618b4195c6ad0d46009a047c25b011d0c6e0a286730a810c161628d0c859b0dac3b142b1847213fa156c6210dad0a9632286ea854718e436c41ad87ba06b2150c699241d01f603e8f82853f10041608910853b107c212855d099d0a261ed889c850f192441d4283873214c436541bd814a06f2075c0eb01ce008a117c425084208ba138c2cb0085080620f842508461574100426d87523f02063c56d018d04ee1be813a84d31bbc20541b98372245a11cc1690fad06e611c891d22a606e211cc27104d206e40da86730472107c21284cd04da1ea2138c565047109b621284230d9e15dc3c04217884a108410b4269a296244211cc1b921062432118cfd319f61b420dcc1b911b908be0bc8b39083a13e2116c67f00d106e60dc88fe83e71a2c27341b983e640648aa88f103722082115c5690b3e153c3458fab0b42444c27542198ad6168a0f9c52f0a4a07cc4244217824a13da0f9c1f3121906e625281b884031edc26741f9878a0dcc7dc87e883ef0dc442341f5847e12120f9c41f084a15940a58e0b1a0d072e17f8ccc83831e8c24e41bb8b0215ac2d241b9883e108c65d85671c4d038e16980e2836f1a646c641ad859233220c9c4d30a6e13520c5c3d50d1a33420b5c07d03d1059e1f086cf049e0f0c44b416382c63d7422c8f6682c7119422f8f4c82ab3de43f8887082770bfc79c4139821a04de3da8c8682570b54034865e82531fa46788d58824b108c212877e82430fdc8c7411f9dbe3b9c22b8ee0823b15ac36086bf0daa0ea487b4115957e1bbc5594111856e02cc64f410f8ae615d4554410d8abe205a085c3c318fd04262b3871a820f14bc6d54103820605240a88a22820727ec0a58b7e81ff0c7433d82028057176c30a4011802200aa07cc0111231038e0088102819f00440e540c78022181a062c011123d02d60088a8e812f00443364093802223e2047c0110315022e00887e481130044327407d802223ca03cc011045501ce0088cc680e30044151406f802218ba034c01111bd019600888d280c70044357405f8022055202dc011119d016600888ca80af0044063405580221a4a028c01102cd009e00885d080470044013401f940e275416289e68033151c0f240119f12014400881070655004646d801900aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152466d812b198618dc26c86030a4641cc8e486990656146412c86290c761b8c3fa87290c2f2f7c6438b708c0710ac2b98a1716e22fa41e486028c0f330c8a3867f0c0a181a308c5610901181e2698bee8a070be40a4875688ef0e6c23b44d3816a1bbc6619147025619fc302850316a20b2460e84d31549140e05a8cc3228e19fc3028f3d0a9219cc66d812b09b21bbc2818523239218445cb45038ce615840b091bb23be14545cb86070c2a140c5ab4615829a39643608e608c2330bc3de8bc68c0f284c3de8a3a8c0b0a1c15280268c07158491e40b599b602d2300ce3b0ba3174454045fb87620d322fcc68d0bf1009617f86b107ee0df401290cd0bf30cbc0268ec48beb22ec3f645f18d1e1b322f6c2e70cc917ae1ed83dd12c917a61c88fda8bcb183424145e187c20f6c53d451387c20f745a8444d87b60f7458f42ad9846052c51640b5816a265c26c844d016a25f44d78d410e521e1c27f898b0a421adc35889b510fa0dac36540b5816a0ab42898a810aea15842f087290f8610ac2ca45e1990e2f7a289c0b5055a3b8c5f784e782722f7a156c0b516e1032e1648eee80e70ab403940b5889a02d425384e70ac2032c54a44e78a42111c77184e708de0f842538c17025605445a082c9192d111e2538b86816b144c05a85610196111c3948cbb1529111e3c387c309fe165453a85730d6e2a9205ac513089a14842738561016a15cc09c85950f861ca46a08c16816b3b8c2908c2f1a821ca43c384ff178e1ac40c7905b0ad2111c05a45b787b625a22c1cb9d1a0a2812289c5610196299c2c187c30a25160e3948cbb170d144e2ca85730a233b8c5cb444d8a26265c289897d0ac211344a383df12d2144427f893509e2262a288c5e10f0d113628985b712fa12842c285e50f0e13fc2c18f3d0b6607042a48523030a143c28891c9089a383c4c345e592fa17863948d410b0626ba2dbc51312fa160c2db89ae8bbf158406545d79506350453145838a3612ec2b683d70d16347c88a8e34885b146c25d85830d521a442168f950a19174e6a08b708ba3037459645cd97ea35045bc45c78ae6295a2e1cb73029627e22dfcbd91a822db201ac255006916de8f88d408b67058401d8e6a80eb129c03a4503859207e2273c4e7030a140a273c51b0976139c281c3d70a05139e345856d09cd16c66a0897888bf117c2d884571b0916c677e84651afd117e7768ef308be35f2151c3d70d120a8a2d7cb8502a2303a01dc03b126e05244bf45ab84aa21e22d4c57521c103fe7b68f6b1d0a3d4426585e10cce03fa289c5890a0a12d478644f18a2640ec27845a1877a170c18541cb86fa072a2b4c549217515061f0863e8323368c67e81911e8914de1f0851987d6478228ac50714260db450245098952129c601416b87fa05aa283c37106e62daa281d0390a0638d20b1c1631b31141625484a717f9140e31c8631065506262548bd4804b062401244ff8782208a27bc6371af10d3e2ae834e8933157c5ef446f894e3072222c2e70cbd10ae2538bde884b15742af8a96869f157c6114109894e2a52083c4a31c6d028e8a38f3d0d7a4602050cfff007101d62ba8709102100e601c915b136211bc083834f136200e48ad80d117d601d42158c1922b62c043b1836b0a5e042405184451e521b2c3448423087e31e4050860d1a69028e2b591390456109431586d10d1210dc0514425980e2e4c27f8c2a8213456c238856b0942018408480d7084a140c36b83a9075a0b6c15f442b869e26c401c915b17d60344283842b0b4d041e01c89b1020e456c2374107807216041a7856b17d6041c4d8915b01a215ac283859f085714b424c8471227214940b08cbb0ace1cb438e84f707c21414252842b1b7628040a88a368a0f26c48ad84ad094244e42838499984e1264515450788e232ec2b3872d0e3a046427b83e10a0a02145184505944a07e45c044f789ee28f2281c65b1c0513fe252911c869f26c401c915b08e203442bf84ff069d14068ad856b00c2196c80b86d689ff00e48ad856b01aa018482f44f7984e10ac60944eb86e6052466c44df86e20dcc5b344d987ae3f0224cc3e122722e2c1e281f902920dcc2b28409183e1e1c345872922c611c40e74039807230c2095c637228e330c33f812a822f1bbc6194039807226c45f586ef09b203442388117069e30cc1fac64d0dd646342a383270d4e1a8424a805b1f850d3e24c89b0822f00e45f586ef022e155c619411780722fac3778c3313622fac26c834f07ea11c42b081171ead136601c8beb0dde3cf42a384d9231a30ca26cc9b109be0fd479e856d228e113c2128cdb09d6309c8e38aad09b202fc68444eb8ce60d4c2758c1f17161ef45dd44eb87ea02fc5a68c9b154101c6661807089bf451c619844101aa19a432486450d12009a228c55f086216443e2849a80732fac4d8803907c211442b0847109be04343e187291ead137e63b8af888a32fac228803997d626c401c847e892b01c48f344219e1a196c76e403993620fd42b086371986451c1e2867f025600e403c84d9084100e624a84a715322d141e28038892b137c1648b4514ba02fc24a44518ac226c41fa84510c7618dc1e28c7f0586197a23fc0d108e2379a0ffc1fd03fe11fa26fc44f1096332454c44dd829a06a226dc37d217901be3ca864d07fe) (ReplayFast.packedGroup 6 0x235c2c94569816a128c0518a21066630142af86851dc6302c46b8712814715a434280a30dde18e460e40a38ad2028c3428b41144e2a541ee85750a420ccc1478c17170e157438245698abe02d425380a30d0a15a41718947126a190c1ef8521051e07e44be45698abe02d405186850a4219ec2c586ef0d4218e45528b51066630bc1478b9706e605349038c8f178e05a435885691e7a1aca350c521146a0ccc1a186a90d6e28bc4ff86c30d96282c17c867306d619e233dc5210abe1a1431c85130cf518e629086a90d411636377846f88de26d2051c6390b0a1a1405a8ee30a421c24385858d0dde2d245168333055a0a3c2cc8161171e1cac1b981f901fa39b40d482c502d2028c57e470b9dc61c242908a270ac225a41478b868e130f741f08b488e031584333c3c5113918e62af80b5094e1a1477185130cce0b8c31c895b136a0f0c2b986ef1d29199e771855f016a1a1425087010dde2d4433386b28e033b8c28985210abe19ee33d8333051e0584380470586e60f0444e470192d2364c5c8467b93da19ec31b82ed0cd119be1b8866e8dd72f7c373c4a317ad1a165ef80b50946285c5eb83330a422fa4147853d82c23c121a7c79315c10a3e3468c8907721b0c356805a816b02d414786ef069e14f43428a5f169227d42ba855f066648fc5ab4685851e0d3c29e86b705820ea41ec8fc122ba1a1452c8575120a16440b787c311562c82342c2c107523f0441d86b713ce27bc1a1868513c90d3e05a853d069e0a3a30ac3910d890d3e37786150d2218545528333069e15d42c887c30e52341c61746918dde28d230ac6b70c2a0b041d48fc10d2215842ba83dd120a16440b787c30e52341c5e0469185820ea47e08575068615842c887c30e5228bc6a089fe8c2b185434846a18d861a24375461585820ea47e0842507ba0d0c0b08a9f14ce0dcc0fc8615058a451c52646918d6e270c41d82c106660d0c1d489cb13821a160b087bd02a219cc72f86550da50a3e5ef8a17051e18be2ba84998abe0ccc5f4866d246e2b8466d8b70881f1e4c57440b5881e02d434885610d09103e59680b58ac202d20eec3c50b3206848f140b589320f7405a86910a7a1b9c2ba85950f821f2c7bc878d03ba1a840aa840f03420ccc380862e8d4312641ee80b50a7a1a4437385750b2a1f2c3c688570d3e1f0c39486a1171e160c56646a18d3e336c3508afc8dcf0f7455285730b2a1f0c3e587290f1a1a7c42b83330dce341c53446e799b6341c5274499893202d414786e70a7a1a447af85950f8205543e187010e5213145b8470188420ee237fc6f919b6443a373c69117dd0a3e29e8a80816b1a4429e8a17016a157c51340b5939215d42ca87cb0f1a1a7c4ed83dd016a18dc14746918dfe1a4437389eb0d6e0b0458e83a902de3f048ae8e2a8dcf1a4437f86e70dee1adc5138bb70aea011c1628af48d231b9c37f83df0aea157c2ca87c10f863de439481dd02d21c1438087090d6e1a446838b208e131bfc2ba855f0b2a1f047bc86e70e0a1c043e5878d0d3e1bdc35b8ad28e0b27b437f85750abe16543e5878d0dce1a7c37b89da8dff14f452c86e70a7a1bdc35b833310760d0c16083a91e1a196432a8edd0da60b143398a45149e1ef452146fb942a3ae45d246e78d6e1b9a37cc7e914c51bde8a38cc30dd719fc30246e797be14f436d8a170abe16543e08f79174e3ae454046db8aea2a02349c55f0aba28a2336c55f0cd9193e127864e8cd7052c0a48b728bd31e4c3f48ac28a37146c2f4453d8cd63b8c34986ef16a219ac34986ef1dc6307433586931dc6157c377853d0d670f7451a8b05058a00f40fc862b07722e5a357d23f161514f637785830a7a13648a38cdb185e19cc3d78b968b07157c26c86af19b616443e18729078a1fa42c146af89b228ec66d86a78c22281234fc3dd0d4d1a4e771866b0d3e2d043498561183a1acc57a4693944e0f742b086928d3f3b8c33586af0d3e02d2357c55f0d5e1a1236cc79313a11abe357867a8d670f0c1628c7e8d5f157c67b8b050ae616543e187290b32341c0a28d1f15fd1a9e1628d2e8d4333dc2cc8d07028a347c585469f8abe3b8c33585130d0a18dc147869392d20ccc66d8b97172215cc14dc8d712110a3e51a83c50d9e15cc62c8c7f0b2a0a6c3e087c30f961de4394878d0b323d5c20580bb06220a3c4ff468593da2d442b985950f861ca42cc8d07028a347c5a5467b99ee276a338c3710ec519be1e28d3c8cd72f7c50b83331dc6157c3358bef15c22fa42b9866d818642b2335cee30abe336c5f78da116e119a625886648ccf0bb431b86648c9f0f2c17c870e8c8718e44cb463fa2fe2cd231cc96d0c430b144ad43bb800618841dd439581560e52317c1611cd50116022843e8c470f8c0944395872a092204ec003013a18863158cd48c3f308c6438b9c8c3715848564619945a2a748f78bbe89074004287447388e645aa1cbcb8f017e074450242e3816a0b8c1cb447d8d9a11f430c848289a71b2c26986cc8c3301148cb4617834635a2303cef11df5180e1028c911f3917be331802d0ca5152e4f680dd13910e5e20d8397016905662ba81591021134e2f7832a85c70b8c05ac4d3016a330c8a3867f0c0a14664cb86ef1369134e2698cdb0256181c28c8b2d1502344430b451989a6181c2b98f3d0a96)) (q (ReplayFast.packedGroup 6 0x11c01287af0ac2465409583330c3203bc68c83cf06661a945df81f718451a9619987130c371f0c3e587290f1a341c43e837117710f3e5f38adf17c215cc1e746198666011c09591950ac200943d78739078a011c8ca80250d4a186c30c46a5808e465401286a518391ce67af8adf079e2f8238cc37116c1186e1f0871308961a6430d46a58d621c4c30dc3e10f861f2c394878d0d4a21f228dc7e914c9072e3f485c5171100963d780250396011c8ca851b0b1b1634215449985b6197a012c047232a009451a80250f5e072c3778a16804b011c28d80250c36126439c82e3232a0b6c38c4739a32a26d224cc1cb004a15cc37784988c37009428d82e3008e4654582851b05c6072c02391950f6e15cc30d4719818203446c88bee85bf18ec32f4025804a011c16f83fd1f6919f6356805a89bb0dbc26e41cb8396146c3a687388397072c771802483971ce428d846f0cfa009428d87390e320f0c0e583c3094e157c4c583712429072e2af83e10ae6129c0e5897d06e622723bfc3c30782254239cc51b05c603443ee851b0b120ccc78685b3096a0a3e290828e831f063c39c470b86de06a233ec51b008e00941fe870b0cfa10aa38cc4a70e311c2e28d82e3008e0094068870b0efe15cc37b477f8abe467c2ca470b85c60ff433e8ae08d5f1fa44a8451b804a1614783804687470dc43a541f787b607da13dc7290a1907761e190c9074609ea012c1dd004a27220eec7a9004a28d40ee86ef004a1ebc50b44c1898231220eec0250f5e0774171874d0aea157c2ca87c30e521e4c49385df13ad07760128a35008e00940ee84a10256146c393870a8a370b843f8917d0c76198a0eec047025615d4012855f0b2a1f0c394870a804b011c8ca802503ba146c17187af0666034431780bf0d5e2aa421d8ddb0a422a4a357c1dd0dde2a02317c94d0dde250a012c047232a146c3d780250aea077417180470d5e030416d80d11ba20b2c253862e8d5f129c171855f0c360ccc357461b894e0b8c377833315c602fc30d46ad85b6192c69b402583ba146c3d782e3008e0ccc06887b90f8a322434683d50772016c01286ad00021dfc3258de10dba11ba3bfc3b91912016c35680010aea157c6ec86551bc21b743bf85908f8b00ec0b08db48f73030c3dbc9550dde25823d7cd4f008d07760ee87a9a32a011a0eec51b05c603440ee87a38fba379c061893a83bb157c2ba85930a360b8c06880470f821f0c3e58f790fe21ca43c68d4f1bce1acc3a48d470d3205a40ee85750f823de475c87c30e52474c26d87a28e13129c384479b8c96198a3c8c0e901da008a335c38505b20874054824884130824066451b808e146c8ca87910cd62a043778aa48cd7011c3d4866b0dde15d48ca83330f361c9c7bc8eb90b2e2f1c3cec1690e7119ae023919517de011c3d4879d05c215d419987af0e4e3de475c8d4702d22e9c35884db02c219ac2af85910dce148473047af8abe17a464483b90c6601a42c884a10cc51e762ba91950abe1f043e18f790e523ae48e9840f0d62351c0b484db0bd1146e02387910f521e748ca8389008e1e443d4879d232a1ebc28d890906662a7a28dd1950abe1f043e187f10e521c348a186991a0e1e4c3bd851b149d1ebe8878f5f0e521f0c199890915051e762ba855f0b261f043e187cb1ef21ca43c6879d0aea1f047bc8eb90f861ca48ca82e1081e474c653837d0f451ea609580468f471f2c3c687c30e521f047bc855f0bd21e760ee85968f371e4c5748d0716151abe3578ae88f2b15d491c4791a266011a3bfc7c10f863de43948eb90a191dee3f4879314851dde3f4879315991d9e3f48b6a826732b4413403f826604d401f80d28eaf1e4c25191f88eab414475c427b8f26030c13d472f8e5e469a3a9c3d122811b1e2518904898f420c3638161098d1d4625184a713411d3e25184a712ad1d362538934808f3e240234747894628823a2c68d19120ee41c6805b0d5a1b123a1d05119791cfe1f586cf21691c6e3f48ac4879f24243da85c485d30f3c17491448e330b8c4ad43898ae62a92177c2ef07111b1e346838d0d8d1c3e3868cdb14d914363c98ada8907120c286470d8f262952385c79313b51c263c9895a8def1acc6f346b7817e2292359c0bf01862582354cb2723de297a352c3731a0e074c0d0827f152e146c53246a18342227a2f0c371083110ae21589968b8f14244d245038dde171a134c3e104d10e56178839486530f24281432386520c8a04ac2db012908be1c6822e82cb0f9c0b2449f8dde127a27bc3df0bc10f361eb84f681430b8c05043078d4a0c1a1a0c3cd06810de61fb8378813b040404e42a987860aa2342c3cb115919ee1ef88fc82cb05d40b2404f8a4a013a321c3cb195118e62bc92468b1715842c8456988ce36c2216c45518ad0a6e1e28426816b0f741f083df14bd028e1ee83e112e9011e2b480b501461a14023858b0dde289c60e8ee3085a1adc1a18a95182e2edc91c8b86808f15a43428b4105362a542ba83dd0666011c60b8c1d0aba109c1e183c115ea336c5c3429b8ad23b8c60e8573144e1a14199829b182d011e54a8a270dee1adc57a8bb7058a011a2b4c0b501461a142518a210ad2162c3778c0b1dc61adc2168343151a2ec4602923916f915a634280b50946028c510855f066630142b48a8d0aea) (ReplayFast.packedGroup 6 0x1be40e480ef044a0ae403b907b20a913de01c822712f1130e2af8beb0ae210742c987c10f861ec439483a302ea136422086991f2e13145b943a3898a2d7a157c7e914c1086e394837881c7038c0c5801881c70e8c2af8025055e2fac2b885930f861ca410d855f0ae2164c3e187290f823de407180d701de076c37c42af855e0e8a222d04300310e8e00c855f0746422c31a841d8ae2164c3e18729098a10721d1c0250745107653180471629086e3f4897883a312dc68281d10296086a1d1c9b105d22faa1bcc7e9172508263f48b74826713fc5e3410d95b61a7c593408f94aa1a7c52f40198032023c25384c30a69023e0478019004a043409983c5041219043e187cb0e521e3465c850c841311b45e883a3161d04ce0478019004a0434619855f0ae2164c3e18729083a1dda086c55f06f204cc22285710b261f0c39483d3078a075468280bb021a0f641ed91df09ee26445e6825501de0b4c0e48d4518ba0822086c3c50b261f2c3c687c30e52102c74a836b05860432222c55f026611b45e88371108e459461b41338a0e04cc2b885930f861ca433383db0ecd04ce236813286f3157c1bc8c330ae2164c22287c286f30de461945b38fd229b22a0c4c513050de62af85710b261f0c39487e9172d04ce4b48ba0811f023c00c813306f2157c38987cb0f1a0a2c34e86990a822b4c1e1826906d60e822a0c55f05161a641be83a18d1a1b121bcc133003200941bc855f07421e2c3c187128743157c1d08793098f1ca43e18712874319bc56b4379811e0064012837907421e1c222c729083b16640a2870886f3157c14587130d321f0c39483790e710e8634f8b008267336c047410d8d1a16d2047c019011e04343e5878d0a82157c253841d158e157c2538c590c7618dc222408f8032157c012808f02660a2c34e83a112ee131c38987cb0f1a0f848ab863b05161a642b989510efe1a7c697889d12c60b0c1b58120898f13642d943a18abe0f848ab83a10abe1c4c3e5878d10fa157c38987c30e520a2c34c836b0f26123c56484438d161b121d0c63b0c6e0bb432f41339726023e1f085730abe1c1200cc3a100322fba008c38505b6087401480110886023c695404d8f5a14e200cc6f70abe009409983a10072131c8dc85930f821f0c3f887290e7a474c88783f90f520bfc1be868d0e120f546628fc1009a3b1400c47af8f2625523d4c55f0f47164c3cec7c30e9b1ca42f4470f974e1c26346813a8def009409983a10072157c8dc85890b261f0c37b84a707ae336c31b84d902c23c4c78686d31cd614cc23d86c11b12069477546f7891e13644cc43a182661c247ff80d10ded086e26783a1043505360a6906c8e1304cc38785730abe164c3e187290e1211fc387874d0abe15cc2c987c10fe21cf43e191ab091e1d4c8418ad48e9b157c2b985930f861ca42b9890f0f2625442478ec912b9123e3d587290abe12dc0a581d12386123c267470f9fca1c3a23fc02508fd1ce63c98aba8e1f157c012847f098e1c3c06887a28e1f009423f855f0ae6164c3e087f10e7a1f0c39484c72116250405f81d1210629da157c381055d11fe4d880a108fd16d610286030b6a0cc237fcd33082518660ba8ea88423420c5a94133804a04cc890821117d6190430c87c28d530c1c02d46198e520d3a108c61901de0ff40e4855f04aa21745f586410f861ca43f4821116e1186609586190c821f043e18f790e52443c2ce840e8c3346e42af8ae50a7b46b43c9421184220f4c62e8068898f0fb465b41338abe00942c481330b96131c5fc86410f861ca43f4853d081d131e09985cb0abe162426386410f821f0c3f887290e7a1fa43c9853d159e2acc2f491c506fa0f5476482ff0d3217e44b8453d85da336c31b84d90cd22dcc0b085331b25131e09985cb2372157c29e84c70b2514f62c482ed19b618dc26c8b750cd205842999008898f1f0c3948793160104ce2af91c70266131c2f0853d0c821f0c3548729008e1fa438744c795122cd40238bf88267157c30c81330c821f043e18f790fe21ca42ce873d0fd21e4c5308cdb148904ce30c819502662a143f18baa8267157c2c482f5210604cc52e8aa707d6052c8ab844b0c761a644138533098d04ce84182f50abe1bfc48485951792128c0b7813318191bfe3e087c31ef21ca465e87e90f262d9c66d8ad68c33157c2f086190c821f043e18f790e52167437f46198bc2157c5428b310c32164a38ccfab0df73634352c6330c5a018a30cc7c10f8605543948edd0f260bb457245e185ea444229ecbd123de2ab2290c5711865011e1f48cb6804b00940238a26851f0f841ed8bbe83ef0dcc38c4047804a07dc171861901a2011c14786ef232a26b41498afc851f009430c86a1152a0a3c7718c1c851f009430c86a1152a46ec2b086a483ef009402381f7232a0a3c37783c50666308c68387271ef2148454e83fd01de346468e8bbf02d21782290c5751d72165c3ce8bbe851f011c8ca80250f5e2f9c2b0812b066615cc56f8be10b8a1cac39480fd0f86164429083fd01de346468e8ba502d21374375828f16dd14863d78025008e46541998be10ac22f9c2b9812b15be171439487c30b221c9c7bc8a7f0df6351c37586b102d2148426d853c8d430f142b0857507be164c44e86a104fd18663d7802517bd0f3e3f48b6e83ef))) (q (q (ReplayFast.packedGroup 6 0x336c2e28af880ef0dcc1e0840880330064043802506a60d0c1fa80f900ee15c406780a900f218cc2af81170942199422682c303f22b1c3388b62822f164448787c30e523d5c683881c8153157c05487930e4e1cac7bc80fd230a29d4533817505e902a65638a4d246a2ada03bc34301f20d4c21e84df0152157c1bc872b01fa08e40d44019829a0df425384a30942009400c808700ee045c377846f0702302c395872901fa1e1c19a8ec905a630bc5e3814b06e2324a19acb05066a2e5c1b482f516a205a40ba83fd01de0b845e3838d03d105361be84a3004a006404381170dde18dc0a6914686fb009400c8087022e15c4377855f0b221f0c394837d07010e36334879b0a9e1aa21c0c79316090df60128019010e045c2b8837c866b0dcc28a81cd130501de01291c70032021c3778381094201dc1c68aa5066a2c121c6c40500722ab458787930e4e3de475c8bd105a6073203bc0250032021c1c084a30dde18dc8a38077029b136466d8673029a0bb43348c0a870300948e38019010e1bbc2af8381071a18e42c887b50e190e368e38aad161e19b461b8ec91a022e821c0c025238e0064043837d8dde160a1b4c3c307ba213219ac79320a2461217ac37324610ba61b89232840b1ec47cb40b789ca02da09fc149085d021e0438205027e110434c85570abe009431a834317d62cb45b882f5174d04fe89080e2810f08141fa8025010e0ba401c85710abe10ac2c887c11ef22a0409f899685d30814104c2f10669021e1028343004a021c102855f224208241fa82e886ab05d40b88a6e84132a145d582090aea1d5217ac1750c4502a623c8bc31542481c5c94087840a00942c480a90d561384043837d0c8a19241b485330d9502a62af80a90d560c9c5f582e995022dc491a8b2c8153162417a82e9015108be0ba869d1f2d08161028025045e3e6c8dc835507023b241698bef0abe1b3c1c687b30f8616441cb87930e4e1cac3d6887517d10e5e5678ae30d3a05d42f1438d8e52123c3c98ae287030094102822f1f3646e400c855f070203441c6879d0b210e3625184a713261ee43e285291bb50e061aa8025040a08bc7cd91b90abe17a4393872b01fa0e041c68b79175e05241d1438d8ee22e9c0b28b708703157c2f487290f86164425081cd85e60e143318665005a18cc03186c50cfe07347844355804a08bc7cd8bea845f081401291c71f122fbc5f5855f045e06541aa8a6f221e0f9c34e81750e4e04a43d88a631f2e3b2454143558abe05c41f6859d0d8e3a7c39a87370e761ca43ba87030ff2474c0b2818d0d3a177427e80010bfe1aec7528ea10b5a32ba117c6cf0abe0b4c1aa910f14c61cac3988149121e1eb42518a7d056208bc541435585a6157c2ce874d0e690b4e34683b906fa18cc31682ae85633eac29486fa855f018c36242558e421372117c4b70a72151210dc5e105ea420c6a9868d071a08bc87486cd0a6611cc28b42058436157c012863709b2336c12a91b9055e08142c887c30e521734158848f16e50ac639484c4855f02845ba82ed0cd21b9c4874255a28e19cc66d84d90abe139484581db014212842b88591029a33fc3e087c30c761fc4394818d098a123c5b2404d8e4e1cac0268780848305d4094414d8abe05342538983116626e20a6c5710b221f0c39485410c3e05341cb421b804a01dc8a3812b19b619cc79e856d0c6e157c0e8824104362de491a8b348483298c4598a828437157c0b883ed120a081625084a70cca0bb44cb41d18256336c79e856d238e422c0ed84a10b221f043e18f790ee21ec4394820503a216ca102c59d055e1a740ba81651f2e29a20edc6370bd901de31b8f3d0ada336c0b091c70abe1624050843d05da19a40e0853300ee157c7448e73092216420e8ceb9226a1552023c5710b2500660e88047003200941e2855f03b618d410286410f861f2c394878d0f261fa46838cb915823b2456a4205878a2c043c987290f0e32e45e141db8d42157c55086410f861ca43c98d070ef63b2452741d18032033e1528f3d228e151c66180710cfe1b943248026808f006406780470202038e2ab8c42819f011c25381010abe11fc2b885910f861ca407180cf221e011c080855f08fe129c2b885910f861ca465b839d06a9033e023810101c6157c23f80cf003104fe2e881da819f0f5c0808ce3019e336c20e40e3888a040406887dc819f0ac42d54047808e009406780e317d6157c2b885930f861ca43c983d50abe15c42c987c30f561ca43e081d11f822b8a07bc79312b9038e26180cf808e157c01280cf136215c42c987c30e521e4c35740cf808e157c012912117d615c43d140b78b0e100467c87d7212a07241e888510f7e02dc09f40a987021ba435584e11f7e182c32280f706d21b2c3628533233202a4214407784361f0a023c0e300ee130c00c855f004a011c4c291ef1286072420085870fae33e461f8413189d011e00c8025008e1f5c17284010392033c12a80ef0dfd033e1e986ed040a0e44067420f87a61a341dc8cc30c621532067c8890481011e00c8025008e0b4c1ff8ca104aa0f4c912915901d2033c02b820f11e9011e0ca855f17d6186402344c38682006203bc0e3003200942228076808f2c6c0238a6e874705d438540778abe13dc5f584c30ae209541ff82d30b261f0c39483a323de) (ReplayFast.packedGroup 6 0xc5c6a3816905c245b40fd827906a20e9213cc7930e5a1d643938f7901862f1459c8217173e101c13c83b884171e4c3938f7907ea076418b8c4d01ae351c1fa8fe3014a45b41cd83a304163ca434683b906a244c4850839705490c5e5d1831706a230ea1bac37d073a007c81183f522da0e6c1ba852309a61fcc2dd862d00c90dd617080a520960884186916d0f320e6c04a83750a62476c6c58c08874705a417080a522da0e6c356879907460e9629184d3239a16ec10943a3873602541ba853123b6362c152421985ee0e941ea82190da50c9e31d883e854b2ed40bc8c1080a30a94193918d0a8e01421cec37d003e0e0e17080a507050e5e3b182c32096138c6c5437d86fa007a1c6c3871f561a94642437d969e2c0c12782c506f90e061798f3a86fb0f0c17481fb22d90cd63c78cf122550c6684a87d70dda039c045809905e6412a0bec56701864774395876d0e0e0db417c831f1d961d8a02bc1e101de05f40c0805702a5056e0ad852b0726029c7c64153814a0b64096402382a6055c0114317955e2f4c58882f5a19e1e4a13ec0c313b501c615280710881007e7c4801e8367160489340c18ad606ca00fca3322b628cc00f8a27142e276c060827d059624d213ec0c10276034434a414d803a4812060ca270182285a08bc14d089103064ed80c122520b84259856b226e045c4e687930e4e1fc413e8663211e270a08bc3e10f261c9c7bc87f1022d00863c9872707c200843a54117989a035c2bd913905c212cc13e86630cca1ab408b863b00b61b8c33f86990d8614945178a3121a6282a113c2f9095d03062bf8a34803f28cc00f8a2713da285c4ed82c5049e0f740609139146a1b3c14489fe8183289c17a89d713d224bc06082c7044d0bd617a89d112524354060822781a2089a17ac0e305ea26f449380dd01f6034409d8da885eb0b14068813b044f3744280918a840b0bcc331401f9466014c5198205144e44e400f89c5137a273c4df89c1016a093c1628334803f15ac89b91390966007c36c89f10e4e3de459c81cd13cd007e89c89ff142e15ac89b913909660bcc0e686650c56089c162801f13c6277c34e8d02844f00f417a804313a9081689c856b033203e489b8205142a27644f589c713fa282411c8a2a840b08144e289bd137e270c4e083db058a0c5a102c22713fe081450c8a0721a6286a102c205058a007c4ee90d313bd08161f48205062f159c1e0824f05121e4c3b182e90a861cac1b68319062e1eb42688a0c86f3093c19ac6cf05110bd650d89df007a27c2174c0c31a2a1e4a156c3dd06da0be43b283688513159c061830f0ec5059e162836d05f2059a0d9d137036508e61628042844f27bc4f289e721a627c2102c9d50086277a0fbc5671ead0536491814c83a3122c0a0414d8c1240ec15e413b817e030c493411793ee2ce450040c78f0a0da2054c0c7010e0064012811703a20d0c22086990aae158407c80cf01521c9c3d887d702d205342f1813b171105365f18bbb168a2e2c57c82c5123504fe1798cec82771fa439580fd016e0bd45d24117810e006401281d1032a306411c834301f205840c58e42818f082404340b786de04fc3f44047822e031c05b83d5010e00640a68571027605d46628fc10882156c34c80470f821f2c3d8878d1f2e19bc5f0413b829a031c05b83d5027600645d283c50c821f0c3948d051f822ee20a6c0c7016e0f5409d8019004a2eec5f183db06e2211c1024117818e04ec00c8025032a0ab40a640c7816e0d0404340b7816e04ec00c8025018e07dc01c40c7810e045c2c38019016e00942b080c702c2089c02387c30e52033c05442279362028421e847101a2371a05bc13b010e00640128117016e0ba40fbc571044e2d845b78561078a07dc14442e9977615845c585b717c5045e09d8025032a006408b82ad84723aa208bcbbb15322e2c3ca8117029908e60ba817114e508167e08c1e83a30d4c043413b810e18d409d418b8292052c5c4413b810e062c00c80250ac21d4c0a680470f821f0c7bc87290fd204ea0a6cbe30d422a6209dcb6f230a146a043c561010e0064012813b0dde309c1e2814d171e3b241698c2305d22efa0a6c373098a052439587290aa603f43d68787153a0bd40ba8bbf03a22bf41b4814c83a3451c26c867320e2308a09dc0250032021c1e281d1008e1f0c3e587290f1a16643f48cb9028a08145c782ad177e1a5c09d42058f861ca42cc81450fd2341c24f828b0d3208141ea87091f82186a102c36b08862e220e8cc270ae60f844b48b8b1d920b4c60f861b121105360088b48810f15840a68571010e00640e88d5117ce336c76482d315be2f845d285c502ea1a74102872683a305342b8808700323e6c5f38b6f121e10ac5b783cf0e4e1dc40b28ba5094207441eb81cc83a32dbc1e787270ee205945d2872b0f5a3f045f090710ce6451c0e641cb931202f4568414d803200947c48be2822f420c60f40878ac200640438f8914fd021e08b8087003205c476482d31f122f845d284b717ce0f9434e84fa822f021c00c811714fe2a7428d8a650e4e1dc43a9816514e5045e00c8087004a471c08b8be7171e1d4c0a49207177d045e1f6859d23d21cd45b7872903a2420c054c1cb0e35021e01291c700322f8c54c9083183e052c3a98bbb10ce481c39a8b8b0e52)) (q (ReplayFast.packedGroup 6 0xee4493816d126618ac0ee418d831a279416483dd199227f20c6ccdb198a0ee486a855b0842129c8b3417d8ac235520b9c6ef172d05b616490b882bf0f7c709414b8962343a093cd7b1dce3b7c23290e681a70edc39a40c98a3a38a203bcc79232d004e0698077033a004c172868d072232041a6860306020324764815e81d7159c81340d3a2422fb403b801301a62e3431b82ed078a159c7d586691736451c5c1814b1a0a19cc218919b0e55034e069807700260f5c31b82ed09b21b5c36986690292156c33987e90e561db43d68329177a2f2c2b18bb481a701dc0ce80130c6e0bb426c8669228e05840e080d316ee2f945f98bdb029210c47398e7d1cee1aec37a8e751cf620042fb85d5217d034e00991470ce618dc176866909b201dc0698b8d17362e0c683814b01d5034e00980d300ed03ae21881930e55034e26c8373070a06740b083a3214a396203bc013003e45340098cdb17da2e541058c1a80bf322c0134049a36605fc0754013802601240ce805f0e8a086a02fc04900be004c1ea8ae70d1a0ee416983431f8218b43198ad916222c2468387270f62049c0be8b0c80bf3e24024805f00260f547e082d30772034c03b8be5177a308468383710e4e1ca43d88787024e0da46128b47191203bc33e407781a601240ce805f002633142a383b90c560f547e0807717e600f40b68b5480ef030c1e58077002633142ad814b03ae1c9c3d8812700260ee4319862d0d1a05cc0bec32b0c2905ce0ce8013198a151c1dc862b07aa3f045fb803d16b205b607783fd07221ab40f485f90606016a093c577045d03a63a18d0681a7004c024805f07aa3f0403b83970e4e3de465e8aa280ef004c1698bc48093004c00f8e91183601245f6405f802633142ad83b90c560f547e0834305a630a461c8bd301860f2c03b814b03ae1c9c3968f790eb2034c2e58bfb23260dc45ae80ef07fa017c20c40d386860b4c5e98aaf186a3ae203bc013068630a400f8e9100922fea02fc16902ea347461d405180a2183c15e4013802644945f68013033a012460d402fa3b2034c02f84e8805303a48e04013a24200a40098ae713c22b2c56c83db005e0ccc07c8b0d16222bec34e8175024d00be00989e115962b9c0148ad905f20f6c1b983c1161215946a081f90e4e0b0c7bc877102fa063458886cf00ee1de4586824d005e03bc1fe82b91a723472017cacb078227846a0872707b60be436787790ee20dcc2b281f90f7a19d433b8809110a2af4129825105320d141a3816d02e61a6c2358469005e13ba0c6cee308822c3434c824082fb278413c8a52802700a40098b7714062da41b883db02fa0ccc07c8fc11f562e7c5d18b8d075a18ac3c98763007a1c9c1618b191ef21fc4152818d064e29aa0beca0306e20f0c5cd85c50e4e1ca47bc878706d22c641fa8ba3197a29ac07783fd02fa34740b4841882fb2e6c5019233173d004e0098bec824f159c0944013802600a400f8373024e0ccc07c8fc11f561a2c7f183ab07520eb4319817d05f2052413382c3058a06a407782b9019a08547fa869921b61dcc394902b076d06a67f18b5d0d9e092a0becfe3179e2f4c5de85770d9e1e4c3b1821d0e4e0b0c077883f0fe2033431d8cef1fe9049e014801f06e60f1c0b08149178a0f6c17c8267072e1c9c395876d063e098c64e877880ef05940ba8254802700a40098a1d175a2a1c1b782f907ca01dc1fa82e117f6049c113826e80ef2a1c5d683e505f228741b782f3024e0ccc07c8bf7044e01da093ca1d029205845f9839d193a344a009c02918ea09dc1fa82e1003e0dcc009812706662aac0ca8e971962052417c83b70e4606a2093c2f906e605840a4839d193a049c1db8735197a05f454d43b7878e1dac8bc86fc824f05f4614401386e60b841fa802918ea2f4c53c8bbd0d9e15ec3c985670ec61c9c8f48f79179e077c19980d702c22f2c35680131a26476417b83a5093219a433291cf176a43bc093845e874b18b4319805b0656130213bc277076e0dcc1d243b798ea0ccc55581951962092a1d2cc7502c2052464e82f3073a0b145928b5505f2344a13bc27713e60bcc1628cca874705840a48e58849708740be82ad168d08765928bbd049e0b14144407797f62d74162807680531784014412387ee3eac7e0862d0c660edc1d680630d020332014c24b043a0bcc1c2866b005207341248f09048642a409186cd1f56105c299424b874a073400f82f304962fb2137c33317ed092e1b5837307462b2c58c8b8d03f600f4137812704950e9617983851da22fb458182c5169d0e760b0839c87470f141b98acb16322e3412782c505d10e760a48e56825f128409741c5814a07121cbc5c50f2630821bec2650ef1099e1ed83c308121e1c0a482f904cd0c861cd8cce84ef28444f982ad1405099e3b5872903a6073c18f83210a7609cc133827686eb1d8480943178cfe1c92152cb6916722e7a0bec3c3029205f203bcfe3155e2f4c5d18b5d00ee0ab43c2853f21e509e63998eb915b1082e024863705da007c26c86691e7a451c2ad8673041613c461687bd1789082e6168d410e561eb46048c31086212dc26641938f5a064a024c01f06fa0e741ba8b03041645b40248cc50a8e3c1c551404994d603bc78381530a8e01240f691990da1082e105836b0f261c9c7bc83f503b2) (ReplayFast.packedGroup 6 0xff40a1843500f905ae29880ab090a1b24125843e81ef03dc4d44157872616140c2852302fe05ac0ab8d9b06610c7e2078be685eb157432084b720dd0a963d7899484df196c36941cb817e072a078ccdb061a06341fa826f01520094078830d031a354c16982bf06060a943778a2d13c60bd45094303947a1bbc50d42bf939e1bbc4e2426f9d920c340c683f504dd09e6504879313a909be0548693004a03c4186818d1aa609bc4e78a1f147a0f7c13f817905a6284a137c0a90d26009407891c70b261f0c39487c10fe202a4186818d04820c0c1f6827f0e9205a434c84db04de1e4c15f4277929a469c52a426f808e009413782768483009412082788607271c3c989bc81e715c423c40f19d9203c2038c0710b1503c6012830d031a0c0c07980f107fa0f5434682d30daa151c0f2800f1d8a23ec1c88f9e86070c340c683fd24763e0a180cc830f850bc62b9852081131a3c04480d485df088412442e985c21a3c34183b300d220fa168c1a10c2d0afe4ea873d13c509f613e8a26857b097415f4299879615840e9405987fa07248278059065d06360c682f12275092e2de85b90d71083e2a58934831b02a40df824b037e02a41058217057a3b241a183dd05a6083c0c68641053205543e042bd842e06fc054820b009219043e5878d0d3e336c4de42a599b60b4c50a89d718a6271459c8a06853315c42ae827f02f205f4503426f941233cc516420f941a33cc51d420b84de082c91480a084170a64137821700920a9474889b10ac2346c8e3820b19461cd47bc87290f8246dc1078aef0d1a47b2105ca51067e337410542a585320a6e0548a30837b1ca440981bc853300948b9826f842e01241378beb05320a6c2af83dd07aa1a3466d83430da618ac01e8b0f078a1bbc213429b87aa1a3466d86d3065a294214cc26f183109e60548a2a84ef011c515426f86a20092131ccf712b5070e7db8482810314c40538d350d9602040e142558aea164c3e5878d0d3e0fa414d8b0484a31a7c5264217962e051e1289173028d083e2548590828f336c0a340058ac20f7c2ba87c10f863de4394859703be00142cc414f8d1a0e4c2fd820e828f3b240248251042e2962002cf57029e051c00242178aea0e4c3468217077218ac1a18cd7022a0954377826284ab2cbc59582551651085e346857507260d44169834319ae0ee43158f47042e098c67988b7156238b458e4263957e2d5c5a48b3f04ab030c129c4a308a1085e5a28b5b15762c8c061821682ef259c3778974806715d47bc8d430b2e077c8e8837702ee00ca128cb171f12090c05489e904971bbc0c6403380660012121c04713d908be1da8b2c80e31ed48db4049809235440388b16809301c40248b2c80e308bc1da807100922dc2117c071015227fa10cd1af158d083669892048013090c00490a880e301c410c839300f217c43eb81af041908660388049068206fe0548a1680e301241178071037e2fbc0ad8cdb07d61b3c1c98be915c21a341dc83cb049e335c5ef862b17ae1bac061821880e308bc1da804900e10866218849b0f421e943bc875b043101c666d899715c20ee412782c700e108be0248d51010e285a0dfc3f305dd04fe8dd8bea82270b1c10540718c56190a024c049162e044c038813f02e731f418c413f809205cc0898049170e33dc56382ed09b218dc3348b9103821ad45be40718092044c0df80a913fa18d41e2844107ba01c44e982c5049e1d8c174836b03f604fa0dfc049010e27fa024c1bf02260124125822f04a21bbc5a8425182b60e4c1ea8cdb0d1a1b4c66b8f231fa63bdc12888f70b32132c5a18793157109465a28b5308622cea125c049015227ac125834313e9092e37789f10c821f0c3948cdb0db10126024802484831e4c4ef41bf868606fa117c7d7212a039c045809918fa1bb41c98f7e844f15c451841bf8226336c0df421d844e1e2a0ebc3c50ac20f741628e94837f06fc37783b90c562c1401e8c1c837f06fc346839302b63c8c66b8e2f1dee075c57a8aed08622bfa0ebc3dd058a33dc64b84cb182d06fe0df86ef015206320dfc04703ad0126291804902ae01240c28099037d075e4ed8cf7144d064e3c185908227044c0c98cdb12f9064e089819319b62c5a0c9c0a119b615842b880cf03ae1bbc0c98b8e83af0b241ee857102f9064e25391f9197505b635989ac822705b420281130326258c169834306a215842f5896512ea00e434e86ef0895064e089816d12fa15841e2868d07261014169834306a2335c1dc80390c56064c37787b7007a26b20c9c3dd080a064c162913d12b2254c3a7869d05a1044e0b681d702262c5a10dc5610dde0fea089c40506a200e42b8868d07261014169834319ae3b241dc8b370c56044c377811516922cfc5ab80bd08a1044e8ef8571078a158463b8e9b0436044c55841d782da075c10e86ef080a144401c8ac70ae215848db8729170e1f0c2538590844f1e0c320421d8ac23dc456341d783ae0ee43158ec90dde1a341c982c9080a0d4401c857104160d0c10dcafd1616335c25386b308a22bca105c24f0c8507762ad8cc483af10141e280cb0f161e0c1a881a98c8200e2089c73d0d3a1fd4281872902263d5a0c9c5711d2905b6054816d0dde06340718a04831b0d0c66d83b913ea278c1968a2c82db0634494892b19b6)))) (q (q (q (ReplayFast.packedGroup 6 0x6c5e34055809a0cdc0178b49157e157c8418b3523be0db406191d0805f0134014c3fd1e0e03bc052854f0a8e14ac170812d005e00a432586470736015436640738c1a01ca0bfc4a7182d04ce1da8ae0809b04cc026817f0ae23b8c0c7417f82fe06c40d783b515c506be026813302fe06bc02481b1235e25744cc83c718fa263467282f9038906c60998ee3035e05fc026818f15fe06c42b08f71169506c64b7821d0d3d05fe0998ee3026610042c3804d03ca063c2b886410f821f0c3d887291a8205fc0d841e58266013420280390c821f0c3948d4103bb155c024417f83ca05a40bf41af8aae04ce0f88797026606bc61781dd17d107c609981f1043201240d7821b185e2bfc3678561017a2d2c1f5824f058e0e641878eea843701241e4856117ea2cbc57191b90d9e0fac12791b70e5e1c9c17b82f90fe22ea436f818307f20e1c886421983e204cc3288be883e304cc0d78c2f03bb086c57f41af826601344d74133809a04cc0d781dd1a821ca43e18641031e1e5c273899683bb06bc011897d0ae6008c10c41b1804625e48d78ac2835f06bc3cb8bee835f008c09a87290f8619040c7c3b5007104ce2ae804d026601246a087290f861c4c0248d410e521e1c0a883c5031e032c5a8418f880a028c89e8c96826701340998183031e06c46a087270fe206bc8a141b1804606c40e3c21b158d063e2028023026a1ca43e18641031e00e2099c55d0266071c2638d40838f0f842ae8023036231dc56341bd87c21b3c1e287c10f861f2c3f887290f1a450c0ea887d1a5e0ce41be4133804604d439487870266056e0118b96826b35044c18715159901368928135009a2fa4489804918fa056c57f8cf7182d056e55c8b21038e2d0a09ac04d076a244c0248d410e521e1c63e92230f8619040ad8bea809b04d402485610792077476081830ade01341bf8593037a1f0a026c1dd026a01340f88be9169646d406b8aff0d9e1a7c3c287870eba0e1c15441f1809a30ba0eec04d026a0ed40ee8be9009230bc0f7836d178107be2b991b107b21c020eec04917d2077461b8bc9160e059c5a941dd985e2f0409fc73d1ee613fa09ac04d0046425c05280ef00360bc42b0813f05ba2e4409a812d094202ec2ca87b509a904fe0118b9103ba2f2460f8b0717e211b409f41dd97d215840ee86410f821f0c3f887290e7a3d5c56a80c3177107765858bcd1846071e1ed813f86da1d2a026c55d027e01246a087290f0e1f0c0e383b50099071e32080490aba071c0ad8ec10ade164a0e3d1bb009213fc389810c82b713fc591869f15ad04fe1da909705e2006c07780a50aba008c026815b027e041c6a087290f0e13fc5e1413f8c8204fc3e183e107b609ea0adc55d051e04fc6138b8b17760544696413f878a15743208e950f860b0c3948f630259041e0118b92809b01345f7815b027e008c0838bdf15c214dc3678ba70c9e2cb20add09717d5041e024909716e90136083802316e2054436784b70ae2056c5ef8ae1009a44aa0adc58f0f862f7c57087292255041e25b857109e6008c5f38ae916f244ac0a887270e561ca43d687c302b6163c083848d17ba1e042988d4c838b31f44c6909501ae452406a82c31f9a18ec3af896e8363008c4be41af8d320e1c8c84187830607120bfc2a10bc505ae2b88bea82b72fd47d98bf882a72e9c5f5873f19e9051e2518a94804707740b5815302b60c34011820b0ae201240a385930f861f2c394878d0d3e44620b5d1210682056c18680f10726008c10585710092051c2c987c30e5209dc0b591c482a70d0c0ad830d0046012452a830d0046051c1f5815301e105ae34c83a082b7077418680230416051c0ad816b07d215c413f859302f21f0c3e587290f1a1a7c8c181450e1d05ae1868023028e0fa40788393041609fc0bc834307420b4c34c91c515b5056e890815b0ac21a341ea830d0046051c1f480f10726082c13f816902d60bfc8888d2706c105ae2b885930f861ca41f4827f02f243643c9898882b715841868023028e0fa410590d904fe05e4169895282af2ce47bd869e828738b44c440898f823de459c8ba68047008c0448575004603c41c9835105a60d0c1d085610d32164c3e08f790fe21d245878b3915b5049e3598afc8047008c09385610286008c078839306a20d0c1d091c70d32164c14587c31c5a2a720a1c0f1028629fc36d853c824f03c4093839306a20b4c1a183a10d3215842ba859305161f043e18f790e521e4c5df8b39184d001636785df07be0f2c2b085750b261f0c0f8800480a3193402891e6824f1584078812707da054e1c983a10d32112a093c3430ac203c4093814387aa0e2c34340338ac2177c1ef803303de0a72093c5750b261f0c394831e8113008c52640818962020203ec0bf017a292a02cc1790cf5008e07881c907fa01640f08181014a0e4c0ad807d038e008c12d832322d901f607883fd03c206048d88393014a0b641778fbb01de054c080819d0a6206bc87782e9024e36247358f031e3243b4791405981e201641c98089028601f4366414380b2050c84a40898d0602220a1c05901e20e4c06a82b3056e092203ec1b10fad016607883d500fa0bfc0c1837b030e2dec806825b0452008c02c407d81e216241c9868d02ae0e3c03e814302d63c342828751134d050e85084b480fb) (ReplayFast.packedGroup 6 0x24e00e801b0db6001406b8023012601443938f79189a077c5f783e907ea2cb2047c3ed07d22cd203ac55f00e9007600280d7004615841e2808f003a15d41ef85df03be1cd47bc87290f0a16647ab8fd7081a03243c9869f04ca25ec4b583f506223d044d640c9803a15d400280d707be077c7bc87851fae0dac39a87290b3205143e085df011e008c4a88d4109fe25744a980c9035100760478005003603ec00d8a4d011e001400d801d200a0a4c4a3408f800a023c06b8561073d023e047801b000a033454a8cf714b1033600d80ed149a0fd400d80990ac20e24087814705c203343c387291a821e4c54b812d151503360a384ff151a19ac53a408b894e022a002c01b000a0384066801b000a039c2ef89a704c60fd44b640e781a2251c03e8de6819b006c00280cd01c310ac36d85610b2a037e3e180298e5200a2066c00501a2006c06685df134e256c0618de6819b15841c4894700fa3d5c39487c302121652017c5610b2a1f0c3e587290f1a16640178f56800b0014073801b019a008c5f786cf15020fb457083cb165a2f7c5b888d9069e093c06187270e5a1de47bc87f102aa1d6417d82fd189a1d248be827501c2037c2fe863d03fd039e073800581f20012073c12f000a006c2958d8d06661a641c680f3207e158407380f5021a16542508204821b1f043e587f10f1a450c27f810c81cf158414580e6825f001406682e1244a0974097413389462df2097c64d0a5646342a78547092a472c32f40cd988e0332096c4b1014e34d41999099104d033600282e10199043e2ca87c30f961e343948f570b321e4c0178a9c820f290c3c98a64819b15b42958d8d1f561a2c091833304963f041d483ad019a12f488b40f5842e15d401181d7158d039e8e38a5503ae297a047c01b149900160028be9000a024c2ba8561011d024e00d80231506175c39487c30db62422047c5930f861ca401185d2800b0014049808e80670f1427f80330f09024e1e2856107be15d4380827f0b260dac0b487c30e52074c0a281b880b30db402c408f80361584049808f153e350439480f50f0e094452c408f821e350439487870f8632ac0478d410e521e1c3e184ff0c8232ac5568a7b05b2105a002c01b0046158400280e70aea164c3e1872900a1039e53180730e521f0c2918641150901460288ae31a822b0a028c79305322f840a88b6e800b158407385750b261f0c3e587290f1a00141e084ff203e0b0c0838d4100a204b41a98ad4825b075c3c98b42820f00141ef85610aea0f0444e901f0b261f2c3c684ff0f861ca43c18d4103a60754188810715aa2c2c1c184271571041e3c9826518461b3c1d340058aea0f7c011800502fa2b1c16181d700a2085a002c5610aea164c3e1872900460f140ea8255103a2b1c3c98005171d039e2b0801b0126039c2b0801b020e043e0878a970b261f2c398810b8f26293a083cd410e521f0c3208cab0a462ab2049c023148629940498cf7042e03d61708051a44a0eb402840ef8e520f040ea81d30f2600bc61140e7949a039c3e187cb0e521e346a084ff0d3e29dc9218a5a81cf164c29180f28133008c5334093804615845218a6d0ae61c4c1f081d7037a455c10b8a610c76468a039cd4115050156052812c809b474c5d240379b760c7470c401b803603e40264029869e2f7a00dc3b5009a00a400d8333007100a6014803700aa129c57a40378036034401b80730052006c02680930f261c9c3f8873d0ea20ac44c540938036269a039c029003611ba014d17300e615c400d80930ac2006c02680230a56039c1e48099005204e409f8c7f15a20b240088ab48133158404c895481cf15845618099836e140a049c5610046258457e8acd011704dc2ca4073a2e615c48d585610036008c03985950f861f2c394878d054a1e4c14c91dd005e26b2039d1ab0ac225ec4bc80c3235207da02ac01b12b500be1e386cf07c2042c79382688053008c56f81391585006e00d87d7212a039c04580990802161c67c804d0736024a00dc04d0a5601540c3801b005244941998baa8053013402a801b005e14ac0c3810715ad006e026852b030e01545698055003613cc026852b030e00bc014804900e644940a94073a1062c6a017c04d0a56061c011802f00e633dc5db4073963a030c7d58de703da45b200dc055009a14ac00d8187177e420c5d78cf715b50156026805500e603bc07a9083020e2b9207ac57301ea0f9c026852b09fe1e143f881b70dbd03be02a80730ae603d41f3804d01de00bc097873f0fea1b7c34c852b1b1904be264810704222cc2077c56107ce15cc1b681ef02ce47443a581bd01762d142ca80ef014a04ba083c26d236103d602480f5020d01ce02a804d0a5607240998073161d04ce0268055026644941998bf882670154011813307b60db43a58c2701ea056c5a440738b0a46c40c284bb0a1e40942b683a900e61562099c04901ea2e8202ac055052e01240c0873d0ff61e340c784ff0265063e0c0873d0fea1b3c02a829700920be41f1906483032c1402a8297009244945f78ce50559056e1b683210559015600d873d0ff61e3402a84ff045e015417c873d0fee1dd434e83e7009a15c41fe81e101de02940b4818106920d2c1b582150126096c16c82b880ab0134014804880370134295815b00aa006c0c38b268037)) (q (ReplayFast.packedGroup 6 0x16c2dd80648033009400c40898112009404488e70a46029c79e85490a8e070c1c040a7806603b4044852311ce0e041cd916d0d961b34801800b233102260198057009a1bbc61380ed17422d6c043830302aa022458784d903b630dc17884a10c210226162824f05120bcc665405787ea00cc02b80510535006650d801917c5015e01980ed00ae01445c94057806605cc067835300a22fac2278b4d18322c041828bc280a30a1c16083b1075204341d2909f0c0901365f58033a2420144078803300a2015c3778cdb0d1a0e4c66b804c80af336c34680f10726335c6058571183a029c582405180a21bbc01980a9146a015c34590a10066015c2b68fab0d160e3429580891b19015e02886ef006615c402b80c7094202a43538a3a818f076c2b081610ae202a45168a3b140a278c89584b702a21ca4398805d0f8616442468c9d0a89015e02b84b1094200cc02886ef0ac215c4063859105da330c1eb91470c6e1f0c33f87291eae02ec14882590cbe22ec1c0405780660144377805703b615c40638c0b09463072063c5610b221f0c3e587290f1a16642d780c7171e029c56640c78ac218440778b0a81031c9c39587290f021eb43e1808080a301440df40a78ac21d5a028c0510d164284028852b1b1a3eac1c6868b0ada00cc044c4f3222e12f426b8380810314e42c840518262014202bc0a700ae343a028c5610ae201448a386730dd616443e187290f5616fc5f484b71a8213342188b6e80a315c402887290f861bac2c8405d82a2382c8954033806601740ec80f109e60fd40678353015206fc0ca89ed141605e459c8cb10e6a1ca404089fd0f26274a040cb3902f20f04021836d05f2039a02ec03300ba0d0c1fa80cf06a602a409280811386403c4de89c7137e0f6c41e408181f20d4c06783f508821a643eb8169141602044f589ef066a2742040c91b0f1e0b143b98ff713b901760df803386860fd406780f906a6017401983df0ac202240638217170e2b1c06682c5059a0202063c0c7176e2b4c58f8bc1225600f425b81510e5612446fe40c796720db48698f791696031c57f40898ae2164448287c302f21ca45b18d41178100ce2b0803302661baa02ec0f90ac20d4c06783f5068615c402e808901be16440ad8081149a2a5452c844d06d620f206fc7c30e521664083815102162a5a044c35307ea0c6202ec0cf026601362b085710dd600a2019c57101121642017c7c10f863de43948b39009900a606f859080430e14365401d80aa285a008d12100aa011c50b801d07ea015401280471462048c02a80f1003a004402383530042085c4e9815713ed008602a8011003a0d4c2ba80470782008402c8a08804300442ba83c100b2048c00e804700aa0d4c4f38cf713a9007600e8055008e28d200ec055008e285c02a8047144e00a4170801100aa03c40128047003a280467989f7025600844e9401d85c2004414b8055004a011c00e8033141e04ac01089de803b0f04170855f00220fb42ba8055020233cc00e812b0abe011c017812d14160ac4517402f8b52035c017402980aa011c51a80550022011c0918029142a01744eb4029802201542b08123008e05fc07882170052274a091c2ed02f9004602a80471392172c02a804713920154023801105da0b840bf8124802301540238181002203c44ff40118aae01540238a1700aa058c0238a35027e0044505402f804a011c11385610b2a1f0c3e587290f1a350427f827902461e4c0178a2c8247048c4ee418180aa011c092817d02ff01540238243079205fc02385610f0e1ca413e81d482ff285c023869f13b505f631b8055004a162426c86690a663c4a0b3c48b1919058e01280471461049607a8049138101560028125000a04ac02a41338736020202ac0f300aa04c6053814b00af43a48b6405580aa015c2ba8561000a1bac2ca87c10f863de43d580f317be2f5c5f484310c222dc41e980ed096e2ce417a84cf06362e9a079c4d90009015602b800500aa12840ed40558ac215d42ca87c30e523d5c05d884b058643c406b8054819b04cc5c3405780ae0b940024057800a04ac02b40818102335a02bc057016b033c0024081814e052c098808080af015c100800480af02d402b80a5000a18dc33484d903820e0481d816317ad015e00280cd00ae299a066c00509b218dc33481c1033a04040528f1d1dee362407980cd0a6903ce2b087c30f961ca43c68f571a8213fc24b8bb8816b001426c86371e7a19a42a384f11d8203cc0ad8a67016a2a020adca9509462a3205ac0b5078a15842ca8d9d0f821f0c3e587290f1a16646a0840b14b62aa40a9c31102a505561ec80b52362107a0a9c3eb0d9e1b820a3c101039505161e48808826f05fc4d7412fa2f618fa066c491019904b600c8746811f0f7c047410f8d26007a01ac1c90069043635184c08213085c58c40f5861a0632076c30d0415021e0ce8086808f067402340a9833a02a2073c3e30501039623a823081c3149411540cd806210ca02bc0570091032625391a881270f242ae8151012500168b98004812715d4180859280bb15d42af853c803715cc00d402987be0f0c213401d8d9e0f7c32084b70f821e04213839f22ae0a2c13f8487091201742fe80e480370f8444e4005800a03e4049400580360074540800501ae2fbc62680290e69) (ReplayFast.packedGroup 6 0x2662021c019002100be00c802e806b006400289c8805f083c14f402981ba25f200ccf89003202540538ec9005200bc01a80430dde03c434683b907260d443158cd7007215c403880db15fa2c2c1298af280e3006404a80430dde029c05180f10d1a0e4c66b85c71f120d440444043814e00a40178035012a021c7648f890d1a0ee4315807101b62b7c0218ae915c60e4c2b98cd704a62b72038c0a70d1a028c04a8f8901e20e4c1a88cd7237206240384035a28e18dc01a82d5064900be04a80a7010e028c0178f8900320afc06686ef153a336c1a884a701122952066c02f1f1202540538087057e028c00c8a7f19b60d442538089148d00a605380a3012a00bc014804901da15c406686ef153a336c253807114a9033605380ed0ae200a402480a3005e3e2453f8cdb094e01c452340a7812a0362051c0951f12035204ac343005200bc04a8a668113029c01c402f9f12028c017808901b203c41c9868d19ae062437785088113028c7c4801901ce336c1698ec901e202241a8839300720e8434c80de805f028c2ba8f890032033407780f119b60b4c1dc8351072603442b0803901ee036c6e98dd90cb63744203802f0b2103de2ba807081df028c06ccf8900522e5c3778b70819b028c7c4801901ce336c1698ec90f6e3ff40438089019a0f941a880d90071039e7c48029003225e4377898281470d0c051802907ea03e410b844702b2157c2ae8b8881470d0c05140df87ca006459c81790e6a342c39480f681b315d42c889050f8605e40a140a3805200644be409580520772046c385055d010e09580948053010c0518029010e1a440df4043808604ac01480a301b2023457040db80321edc06d86ef024d036e05f8ade81b3037c2b980290146036c03880d881bf036400c80290146036c5f782cb236e1ca43c38033014e00e44738bc681b700642c640d98052028c06ac0190a31031e2b885731479028e6a78042809b22cc59740438032010c0508029009a1bbc8a38f3d0ce615b44598c2e809b006402180a11f12451c79e86730ada22cc5f440438052028c377804d0086021c4fa4043809a028c3778029008645ec7c481150ac2469c394878700662c9c00c88e7169200e425380a680670db401940a78ae201c2051cf89009a2cb204ac9d70dde278a046c6ef160901762158590809b3e24014804d0dde0174046808713ad02361278043058e0f1c7c4805d009a0fac37786cf061a15848d380bd02261cbc396830f0c560be43ac827506260c547d581611cce39641c286c1140e3c145d4405d809a1bbc7c48ae1049e010c16383c7009a0fac37786cf0ac2469c05e81130e5e1cb431582f90eb209d418a8f8900323eac5f48ba711660172026c04d008600a47c4812f0ac22fbc28981f914690136014804d160901764738038809b0064068824f033a010c0148f89025e15848d380bd02261ca431587871f5601341ee836918c20c3a026c0bd049e0f1c2b091a70e5a1d6413a81fd03d61c740148be70de62fd425387ff1006013408c871101b2036c0468453086212e402e4081a116076c25a828323da0a541ca40438052021c0218081019a031c00c85610792035404a8d4102a21c9c39587290f5a1f0c05186cf0dde15cc4ca80a70072028447387b70112035e127876e814f12dc4068590814700a40218081010e03340638019135a267405180a70072028447387b7227a343404440a7803200a44d680d5012a350439487c30e561eb40a885610ae212dc4598591099e19cc2489147014e1eda06ac0290792021c066801909b23eac1c687b70c56022412780a70d9e1bbc3b787270549029e4d6803d1339020601480870032420c1da8025126624e449b89b10d9e15cc25b8937061a158401d808123c902961c380630d95010e0148087014e033406380190c5e461c021803901420ccc47387b7012a02246a080a50e4d033600c892f0dde24e2063c01902ed029606883c9049e02943b7816d18c1010e01480190ac2031c04a8d4102a212dc459804321a61cac398867301121eb41c38cd70b8e1b3c37785450a722652063c029003213641c6852b0112363459c86990e6a340c39482a4814f00a4043801922e624d2052c6cf07d20f240528d410e4e262c3b7824f12b502964c6895d0b9e03da04ac01913321bbc4dc408980322644377898480cb390471284f51c7d013620884d4808715c424040299f12010c00c8051019e10ac2b0816b0051010e0268557008600644b68019009a033c2ab8353008617ac4c5895b060a269a02bc67311650136021801900a20fd40678353007225b44c589470472256a021c01900a200e41a980cf07ea010c22080d50d3218ec026844d163e2adc5a0836d198101362b8804d15a62edc2538070809b0b241b6803312361e1c0b48729044a035c1558cbb15e9010e00c805100720d4c06783f50086296458f8271156d010e00c805100720d4c07c80cf0592010c53a8ad312622eda021c57106da010c0198425152a1e2c253819280670f0469f4019a242015c00c86ef009a00cc0128351172d00ce02b80190dde00cc619404d811201340328024809b0c3402b8089010e04ac00c86ef00660c0c1c0839b22da0e0c04a80a504421e645e88fbb02960db46c58c12803300cc00c8089009a01962918381073645b411087f309a6))) (q (q (ReplayFast.packedGroup 6 0x3a120a9c2eb1aee0694721414f85f205247fd401f833a3fb2002c005003d052e0028fe282870014634413f800a12aa09dc005131d04e6002899a826f00144d54133800a1bc2098c005164904b60028b68824f00145de4125800a2eb2091c00517a5048600289b6823300146104115800a28e2089c0051795043e0028b54821b001461c410b800a2a42083c00514f103de0028a8681eb00144a540f3800a2f92078c00517b503be0028aca81db00145c640e7800a260206fc0051405036e0028b9a81b300145bb40d5800a257a066c00515b1032e0028afa8193001457340c7800a2c2205dc005166502d60028bfa8167001461440a9800a26ea053c00516b9028e0028b108143001460a4099800a300204ac0051705024e0028b3c8117001457840899cbe398c22d8e5c810f39c403cce8508ae39fa03acdb51cae394c72f887f1cc501ce059811b1fd101c62678459034d01be2b5859e80bb0f147dc8d0680b300144cd898f06da2602018c0310bb215a2009c005002501260248057800a31ba02ac0050e8101360028c08809300144cd895f058a25ca023ccd70969010e002825e806b00145ca4029800a2c0a012c0051789008e0028aa2803b001406e8b4e80370b241ee8c4b1879006600289b280232fb4002c019000a336c011400580320044014801b000a016401281c700390096002897c803b00145b8401b803a2e5c002c0430036420c00280490ae6006401a85610b261f043e187cb0fe21ca43c684c5004a46bc09c8047011213fc4ea40478032028439e8a08804b24bc27f892c800b006c8418005009215cc00c80250ac2164c3e18729098a135409d8047235e2762023c5610ae600642c987c30e52479426a84c50f961e343c183c90d9e249c49783e1093e34bc1888265074d00960248573004a00642b080470b25001600c800507ae006c2b6868b1c6a0e1c29582a30c62018c3644049806a02a402b4035804a00640028561006a1904023c7c30e52135405d83cc8037158400c8047004a01242b985930f821f0c3e587f10e521e3402a873d009a0f041f0828b003610348ab8699058618ec02e812b000a09e202ec36b02420092026c561003201242b985930f861ca4026805480b304ac01240558032011c01a80a1048101362b08019009215cc2c987c30e521f043f880470e7a013402a8059125a04e4504405987a200941f88019059e001202ac09500e101360248025009a0b5c888404d8ac200642b985930f861ca4038806f0115012600e8019008e015c01a80730ac215c42c987c30e52321c60e40299a9e009600e8087004a00a44f680358032001402a80a0805300a4012805913d900a601289ed00520064079402980320134014800500ba00942b08035009201d431b83e1006a01241e0857100323a548ab82c305bd01d600c8139165501760128035009200740378b56809b009401a804900de27ba014c025006a012400c801100de25ba012c01d010e013401a80490032009403a805c804b00a48418035009201d4021802480eb00640028029093a00d2012c93700de00944d84029809a00d4024801900ea00a402ec139144d00a60268035009201e400c8005006a0124014878b0f06040402e80a080f300642734075806a01240498079006a0124026801900aa158400280a10ae601d4037859509b204da049ca17003201544cb408b803204e45f040818306187203cc01900220094499892f136233dc037892709b224da03ac3c107d61f043e187cb0e521e348f2840d02a6102a037c01900dd013600e8087006a012400c801100ae0014050804d09b20f041ee85710ac20064008807305923a52039c01d003226e4037c8f71a81013601a8049009a015e2b08019003a00440128a2d1272031c045404d8032004401a8049000a02842b88057009a01661da803480af00741da899c809b006400e801122a22f9c2b080c909a900d600c8011009a296401a804d00ae03d402c8019008e271c09c89c080b302a449240578032001426c804d0032001401a83eb0142015c02e8cdb00320014171801d0b12020402c8a65035a298a02ec0190c8101663e187cb0e521e3403982c920f1015e0508cdb09b224fc4a48057228d00d601a804d809a420c00c8059000a011c0688de7027624cc2ef8a1480b31364026c019008e013407a805900ba01bc00c8047042e04e44f5405d926e024c495404d804a007400c8589000a02841eb863700ea017410b80810da619cc2ef804c80bb00640028561004a15d400e858910223de43e085df0102017203ac075042e024c4b74075803200140508561004a01d41f4801923ee09fc22591571e2613d415385311e0601ec76740758032001400e89b90126336c4c1406f8032011c08790d880b30064023801d145a27d403a8938806b0074552402f8e52321a014c3c10195007600c802f003a077400c801107ea007410b8019019e03ec71d8029013100be011814f01e1007600c8047003a0064017801101c500be00e8019000a01e431a85570dda11da00ec0190022007410480a3005e4654037916f0072016401a40a3803202d2049c019012501662b883c1003201642ef892c803b082400c801d04120064051806f000a285a051c0fb0c02265a04acc871749009600c802505c60012044c019000a46bc4eb40718b62) (ReplayFast.packedGroup 6 0x24f42bc805112b2265c31086b680a3023c0978105031d010e00281612039005628f8014806b44dc843401b831a482a00ac59b0d761b041b18365117618940a04007870a196432a83b91f56444401a8013005e3cf42a383d702c2001400c809d003e19fc34484b50046010c23d86bb00a20a44003805f0492005408882eb0b8205ec00d8e2303463592028c6270be9001e1eb80070491010e365901d00c60d5c1ae8ca4806b004c00f8689096a196400c809d2222008c1c38531014a1b2c313803507ae02ac048904a806b0064024802901a2380a00fc6551f560ee432c919d228e42740098011005e0e1c66b801e805f034400c8029000a05846da80550292029a012c3a907563f7a011c6890459007e84e80130969007608080d118da053463240178916189415e4011802e0044002401b803a008a008c02f003e0e6c8b9810100a20044068801520160f5c31b812b02020b9c1dd80430806006c103824904ae16847de401b85ce0eec04f80ab04ae12d41de830b0b921982008c10100220b9c1e680fb18da32fc6c04011a2e601440218025003600441b6803480a3010c0808051019e009401483f501f636a400e803500220db408340518202033c068402982020142012c10101a201446e9401b80860404083812300b2006c16d8054803f00bc1da8011003e0ed4021839b1e5200940938179023205f41ed87bd0e5219cc3c391470e3e032a012c01f07363ca464387290f0e015c01283db06da1ef438f8673228e00a202bc11307b60db4019871f0592031c095810e803f010c01a4017802e3e24009801f027604e407a837100ae336c05b80d1018628fa02bc013033a038c05486cf027204ec1ed837101ce0be402b83330242030402e4057802604e409d83db007205d434e805680bb05dc33c4057802604a42b38136803f015c7c480170086017405d801f01de04b41b883db0ec603b200fc0bb003e041c06680bd028a052c2ab8142803f02ec1b9804304ce007a05dc19d0086004c06480d9078e066405e8149039e1c9c16d80d101ad017602e82e70175017602180d3025a0dc41ed805d09b2036a069c04305ce067426c839c80af3e2400b82c300ae02ec16480d501a6069206ac04302560602069c3db0c6e0f5c06981fb01a9034e17c83db0c6e0f5c07440bb8c6e0f5c021812501b20dbc17c80d301760f8c06a81fb01d30a34126876924920ca206ac2f906de0f243be8cd302b1034e14280f303f603aa02bc04300ae016405382f901a603dc0648557078e02f40a4819f0169034e02182cb003d029e06c82cb01dd016609282cb019901560688dd100a302fc06180ca805f004c00c40179f12005a00dc13b024e04c40968c55005e1cd200bc013004a014400b812b0036016400f8055016a036465e8149078e02f47ea405580360dc402a82b505961e143c3815f1ef21ca401c8cbd066604d4086401f803e03ba02cc3e5027202a406a80e700b21b3c65e82f904ce0524069401b9d92010c09c80a901d2048200bc3e5002e336c7648043009204e4090837100b9005e02883e5002e0ccc00d80d901ce036c1b8818100b9006e0ce816102de07640a48e431a423884053857b240d005e0b783e5033a076401c81950aaa1cdc3ba80f91c46442c00b815d1c86052406c810901ce0dc41e2801a81f3029c0b2810901ba039a053c0a901ba029a028c16f033a076407c834300a205840ca8e430353052401a41a5825604c20cfc3e702b21b3c40c81ce8333052405e8e571eee374203cc079118505ce0b9846108b63aaa0c9c17102ea29d20c8c195020629c4721418f9a4a3132061c0bd018604da0c6c261017a316a0c2ce81030a3a1a0c4c4391c35061e79b8f2f1e65061622b8e7282ab05540c28f6d08aa3d6a0c2c45b08ae3d4a0aacf611e9611847b2407982aa01e473881a11d5901e622b846100f206847584183830602ec1f580b483070f841ee80a68303042416480d881af049405d80c918c2035a0bfc977094a2d820bec17d0aca04620bec3c51976074c0768151023105e607980ed06da049a0bbd24901a901be2be851f00dd056e0ad819119fa10520b9ceb51d661154757416b9ada35c42308d7282d3307c5dc869d1845058e7308d83033e3a7a0adc19102b6118c22a8d9e82b7365c22e8f48809f44e428f856b0976013a0a2c3c509d503061b682f9028a15946898685006502de0218162809f07cc027401f818200a480c8149003e292405b851f0a4a294452784b70aca350439587ad099e10c452540b7803e455449d80d100fa376a00fd019003e01c6292879e803f0c340ce816115fe052480c85651a821c9c3958f790f6203f43d680b702b60664730851f02d2007c2bc8171096e01c427c401f861a3e241c28ae506e6007a0b4caf30b3a2bba05bc56502de02da0adc19d1cc2147c0ca906315ad03060ad816902d616042b580c10b4a05cc0bc837302ed05e6259895482ef05240ce817682e70304292852d029206740b9837302ef02e472c417395ba2b8c21d8ade817316042b5851f0d820e1471e909d0752079c64680b9234105ae0b481490026035406580d1100905a60ad830d033a0584292802882b70524186819d1cc205840d9815b02c7004c06a415b8202032c068888082b305247d8814e82af0fa406e83751879055675a8f430342)) (q (ReplayFast.packedGroup 6 0x4c00885a7000e1974009801100de005c8ad91390a5a149400e80210046058400c801500f6419c7e3800b048d008e010801300221494003865d0c56198c16d8f89002e44e4008915b01a200ec07d801f1481008600981bb0021007e0028149000a00b41b885c2803b004c00885250a5a001c21b8fd30bce427200cc16101a200140ca8a710206006c6d9401780260044259800704090056015808680270054319862d0026018c0038385011a1b2c33f901900b6088c309852706cd004e3a98013002a18dc319862d00c618ac1a9800701a2006401480011bc2379c36e8133014602cc05a87fd007a124a00ac01d002e0b9c00a401d800e004c259865c802f007c36b856b002e008434480070cba3eac169801d2022029200fc017003e008434483ab07520e14013806319cd0076068801900520072010c0070cba03447d582d3213a0064014801d070e011a00ec1610039005e003865d002a005c13786d1075a2baa00bc0070cba00842b584b5004215ac00b4021800e197401084b5002f008c2988016804700640148dca8043001c36b83ad0c5215441d483ab0cba00547d582d3095a168c1c285bb086e170428f852f0d7611241b1823502c2034422f8103003636d200fc67f060e15243684015800e197a007c6290aa2168a003c00f00221d4c003801f0cca0b9c16d800f0026004401088e70072005429882c31f560b4c1a9863b005e1a2435d8437210e0b0c31d8023004a020411a815a805f004c4738039070e14c436886d30d8a151c1d4850b1f16008a012c183012a0284078808b01320de40494023803200a40688dd71bb2377422d808b0126055c0854021803e001c2f6800f003e005e00882d31f56005c0b08013003203440148db4803f003c00886330c5a018c00f8fc106b2182c012401f803e003c0088657222218cc31680630c6e004c00383870d8a19fc011801901a200a406288e3009237fc7048e051be238046fd806708b60cf200fc00f0022195c888863705a6004c0174015801e001c00a8011070a1b2c358913f0fc2013200ac00f00221c640038015070a11f200ecdb5002f06a406f815102290056304800f00221c64003801500421ac403b8422802b003c00883850d99003e00385a70ad6005436a83ad077e0ea4292852d213a3f4c32b862d0c6614bc89c8161000a06d4003806f22b6023400e8069022e003c0ad8031002e007c01c80d102ea00cc03c86bf02aa13d473f8e11028e00ea019c17f029200ae01a8e8308aa39d200fc52d022e056c03f852f0a4a05840029129006601e400f8beb17862e4c1b8802a806b116c01a403381361afc11b83090f220ae2018c19500a601aa00bc1730085003e2968015213a195c003806f003a045c31980690c960a5c316808d0ad61b541d783ad075214947e9852f2272058400281b522b6040c01f8017057200240078073047a01d200bd0ff043e00c40ca8c3f032e160400b8097061100c67248e4f1ca2393409f8e1e803b005484e86330c5a02342b586d507520eac292852d1fa6195c297913902c200140da800700de456c00e803302b6040c01f800f0c16238c18b8652801f056c122800921521afc00780371c92393c7258e510062391a01fcbb114e205d40298038806f35bc6b38d6b06b635d2019c07b0f4e0914005c00b215100b65898ac116c200f45af402b89de05240d5872301fa1ca43b58789039e242c0a7803304d62bda00ed15b002a427432b91390c6618b40468ce90012047411e852f0a4a058400281b50a5a001c037803f003a040c5d885ef0be600ac029819514e239247288db318a23912015c039003601ac0ba8db2803b14b4297802b041a00fc003806f210e15ac00a86d50752149484e8fd30cae06d48ad913900d633a400486bf023a17bc2f9801d0b0207a200ec03902c2001400e801f005a00ec03280b11b7500ae01f800700de14b4843807f0ad6005436a83bf0a4a42747e986570c6614bc89c8161000a06d48ad8053039a026c0ca8ce9042600241f7836b0d7e04747d381550bde17cc028801f116203fc01585db0fa23f2410190eb006d014621e8beb03561c8c39484ef121605a201fc00700de14b48438525002a42747e986570a5e44e40b0800522b615ac068811b0202014c0e6905f007e06440ca8ce9207e17bc05785f3005a10f4044402d82aa007c4588065005a010e75a8ead08ae3ac2016c17109ea1f7c795401f832605ca00ac5250a5e14b4003806f227215ac34486bb0d82421c00a865702c21eec36b83ab0752007c1798039005a08d47ec836302aa01ac002807902e613d40ba817f02923a0c01ac4611cdd00b621b815a803f10dc2b586570dae0efc84381030f7605848ad800505e600e400d80d1039e37046dd8dc51b7236fc6db872b09ea124421680fd034e020c4cf4015800e19fc34486c122b644e4016866511760022003c6590caa0ee47d5801f0d12008c00380110966456c2568061086e006c00a851f0d82421c22f8ce91e11005632a8007002212cc8ad84ad00c2006c2b58fab003e1a2421b80230772196401a8d9519d23c241cd800502c2061401d80bf0315001e00f867f0d12008c32a8fab0772196431d911106a6001c2b584b322b612b436b8061086e0eac1d483af003600d400a8187070a1b2c78486990d620d7c01c80430676) (ReplayFast.packedGroup 5 0x107360014009801100e2000429786cd0d1210dc2b591370d9644fc8c4915b1b96181c00d40019f12004c008915b227215ac0038003213a1b5480b80050002013c07085251b1a445c32d84bd097e135c00484ed027a0574020824480131e6443b40058026406400840018026004489c8017001200ec8ad8003000a062c05f909d0c5a18cc0688001086e040c00586bf065644fc0c4400b8026004489c8003000a00240c580170076040c042909d0c6610dc8ad80bf000e15ac36a901701a21b0c0058d631aba357c6ad8d6109961b74617400b8026004428f9139002e002401d915b000600140c580bf0ad61b541d683a901a20004003806b047e08dc33182bb0b36006407d8da91b92012c6f040098026004489c8161000e15ac00186d5202e0eb41df83a9213a18cc002800106d6005c8ad80090a5a147c35f84370016003c32d80b9032a003411b814d05760052006c0d1001a35a4042816d003a1194731401d9cf239ec36e8e7c801f198c11f816b001e39c42338e74801f11942318e84801b36dc6df84651aad002e008915b01a2001400d803f0832370c6e38dc50dba303a004c0130022000c84e862d0c661b0c1958009086e44c402284ad0bca31e2004c0130022000c84e86330c5a44e400086c306560584003856b0daa0efc002836b001212b40fa819a8013004489f8185007e106460240038026004489c8001002e456c003868b0d8205840018233046e197c0cd8fd3207603446ca8103003636f2001c013002215ac00086c10cfe1a24003800300b6009c36b83ad001d000e0098011000e000435e856b0d82184c6d58013002215ac00086c122721a2c0b0913720320654833816300090006005801f0026004400284ad002e456c89c856b02c2008400080230a3e166c012862b0c6618b432d800300520074004822100da016c056867f001a1b1424580968053065461f83fd02cd009600f80210002001c24c4023803e008400080070932002c00980110d9a1b2c3f9913922b6196c02d860f1e110086005801300221eec32d841a803f004c008868b0a4a1b32000c0010026004489c8161002600442c081c90016001425680170ad644dc2d18019003a30fc62783a90dae1b5431681d0803b0bac1688152803301ac10681e28003004c008800b000a12b400b915b227215ac003913700e200e40ca816100320084833901d01ca007408f865f001218ac675801f0002397427a8e4280430bac0a9835502ea05c41b98a60803b00640b0819501f6034400282350476419c08f80150076007c0d08dc91c463a4c03e827301ba2ada00ace551c86388438b8e648017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29743 : (runProg 6 (evenMask 217) (s29743,get4 s29743 0) p29743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h14 h16 h39 h44 h56 h80 h84 h102 h103 h120 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3889,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z906 u20 20),Z4985,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1595 93),(R Z5756 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),Z6974,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z148,(R (R Z4340 u39 39) u103 103),Z148,Z148⟩,⟨Z1125,(R (R Z5260 u39 39) u103 103),Z1125,Z1125⟩,⟨(R Z1868 u116 116),(R (R Z6110 u16 16) u80 80),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u124 Z2975 124),(R Z7258 u44 44),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z353,(R (R (R Z4592 u39 39) u102 102) u103 103),Z353,Z353⟩,⟨(R u93 Z1286 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2217,Z6414,Z2217,Z2217⟩,⟨Z3328,(R (R Z7459 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z543,Z4833,Z543,Z543⟩,⟨(R u124 Z1446 124),Z5611,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2412 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4019 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z969 84),(R (R Z5013 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5797 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2713 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z182,Z4417,Z182,Z182⟩,⟨Z1158,(R (R Z5286 u39 39) u103 103),Z1158,Z1158⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨(R u124 Z3026 124),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z385,Z4671,Z385,Z385⟩,⟨Z1330,Z5525,Z1330,Z1330⟩,⟨(R u124 Z2276 124),Z6498,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3432,(R (R Z7486 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z568,(R (R Z4860 u39 39) u103 103),Z568,Z568⟩,⟨(R u29 Z1472 29),Z5642,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2483 u80 80),(R Z6855 u128 128),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4086 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1036 84),Z5208,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨(R (R Z2811 u39 39) u56 56),Z7150,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z263,Z4467,Z263,Z263⟩,⟨Z1199,Z5431,Z1199,Z1199⟩,⟨(R u109 Z2121 109),(R Z6270 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3094 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4772,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R (R Z5551 u39 39) u102 102) u103 103),Z1376,Z1376⟩,⟨(R u45 Z2306 45),Z6594,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3489,(R Z7699 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z614 u80 80),Z4924,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5680 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),Z6912,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4223 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z5235,Z1095,Z1095⟩,⟨Z1830,(R (R Z6043 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u120 (R Z2889 u116 116) 120),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u120 (R Z2889 u116 116) 120),(R u120 (R Z2889 u116 116) 120)⟩⟩,⟨⟨Z317,Z4527,Z317,Z317⟩,⟨(R u120 Z1237 120),(R (R Z5456 u39 39) u103 103),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2179,(R (R Z6343 u16 16) u80 80),Z2179,Z2179⟩,⟨Z3235,(R (R Z7435 u16 16) u80 80),Z3235,Z3235⟩⟩,⟨⟨(R Z508 u78 78),Z4812,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1407,(R Z5589 u102 102),Z1407,Z1407⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6729,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3542,Z7774,Z3542,Z3542⟩⟩,⟨⟨(R Z771 u80 80),Z4961,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5718 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3990,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z922 84),(R Z4993 u102 102),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1627 u16 16),(R (R Z5763 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2613 113),Z6980,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z163,Z4352,Z163,Z163⟩,⟨Z1140,Z5267,Z1140,Z1140⟩,⟨(R u45 Z1880 45),Z6130,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7273 u44 44),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z359,(R Z4620 u102 102),Z359,Z359⟩,⟨(R u93 Z1299 93),Z5489,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2233,Z6434,Z2233,Z2233⟩,⟨Z3339,(R (R Z7465 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z548,(R Z4840 u102 102),Z548,Z548⟩,⟨(R u84 Z1450 84),(R Z5618 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2435,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2435,Z2435⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z4046,Z35,Z35⟩,⟨Z980,(R Z5022 u102 102),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5810 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2731 u125 125),(R (R Z7069 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u84 Z186 84),Z4427,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1169,Z5297,Z1169,Z1169⟩,⟨Z2048,(R Z6206 u44 44),Z2048,Z2048⟩,⟨(R u124 Z3031 124),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z395,Z4737,Z395,Z395⟩,⟨Z1350,Z5532,Z1350,Z1350⟩,⟨(R u124 Z2282 124),(R Z6542 u44 44),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3452,(R Z7533 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4869 u102 102),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),Z5656,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6886 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4091 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1040 84) u116 116),Z5212,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1812 u103 103),Z5974,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2818 120),Z7176,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z285,(R (R Z4482 u39 39) u103 103),Z285,Z285⟩,⟨Z1209,Z5436,Z1209,Z1209⟩,⟨Z2136,(R (R Z6302 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u14 Z471 14),Z4777,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1383,(R Z5558 u102 102),Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R (R Z6630 u44 44) u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3496,(R Z7735 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4929 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5687,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2515 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4314,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1102,Z5240,Z1102,Z1102⟩,⟨Z1845,Z6058,Z1845,Z1845⟩,⟨(R u113 Z2921 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z329,Z4550,Z329,Z329⟩,⟨Z1241,Z5463,Z1241,Z1241⟩,⟨Z2184,Z6354,Z2184,Z2184⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7442 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z512,Z4816,Z512,Z512⟩,⟨Z1411,Z5593,Z1411,Z1411⟩,⟨(R u109 Z2356 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3563,(R Z7798 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z776,Z4968,Z776,Z776⟩,⟨(R u29 Z1567 29),(R (R Z5725 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),Z6946,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,Z4997,Z927,Z927⟩,⟨(R Z1632 u16 16),Z5774,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2617 113),Z7001,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z167 u20 20),Z4374,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1145,Z5272,Z1145,Z1145⟩,⟨Z1936,(R Z6146 u116 116),Z1936,Z1936⟩,⟨(R u124 Z2988 124),(R Z7286 u128 128),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z366,(R (R Z4627 u39 39) u103 103),Z366,Z366⟩,⟨Z1310,Z5502,Z1310,Z1310⟩,⟨Z2238,Z6458,Z2238,Z2238⟩,⟨Z3359,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z559,Z4848,Z559,Z559⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5625 u39 39) u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6839,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1018 84),(R (R Z5030 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1723,(R (R Z5823 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u126 Z2769 126),(R (R Z7073 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4436 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,Z5419,Z1181,Z1181⟩,⟨(R u120 Z2075 120),(R (R Z6235 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z3035 124),Z7362,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z402,Z4741,Z402,Z402⟩,⟨Z1357,Z5536,Z1357,Z1357⟩,⟨(R u124 Z2288 124),Z6562,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3458,Z7652,Z3458,Z3458⟩⟩,⟨⟨Z600,(R (R Z4877 u39 39) u103 103),Z600,Z600⟩,⟨(R u93 Z1489 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),Z6896,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),Z5216,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1817 u103 103),Z5998,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2831,(R Z7182 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4510,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1229,(R Z5445 u102 102),Z1229,Z1229⟩,⟨(R Z2159 u44 44),(R (R Z6310 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7423 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z478 14),Z4800,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1394,(R (R Z5565 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2319 109),(R Z6662 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3505,(R Z7742 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4952,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5697,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2521 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4326,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1113,Z5248,Z1113,Z1113⟩,⟨Z1851,(R Z6074 u44 44),Z1851,Z1851⟩,⟨(R Z2942 u125 125),Z7249,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z340,(R (R Z4559 u39 39) u103 103),Z340,Z340⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5468,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨Z2188,(R Z6374 u44 44),Z2188,Z2188⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z7446 u16 16) u44 44) u80 80),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z519,Z4820,Z519,Z519⟩,⟨Z1419,(R (R Z5600 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u45 Z2383 45),Z6756,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4973,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1581 93),Z5732,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),Z6959,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z959 u20 20),Z5005,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z5790 u39 39) u102 102) u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7013,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z178,(R Z4386 u102 102),Z178,Z178⟩,⟨Z1149,(R Z5279 u102 102),Z1149,Z1149⟩,⟨Z1946,Z6170,Z1946,Z1946⟩,⟨Z2999,(R (R Z7296 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4632 u39 39) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1322,Z5516,Z1322,Z1322⟩,⟨Z2269,Z6478,Z2269,Z2269⟩,⟨Z3390,(R (R (R (R Z7478 u16 16) u80 80) u116 116) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z563,Z4852,Z563,Z563⟩,⟨(R u124 Z1458 124),Z5632,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z6847 u128 128),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4079,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1026 84),Z5037,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1760 u102 102),Z5846,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 Z2778 126),(R (R Z7080 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4443,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1195,Z5424,Z1195,Z1195⟩,⟨(R u45 Z2090 45),Z6254,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3051,(R (R Z7402 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R u1 Z408 1),Z4750,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,(R (R Z5543 u39 39) u103 103),Z1364,Z1364⟩,⟨(R u45 Z2299 45),(R Z6578 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3464,Z7688,Z3464,Z3464⟩⟩,⟨⟨Z607,Z4888,Z607,Z607⟩,⟨(R u93 Z1494 93),(R Z5673 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),Z6908,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4210,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z6030,Z1822,Z1822⟩,⟨(R u120 Z2876 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z303,(R (R Z4521 u39 39) u103 103),Z303,Z303⟩,⟨(R u84 Z1233 84),Z5449,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2171,(R (R (R Z6326 u16 16) u80 80) u116 116),Z2171,Z2171⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7430 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z500,(R Z4804 u102 102),Z500,Z500⟩,⟨Z1403,Z5572,Z1403,Z1403⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6716 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3531,(R Z7749 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z724,(R Z4957 u102 102),Z724,Z724⟩,⟨Z1553,Z5710,Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4334 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1118,Z5253,Z1118,Z1118⟩,⟨Z1859,Z6094,Z1859,Z1859⟩,⟨(R (R Z2969 u60 60) u62 62),Z7253,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z349 u103 103),Z4568,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1255 29),(R Z5475 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2211 u44 44),Z6394,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3319,(R (R Z7453 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z531,Z4827,Z531,Z531⟩,⟨(R u84 Z1441 84),Z5607,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2395 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4980,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5742,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),Z6966,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3892,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z907 u20 20),Z4986,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1604,(R Z5760 u102 102),Z1604,Z1604⟩,⟨(R u49 Z2589 49),(R Z6975 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z152,Z4343,Z152,Z152⟩,⟨Z1133,Z5261,Z1133,Z1133⟩,⟨(R Z1869 u116 116),Z6114,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u124 Z2976 124),(R Z7259 u116 116),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z354,(R Z4595 u102 102),Z354,Z354⟩,⟨(R u93 Z1287 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2220,Z6418,Z2220,Z2220⟩,⟨Z3333,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z544,Z4837,Z544,Z544⟩,⟨(R u84 Z1447 84),Z5612,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2420 109),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4020 u39 39) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z971 84),Z5014,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5801 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u84 Z183 84),Z4418,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1160,(R (R Z5287 u39 39) u103 103),Z1160,Z1160⟩,⟨Z2041,Z6194,Z2041,Z2041⟩,⟨(R u124 Z3028 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z386,Z4672,Z386,Z386⟩,⟨Z1341,Z5526,Z1341,Z1341⟩,⟨(R u124 Z2278 124),Z6502,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3433,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z573,Z4862,Z573,Z573⟩,⟨(R u29 Z1474 29),Z5646,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6857 u116 116),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4087 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1037 84) u116 116),Z5209,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R Z1788 u39 39),Z5962,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2812 u39 39) u56 56),(R (R Z7173 u16 16) u80 80),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4468,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1201,Z5432,Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z6278,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R Z7414 u16 16) u80 80),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨Z455,Z4773,Z455,Z455⟩,⟨Z1380,(R Z5552 u102 102),Z1380,Z1380⟩,⟨(R u45 Z2307 45),(R Z6602 u44 44),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3491,(R Z7706 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z615,Z4925,Z615,Z615⟩,⟨(R u29 Z1502 29),(R (R Z5681 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),Z6913,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4224 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1096,Z5236,Z1096,Z1096⟩,⟨Z1831,Z6046,Z1831,Z1831⟩,⟨(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R (R Z7196 u16 16) u80 80) u116 116),(R (R u120 (R Z2891 u116 116) 120) u128 128),(R (R u120 (R Z2891 u116 116) 120) u128 128)⟩⟩,⟨⟨Z321,Z4528,Z321,Z321⟩,⟨(R u84 Z1238 84),Z5457,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2180,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2180,Z2180⟩,⟨Z3237,(R (R Z7436 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z509,Z4813,Z509,Z509⟩,⟨Z1408,(R (R Z5590 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2334 45),(R Z6730 u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3545,(R (R Z7776 u44 44) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z772 u80 80),Z4965,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5719 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z923 84),(R (R Z4994 u39 39) u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1629 u16 16),(R (R Z5767 u39 39) u103 103),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2614 113),Z6982,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4366,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1142,(R Z5268 u102 102),Z1142,Z1142⟩,⟨(R (R Z1920 u102 102) u103 103),Z6134,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7274 u44 44),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z360,(R (R Z4622 u39 39) u103 103),Z360,Z360⟩,⟨Z1304,Z5493,Z1304,Z1304⟩,⟨Z2235,Z6438,Z2235,Z2235⟩,⟨Z3351,(R (R Z7466 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z550,(R (R Z4841 u39 39) u103 103),Z550,Z550⟩,⟨Z1451,(R Z5619 u102 102),Z1451,Z1451⟩,⟨Z2443,Z6829,Z2443,Z2443⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4048,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,(R Z5023 u102 102),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5817 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,(R (R Z7070 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z187 84),Z4428,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1172,Z5298,Z1172,Z1172⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6210 u116 116),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u124 Z3032 124),Z7353,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z398,Z4738,Z398,Z398⟩,⟨Z1354,(R Z5533 u102 102),Z1354,Z1354⟩,⟨(R u124 Z2284 124),(R Z6546 u116 116),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3454,Z7597,Z3454,Z3454⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4871 u102 102),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z5657,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),Z6891,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4092 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z5213 u102 102),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R Z1813 u103 103),Z5978,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2820 120),Z7178,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4484 u39 39) u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1215,Z5438,Z1215,Z1215⟩,⟨Z2156,(R (R Z6303 u16 16) u80 80),Z2156,Z2156⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R Z7419 u16 16) u80 80),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u14 Z472 14),Z4779,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1386,(R (R Z5559 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u109 Z2315 109),(R Z6638 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3498,Z7739,Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4930,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5688,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2516 113),Z6922,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4316,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1107,Z5242,Z1107,Z1107⟩,⟨Z1846,Z6062,Z1846,Z1846⟩,⟨(R u113 Z2927 113),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z331,Z4551,Z331,Z331⟩,⟨(R u120 Z1242 120),(R Z5464 u102 102),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2185,Z6358,Z2185,Z2185⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z7443 u16 16) u80 80) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z513,(R Z4817 u102 102),Z513,Z513⟩,⟨Z1413,Z5597,Z1413,Z1413⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6751,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3564,(R Z7805 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4970 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5726 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2555 113),Z6950,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z5001,Z934,Z934⟩,⟨(R Z1653 u80 80),Z5778,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2626 u116 116),(R Z7002 u44 44),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u84 Z173 84),Z4378,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1146,Z5276,Z1146,Z1146⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨(R u126 Z2989 126),(R (R Z7293 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z369,(R (R Z4628 u39 39) u103 103),Z369,Z369⟩,⟨Z1315,Z5509,Z1315,Z1315⟩,⟨Z2239,Z6462,Z2239,Z2239⟩,⟨Z3375,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z560,Z4849,Z560,Z560⟩,⟨(R u124 Z1455 124),(R (R Z5626 u39 39) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6840,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4066,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1020 84),(R (R Z5031 u39 39) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1735,(R (R Z5827 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7074 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4438 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1184,Z5420,Z1184,Z1184⟩,⟨(R u120 Z2076 120),Z6238,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3037,(R Z7364 u116 116),Z3037,Z3037⟩⟩,⟨⟨(R Z403 u80 80),(R Z4742 u102 102),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1358,Z5537,Z1358,Z1358⟩,⟨Z2290,(R Z6566 u128 128),Z2290,Z2290⟩,⟨Z3460,(R Z7653 u44 44),Z3460,Z3460⟩⟩,⟨⟨Z601,(R (R Z4878 u39 39) u103 103),Z601,Z601⟩,⟨(R u93 Z1490 93),Z5666,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),Z6901,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3718⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,⟨(R u29 Z1057 29),Z5217,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,(R Z6002 u44 44),Z1818,Z1818⟩,⟨(R Z2839 u103 103),(R (R Z7188 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4516,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1230,(R (R Z5446 u39 39) u103 103),Z1230,Z1230⟩,⟨(R Z2160 u44 44),(R (R Z6314 u16 16) u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7425 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨Z488,Z4801,Z488,Z488⟩,⟨Z1400,Z5566,Z1400,Z1400⟩,⟨(R u109 Z2321 109),(R Z6666 u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3506,Z7746,Z3506,Z3506⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4953,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1531 93),Z5701,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,(R (R Z6935 u16 16) u80 80),Z2522,Z2522⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4327,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R Z5249 u102 102),Z1114,Z1114⟩,⟨Z1853,(R Z6078 u116 116),Z1853,Z1853⟩,⟨Z2946,(R Z7250 u44 44),Z2946,Z2946⟩⟩,⟨⟨Z343,(R (R Z4560 u39 39) u103 103),Z343,Z343⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5472,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z2189,(R Z6378 u116 116),Z2189,Z2189⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z7447 u16 16) u80 80) u116 116),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z520,Z4821,Z520,Z520⟩,⟨Z1425,Z5601,Z1425,Z1425⟩,⟨(R u45 Z2385 45),(R Z6758 u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3574⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4974,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5733,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,Z6961,Z2575,Z2575⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4015 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z960 u20 20),Z5006,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z5791 u39 39) u102 102) u103 103),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7016 u44 44) u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4388 u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1152,(R Z5280 u102 102),Z1152,Z1152⟩,⟨Z1947,(R (R Z6174 u16 16) u80 80),Z1947,Z1947⟩,⟨Z3017,(R (R Z7298 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z380,(R (R Z4646 u39 39) u103 103),Z380,Z380⟩,⟨Z1323,Z5521,Z1323,Z1323⟩,⟨(R u124 Z2271 124),Z6482,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3393,(R (R Z7481 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z564,Z4854,Z564,Z564⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5633,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2466,Z6848,Z2466,Z2466⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4080,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1027 84),Z5041,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1761 u102 102),Z5856,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2787,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z247,Z4444,Z247,Z247⟩,⟨Z1196,Z5425,Z1196,Z1196⟩,⟨(R u109 Z2110 109),Z6258,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3081 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4769,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z5545,Z1368,Z1368⟩,⟨(R u45 Z2300 45),(R Z6579 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3465,Z7689,Z3465,Z3465⟩⟩,⟨⟨Z611,Z4897,Z611,Z611⟩,⟨(R u93 Z1496 93),(R Z5674 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),Z6909,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z5228,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z6034,Z1824,Z1824⟩,⟨(R u120 Z2882 120),(R (R Z7192 u16 16) u80 80),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z306,(R (R Z4522 u39 39) u103 103),Z306,Z306⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5453,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z2173,(R (R Z6330 u16 16) u80 80),Z2173,Z2173⟩,⟨Z3211,(R (R Z7432 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z501,(R (R Z4805 u39 39) u103 103),Z501,Z501⟩,⟨Z1404,Z5576,Z1404,Z1404⟩,⟨Z2329,Z6721,Z2329,Z2329⟩,⟨Z3534,(R Z7757 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4958 u39 39) u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1554 29),Z5712,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4335 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1119,Z5257,Z1119,Z1119⟩,⟨Z1862,(R Z6098 u128 128),Z1862,Z1862⟩,⟨(R Z2971 u62 62),Z7255,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z350 u103 103),Z4588,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1260 29),(R Z5476 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2212 u44 44),(R Z6398 u128 128),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z536,(R Z4829 u102 102),Z536,Z536⟩,⟨Z1442,(R Z5608 u102 102),Z1442,Z1442⟩,⟨(R u45 Z2398 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3591⟩,⟨⟨Z883,Z4981,Z883,Z883⟩,⟨(R u93 Z1592 93),Z5746,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z6971,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3976,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z920 84),Z4990,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1606,(R (R Z5761 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2591 49),(R Z6976 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z159,Z4349,Z159,Z159⟩,⟨Z1134,Z5262,Z1134,Z1134⟩,⟨(R Z1870 u116 116),Z6118,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z2978 126),(R Z7266 u116 116),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z356,(R Z4596 u102 102),Z356,Z356⟩,⟨(R u93 Z1292 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2223,(R Z6422 u44 44),Z2223,Z2223⟩,⟨Z3335,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z545,Z4838,Z545,Z545⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5616,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2421 109),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4023,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z972 84),Z5015,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2719 113),Z7060,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z184 84),Z4419,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1165,(R (R Z5291 u39 39) u103 103),Z1165,Z1165⟩,⟨Z2043,Z6198,Z2043,Z2043⟩,⟨(R u124 Z3029 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z389,Z4734,Z389,Z389⟩,⟨Z1342,Z5527,Z1342,Z1342⟩,⟨(R u124 Z2280 124),Z6534,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3434,Z7522,Z3434,Z3434⟩⟩,⟨⟨Z579,Z4867,Z579,Z579⟩,⟨(R u29 Z1477 29),(R Z5654 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6863 u44 44) u116 116),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4088 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1038 84) u116 116),Z5210,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z1789,Z5966,Z1789,Z1789⟩,⟨(R u120 Z2815 120),Z7174,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z270,Z4470,Z270,Z270⟩,⟨Z1203,(R Z5434 u102 102),Z1203,Z1203⟩,⟨(R u109 Z2128 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R Z7415 u16 16) u80 80),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨Z459,Z4774,Z459,Z459⟩,⟨Z1381,(R Z5553 u102 102),Z1381,Z1381⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6606 u116 116),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3493,Z7733,Z3493,Z3493⟩⟩,⟨⟨(R Z616 u80 80),Z4926,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5682 u39 39) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2513 113),Z6915,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4231,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1098,(R Z5238 u102 102),Z1098,Z1098⟩,⟨Z1834,Z6050,Z1834,Z1834⟩,⟨(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R Z7198 u16 16) u80 80),(R (R u120 (R Z2892 u116 116) 120) u128 128),(R (R u120 (R Z2892 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z323 u39 39),Z4531,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u84 Z1239 84),Z5458,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2182,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2182,Z2182⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R (R Z7437 u16 16) u44 44) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4814,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1409,Z5591,Z1409,Z1409⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6733 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3546,(R Z7785 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z773 u80 80),Z4966,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5720 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3992,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z924 84),Z4995,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1630 u16 16),Z5768,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2615 113),(R Z6994 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4367,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1143,(R (R Z5269 u39 39) u103 103),Z1143,Z1143⟩,⟨Z1925,Z6138,Z1925,Z1925⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7276 u44 44),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z363,(R (R Z4623 u39 39) u103 103),Z363,Z363⟩,⟨Z1307,Z5494,Z1307,Z1307⟩,⟨Z2236,Z6442,Z2236,Z2236⟩,⟨Z3352,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z555,Z4842,Z555,Z555⟩,⟨(R u124 Z1452 124),(R Z5620 u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2449,Z6830,Z2449,Z2449⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1016 84),(R Z5028 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5818 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7071 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z189,Z4430,Z189,Z189⟩,⟨Z1177,Z5302,Z1177,Z1177⟩,⟨(R u120 Z2073 120),Z6218,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z3033 124),Z7354,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4739,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1355,(R (R Z5534 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u124 Z2285 124),Z6554,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3455,Z7644,Z3455,Z3455⟩⟩,⟨⟨Z593,(R Z4875 u102 102),Z593,Z593⟩,⟨(R u93 Z1486 93),Z5658,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2492 49),Z6892,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4094,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,(R (R Z5214 u39 39) u103 103),Z1042,Z1042⟩,⟨(R Z1814 u103 103),Z5990,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2822 120),Z7179,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4487,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5442,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2157 u44 44),(R (R Z6306 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R Z7421 u16 16) u80 80),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨Z475,Z4783,Z475,Z475⟩,⟨Z1389,(R (R Z5560 u39 39) u103 103),Z1389,Z1389⟩,⟨(R u109 Z2317 109),(R (R Z6651 u44 44) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3500,(R Z7740 u128 128),Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4931,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z5692,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4318,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1108,Z5246,Z1108,Z1108⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R u113 Z2933 113),(R Z7241 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z332,(R Z4556 u102 102),Z332,Z332⟩,⟨(R u120 Z1243 120),(R (R Z5465 u39 39) u103 103),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2186,Z6362,Z2186,Z2186⟩,⟨(R Z3263 u125 125),(R (R Z7444 u16 16) u80 80),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z515,(R (R Z4818 u39 39) u103 103),Z515,Z515⟩,⟨Z1414,Z5598,Z1414,Z1414⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6754,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3566,(R Z7806 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4971 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2556 113),Z6951,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,(R Z5003 u102 102),Z936,Z936⟩,⟨(R Z1654 u128 128),Z5782,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7004,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u84 Z175 84),Z4382,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1147,(R (R (R Z5277 u39 39) u102 102) u103 103),Z1147,Z1147⟩,⟨Z1940,Z6158,Z1940,Z1940⟩,⟨(R u126 Z2990 126),(R (R Z7294 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z372,(R (R Z4630 u39 39) u103 103),Z372,Z372⟩,⟨Z1316,Z5510,Z1316,Z1316⟩,⟨Z2240,(R Z6466 u44 44),Z2240,Z2240⟩,⟨Z3382,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z561,(R Z4850 u102 102),Z561,Z561⟩,⟨(R u84 Z1456 84),(R (R Z5627 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R Z2459 u16 16),(R Z6841 u44 44),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4070,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1021 84),(R (R Z5035 u39 39) u103 103),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1736,(R (R Z5831 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u120 Z2773 120),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4439 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,(R Z5422 u102 102),Z1190,Z1190⟩,⟨(R (R Z2078 u102 102) u103 103),Z6242,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z3042,(R Z7371 u116 116),Z3042,Z3042⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4743 u39 39) u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1359,Z5541,Z1359,Z1359⟩,⟨(R u45 Z2297 45),Z6570,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3462,(R Z7661 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z605,(R (R Z4882 u39 39) u103 103),Z605,Z605⟩,⟨(R u93 Z1491 93),Z5667,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2503 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4118,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),Z5221,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z6014,Z1819,Z1819⟩,⟨(R u120 Z2869 120),(R (R Z7189 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4519 u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u120 Z1231 120),Z5447,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2162 u44 44),(R (R Z6318 u16 16) u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7426 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨Z489,Z4802,Z489,Z489⟩,⟨Z1401,Z5567,Z1401,Z1401⟩,⟨(R u109 Z2324 109),Z6694,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3527,(R Z7747 u128 128),Z3527,Z3527⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4954,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5708 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2523 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4328,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1116,(R (R Z5250 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1855,Z6086,Z1855,Z1855⟩,⟨Z2956,(R Z7251 u116 116),Z2956,Z2956⟩⟩,⟨⟨Z347,Z4564,Z347,Z347⟩,⟨(R u120 Z1247 120),(R (R (R Z5473 u39 39) u102 102) u103 103),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z2209,Z6386,Z2209,Z2209⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7451 u16 16) u80 80),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z522,Z4825,Z522,Z522⟩,⟨(R (R Z1437 u20 20) u60 60),Z5602,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2386 45),Z6762,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4978,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5737,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),Z6962,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4016 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z967 84),Z5007,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z5795 u39 39) u102 102) u103 103),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7017 u44 44),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z180,(R (R Z4390 u39 39) u103 103),Z180,Z180⟩,⟨Z1154,(R Z5284 u102 102),Z1154,Z1154⟩,⟨Z1949,(R (R Z6175 u16 16) u80 80),Z1949,Z1949⟩,⟨Z3018,(R (R Z7299 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z382,(R (R Z4647 u39 39) u103 103),Z382,Z382⟩,⟨Z1327,(R Z5523 u102 102),Z1327,Z1327⟩,⟨Z2272,Z6486,Z2272,Z2272⟩,⟨Z3395,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z565,Z4858,Z565,Z565⟩,⟨(R u29 Z1468 29),Z5637,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2472,(R Z6849 u44 44),Z2472,Z2472⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4082,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1029 84),Z5046,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1762,Z5915,Z1762,Z1762⟩,⟨Z2802,Z7082,Z2802,Z2802⟩⟩,⟨⟨(R u14 Z261 14),Z4450,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1197,Z5426,Z1197,Z1197⟩,⟨(R u109 Z2115 109),Z6262,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3082 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4770,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5546,Z1369,Z1369⟩,⟨(R u45 Z2302 45),Z6586,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3467,(R Z7691 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R Z612 u80 80),Z4922,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5675 u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2508 113),(R Z6910 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4216,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),Z5229,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z6038,Z1825,Z1825⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R Z7193 u16 16) u80 80),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨Z308,(R (R Z4523 u39 39) u103 103),Z308,Z308⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨Z2176,(R (R Z6334 u16 16) u80 80),Z2176,Z2176⟩,⟨Z3216,(R (R (R Z7433 u16 16) u80 80) u128 128),Z3216,Z3216⟩⟩,⟨⟨(R Z506 u78 78),Z4806,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1405,Z5580,Z1405,Z1405⟩,⟨(R u45 Z2330 45),Z6727,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3536,(R (R Z7758 u116 116) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4959,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),Z5716,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3825⟩⟩,⟨⟨⟨Z139,(R Z4336 u102 102),Z139,Z139⟩,⟨Z1120,Z5258,Z1120,Z1120⟩,⟨(R Z1865 u116 116),Z6102,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7256 u128 128),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z351 u103 103),(R (R (R Z4590 u39 39) u102 102) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1261 29),(R Z5480 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2214 u44 44),Z6402,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3321,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z539,(R (R Z4830 u39 39) u103 103),Z539,Z539⟩,⟨(R u124 Z1443 124),(R (R Z5609 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2409 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3593⟩,⟨⟨Z900,(R Z4982 u102 102),Z900,Z900⟩,⟨(R u93 Z1593 93),(R (R (R Z5753 u39 39) u102 102) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),Z6972,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3984,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z921 84),Z4991,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1624,(R (R Z5762 u39 39) u103 103),Z1624,Z1624⟩,⟨(R u113 Z2612 113),Z6977,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z162 u20 20),Z4350,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1137,Z5263,Z1137,Z1137⟩,⟨(R u45 Z1879 45),Z6122,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u126 Z2979 126),(R (R Z7272 u44 44) u116 116),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z357,(R Z4619 u102 102),Z357,Z357⟩,⟨(R u93 Z1293 93),Z5488,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2224,(R Z6426 u116 116),Z2224,Z2224⟩,⟨Z3337,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z546,Z4839,Z546,Z546⟩,⟨(R u124 Z1449 124),(R (R (R Z5617 u39 39) u102 102) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2424 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4028,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R (R (R Z5021 u39 39) u102 102) u103 103),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5806 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2720 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z185,Z4423,Z185,Z185⟩,⟨Z1167,Z5292,Z1167,Z1167⟩,⟨Z2045,Z6202,Z2045,Z2045⟩,⟨(R u124 Z3030 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z392,Z4736,Z392,Z392⟩,⟨Z1347,Z5531,Z1347,Z1347⟩,⟨Z2281,Z6538,Z2281,Z2281⟩,⟨Z3451,(R Z7525 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R (R Z4868 u39 39) u102 102) u103 103),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5655 u39 39) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6873 u116 116) u128 128),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4090 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1039 84) u116 116),Z5211,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1799,(R (R Z5970 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u120 Z2817 120),Z7175,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z276,Z4471,Z276,Z276⟩,⟨Z1204,(R (R Z5435 u39 39) u103 103),Z1204,Z1204⟩,⟨Z2133,(R (R Z6298 u16 16) u80 80),Z2133,Z2133⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4776 u39 39) u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1382,(R Z5554 u102 102),Z1382,Z1382⟩,⟨(R u109 Z2313 109),Z6614,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3495,(R Z7734 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R Z617 u80 80),(R Z4928 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5686 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R Z6916 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4250,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1101,(R (R Z5239 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1837,Z6054,Z1837,Z1837⟩,⟨(R u49 Z2895 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z328,Z4534,Z328,Z328⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5459,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z2183,Z6350,Z2183,Z2183⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R (R Z7438 u16 16) u80 80) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z511 u78 78),Z4815,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1410,Z5592,Z1410,Z1410⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6748,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3547,(R (R Z7786 u116 116) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R Z774 u80 80),Z4967,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5724 u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3994,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4996,Z926,Z926⟩,⟨(R Z1631 u16 16),Z5773,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2616 113),Z6996,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4370,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1144,Z5271,Z1144,Z1144⟩,⟨Z1931,(R Z6142 u44 44),Z1931,Z1931⟩,⟨(R u124 Z2987 124),(R (R Z7277 u44 44) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z365,(R (R Z4624 u39 39) u103 103),Z365,Z365⟩,⟨Z1309,Z5498,Z1309,Z1309⟩,⟨Z2237,Z6454,Z2237,Z2237⟩,⟨Z3357,(R (R (R (R Z7468 u16 16) u44 44) u80 80) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z557,Z4844,Z557,Z557⟩,⟨(R u84 Z1453 84),(R Z5624 u102 102),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2456 u44 44),(R Z6833 u116 116),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4063,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R (R Z5029 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1712,(R (R Z5822 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u120 Z2764 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z194,(R Z4434 u102 102),Z194,Z194⟩,⟨Z1180,Z5306,Z1180,Z1180⟩,⟨Z2074,(R (R Z6234 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u124 Z3034 124),(R Z7356 u116 116),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4740,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1356,Z5535,Z1356,Z1356⟩,⟨(R u124 Z2287 124),Z6558,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3456,(R Z7645 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z595,(R (R Z4876 u39 39) u103 103),Z595,Z595⟩,⟨(R u93 Z1487 93),Z5662,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2493 49),(R Z6894 u44 44),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4095,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z5215,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,Z5994,Z1815,Z1815⟩,⟨Z2828,Z7180,Z2828,Z2828⟩⟩,⟨⟨(R Z296 u102 102),Z4488,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1228 84),Z5443,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2158 u44 44),(R (R Z6307 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u14 Z477 14),Z4799,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1391,(R (R Z5561 u39 39) u103 103),Z1391,Z1391⟩,⟨(R u109 Z2318 109),(R Z6658 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3501,(R Z7741 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4936,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1528 93),Z5693,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4322,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,Z5247,Z1111,Z1111⟩,⟨Z1849,Z6070,Z1849,Z1849⟩,⟨(R u113 Z2934 113),Z7248,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z334,(R (R Z4558 u39 39) u103 103),Z334,Z334⟩,⟨(R u84 Z1244 84),Z5467,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2187,Z6366,Z2187,Z2187⟩,⟨Z3274,(R (R Z7445 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z518,Z4819,Z518,Z518⟩,⟨Z1416,(R Z5599 u102 102),Z1416,Z1416⟩,⟨Z2382,Z6755,Z2382,Z2382⟩,Z3569⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4972,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),Z6954,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z957 u20 20),(R (R Z5004 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z5789 u39 39) u102 102) u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7009 u44 44),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u84 Z177 84),Z4384,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1148,(R Z5278 u102 102),Z1148,Z1148⟩,⟨Z1943,Z6162,Z1943,Z1943⟩,⟨(R u126 Z2991 126),(R (R Z7295 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4631 u39 39) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1321,(R (R Z5513 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2241,(R Z6470 u116 116),Z2241,Z2241⟩,⟨Z3385,(R (R (R Z7477 u16 16) u80 80) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z562,(R (R Z4851 u39 39) u103 103),Z562,Z562⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5631 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6842 u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4072,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1023 84),Z5036,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1759 u102 102),Z5842,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z7078 u16 16) u80 80),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4442,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z5423 u39 39) u103 103),Z1193,Z1193⟩,⟨(R u45 Z2084 45),Z6246,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3044,(R (R Z7399 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z405 u80 80),Z4744,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1360,(R Z5542 u102 102),Z1360,Z1360⟩,⟨(R u45 Z2298 45),(R Z6574 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3463,(R (R Z7667 u44 44) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z606,Z4884,Z606,Z606⟩,⟨(R u93 Z1493 93),(R (R (R Z5672 u39 39) u102 102) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),Z6907,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4120,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z5224,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z6022,Z1821,Z1821⟩,⟨(R u120 Z2870 120),(R (R Z7190 u16 16) u80 80),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z300,(R Z4520 u102 102),Z300,Z300⟩,⟨(R u84 Z1232 84),Z5448,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2170,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2170,Z2170⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R (R Z7427 u16 16) u44 44) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨Z499,Z4803,Z499,Z499⟩,⟨Z1402,Z5571,Z1402,Z1402⟩,⟨(R u109 Z2326 109),Z6714,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3528,(R (R Z7748 u44 44) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4955,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5709 u39 39) u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2524 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4330,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1117,Z5251,Z1117,Z1117⟩,⟨Z1857,Z6090,Z1857,Z1857⟩,⟨Z2966,Z7252,Z2966,Z2966⟩⟩,⟨⟨(R Z348 u103 103),Z4566,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1254,(R Z5474 u102 102),Z1254,Z1254⟩,⟨(R Z2210 u44 44),Z6390,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z524,Z4826,Z524,Z524⟩,⟨Z1440,Z5603,Z1440,Z1440⟩,⟨(R u45 Z2394 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4979,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5738,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),(R Z6964 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4018 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z968 84),Z5011,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5796 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2708 113),Z7037,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4392 u39 39) u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1155,(R (R Z5285 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1950,Z6178,Z1950,Z1950⟩,⟨(R Z3023 u60 60),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z383,(R (R Z4648 u39 39) u103 103),Z383,Z383⟩,⟨Z1328,(R (R Z5524 u39 39) u103 103),Z1328,Z1328⟩,⟨(R u124 Z2274 124),Z6494,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3422,(R (R Z7484 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z567,(R Z4859 u102 102),Z567,Z567⟩,⟨(R u29 Z1470 29),Z5638,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2482 u128 128),(R Z6850 u116 116),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1032 84),Z5050,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1763 u102 102),Z5954,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7137,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u14 Z262 14),Z4466,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1198,Z5430,Z1198,Z1198⟩,⟨(R u109 Z2116 109),(R Z6266 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3088 124),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4771,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5550,Z1370,Z1370⟩,⟨(R u45 Z2304 45),Z6590,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3488,Z7697,Z3488,Z3488⟩⟩,⟨⟨(R Z613 u80 80),Z4923,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1500,(R Z5679 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2510 113),(R Z6911 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4222 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,Z5234,Z1091,Z1091⟩,⟨Z1828,(R (R Z6042 u16 16) u80 80),Z1828,Z1828⟩,⟨(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R Z7194 u16 16) u80 80),(R (R u120 (R Z2888 u116 116) 120) u128 128),(R (R u120 (R Z2888 u116 116) 120) u128 128)⟩⟩,⟨⟨Z314,(R (R Z4524 u39 39) u103 103),Z314,Z314⟩,⟨(R u120 Z1236 120),(R Z5455 u102 102),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2177,(R (R Z6342 u16 16) u80 80),Z2177,Z2177⟩,⟨Z3234,(R (R Z7434 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R Z507 u78 78),Z4808,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1406,Z5587,Z1406,Z1406⟩,⟨(R u45 Z2331 45),Z6728,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3540,(R Z7770 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4960,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z5717 u39 39) u102 102) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3830⟩⟩,⟨⟨⟨Z141,(R (R Z4338 u39 39) u103 103),Z141,Z141⟩,⟨Z1121,(R Z5259 u102 102),Z1121,Z1121⟩,⟨(R Z1867 u116 116),Z6106,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7257,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4591 u39 39) u102 102) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2215,Z6410,Z2215,Z2215⟩,⟨Z3325,(R (R Z7456 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z542,Z4831,Z542,Z542⟩,⟨Z1445,Z5610,Z1445,Z1445⟩,⟨(R u109 Z2411 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3594⟩,⟨⟨Z901,(R (R Z4983 u39 39) u103 103),Z901,Z901⟩,⟨(R u93 Z1594 93),(R Z5754 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),Z6973,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3888⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29743 ok29743)
