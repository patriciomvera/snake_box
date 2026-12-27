import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s27120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 120958896808076) (lf 7084324430306089467934) (lf 120958896808076) (lf 120958896808076)) (node (lf 499741) (lf 140751984918616) (lf 499741) (lf 499741)) (lf 106994141370981130044981282)) (node (node (lf 84122371432583) (lf 954862087988478004) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 7822284272944942678060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15503909063) (lf 7315742765)) (node (node (lf 96217938911367) (lf 7084324422609508073488) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 12885540928) (lf 131403384971407) (lf 131403384971407)) (lf 1712273) (lf 140753462083774)) (node (node (lf 30238650343447) (lf 7896071238244798824472) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 107762072190996) (lf 105015777091751) (lf 105015777091751)) (lf 15101272279) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 734172511369134104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 7822284265248361283614) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 108862791794726) (lf 12953575599) (lf 12953575599)) (lf 8929278100447367282850)) (node (node (lf 6198790635083801870468) (lf 12886237248) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 7896026214343152943150) (lf 128104447402121) (lf 128104447402121)) (lf 14564237449) (lf 7449944145)) (node (node (lf 79724190736521) (lf 6346382606463792283672) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388627) (lf 9002677715489687502856) (lf 12282388627) (lf 12282388627)) (lf 64327135043605) (lf 3449251)) (node (node (lf 118209782145171) (lf 711654508266242076) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 108861718052886) (lf 31339772813353) (lf 31339772813353)) (lf 1827019) (lf 3342661))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (node (lf 95119098552453) (lf 8264925063722461151272) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197744825) (lf 127555697705016) (lf 141300197744825) (lf 141300197744825)) (lf 15369543845)) (node (node (lf 86321394720907) (lf 15033172003) (lf 86321394720907) (lf 86321394720907)) (node (lf 15772000427) (lf 819754093462863924) (lf 15772000427) (lf 15772000427)) (lf 14027415693) (lf 1108019665060905138)) (node (node (lf 1220629) (lf 8264852997332330070040) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 107761266884616) (lf 101716973740197) (lf 101716973740197)) (lf 65426915254343) (lf 3375389)) (node (node (lf 48932092846103) (lf 94568469331996) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703129) (lf 127554355527716) (lf 106115288703129) (lf 106115288703129)) (lf 6510338135) (lf 3408215))) (node (node (node (lf 10134610055) (lf 819749701120606252) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952419553314) (lf 7084333445201925619756) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 130855843250256) (lf 1728707) (lf 1728707)) (lf 16577781959)) (node (node (lf 6346382602072256233604) (lf 6641530507245635469328) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 117659824472116) (lf 846771849111306380) (lf 846771849111306380)) (lf 1062970472298741900) (lf 16577781975)) (node (node (lf 99516339658901) (lf 783709903281045528) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 6051198666989325418510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 135804116066455) (lf 3309863)) (node (node (lf 119309428007049) (lf 7896071240443822080028) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 2097280) (lf 1548467) (lf 1548467)) (lf 12987084341976450695248) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 1288063580368977934) (lf 7084333437505344225310) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12685058221) (lf 91270471270436) (lf 12685058221) (lf 12685058221)) (lf 1876163)) (node (node (lf 10268778631) (lf 1008913530995081268) (lf 10268778631) (lf 10268778631)) (node (lf 57727112241189) (lf 954857684640317484) (lf 57727112241189) (lf 57727112241189)) (lf 14027382981) (lf 15906676909)) (node (node (lf 783713206245908618) (lf 810727102998806544) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1071961176664260774) (lf 8265105220901695832128) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 5839167571) (lf 1056833)) (node (node (lf 47832447049751) (lf 963853888912998424) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 134150351650836) (lf 135802102669479) (lf 135802102669479)) (lf 123709622493337) (lf 3350935))) (node (node (node (lf 1409392645) (lf 819744752580083736) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 1008893184392675358) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 129753513033766) (lf 12819292319) (lf 12819292319)) (lf 7852630117)) (node (node (lf 13624254603) (lf 117653516173347) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160329) (lf 8265006131814288850990) (lf 128105521160329) (lf 128105521160329)) (lf 15638077577) (lf 1657395038999380072)) (node (node (lf 936828446616682632) (lf 7084252369413516525592) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482805) (lf 1114120) (lf 1482805) (lf 1482805)) (lf 102762974726246480931749908) (lf 3383707)) (node (node (lf 118209782145159) (lf 6346436651858344083484) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772715033) (lf 135249997512726) (lf 31339772715033) (lf 31339772715033)) (lf 794717) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 878296495940796446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 98967321215016) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 127556503011396) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274535)) (node (node (lf 10537246859) (lf 5829855753602429288464) (lf 10537246859) (lf 10537246859)) (node (lf 1417261) (lf 7822284277342989189172) (lf 1417261) (lf 1417261)) (lf 14027366541) (lf 13724904574675183108148)) (node (node (lf 46731190542357) (lf 8264898033328603856920) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 127552476479496) (lf 134702322573461) (lf 134702322573461)) (lf 103366625961301253300994070) (lf 3490077)) (node (node (lf 48932092846089) (lf 6715425576528734748700) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992488) (lf 114360350015526) (lf 864792845495992488) (lf 864792845495992488)) (lf 6376054815) (lf 3391835))) (node (node (node (lf 13355901063) (lf 954870334929666092) (lf 13355901063) (lf 13355901063)) (node (lf 100617059377319) (lf 95669054717996) (lf 100617059377319) (lf 100617059377319)) (node (lf 1745093) (lf 140751984918616) (lf 1745093) (lf 1745093)) (lf 1621353597059760168)) (node (node (lf 43432789811215) (lf 6198817656675055681552) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 105565330604086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 61028331806735) (lf 8658002029)) (node (node (lf 117110136316053) (lf 95667712540696) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 1163278) (lf 1499191) (lf 1499191)) (lf 9076770979996205891734) (lf 3457325)) (node (node (lf 7969822186296669536392) (lf 963856087936253980) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466539) (lf 127555697705016) (lf 1466539) (lf 1466539)) (lf 141302345490649) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 774698303698001936) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777367054) (lf 810734799580200990) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 127554355527716) (lf 1564735) (lf 1564735)) (lf 1892547)) (node (node (lf 9731907717) (lf 100060793061411) (lf 9731907717) (lf 9731907717)) (node (lf 31338833158153) (lf 8265096202707324796972) (lf 31338833158153) (lf 31338833158153)) (lf 14564335815) (lf 7449927759)) (node (node (lf 9346855575561) (lf 864770298527350800) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 1008923970718318670) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16309215443) (lf 17248813248)) (node (node (lf 87421443301511) (lf 116558433779736) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 129752305074196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778333) (lf 3473729))) (node (node (node (lf 4630683653) (lf 954852741401444376) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 117658348077086) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 140748629475366) (lf 1564831) (lf 1564831)) (lf 6778560549)) (node (node (lf 1155085) (lf 1008922877850550356) (lf 1155085) (lf 1155085)) (node (lf 8560118005452542083208) (lf 1008901980485697582) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1044949476048404616) (lf 1657395038865129552)) (node (node (lf 1543675923) (lf 8264843990133075312664) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 127552476479496) (lf 64324987412517) (lf 64324987412517)) (lf 119311307415701) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 8264898035527627112476) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 118757322850326) (lf 35737953443865) (lf 35737953443865)) (lf 761885) (lf 3490127))) (node (node (node (lf 1543626759) (lf 107212987547678) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 8265006128515753967656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1597507) (lf 140750642741316) (lf 1597507) (lf 1597507)) (lf 6912794663)) (node (node (lf 9731940485) (lf 7084234350616960499728) (lf 9731940485) (lf 9731940485)) (node (lf 11068532865973856059404) (lf 954862082686828596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 15906611397) (lf 134706416615604)) (node (node (lf 83418980840614172431630340) (lf 6715389545532692463640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 140746616209416) (lf 101716973625493) (lf 101716973625493)) (lf 135804250415303) (lf 3440927)) (node (node (lf 84122774184073) (lf 98966515908636) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845361676440) (lf 1622086) (lf 864792845361676440) (lf 864792845361676440)) (lf 15101321375) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 13087637548) (lf 13745036271623) (lf 13745036271623)) (node (lf 100617059360903) (lf 7896017206044386557996) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369674949) (lf 140753058660456) (lf 15369674949) (lf 15369674949)) (lf 16040960235)) (node (node (lf 25840603750407) (lf 711647911196475408) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 12214452278) (lf 61026049777679) (lf 61026049777679)) (lf 100949364644900102929432590) (lf 1711431637323710524)) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 90169483231246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 53332287348821) (lf 3506479)) (node (node (lf 1279055281468375052) (lf 116558702215196) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362575917) (lf 114362363281476) (lf 4362575917) (lf 4362575917)) (lf 141302345474257) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 1008913528579162128) (lf 1335435) (lf 1335435)) (node (lf 122056462221454) (lf 7822239229252087496734) (lf 122056462221454) (lf 122056462221454)) (node (lf 4228309039) (lf 140748495257636) (lf 4228309039) (lf 4228309039)) (lf 1925283)) (node (node (lf 92919001391241) (lf 12214362166) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335525) (lf 7896017207143898185774) (lf 101716168335525) (lf 101716168335525)) (lf 14564253833) (lf 16040911023)) (node (node (lf 1224988445433233416) (lf 116557896908816) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7717969971) (lf 117661971955796) (lf 7717969971) (lf 7717969971)) (lf 1744981) (lf 3293443)) (node (node (lf 118207768879239) (lf 6198817663272125448220) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 9002902902068126203924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827037) (lf 3178821))) (node (node (node (lf 11074084997) (lf 878296495806578716) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 7822194198753371848744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806492703664705601592) (lf 107764488110136) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15638241445)) (node (node (lf 24740152582149) (lf 14228676692) (lf 24740152582149) (lf 24740152582149)) (node (lf 3154485291) (lf 116559910174766) (lf 3154485291) (lf 3154485291)) (lf 1663051) (lf 16443662515)) (node (node (lf 12013723795) (lf 6715326495137909162008) (lf 12013723795) (lf 12013723795)) (node (lf 93089501971846011145191444) (lf 9445471630853560107016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 9002984002601856041108) (lf 3277077)) (node (node (lf 13745439023113) (lf 7084324429206577840156) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719529) (lf 91270471270436) (lf 106115288719529) (lf 106115288719529)) (lf 1810645) (lf 3375445))) (node (node (node (lf 9597689991) (lf 954870334661230632) (lf 9597689991) (lf 9597689991)) (node (lf 1368103) (lf 1008898681950814248) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 134153707094086) (lf 680003) (lf 680003)) (lf 15638257831)) (node (node (lf 95118293049477) (lf 5829873768000938803216) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125901) (lf 7896161325630509187124) (lf 130303739125901) (lf 130303739125901)) (lf 990906280788394124) (lf 1684411689229664310)) (node (node (lf 99516339626131) (lf 7895981166252251250712) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460773) (lf 101164465455116) (lf 134702859460773) (lf 134702859460773)) (lf 118211661586583) (lf 3195173)) (node (node (lf 119307280507017) (lf 8264961085922410414108) (lf 119307280507017) (lf 119307280507017)) (node (lf 516139) (lf 1933420) (lf 516139) (lf 516139)) (lf 1843297) (lf 3490145))) (node (node (node (lf 9740061023700435124228) (lf 11678277678) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 7896026213243641315372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834057990151) (lf 135256305746036) (lf 47834057990151) (lf 47834057990151)) (lf 16040943787)) (node (node (lf 87420906365063) (lf 756683907470262288) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142328850567594852366) (lf 123157516910646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 5436465169) (lf 17248936127)) (node (node (lf 7822230218758660702340) (lf 8264961083723387158552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 134149948997646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1549291054346977304) (lf 3408183)) (node (node (lf 10478164998020038557708) (lf 6346436652957855711262) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074909) (lf 140750776959046) (lf 4094074909) (lf 4094074909)) (lf 1153045214564942040) (lf 3449251))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651824268) (lf 7895981169550786134046) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559221) (lf 140753058660456) (lf 12953559221) (lf 12953559221)) (lf 1892581)) (node (node (lf 92918464454791) (lf 954870335466537012) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 7896071249239915102252) (lf 1384489) (lf 1384489)) (lf 14430036103) (lf 893029)) (node (node (lf 6420178585566483398790) (lf 94567664025616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 7896161332227578953792) (lf 105015105872015) (lf 105015105872015)) (lf 15101206673) (lf 135255903944894)) (node (node (lf 47830836387863) (lf 8265006119719660945432) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 108861583835156) (lf 105015777091735) (lf 105015777091735)) (lf 123709622509721) (lf 3473723))) (node (node (node (lf 872488965) (lf 774708756306296856) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 8265006123018195828766) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 114360350015526) (lf 12953575583) (lf 12953575583)) (lf 7315726437)) (node (node (lf 1006739467) (lf 12885450816) (lf 1006739467) (lf 1006739467)) (node (lf 101716168319113) (lf 8264961095818015064110) (lf 101716168319113) (lf 101716168319113)) (lf 15637979273) (lf 8657952849)) (node (node (lf 114908697059469) (lf 6420169582758764707864) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308953267) (lf 82472499068936) (lf 16308953267) (lf 16308953267)) (lf 102762974726248130400632900) (lf 3482023)) (node (node (lf 100615985488007) (lf 7822131141761518780444) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 118757322850326) (lf 31339772813337) (lf 31339772813337)) (lf 1728715) (lf 3162439))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (node (lf 125905692598437) (lf 95668786282536) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197728441) (lf 129754720993336) (lf 141300197728441) (lf 141300197728441)) (lf 9003074085041038983332)) (node (node (lf 95117487743115) (lf 15033720928) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452171) (lf 8264961099116549947444) (lf 11745452171) (lf 11745452171)) (lf 15906463941) (lf 2007157)) (node (node (lf 15944596496403) (lf 86871619387416) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740181) (lf 108860778528776) (lf 101716973740181) (lf 101716973740181)) (lf 48934106488855) (lf 3391773)) (node (node (lf 31337759285257) (lf 7895990175650529263644) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 140748495257636) (lf 101716973658265) (lf 101716973658265)) (lf 6510338127) (lf 3424599))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 7822203208151649861676) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 140751448047696) (lf 1613893) (lf 1613893)) (lf 16577781927)) (node (node (lf 1171471) (lf 6715317483540607893520) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674276) (lf 123157382692916) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 44535523139599) (lf 16577781943)) (node (node (lf 117108525703317) (lf 7822203197156533583896) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 9002677718788222386190) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076798002144061571270) (lf 3162411)) (node (node (lf 828746454143238280) (lf 8265006121918684200988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 108863999754296) (lf 1548459) (lf 1548459)) (lf 12987084341976450662480) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 1288081172555022350) (lf 7895990176750040891422) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12685058205) (lf 9445480653445977653284) (lf 12685058205) (lf 12685058205)) (lf 1876131)) (node (node (lf 11342520455) (lf 12080930868) (lf 11342520455) (lf 11342520455)) (node (lf 31338833174537) (lf 963864884029276204) (lf 31338833174537) (lf 31338833174537)) (lf 14564253893) (lf 130307833233580)) (node (node (lf 783713206245908614) (lf 98965710602256) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071952929991475342) (lf 117660629778496) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14430150867) (lf 8657838145)) (node (node (lf 87421443301523) (lf 1008889885857792024) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 9002749779680795328532) (lf 135802102669463) (lf 135802102669463)) (lf 14564368537) (lf 3375425))) (node (node (node (lf 2483134469) (lf 864774695634100248) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 10603839518) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 130853024677926) (lf 1564855) (lf 1564855)) (lf 7315693637)) (node (node (lf 11476787339) (lf 117653516173379) (lf 11476787339) (lf 11476787339)) (node (lf 828755251310133384) (lf 105564793733166) (lf 828755251310133384) (lf 828755251310133384)) (lf 15638143113) (lf 1657385143260479568)) (node (node (lf 114358941237388) (lf 702645109988229144) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339638579237) (lf 101164197019656) (lf 31339638579237) (lf 31339638579237)) (lf 119311307530389) (lf 3178761)) (node (node (lf 6715326495144419672198) (lf 6641584557038233780252) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542185) (lf 140747555733526) (lf 35737953542185) (lf 35737953542185)) (lf 6510321693) (lf 3359055))) (node (node (node (lf 1543577607) (lf 783715955963707422) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 819747496393097256) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922748) (lf 129755526299716) (lf 140750441922748) (lf 140750441922748)) (lf 7449927751)) (node (node (lf 11610988683) (lf 6198790635077291409424) (lf 11610988683) (lf 11610988683)) (node (lf 59926403915789) (lf 7896071253637961613364) (lf 59926403915789) (lf 59926403915789)) (lf 15906611409) (lf 134706483601589)) (node (node (lf 46732801155093) (lf 92369177608216) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 129751499767816) (lf 103916265447589) (lf 103916265447589)) (lf 103367511432038939215151126) (lf 3522845)) (node (node (lf 10330573028832560988180) (lf 810733700068573212) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864792845495992472) (lf 127554489745446) (lf 864792845495992472) (lf 864792845495992472)) (lf 6375989279) (lf 3490139))) (node (node (node (lf 13356032135) (lf 963877534184423468) (lf 13356032135) (lf 13356032135)) (node (lf 96218610196615) (lf 7084360466799689891884) (lf 96218610196615) (lf 96218610196615)) (node (lf 1876165) (lf 129757942218856) (lf 1876165) (lf 1876165)) (lf 15638257833)) (node (node (lf 43433863553039) (lf 6346391609265000529936) (lf 43433863553039) (lf 43433863553039)) (node (lf 1062952877763625100) (lf 954863182198456374) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 43435743043599) (lf 1711438234930479164)) (node (node (lf 99516339626117) (lf 810731501045317656) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 114358739402766) (lf 65424767508519) (lf 65424767508519)) (lf 9076798002144061472918) (lf 3359023)) (node (node (lf 972878684850667656) (lf 1008892084881047580) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 104466222563498) (lf 129754720993336) (lf 104466222563498) (lf 104466222563498)) (lf 141302345490641) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 819734300642795536) (lf 1335431) (lf 1335431)) (node (lf 105014031999119) (lf 8264952079822667284510) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592311) (lf 129753378816036) (lf 4362592311) (lf 4362592311)) (lf 1892515)) (node (node (lf 92919001325701) (lf 954870335600754742) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 116559775957036) (lf 57728185999397) (lf 57728185999397)) (lf 15638077639) (lf 7449927727)) (node (node (lf 44531361898509) (lf 105562780467216) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 14362001486) (lf 1466419) (lf 1466419)) (lf 14430134419) (lf 3162371)) (node (node (lf 100615985504407) (lf 8265105198911463276568) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 134150351650836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761931) (lf 3506497))) (node (node (node (lf 4630814725) (lf 10939990040) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 123155906297886) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 9445561719338782097446) (lf 1581121) (lf 1581121)) (lf 15906709733)) (node (node (lf 15944059559947) (lf 14227767331) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044936279962468488) (lf 11677581358) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1044953874094915720) (lf 7986913395)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 130851011411976) (lf 64324987412501) (lf 64324987412501)) (lf 9003002018649834406084) (lf 3408145)) (node (node (lf 7896026205551489900678) (lf 92369446043676) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 127553416003606) (lf 106115288719541) (lf 106115288719541)) (lf 15101305045) (lf 3539279))) (node (node (node (lf 4764852231) (lf 10603487262) (lf 4764852231) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 105564391079976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 118760544075846) (lf 565315) (lf 565315)) (lf 16040927463)) (node (node (lf 95118293082253) (lf 684626313432203280) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865973856010252) (lf 963869282075787316) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 14832672909) (lf 134706416484532)) (node (node (lf 86321931657363) (lf 7084324427007554584600) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 9445777875628221857800) (lf 134702591025317) (lf 134702591025317)) (lf 119311441649815) (lf 3473695)) (node (node (lf 101715094462613) (lf 7084369465202851627036) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 1704016) (lf 516157) (lf 516157)) (lf 1827031) (lf 3408225))) (node (node (node (lf 22541666164743) (lf 95668451000366) (lf 22541666164743) (lf 22541666164743)) (node (lf 127005875364007) (lf 8264952087519248678956) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295801989) (lf 130857722298476) (lf 14295801989) (lf 14295801989)) (lf 15906726091)) (node (node (lf 43433863667727) (lf 7822131135164449013776) (lf 43433863667727) (lf 43433863667727)) (node (lf 11142112669538808283150) (lf 116560447045686) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1712209) (lf 17249001711)) (node (node (lf 6641530511650192507012) (lf 7084369463003828371480) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 101164599672846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 48934106603545) (lf 3522863)) (node (node (lf 1279072873654419468) (lf 8265105201110486532124) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4362575901) (lf 134153572876356) (lf 4362575901) (lf 4362575901)) (lf 141302345441489) (lf 3309941)))) (node (node (node (node (lf 1597579) (lf 10939924496) (lf 1597579) (lf 1597579)) (node (lf 122058542669974) (lf 8264961087021922041886) (lf 122058542669974) (lf 122058542669974)) (node (lf 4228309023) (lf 9445777891021384646692) (lf 4228309023) (lf 4228309023)) (lf 1990851)) (node (node (lf 10268844169) (lf 105558351282211) (lf 10268844169) (lf 10268844169)) (node (lf 128104447402149) (lf 8264952088618760306734) (lf 128104447402149) (lf 128104447402149)) (lf 15637995657) (lf 131407344877742)) (node (node (lf 1225023080250851340) (lf 117657408552976) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12282405043) (lf 123159530176596) (lf 12282405043) (lf 12282405043)) (lf 64327403610181) (lf 3318163)) (node (node (lf 118209782161559) (lf 6346391615862070296604) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 9002947938064399990804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 3195205))) (node (node (node (lf 13221568645) (lf 810737553593761820) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 8264916056523206393896) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441222253865320508) (lf 108863999754296) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 16443613413)) (node (node (lf 24740957921293) (lf 14362632278) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 8265105211006091182126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1925323) (lf 16577880275)) (node (node (lf 14161207443) (lf 7084261376612771282968) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 91268592222216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9003002017000365523092) (lf 3408153)) (node (node (lf 48929945346069) (lf 774704903049543708) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 1343524) (lf 106115288719513) (lf 106115288719513)) (lf 14832803997) (lf 3391829))) (node (node (node (lf 10134560903) (lf 1008913530189774888) (lf 10134560903) (lf 10134560903)) (node (lf 30239724216359) (lf 11274928168) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 140750776959046) (lf 1614019) (lf 1614019)) (lf 16577847527)) (node (node (lf 10537246853) (lf 6198808649475800924176) (lf 10537246853) (lf 10537246853)) (node (lf 103915460010125) (lf 8265096207105371308084) (lf 103915460010125) (lf 103915460010125)) (lf 1062963874826322060) (lf 16577880279)) (node (node (lf 117108525670547) (lf 8264916047727113371672) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 114358605185036) (lf 134702322458773) (lf 134702322458773)) (lf 135804116164759) (lf 3309861)) (node (node (lf 119309428007063) (lf 100066027552796) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 1949806) (lf 417835) (lf 417835)) (lf 106390194929471084095537232) (lf 3514795))) (node (node (node (lf 9740061028098481635332) (lf 13087653934) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486322024707362447522) (lf 8264961094718503436332) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 56630151012359) (lf 140753863966836) (lf 56630151012359) (lf 56630151012359)) (lf 1071986469458493610)) (node (node (lf 96216999387271) (lf 7822176171160722800656) (lf 96216999387271) (lf 96216999387271)) (node (lf 11142328850567594819598) (lf 954868679756595264) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 6510223377) (lf 16577847519)) (node (node (lf 7822230220957683957892) (lf 100065759117336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 8781532962685419290638) (lf 101717107957927) (lf 101717107957927)) (lf 123709622509781) (lf 3424567)) (node (node (lf 103364630315148) (lf 8264898036627138740254) (lf 103364630315148) (lf 103364630315148)) (node (lf 499765) (lf 127557308317776) (lf 499765) (lf 499765)) (lf 1153045214564942032) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 8264916051025648255006) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 134156257230956) (lf 12953559213) (lf 12953559213)) (lf 1925349)) (node (node (lf 9731907719) (lf 963869287243235380) (lf 9731907719) (lf 9731907719)) (node (lf 31338833174565) (lf 8265006130714777223212) (lf 31338833174565) (lf 31338833174565)) (lf 15503777927) (lf 892973)) (node (node (lf 711647915559436422) (lf 7822203192758487072784) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384938639) (lf 8265096213702441074752) (lf 131403384938639) (lf 131403384938639)) (lf 15101206673) (lf 2105473)) (node (node (lf 47832447000599) (lf 105563317338136) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 114359142055956) (lf 135802505339063) (lf 135802505339063)) (lf 14564384921) (lf 3506491))) (node (node (node (lf 2483101701) (lf 878296495538143256) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 105563719991326) (lf 352291) (lf 352291)) (node (lf 1581247) (lf 118758396592166) (lf 1581247) (lf 1581247)) (lf 7047258181)) (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 100067235512366) (lf 128105521160357) (lf 128105521160357)) (lf 15638143185) (lf 7315726417)) (node (node (lf 79724123619464) (lf 6641530511643681980440) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308920467) (lf 90169080578056) (lf 16308920467) (lf 16308920467)) (lf 102762089264516544363790356) (lf 3514795)) (node (node (lf 118208171532423) (lf 8264852999531353325596) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558569) (lf 129752439291926) (lf 35737953558569) (lf 35737953558569)) (lf 122060556353738) (lf 3211591))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063557) (lf 7822230227550390878248) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624304824) (lf 130854232637496) (lf 106115624304824) (lf 106115624304824)) (lf 7449944167)) (node (node (lf 9731940491) (lf 15033172035) (lf 9731940491) (lf 9731940491)) (node (lf 15772016811) (lf 100067638165556) (lf 15772016811) (lf 15772016811)) (lf 13624713357) (lf 7852679221)) (node (node (lf 29139004465171) (lf 6641584554839210524696) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025331) (lf 114358336749576) (lf 134702591025331) (lf 134702591025331)) (lf 65426915254295) (lf 3440925)) (node (node (lf 48929945329673) (lf 8264925057125391384604) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288604825) (lf 1359910) (lf 106115288604825) (lf 106115288604825)) (lf 6510338079) (lf 3277145))) (node (node (node (lf 13355835527) (lf 864785690951942188) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 7895990184446622285868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459221259480481796) (lf 134154915053656) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 15503777959)) (node (node (lf 43431850270727) (lf 702640711941718032) (lf 43431850270727) (lf 43431850270727)) (node (lf 1062944631225090188) (lf 864791189248278582) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 61028331806791) (lf 16577650871)) (node (node (lf 99516071190661) (lf 7895990173451506008088) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 82472901722126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8191327264458147414166) (lf 3375405)) (node (node (lf 972861642219094152) (lf 105563585773596) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 114361557975096) (lf 1564851) (lf 1564851)) (lf 12987084341976316444752) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 1288081174635470870) (lf 8264925058224903012382) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12684992669) (lf 101166076067876) (lf 12684992669) (lf 12684992669)) (lf 1925351)) (node (node (lf 84122371432581) (lf 12080144436) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999399) (lf 11543363628) (lf 57728185999399) (lf 57728185999399)) (lf 15637995717) (lf 1957999)) (node (node (lf 783713206178758790) (lf 819734302253563920) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176664260750) (lf 123158187999296) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16309199059) (lf 8657838145)) (node (node (lf 100615582834835) (lf 10201186328) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418967) (lf 101165002326036) (lf 135801968418967) (lf 135801968418967)) (lf 15101272217) (lf 3408193))) (node (node (node (lf 4630618117) (lf 864780748853870616) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 116558836432926) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 134151559610406) (lf 12819226783) (lf 12819226783)) (lf 7852564549)) (node (node (lf 13624270987) (lf 639043) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279962468516) (lf 954858784151945262) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1044953874766020804) (lf 1657395038999380048)) (node (node (lf 114358941237384) (lf 7822122132363240767512) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638579221) (lf 108860778528776) (lf 31339638579221) (lf 31339638579221)) (lf 117112149942421) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 756690504540028956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 91269531746326) (lf 35737953542169) (lf 35737953542169)) (lf 761941) (lf 3408207))) (node (node (node (lf 2617319431) (lf 819744752982736926) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 8264961092519480180776) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441922744) (lf 130855037943876) (lf 140750441922744) (lf 140750441922744)) (lf 7986798663)) (node (node (lf 86321394720901) (lf 6346364587667236257808) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532865973856059428) (lf 8265006135112823734324) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14832771213) (lf 134705544077493)) (node (node (lf 29139004465157) (lf 6420241640352802766872) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 130851011411976) (lf 103916265447573) (lf 103916265447573)) (lf 119311441748119) (lf 3359007)) (node (node (lf 10330573028832560988168) (lf 7896017197248293535772) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 833265998702641304) (lf 1507384) (lf 833265998702641304) (lf 833265998702641304)) (lf 15101321431) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 11543085091) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 810742496161595436) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613957) (lf 130857453863016) (lf 1613957) (lf 1613957)) (lf 15638241449)) (node (node (lf 25840603750411) (lf 6641539514444890226704) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433647) (lf 963870381587415094) (lf 1433647) (lf 1433647)) (lf 100948774286038799349235726) (lf 1711438234930348092)) (node (node (lf 117108525670533) (lf 7896017195049270280216) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 134149948997646) (lf 30239992635415) (lf 30239992635415)) (lf 9076798001593970114710) (lf 3408175)) (node (node (lf 972878684850651272) (lf 10469621788) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 130854232637496) (lf 1548349) (lf 1548349)) (lf 123709890961617) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 864770297789153296) (lf 1597575) (lf 1597575)) (node (lf 122606218043535) (lf 98966650126366) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 130852890460196) (lf 4362592303) (lf 4362592303)) (lf 1990891)) (node (node (lf 10268778629) (lf 1008913531129298998) (lf 10268778629) (lf 10268778629)) (node (lf 57727112224777) (lf 117659287601196) (lf 57727112224777) (lf 57727112224777)) (lf 14027382921) (lf 7449731119)) (node (node (lf 44531361898505) (lf 954842291477528592) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691421747) (lf 15033172046) (lf 3691421747) (lf 3691421747)) (lf 16309182611) (lf 3187075)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 9002839851673342902292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 778323) (lf 3522881))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (node (lf 24741763391493) (lf 6715389554328785485864) (lf 24741763391493) (lf 24741763391493)) (node (lf 1441187619047702584) (lf 8560181054193896308774) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443580645)) (node (node (lf 24740957888523) (lf 14228414548) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936279962452104) (lf 7896161322331974303790) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1044953874766020744) (lf 7852679219)) (node (node (lf 12013707411) (lf 6346391613663047041048) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 140746616209416) (lf 64325255864357) (lf 64325255864357)) (lf 8117540287063797563540) (lf 3457297)) (node (node (lf 7896026205551422750854) (lf 6420241642551826022428) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974313) (lf 134150485868566) (lf 101717107974313) (lf 101717107974313)) (lf 1843421) (lf 3178833))) (node (node (node (lf 4764917767) (lf 10940039198) (lf 4764917767) (lf 4764917767)) (node (lf 8412526037914533249156) (lf 954855485617061928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 127556637229126) (lf 581699) (lf 581699)) (lf 16577798375)) (node (node (lf 10537279629) (lf 7895891089861657165840) (lf 10537279629) (lf 10537279629)) (node (lf 95119232770189) (lf 1008905279020580916) (lf 95119232770189) (lf 95119232770189)) (lf 15906414733) (lf 134705476960436)) (node (node (lf 99516071190675) (lf 774702704026288152) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 1146892) (lf 134702591025301) (lf 134702591025301)) (lf 135804250415255) (lf 3490079)) (node (node (lf 119307280507029) (lf 819740899323330588) (lf 119307280507029) (lf 119307280507029)) (node (lf 499755) (lf 1769560) (lf 499755) (lf 499755)) (lf 14967038111) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 954870335063883822) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005338427527) (lf 98967589650476) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 134156257230956) (lf 1630279) (lf 1630279)) (lf 15906726059)) (node (node (lf 87420906365067) (lf 86871082516496) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567594852390) (lf 8265105215404137693238) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 6510223439) (lf 17249001695)) (node (node (lf 7822122132367603810436) (lf 819738700300075032) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 114358739402766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53332287348761) (lf 3424565)) (node (node (lf 1279072875734867988) (lf 117658213859356) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 532541) (lf 140750642741316) (lf 532541) (lf 532541)) (lf 9445746397716005191888) (lf 3162487)))) (node (node (node (node (lf 1335443) (lf 9664225296) (lf 1335443) (lf 1335443)) (node (lf 122058542669966) (lf 100066161770526) (lf 122058542669966) (lf 122058542669966)) (node (lf 4228243487) (lf 101166210285606) (lf 4228243487) (lf 4228243487)) (lf 1990819)) (node (node (lf 11342585993) (lf 954870336271843392) (lf 11342585993) (lf 11342585993)) (node (lf 101716168335497) (lf 98967723868206) (lf 101716168335497) (lf 101716168335497)) (lf 14564335813) (lf 7449976937)) (node (node (lf 1225023080250851336) (lf 123154966773776) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (lf 48933972254741) (lf 3326211)) (node (node (lf 100615985488019) (lf 6641539521041959993372) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 9002983966861419020308) (lf 1515577) (lf 1515577)) (lf 1810635) (lf 3227973))) (node (node (node (lf 10000375941) (lf 107212853329948) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 94569274638376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441222253865320504) (lf 114361557975096) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 15906676901)) (node (node (lf 24740957888517) (lf 14362001475) (lf 24740957888517) (lf 24740957888517)) (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (lf 1663115) (lf 16577880243)) (node (node (lf 14161436819) (lf 711652309242986520) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 9445480638052814864392) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 9003002018649834291348) (lf 3424537)) (node (node (lf 31337759301641) (lf 7822194192156302082076) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107875993) (lf 101166076067876) (lf 101717107875993) (lf 101717107875993)) (lf 1810589) (lf 3424597))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (node (lf 30239724199943) (lf 116559507521576) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 127557308317776) (lf 1630403) (lf 1630403)) (lf 16040911047)) (node (node (lf 11610988677) (lf 6346382602065745772560) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884133) (lf 116560312827956) (lf 130304812884133) (lf 130304812884133)) (lf 1062970472298791052) (lf 16577880247)) (node (node (lf 117110136283283) (lf 94568200896536) (lf 117110136283283) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 127552744914956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 135804653068487) (lf 3162407)) (node (node (lf 101715094446217) (lf 864776895597117468) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414164371881738282) (lf 1998964) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 12986944728738600517712) (lf 3539297))) (node (node (node (lf 9740061028098951421958) (lf 819754099167117364) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486285992611741450374) (lf 100067101294636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736546106338197510) (lf 140753998184566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1941613)) (node (node (lf 96217938927759) (lf 92368640737296) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 963875879145553984) (lf 96218744414351) (lf 96218744414351)) (lf 1513262256791076880) (lf 140753999085758)) (node (node (lf 7822230220957885309060) (lf 864774696573861912) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957911) (lf 1212436) (lf 101717107957911) (lf 101717107957911)) (lf 14564384981) (lf 3473719)) (node (node (lf 120956816359564) (lf 92369580261406) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094009373) (lf 140751448047696) (lf 4094009373) (lf 4094009373)) (lf 1153045214564909264) (lf 3219847))))) (node (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 34636696838159) (lf 94568603549726) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559197) (lf 140753327095916) (lf 12953559197) (lf 12953559197)) (lf 1990885)) (node (node (lf 92919001325703) (lf 1008905279020367907) (lf 92919001325703) (lf 92919001325703)) (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (lf 1035945575395639430) (lf 15906726061)) (node (node (lf 783705509597364358) (lf 95667175669776) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 855780147877691534) (lf 116561118134336) (lf 855780147877691534) (lf 855780147877691534)) (lf 1728595) (lf 1056865)) (node (node (lf 47830836371463) (lf 954846689524039704) (lf 47830836371463) (lf 47830836371463)) (node (lf 101717107859607) (lf 118757188632596) (lf 101717107859607) (lf 101717107859607)) (lf 15101272277) (lf 3522875))) (node (node (node (lf 4630585349) (lf 810737553325326360) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 963857187447881758) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 127554489745446) (lf 12819292335) (lf 12819292335)) (lf 7047258149)) (node (node (lf 11476770955) (lf 116561319460942) (lf 11476770955) (lf 11476770955)) (node (lf 128104447385737) (lf 864786791201767470) (lf 128104447385737) (lf 128104447385737)) (lf 14564335753) (lf 8657903697)) (node (node (lf 936828446616682632) (lf 6715317487938654404632) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929043885775664726162) (lf 91268592222216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 102762974726248130400632852) (lf 3547567)) (node (node (lf 118209782210711) (lf 86871887822876) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 130851950936086) (lf 35737953558553) (lf 35737953558553)) (lf 6510321749) (lf 3260743))) (node (node (node (lf 13221798021) (lf 774708756708950046) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 8264952085320225423400) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 140749837434936) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7047274567)) (node (node (lf 95118293049483) (lf 15033983072) (lf 95118293049483) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 864790089736650804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15906463885) (lf 7852433461)) (node (node (lf 29139004497941) (lf 6715371531134182948888) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 118756383326216) (lf 99517816152213) (lf 99517816152213)) (lf 65426780905495) (lf 3473693)) (node (node (lf 48932092846101) (lf 95667980976156) (lf 48932092846101) (lf 48932092846101)) (node (lf 7084382990303170461848) (lf 101166210285606) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6376054863) (lf 3359067))) (node (node (node (lf 11208417415) (lf 878307491996762156) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 8264925065921484406828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565910645915652) (lf 135254426697816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1908841)) (node (node (lf 25840603766799) (lf 85771570872336) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763674252) (lf 8265006136212335362102) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 44535523106831) (lf 1112522164304265398)) (node (node (lf 117108257235077) (lf 8264925054926368129048) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 91268994875406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076798002144061571222) (lf 3391789)) (node (node (lf 972878684850667668) (lf 954848888547295260) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 118759604551736) (lf 1564843) (lf 1564843)) (lf 123710025179345) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 116561319460899) (lf 1138823) (lf 1138823)) (node (lf 1288081174635470862) (lf 95668115193886) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 864795044384964764) (lf 118758262374436) (lf 864795044384964764) (lf 864795044384964764)) (lf 1990887)) (node (node (lf 92918464454789) (lf 864791194952532022) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727112241161) (lf 7896161321232462676012) (lf 57727112241161) (lf 57727112241161)) (lf 13356277897) (lf 7449960495)) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 1071961176664227982) (lf 14227767374) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14295916691) (lf 17248821441)) (node (node (lf 118207768879251) (lf 8265096191712208519192) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 118757188632596) (lf 135801968320663) (lf 135801968320663)) (lf 1008925627905638552) (lf 3440961))) (node (node (node (lf 2483200005) (lf 83568118489112) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 8265105202209998159902) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 135251071254566) (lf 1564847) (lf 1564847)) (lf 7852564517)) (node (node (lf 909820592747806859) (lf 1597518) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1044928033423917192) (lf 963865983540903982) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 972891882010476680) (lf 1657395038999347280)) (node (node (lf 114358941221000) (lf 7895909108658213191704) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325255864371) (lf 114358336749576) (lf 64325255864371) (lf 64325255864371)) (lf 121510599237781) (lf 3293449)) (node (node (lf 7896026205551489900690) (lf 7822176177757792567324) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339638497305) (lf 101165136543766) (lf 31339638497305) (lf 31339638497305)) (lf 6241820701) (lf 3457359))) (node (node (node (lf 4764803079) (lf 89620801503262) (lf 4764803079) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 100066832859176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140750441906360) (lf 134153572876356) (lf 140750441906360) (lf 140750441906360)) (lf 7986798631)) (node (node (lf 95117487743109) (lf 6715299469142098378768) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 105565196386356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 15906513037) (lf 134706416615636)) (node (node (lf 46732801187861) (lf 6641602569237720039448) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859493557) (lf 134149546344456) (lf 134702859493557) (lf 134702859493557)) (lf 122610110881943) (lf 3408159)) (node (node (lf 10330573028832560971784) (lf 8264952078723155656732) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 864792845495894168) (lf 1605700) (lf 864792845495894168) (lf 864792845495894168)) (lf 1843423) (lf 3318163))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 100616656707719) (lf 7822230229749414133804) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295801989) (lf 134155988795496) (lf 14295801989) (lf 14295801989)) (lf 128108541542568)) (node (node (lf 43432789794827) (lf 7084261372214724771856) (lf 43432789794827) (lf 43432789794827)) (node (lf 25841409253391) (lf 1008906378532208694) (lf 25841409253391) (lf 25841409253391)) (lf 100949364644900102929465358) (lf 1711438234393477180)) (node (node (lf 117110136348821) (lf 8264952076524132401176) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 140747018862606) (lf 65424633159703) (lf 65424633159703)) (lf 1777753) (lf 3457327)) (node (node (lf 1286173) (lf 8265096193911231774748) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 140749837434936) (lf 4362575925) (lf 4362575925)) (lf 141302345474265) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 954870333050617872) (lf 1204363) (lf 1204363)) (node (lf 104464276177038) (lf 819741998834958366) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362592287) (lf 134151425392676) (lf 4362592287) (lf 4362592287)) (lf 1925315)) (node (node (lf 11342520453) (lf 12215148598) (lf 11342520453) (lf 11342520453)) (node (lf 57728185999369) (lf 123156845821996) (lf 57728185999369) (lf 57728185999369)) (lf 15638143175) (lf 16040943791)) (node (node (lf 44531361882121) (lf 9664315408) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691405331) (lf 8265105231896812109908) (lf 3691405331) (lf 3691405331)) (lf 8929188018558074372242) (lf 3260675)) (node (node (lf 100615582834823) (lf 123155503644696) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 9002893894868871446548) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1558297154291384394) (lf 3547567))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (node (lf 55528357437477) (lf 774711500119310376) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806492703664705601592) (lf 9445777892120896274470) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 15638241477)) (node (node (lf 15944059559941) (lf 14227767363) (lf 15944059559941) (lf 15944059559941)) (node (lf 1400875) (lf 8265096203806836424750) (lf 1400875) (lf 1400875)) (lf 1044953874766004360) (lf 16577896691)) (node (node (lf 14161191059) (lf 6641539518842936737816) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 90169080578056) (lf 64325255864341) (lf 64325255864341)) (lf 9003002018649834406036) (lf 3522833)) (node (node (lf 1253401) (lf 6641602571436743295004) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 140747555733526) (lf 101717107974297) (lf 101717107974297)) (lf 15101304989) (lf 3244369))) (node (node (node (lf 4765048839) (lf 10603749406) (lf 4765048839) (lf 4765048839)) (node (lf 8412526040113556504708) (lf 963862685006020648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 129755660517446) (lf 614467) (lf 614467)) (lf 15638257863)) (node (node (lf 11611021453) (lf 83572547584016) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125925) (lf 12080234548) (lf 130303739125925) (lf 130303739125925)) (lf 1062970472298791108) (lf 2023543)) (node (node (lf 117108257235091) (lf 7822194189957278826520) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996881045) (lf 129751768203276) (lf 103915996881045) (lf 103915996881045)) (lf 135804116164807) (lf 3522847)) (node (node (lf 101715094462601) (lf 7896026204447548293148) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 1900648) (lf 516147) (lf 516147)) (lf 1826975) (lf 3473761))) (node (node (node (lf 9739988966106397196292) (lf 1008913530592428078) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298439) (lf 7084369473998944649260) (lf 127005875298439) (lf 127005875298439)) (node (lf 56630687948871) (lf 140753327095916) (lf 56630687948871) (lf 56630687948871)) (lf 16040943819)) (node (node (lf 96216999387275) (lf 6715371526736136437776) (lf 96216999387275) (lf 96216999387275)) (node (lf 11142328842320922066958) (lf 117659958689846) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 53331750412305) (lf 17248936159)) (node (node (lf 7822230220957885309074) (lf 7822239225953552613400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104703966975552176150) (lf 127552879132686) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 53332287332377) (lf 3359031)) (node (node (lf 1279072875734867980) (lf 123155772080156) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4094074925) (lf 135253218738246) (lf 4094074925) (lf 4094074925)) (lf 1013431976714764496) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (node (lf 999903581552427150) (lf 864777995108745246) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575607) (lf 107763280150566) (lf 12953575607) (lf 12953575607)) (lf 1597603)) (node (node (lf 11342651529) (lf 963875879145463872) (lf 11342651529) (lf 11342651529)) (node (lf 128105521160359) (lf 7822239238048180518958) (lf 128105521160359) (lf 128105521160359)) (lf 15638143173) (lf 7449976913)) (node (node (lf 1225023080250834952) (lf 5829873772398985314328) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16308936883) (lf 78074452492296) (lf 16308936883) (lf 16308936883)) (lf 64327403610133) (lf 3416479)) (node (node (lf 118208171532435) (lf 7084261378811794538524) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 1228822) (lf 35737953558581) (lf 35737953558581)) (lf 1827027) (lf 3293509))) (node (node (node (lf 11074117765) (lf 954852741669879836) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 7822203205952626606120) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441222253865304120) (lf 118759604551736) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 16443547813)) (node (node (lf 9887652990688889487364) (lf 14362894422) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11611234443) (lf 123156980039726) (lf 11611234443) (lf 11611234443)) (lf 15906513099) (lf 16309182643)) (node (node (lf 945853788350218387) (lf 7822131139562495524888) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025196665124454420) (lf 101164197019656) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1761367) (lf 3490073)) (node (node (lf 48929945346057) (lf 7895981168451274506268) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703145) (lf 114360215797796) (lf 106115288703145) (lf 106115288703145)) (lf 1826911) (lf 3359063))) (node (node (node (lf 13355786375) (lf 810742494416699427) (lf 13355786375) (lf 13355786375)) (node (lf 56628540203047) (lf 123156577386536) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 129756331606096) (lf 1663171) (lf 1663171)) (lf 16040911015)) (node (node (lf 11611119757) (lf 6420169578360718196752) (lf 11611119757) (lf 11611119757)) (node (lf 130303739076749) (lf 8265105214304626065460) (lf 130303739076749) (lf 130303739076749)) (lf 1062970471896088716) (lf 135805995245751)) (node (node (lf 86321931657349) (lf 6641611576436974796824) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 130851279847436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 122609976533143) (lf 3211559)) (node (node (lf 119307280490633) (lf 7822284264148849655836) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 2015350) (lf 1564861) (lf 1564861)) (lf 12987084341976450695256) (lf 3162467))) (node (node (node (lf 9740061028098951421956) (lf 864790095440904244) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8486322021408760414342) (lf 864785691690139692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12027736550504384708614) (lf 893035)) (node (node (lf 96217938911371) (lf 6715389541134645952528) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 1008911876090347584) (lf 131403384971431) (lf 131403384971431)) (lf 1843409) (lf 140753998954686)) (node (node (lf 1237015) (lf 7822284261949826400280) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 101165002326036) (lf 135802102669491) (lf 135802102669491)) (lf 119311441764505) (lf 3359035)) (node (node (lf 120958896808084) (lf 6715389548831227346974) (lf 120958896808084) (lf 120958896808084)) (node (lf 499757) (lf 134154915053656) (lf 499757) (lf 499757)) (lf 1153045214430691536) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p27120 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x351a6f5c6530d3537a6058812e9bcf1d0c3a747fd858a0faa3cdc7fd0f353796111865104c9356632c8d589bc71154326854108fd37862188ddf8bae086a3d2cd0d0f491f9e373865b1ab915ae3e787608a9f168426b454d8a9e15342d245698ad2167c2b5472f8a16159a1ccc64d0a8e11fa03dcdc1009e1f9c03d87cf0e5d0e5e1cb83e5073137762128cea9bb7002400281aa86cf00140d6436386ce0f841b14dd98b9a17da685c06b1a15375e27f86d497cf166421586fe836706cc5bf81c517cd06ce0e181c9170d06be0d98011035d37561d58dce978337546eb8bc105222fa26ebc295052e2ef26eacb3116560a4c5924dd3845200fc1274dd1882e17146b74dcf92e20ec45674b5f826605ca5adcb5d16b61a845af4dcd8d8e27c236ac5b30b0e17da369c6d50c0e1b4a6e5c017019233126e4c5f9094e17ea6e3c4ff0b6a13826e2c8070ed31fc43b44dc38b9e17da6e0c6470cd136fe15c82f89b7b190412b4dbb89f21c7a400c2f91002200c3b64db9814a03826dbc6b70da136d61ef83858ba208721bfc38506fe0faa140c429085a0a026d9c427072136c609981ac9b5f02940834dad814a040a6d5cce707d61af41934c6198be318434e8c5c9b130f746c487fe99ab33542d24da782b6369a6d4c663050117fe2108d288bfb17fc2cc85fc8f0f0f743cb87868ef71fe43bd4da78b7607fa6d2c5d10bed368e28686c09b4302940824d9f845a0afc0104d91809e36426cecc9f078a05ca1b5c36b04c9366e21084449b33004c3104d978ca211f622a847c9b2b0c6c1f54d938456197c3104c35809a013c61a4d7f8276153428b47fd8ffa1cb23f1c10b0fc51ed66bf87b49b23115423e80790e571e8c3fd872a9b1f004400b81049b1b0af418348f989ea13ec47c45238a4620143dec7f90f79362e329866e9b1320343bf4d8784421d6c11e4d858b0e1c426c1c415086d36061fa86ea88cb114c2324d7f8ff61e8a6becbbb17ae0a245e24239844208e246ac8d5119e06244644d7b87f61baa312c4530c4a11926bcc69b057a0faa6bbc2bd0156040a6bac13302e935ce0ca85d5043d35c62eb84310e0132fe2148cbe9adf35842ef4d6d8b7211a426c4d6b8ba61b9437f4d69883606041064d67883a03cc1074d4d882a35326b2c3f50b5217046b1c5e11ac310ec6afc7d90fb61e4a6aec5cf0e1e1c862128700889f17240c1820b0a961c843a8417d8bbe147c0fa417782ee00240be444d889e0f7c226473d802e00442ea8104890f01a424345618ff21cf2243c45d0ac219842434d5b885e1c0a6acc22b070e0a7c13f4d5781560bf40814d558c6a19ba6a9c32307d5354618d83929a9f01140bc4d4d87ea10ea6a5c017035935263fd87e29a8f04cc0d847f38a1616923f2c7e50cd11c6e38d87f28fcb1f943acc7fd0eb1351635b86e68fd304d41f547c58fd21f123e1c0ad02091d363e1874c9a87197433283088e4f1d5c2f087270fb934c6698874c89db13b439187529a83344c3ff4d3f8502197c33187029a7b198c13f4d3b84560a0269cc139035534de09981aa9a6b13fc2fb4c978b6e325a699c40d19111eae3d58d31901a1f42697c16d02b60082696c15702ce0082695c6150da134a615e830c991316ec6444d278b7214d2692c6611a4711742434d219a12178268fc3c519dd347622e8665090d346e115866505013466203844a9a2f16d427f84d89a2b142c29d4d13901a1eaa39cc7e90e71344635b86ce9a1f16d426c4d0d8ffa1e6a685c66504fd1efe40687be8f5f1d0c3e947238e461eba3b3c8030ecd342665887d28f8720343ff47218e421f0a683c5bd1a0b101c100475b8f3e1f3c3ad4d03880a339264cc5bd193134063ba87f90e8933fe15e8cda99fb19c43454cfb8eea1fe44024cf9857a0c2267bc2bd0d12090c1714cf58e4a2022679c0b10cfa3392678c07516511fbe39187ee99970ff46654cef880a1112676c3c5088933ae1e08c9c99d3036c1004ce7845a08bc1f54ce5857a0b9a671c0e30621338639187350235337e3c6874390061d0a3b1c729086d1c5620482bd047e336c26782e285771c543b182ba99bb0f2c5e64cdb847e336620482e099af040410e4cd58276086a669c45f08c21692668c3410fd932ce65986b097d71a145f54ccf82821b0c29b4ccd8d0a0b42665c5b10d0a1bba664c31b0fdb0af420483ea8fd716c40fa472999621e3238fc3ff0d0a1ab43f587ed0e521c7c3d588010dde16446504cc7881605840ff4cc5840207f420581789987096c5e24cc18b621bb265fc1930435042e3fd875c82130424007810a997b10dc3cac7270f291dce39387728fbf1c543ef86009977021c0cb81ea8edf1fc43b7476b901a1daa65cc133004132de2858536856309141584cb58d5a1bbc659c7ed1963200c4004caf80b20412656c417195710ec654c20f194f1e2c652c80d0e991d563ed8754994711141f083929943164c2774c9f877e32762018444993710241714c9981be325e2068200992b170c2e28a2a992710541f9843b01761e4c0fb87258e4a1d22648c0bb03ee323e08d87338e86200c3994c8d89ea322e2e185e09913058c0ff443f8c2a183410d819503261b9a21ec43f07a610f2643c5ab07e607d2642c5c51907105c1064c81813e07b22f2c4bb09ad178e2f285910bc531fe1d384130879) (q (ReplayFast.packedGroup 6 0x1c0a779c7bd0a4d3bc61388db29ddf1c643004e47883e391a776c3fb0d8e1bb2775c3b908893ba62818ee78b6a17da771c0cf1dc53b961d584369dc7030c0104ee1847e0aaa76fc5a109b93b763c288089db709bc1c84ed9886e3b5e39486ee9dab168c26e4ed381ae04ba768c3151d4b0fec75286ec9d9f197c13d4b7982122de2763c40d1d8d3b36287813e9d970a1c6134ec984e203ec1834ec78b6e3a12762c5cb01e60842761c2e11d8318f412a4ebf878a021c0f54ebd880a3a6a75dc50b0ac93ae636183609d6f096c1b94eb582d20d82759c06300413ac602c810c9d5f20243d885da9d5b174465f4eab9b8a0b32748c42d1d213a7e2028e9e9d5319f41734ea7828e07d2752ccfb06793a8e1b283e905c53a8605881f89d3f1094387844a9d3b05bc0ff4e9b8842112a74cc42106193a5e2db87a69d2b0c543bf4e93829e07e2748c0fd07093a3e1e2844c9d1b1c3c745c4251a313a2607e830c9d0f196413d47738ee61eca742c0d304013a0e3a1873a993b107c1d98c9c849f010c1274e8184d20c1a73fc63904a139f62db8d049cf716dc1004db183a236c273cc6391cef00e41294cb980c232e269dc0631a751e0617c876f0f011e9627c87a49ceb173c37f4e73807e04ba70ec5211c39392e0318e4a9c03101c2224d978c1e38023d2c4650f4a365a733c0431ccd39c62ea821c9cdf18e46c54e6d8d720c9a72bc641008e395a735c067070e09fa734c41f19d519e633c82c69cb30a6c72c4e67854a18e4317c35104a90cd619a862f04751cc631884648cf712ec33d472b86360e52389c66504f901de395807685b70d2c16d40bf8e261cc405f4e658c7e0952731c5990acd39862048ce49cbf063c09f4e5d8c72094a72dc421193d0b6e16d824e847318c411c875b08cd396632c86391caf09fc13e82550eba094a72ac64104a9394e32082529ca3016c0eb80a09c9f00e41274e2382c2379620587f58b7a07fa270c71108821c0a26dc4db0b3a1382131c10b04c6379400b8e2284c7194402b810b0fea098a726c91b123a15c448c4d3b860a197c69d42eb82660bac6d84e4b860a1f82724c429072914be28a86bd027d14ae297852a9c8f0eec222467585b219d40534e45883e111a721c5df0f061f4a720c31b06b938fe331827c9c7b15d448d42c5858a188271dc40306bd38e61a7844307a1029e05382c69c6f108c2254e358ca638c2719c5bd0f4d38c6319866e9bc710ac1f54aed944e060457645799bc615042bc4e2f87c60802716c37d036138ae32e8d229c5310c4713c5d7043938962da84d69c470da40d84e2182ba04fa70fc02d0c49387631684669c370f7c1cd47c58b4217ea3d3c40703fd15e63d387c50af1303618e813e8fe31fc46064e198b7a07f26eac02d0c8e18943d2847e9acb16e469fc5350b461362674c5a10bed335e3db879c999b174410c4c91897a02ba406cca50419200e323847c8ff7030401047f988520e123fbc5b703f91fc6608828d18111f8632f827c8fb71ce4001417d8b5605f238dc63b0e351f663858d648c930ff4648407f8c9201fa3e7c22b1a7d1f361ff8ccc873311541cc47cb886637523e4c5bd19d108f6110823c8477088411d42678446099a23fc45508fd098e111826284c3088c1304797885a335a3abc7970ead1d2e3cb874a8e6f1e5c39b47858fb61e123d8c7db0fb11e263ed87b08e7f1f6c39f471d8f121c7238cc7cf0e311ea63e787a88e6b1fc439a47758ff21dd23c1c8030f051c5e40187168f8f20343e34777901a1dda3dbc7f70f6d1c4e3fd87128c031f8430045978f9a165a3e3c7c70b2d1e163e585968f071f242cb43dd8f0a0f723c0c78307b91c5e3c083dc80071c5c00147138e26000a38cc71900051c7638e80029c2f18543454e158b6e36926f2c0571bc90a0611582809b7b08a46de4d7f88c235fa6cbc0571b2d359e2e58d669b8310846774d5780c6355a163c22d058d09f6115827c84f708ac13d42578452095a12ac22904a90946114825084a708a41294279845609e2193c22f064d145e2308516849f08a41274cc18802330269ec0671a7935660338d589ad710ac6b54d1b80d6346a6a4c3e907ce0e4a664c18b00410bae07a802085cb0b941f182ea8f47017c69142658c8e09946a48dc08ebb109c66447498e920f743ed8784853b017414e855c84cb088c22a875d0f46099423f83690a7e06c2709c4bd09b91f8e1bd83ea8cd3196c338862080ff0a3403f87e30cd138460508007020d34f6115838f1a79383e1c483ce9b9716f46e5455d845615723ddc8030f75383666f84349a3b01ac68e446788a6119a6d4c06704560e3c6d44e0b8cca37ba704c0a90b4937be0328d228abb198c6f745578aba155a295c52b0b49381e2dc85368d9318b429086c89c0b173c2fd477f901a1dfc1ee4e0388120d92700c6150d3537fe2128c9e9a1708ac685453d806e028229cc5390b3614f26fec5bb03f937ee3378df98c0a1a6a6fbc6351beb19543374df38b4616842b14df187d20c1a36cc3e3060d0d361a6834307d51ace35986d880ff088c03f4d8586fa0faa3fac2ed020d15ae2b587a88f3f134c26285a48aaf155c2d2471b9b0a1b3a13fc22b04fd193e38d879e86d71fec3fa407f8c9e0daa03ec42f07d5000603e800100fd37be1c4827e9bdb19c434d4d4783a6) (ReplayFast.packedGroup 6 0x172c50d903b041d41c657c83a7132d41be1f48308a0db337c21d506b994e10ea834c3631ca614e2833c415082e2832832c1a50435418e33882e2a0c312f480b4da99b521f3c0318fa8a0bf1f3c0318e269bf3180c6fc505d856e0faa82dc6891fa9416654b8fd313ed0b161f483e30589264e4c981891281415e1f483e306bd415607f802099ab086c66a81b095eb25e457a81831435414e3888be08c9f0c7c36040318c9e00c239fc73f0f25414618e8020a09f1a2412582e2a09b10243f68ce7063e1882825c5b908d23f7c2994f0f9ace1074787436d85e60db4104504999ea1bba823cca5041d080e2de8202a08b1b0c1b24ff182d23fea371c6e31fe13a762de840b1d3a1f240ff87971b96410e0ac8020a0830c24819830ca07f12ec25e82c6a07b2fec5df828917910b1667382c507d540ee57780e9143540e620b84131435397601f8e5ca06f038c7138a28a06b00fc6dc502d882a40b22aec0630ab940ce031827ea063337c21e502f96aa2f4c0898b68a05b104c551502b822e2d526cccd990c42006c083502987d60d041705027863e0faa812c1890411408e30386030dcd3f3e7e78364a043329480f4ff988123fe2514ca29156203a4506501f957e2c546b38a32a03b01d44cb4a2981ce03ac514501b857e041a80cc2bf202f086c10e8061020d40566538434a027005c0d8501180b23ea2807d007161940362de8201099e2f4a805cb2920122f123d1c4b70f4612b2804c05d04f1334615e840919a20b82803c7112001401605582c6a00703a42e5820ea0031c245f04fff8afa3aea7fec24905c93fee234858b0a713fe61718ff786820faa7fac5d708621c0a0b7c16f04053fce34c86209fe31b743104fc18b763f0233dc2c10cf53fbe2e4820e9fdb105c1074feb81d232b27f4c40d01be0b9a7f3c79508753f9621483ea9fc7102c74e4fe1831217241064fdf8b46135a7eec40902de037c1014fdb848e0ad27ecc2c31d013f5e2d88f509fab11ac3214fd3999616c467a8f509fa30ec421e4fcf87d20ba27e6c0750399392618d8e489f97102c0ff4fc9857a0b8a7acc5c31eb1372e0038dca9f4f01ac7d34f1f88563c7a79ec50b1e793dfe2e48f7e9d4f0fe4753402b80561cc211cc033047138b609c8e2c8577089415d4faf88023eba7bdc0330e613bb631f8f7a9c3b16b47764031806238726d8c05b1b613a162068e849d3b16ec74e42db807e0b6a7e3c423070939e63b18d7a9cdb101c6444349869239b2729c0471ca536f61538e788e43011c6de4669884a1c8433486fe9f8b108c7b14fc3885e1a641368cf89f8307fc10080a51a5d3ae620085b10e8632c40fa8eb919813efe2d68149080207d26d9c2691b653ef606a8f489f771c446b84fb98b8216ac2ef4fb7881632223edc0a300521f6a7dac5c903060832740c4271d013ece2eb84310dfd3ec60c9842907213ace184830d014a3aca7d7c5b103ed3eb62de82009f5708fc15a4fa98862085a1bcc4c309a216921bbc37907ae0dda276c5cb09da082a7d3c6651a461754140c281043501ee012862700f539b609a8e6c9f4b016c09981d103613e8e030810c9b3300546cc4d9189ca36427d0c29f1c61348632f8dec8d931c1c69086ee85bf00fc16f464f8c9e1b227cfc19b03cd3e760e880a085bf18f416f82529f37196c34d4f9980ce0e1c13c4f9780c604327cac5b108021bba7c9cca708711c4e03587128f231da43c847db8fb605426f5c6711bd53e4632c866e9f1f19543814f8d8cb23e32695cd2b0d1536463258d909f1b0a7c3374d93853619ba1ccc6711b2501de03b83989f1709241704f8988ca1e6c03c4f878b8a3d4a7c2c65904f93e0e1f98f81882e10e27bfc18304153df6332806b1cad3dee1a982509ef305a41e181e89eef118422e85649eeb19dc2d24f73845a08ac1834f718b7602b42d24f6f8b563a9a0d2c19f034a00827b6c50b0afa14d27b5c45b08be135a7b4c4290baa069c10d4f678b563d427b2c4290326085a7b1c5d5032a086a7b0c4290346085a7afc5ab1ea21ebc2ef4f5d89ee170c7adc5ab1ea21ebc2f04f5981d213dc1078d310bc51cde39b87dc9eaf036c1014f558b4616842b34f53841e0b4e69885de859f0b4c1ea82ce9e7b15fc79e4f5187fa02ec0fb4edd8e123b72293c5090ae6149a7a7c16106c53d3631f82569e970f6c19f430f8ba61bfa185c30f07ce0c2a7a4c1631bf93c662058f189e8f026415a4f458a121f1a7a1c269072d3b7676e86ee9e3f1b9478f4f418da631ea79fc0e304213cf60b185349e7709a46a4cd4906113ce676e8eec9e6f06640f54f35885e1c02799c5b7198d3cc606a81fc9e5f17342c185f69e5b109438784489e57198c13d4f29884a1112793c513027d3c962108cec9e47101c723444988060f042244f2180c609e217cc2b901e60be2779cef310093c7e0cd83949e3b173c2fc4f1b8ba61c8278cc16103f51dce17c877309dd3ae60a08eb89e2f10846754f1584d609c41e64f13826e1aee35d85169e23100c2244e9b88063a6a702c70f1c093c3e78582f89e1b18f41284f0b8eaa1dc2784c25b05e53c1e67d833a9e0b08cc16683db06753c0e1f183df07c209a4780c3090de60e4a77fc2b90ffe201c3b587690fde0bd41668efd85121aa277dc76b05f13be606a8d069def0ae41684ef58b9e))) (q (q (ReplayFast.packedGroup 6 0x36bc514cfe3081616f471187c91b96410a3b2d01907fe2afc15c8425218e1c1412f840b0d0a28a43b287ff1dee1bbc05885ad02de2c6a514ca33083a28a465290bb0efe082484e8af9062605fc8445043a0863f2a86dc5bd19a543561ae863f06c1431e226900ea18b0ffc16890b99b8a1bc276dc4291db53f9618d8fe4a15f0ae478750a78162341a84dd03f07d5425e12c83929ddf0594862425f93ee2afc84b901884bb097c12e8eeea12f0ae405d8fd70e8e1da43e6508580b20282840c7290875413e3948cc0a09b0c6c8704a4180ea2902823c423043941162dc84d6a03b17540d3821e9e1f1a54787501ba10a3f5a80cc015152d2dce2118cea96e342bc53d4b238526309a58fc74b16452a8e05d81188cc7198c1ca49fb963e2dcc1488b7086db28ec4d889fb07fe0ae41b68fd6941b2a8c506909b1562106c8634aef817626c250dd08114362bbc3a0841d0b96411a803c7470ed20b3a1b6c36d0e810a361468b2b178e0a3c5f44f8f8bae334a765c6531f1d3a0e075811a9cd7144c2b24cdf99be10e2608ce83039d30262d78e6a90b7216c6088ecb1691216e42d828f052a302213ad0db04ea2942778c5af07e639ae0a481f49c4f016402e830699a3065c7784b3da1aa2c3259bc0e7212d29665a88c31050e306243bc409068221da42dcb3705122cea13ad0f315f100568038015084a2c320d5c4010fd5005600a900e8037400c57f401590b62cf400d81ab021e005432f82750bfe3684668401583562cf41d983bf00360af413f9041002a4044867485b8356006c59e83bf07660f0415e810f14be216c13a8a59203a2ca252cc4091ffe389a42dce6b2066085a00dc40908962cf41d983bf10b61c140d582bd060e33e4204810f0d2e1a6400d801514b241341258d7d1c620b8a52ccc9914b14046204904e94b327ec52689b114b2106c2009003214e1d3a00dc2bd081204146d0801b05c2092c867485b993e216a713cf8b0141216e59e81ab057a33e486187ed1ff20d047188d7d10b52cf66e081aa90b70af4204885b209e433a0d5d007167a06ac5868b6587820efc1d982791e42019c6d48af9132e28a4519818116c936b602d90108357401c0d58b0c9aef10048224cf1816243c2591c80b0de121de16b83ea83572cf443b81ab07660efc1e08b231c4e33c402c8b692172039c6618a1a9647016c0309018835710241d983bf0782043c0d5901b16460b841728d771b5a389e551896721ba28326d6c2f116d238d46be90b89647043c6d68fff1c4e29045518967141a01d40c08b22a0370f041df83b30356043c12480a121ee33c66788949149a43744fd41ab821e376c0d580a1002e040c80cd0f71c4f33c485c8b6890ef21dc2eb8dae99e3330c67889789b5f086c030821c912b02847ff803703f521de204810f10ee225410b8daf20360b8244ac877167a0efc1d983c1112a2f145948bbb050e297a44ac409021e02847ff800905c206c42ea907890ef225459e83bf076621dc204824906a20fac6cf8e27027e167c10d4e27a032389a178cbc516d20bc45ed50f7948233c44b35019842a043c80c8895967a0ecc20483c1021e0fa418e834105c222546d7cdaf042d225608781b10baa41fa43bc877112a330c42d4fff806a028237ac6e70dea3ffa7eec6cf06bd2f2e02d81aa9773362c7c7866e967b401c204844516192ce659c8b3c966316ec7ee46638cc6018c13e46fd8cde362c32a86fc964f376c02d80a08e67145c2d241199f5e1ccc08c4b25964a0a441458bb8964b2c9c1428b24851b2f2c146828b16612f2e5e58297164d43d632a86e70c0e19ba1a3c34707d543ce1d489969c23016470850f18e4a3eba877c409049205ac1ae50ed80b606c2875cecf1e561bf2874c05d1c7d439e18683070cbe439602e827e9db7068c76d50078866401a867c42f219d438e03a8a589ca3376c72850e1834e0e521bac18106e905be2dd816ea1bf3cac68d827900ce15a25a9c07514bd2ce659c828916a543760c08b9ea08b1fac66081412089436e86d83b1074e293286dc979074a252282fc5d70862417a86cc3f50dd9435e3728702a1a7434c1f550d5932e0ec452f50d38bae41e2868c23f05c93e7e1db8f9ea19f1a6434b904ca19b13e480180e919c1432e2e48caca13b2afc84e8a32a19302ec5aa50c79bce400a862c24506c5430e2178699061243063318ff49b53175c7678da91fe942fe0738caca17b09a47d850bb81ce0db285cca4101ce27ea85bc4310bae420a85ac1db043542ce20b9002a16328147e989a4a15f3f4c4ec50ad8b36168c26f509982d20c7484c50ab845e4142854ccf51f5d429e65887430b623ebc37780b10cfa398276fc5991dbd429616083ea86db32943b5836d0efd33260c88cc8a1471a1415c82cc8407037c10150a19452427e087909699c333843a9509da10e359c588509b94ce3f5c4e25081a10229ea84cc18b1d99425e0848b68a12b16c43775093883a083a848c31d0fd9423e2d88401210a07d2846c58503d541560809054a1171c447d950898dca0e52227c509089d3d5e0b58f56a10f039c20e8feea10b33d46605083a0fe3c62840cfd713b141fe10e80a5202d41f6033827c997f175c65f507b963a15cc58d5079843a02ac80b50778d9e0d8280cc40920320faa83ac15902d60082839ca1b15de) (ReplayFast.packedGroup 6 0x32c17441038032004c08143db87b60c4c82182f28fd7005c0088106867b006c5864135884a43e200dc01b026a0cf452f89f70e92109487c84050e0a44646528a3315f2106c8a14749884a44c219ec01b026a297c2128405057a0fac673801503e20cf43a4870513ee005457182bd1a560fac18991368e9344e415e90c31ae23ecc34b86bd19ee188219ec405077244fc80e86f3194504d652f801b229604d44fb43338b721694262853a826b04d419980151536284c073909e866704d42028425067a0f142238705157e100420287491f5e1fac0588a330666407a19ec425080a1d247d780b106791d2681087408dd319f4172433d9a5616c419e466988323a5209ac01515c610140f881350cd11ae635c86d08cd316c420284251a560cf619e82b707f22afc4cb8af91d4e106418a8748867b16c417083eb04620c4c4cb833987f2051c8888ea6826b02c47d787450eea02c400a8abf026a0adc6704135884a10141f59139062634ac1fc8ce70bae265c57c814708320ce419e81350e0a1ba47d98b910d7a1a243344ce187f22be420c8ce0a2971094898801a86671074199514981ba0b8219cc3eb06260ce28a3c6bf0a260c9a8a2c7051d79450e8018b14a1af2c3486b8af8a2830c8c1c9433b862a0cea89fc269084e33e289ec5150d8144ee19283eaa273186c00f83269d4b1b1c2d6814b1d4944de4cb814706713bae20f8eea9d530adc7545135829627ba899d12119ea387282ec3ad19be3a9a156c22904560ab2680c14f1a0133b612080dd05c907c62118cec826b02c401e81f102e61d0409a905d0efd44c62028eeaa25f0c841ca433987f216c419c87eaa25b108c87cc4050895435e1cf8ae2a16303a47bf5073828e2df2837c42b21ad407620f83b9088d3d0e34a84ee9b6710a480e4ce195f2265c0a383150e9207c24f5cca71fc11d1e1348e8106160fa4670401b93ee006c54b42d1841605fc7a18db30de641ba00dc2d1003610cc7eb8741194a42c420b900313d5006e168801b1fae1d1c3b48741194a02ec51990f920e60f643e6437388361ddc65283710412096612c80e3060d006e1688a5f1fae1d1c3b48741194a02ec1b98a230f9a0f6400d437387720dca3b2c7650e890cde2008336a0b30c846d942d185a2283482c512b8a1e1434193512987d619e61808678a2270ee42264ca384d2108c65142d185a2297a7d8cd711f661c7621f8f9a829b05140a6871c85a30b441b9c373089934ae4cb83a315f10b4600a8ae305a227da355c63b1a550b461ce83c507722a5c1b982d1132d0dce382905885a335c47d9868d0dae3f5c3a387ef0ed21cd43a0877701760ffc57c8b15062a1a1427c911305a21aac08f823107b2199c037837304b20aba331cf650326198c7d842fb8c7a0bea893c2bd19ca0b8c3aac03f0c72095217dc03904a90bde17d83d905ed0f7631a866f0c1e1b42199c4010b621d3c3aa8cb10dde330433e833305ce0adc1ee5125a1e2168c6b643378e8632c43f583371981448e32c9032a2430fe42d7814f03e9447e209843899e710042d88743196233ca88ec03702e50ce63a2874b0eea202c19c86ef046219f41714fe188363f8288dc6030da1446620085b10e821ffc679cfaf19e61bba88bc18b064d444e1fd91131fad401e05d90071fad44560238e54a227051c888c7450eea0ce2887c6350da144368868ac307562b9a886c3a1074a2b32885c421088d3406680833ca21320243928ea6a20f002400880a0963f16c42008b1f1f5d441617382e3220700fc73251018b42136287fc1151651438e1f882cc9fe71a5c7f9503b87e20b4253dc3c314f5403e5a286a7169140366d08da980ca0164258425f8d3e311208cc30d0612018c6d04015a01e36a412f8e2901c643fc00a810f08060f041df8a97023240ec59490e30d0a13e48068bd8a19311cc0b88d26a07710b481d50bb8b72137c2d1853a93d727ac3848fd2a0772254080805b042d394681b803906b936a68078c9d201e43fc1df83c1080600540878a971ca236a459490bb112a016481d8b68a17736a4594810f13b242ec8644e5187820efc5198a5f132e043c0c08075173e394459450b194461c248585071a0e22c3287fd00f04be43f62018d9aa1c7438c4c550fb8586032464850f981762d9c58a50f78c7218d41b14a2f830a06045174b538c2a18343734119932e2a5c4fb80bb16a60462879c57d0a1643c62348d26a1c312e426f50dd8c761a2a670c6f319c142f6116822b061142862e987029ee704147b9503786ba43541294ce185fe0e4a5b8c50b0afa16e4234853296cf03a427c8ce114812d96319866f15df18343454aa3834606740104a7b863642f2520c41b20050db618683070cbe09fa12fc25f06da0ecc8074a1b97c228363848b0c86db0db480747f38b721fca1b6d0a11a0e100c212801504be0efc225870521422d541e08b6516e20db471480e3141a330c5778a7a86db40dc1b64a0d94ce27145208aa286db043c506810914362d9c20c825b06d9428608790a10bae10c483f50c7800a041a520ca4112cd19e60558678a1773ffc01a800f01c136a64bc8075149929ee2118a7b147636a46614f578b7a102c7ab509d8a261692844c3f10875410e12c839084bf431c12f8710a0331d443b2c5610395097e12f840b084a339c3b285d721b6)) (q (ReplayFast.packedGroup 6 0x7443e9874319623ebc7ca8837816219f426d44618b8622ba0e8c1d109e620dc23088b8906f475c45f41d18b62177c279845b08ba12bc304861b17ee2c7c2cc8f770d9e22e422d8577106e074428d4bf789e611825f9ccf51f2914863a18cb1035614846604ba98d8605048474b818b9e334a2f6c5e70bda334a58fc45f08b63dac26c867d148b02c48548f94935f116c5fa446188be116c23085b90a66411426c86c30cfa02c458f49ab98ce151c5d847e387021f8a4a2c14b028e26ba03bca45135605244a2404b809601da2a2c3ff0d0a16a4377402d8c5600b228ec51d174215145fb451d8a8615045d4451b8a3a2e0428d8b888a3b147c28e8bf2a3eb16cc2fb51f397ae0a4c5e651f18fa632327cec4010ec63e52401c05b1f39119602984e7100500b601684648c5f010c31741d5a0fe40aa03cc13303aa06c2011c023022e01e2140c387050147be27d80e723d147b620b85c51ac542be07990aea3d70ffc34286c8a3d317142d4870722d1479e2e286c8a3cb101467951e381d213dc8b5417d8f1a1e4c3a18cb10f6205f466051e1829206ac3d791d6a3bf1744211821a88cf18c4233510386a6440a8eec4090fda476e852869a978f2ef45e38287165508f6019823ca3b33a4434d506da0da321a8ebc5711f7147562da85f89c770c6c71d51d38b46167429951d18522304a6c3c5b90a65119e6c38466a39f017413e51cd81ae0b92832c42320c939e61f786851cf1472e0c0841b1fed32de2d9857b196d3f3e204823f1f9d47262d885db1a1233028e3c1ab1bce08327dacea71bce3ed275ac31b076e3ad28e2c4051c8d470e21685d71c52086c0c59054a3830fd43428ed7211146fe35687ef0fad46f62d588e69e1f03cc7874ef39c3a1b1c77951bb87f207d28dcc0631f0944f63ca843c80f70a5403d50258836409282cc3bd20b13bbe1e18eee9edf0fe47b750bd864a44f2132c05704c9098e03082629d6742f47594edd87ea3b72782c3f71e090bae03082ea8d9316a436451b187e646c28dbc95d0aea2a528dac3ff0dd946ce0c6813ea363337c0fb4e5f82aa397a8d7cb45050e308a8d6c7431f7d45860739160a357105c7da46cb863e1b2c360509381ce424a8d4c31b03690386007800501c145ee8bd85e0886f1e3421b51a787e6358a8d2c3fd03e9468e258845b08d61882710c009063a057481b416f881605ba287c50f1c4146865948bd7051e2f126d1c31f1b45467e83a81fea33b0fcc0fb519b9ebe267a72fc5131cbd46668b2843c97f72fec14b8b2e960718d431c835e92ff46644bf8575160546662bb85711301465e51685711461465620590ab06c20d7c1149074a3270fd47c0519182fe3fda680c3c302d234028c0c2292301463e2e28727041546360688020a3170c6c8c4c42b0721388618e8e20a30f18f473b4e5f863a397a169c5c505a6082a8c2c4170875368e3658da29c7b38f446b5183813a04b28c0c22b05553a8e2048ea2a2ff00dc1b25165944a45944fe514188561b748a0517d87be0d728bdcd31041943fe5b490ff17a53fde2e282d3041932a620b8ca886970d2c7fb4de38636378a8bcc555043545de8ad89950ae226428bac3e907c60d92815cbd320562ca28afd15f161545ce0ca85850ac94146673905107d545c6394843ca2df17647264fdd845208bc7ee508187ea420486c516d928615dc5164fad81aa3eb27eec61d0c163f72607c2cb181d45ae2e2841722d31784698820ea2cf102c30a9005204d45961d28a1ca2c726142bb8b06a2c310747c34eb788323ada8afc571160d3d4e2e284171ea543561d883a711ed41de1b086b7171f435483b4b4797622d1c0dc8b8ea2bb1ec42f1515b8aea15dc58c5013801e404a104c41d0411456620e8fb4a2af019c2b251559ca63c346e984da983308cc60c5095829e444489046e988021d0c6588faf212a02c437442ef8e9a3ed2104cca50eee1dfc10482ef06e144262d8910919953a2e0cb8271072d2bd66e9824f03f5286e1f5837b060d006e00d8a1a9327264c57a401b9d16006a1bac41b06e9454e3198cfc995b0fd4656463f8c7e1b428a8c6b70da2180c6a24f3d8b763cf2886c5bb040128be1dc83bf064d264e5178992a03b44345268a47073e29421c6c38d2039006e00d8a1a82232d54594811116d1431e00390c6a29f075c10d401b826a006a8a6c007000a04128a5d10721d9450e01c80a0a273174c3805137813e0aaa89ac5d31e69407609c86bc848b0f0c122809305551af635e83268037005400d8ae2a00f1d3c520401b952e006c80389f69d270fe42d78e9282bf16f40af901ca0b3063482c513187ea0e7c70e87291b0544661dd844c9e230efc78850658baa4192101c40d04050dce0c08372a00f08cc3429006a1f30eac586509f851e30c284bc0671a7141860a39134a08717543975021849e42ea80fc2331775328e18a8ca2a03b036c0fe477b87ea1bba3a8c5a120c10dd63a8877b06e9400615c83f70e2d0dd618a83a306e91d9e1fd86f08dd732c437583318ece1c5c19882cc8ea71d3c3a987170ede0c4c84b82f29ee7101c71b4cad8e1232b219ec3ad20623a9a00dc01b06793a5612091489a5700640098f729a03162c6404ce18b7211a426f401b80361c4219ed0010679328e1fc8ca28d3b2f645ed869d17ad328e68091209723) (ReplayFast.packedGroup 6 0x46360a0874303551cfe0e7873f087146166528c84a2f717441c2800d0435406620b90190419333e3a18cb10356333c3765173813207b2894cca51acd436e2db8f1ca19f0b5c16e83ea9f1302540448020809b009c0268f88a157029401e800ca153087483ac3df04014196729918709b540c61b18e5321753d468188f508ce319c432e8620a0ab47a41e986c8a0a30fd48c250458b4e177a3edc1ab0fb63eba7f9c46d01b613627e0c5b50a0617ea7c7c18d032e2c2265ccde30dcd1bde25f86f70b4900360068cb89f0300348e14f77801a41927b5c00d233d3cc600691949de700348554ee5801a4142771c00d20e92a8e0068aa2999300346644eb3801a3fca514c00d14513a760068e9c9d5f003482a4e89801a433a162c00d05891b8e00686e29ce300347e04e61801a3aca1ccc00d0731069600681a49a5b00346964d2f801a34ba72ac00d1dc50bae00682ea9b3f00346cf4621801a1882010c00d0041012e013804a854f00e41534e458a62353a71fc5091c6f16b47794d999c7e0e5413c4d8d90121c947b74c8b873e447a3cdc6330d1500ae32c82a121c9008e015879b004515e602785788af713dc64545338a1615ec2994d2989f6358a669c4252141319e1f483e306b9314e0238e531cc23952167c233059d2c2600680c523191fee00680cd0ff525164a58a49075a294a03bc94500ed25fe4bf8b08986f003431e839886cf00241b34c1d801a45047f94b09960a2c242b9898298230fbc7724c0381fa3d925fbc0fd085a34a25c0c3ef075a10e2591c42d1d11231e1fa8dd0801b2e0459188c7001a2fda5fcc5d90e212efe2e98eba966b174c2b14b23801a1c420fcc40103f121163828134803f151c5e8400d801a231c00f8844914b01d408e401f9932007a3f8c41f0fe1224e1d98d5090e3108467c4851880a3c92412c0d305c1007e00f800d1821207e1fe8c088fe30ecc395401f803e16f47c7401f90e20034463801f09e616a438388510fa632c42a247bd988647445a5452596720a1c14a8c36850b1fc42928285164517c62d484619d5e151200fc00d118e2f4c230801f103d118600688c717a617c4230400d801a357230bc0d709b118268d78bbe8bdb16b4284814b1de516fe214821a8a4b30741448c408a430eec6e044d7880638da23dc4031125117e40b8f6e88bb10140f8445b81fa11ea228c0b1025500365c0800d0be2231a006cb81118e003440f8b81118e00342798461003f117c22d87bc801b2e046338c5308a215bc463800d114a178c3e98cb1003d01ee20b9088801b231c228856f18ce22942f187d319621484669861718a6117c22d85bd09ae436c2df85d3094a129c29281b70c1211740068bf918062cd4663825700f62f0a292c8c70a8a2092290cc670bae17b446390db114a148200fc01f0a49334e63384510dee334c2f787108c2f314c30b86090d15319e6338b811821320e1e28e0098cf10942de8cd30dee3462629cc990bda304642288c68bdb11442f68bd2970316d45c048bf882a10ea44ed1bf0bc5214642885e08f7b16f444e445188a2231c5ea87bd21b621162f888448f7b11745e885d30df61ef445f4bf797c2229638688a49357105c1f9843a90d703f47144867a356329c7c048498aea35ba412c867104a212443585a913552fce2d583f323d92fc62d483f523d92f1e6048149182126ae2ba89ab23552dee38590d8964b357c21c4b1f8b561922428c5c30b8a21424d7c7af1edd26ae69885dc917316e429d48b18856175c10d8fb307161132457c41d1f69207e45784f7103d229e1939128913b035426c416f81aa05ba26fc67d09bd224e1d98e449113100c41c48838dce21ee2188f6290eb16f479848698862405a3b1c3fb0ec6387242cc5d522e520f604d81ec90730c6c1d98360906f0c6c1d9841f0721205e3d785e2901f2c945e347df8fa632c470e42a7854e09523dec54117bd114622884ff0bfa1c1429047a19356314a3a3c5d30ac91c5e2118e708d2310846c6461f8b3207fa30dc42b0e8d184609082e488cf174c2d240338066119a2f8c707003d17ae2e2841b22f514962a288388a43007c422447b885a0872230c4f5107911462db8b80857705245c3414d97e606aa072c5c9190502ee11282270e2d00c620e91ee803f007c29288c6805b0c6c1d98eb8803f007c2d884610176007c228845b0fa21f4c3eb87dd0ed6344c3a18cb10a421cd43f781ab1f5e33047ca8141016200b4361867d0f321e8485d84db101e140440b88a71fa619fc05985c310d200c436286b511063f3c42c80e501d61a5417b811d051e1aba072c869080221d415d91e50eba1e1c44e8413112500c631680310fbe053434880e508f613c205dc01f08b62fc42f58501017517ae00f85eb118e16c47d787430fa6118623085e08177207c05d89af003e17ac46385b10c3e185c30886090c36116c38888af10e232343e991e51b3221ec34d80eb0d2a2dea2f5c7bd135e17ac2f88cd2903305040d547bd88b62fc2292c4ff117107463a287bd0a49007e00f84f319623e5422d8743106e3eba00fc7d3163e007c2b785b1118e11842ef401f83a213cc22d845d095a12bc0f786110c12007c006861b0cde027c04e8b1f1032005444486d102e644cc29c88b0963f13cc45cc5b5163d222640c801511110746279845b08c2)))) (q (q (q (ReplayFast.packedGroup 6 0x170c2e08a56964b0fcc6b74a1b8d861ffc86c48bb87ea41aa45ac78b0875208627b8820912f16f47f94803806e200a449c5d5235d222e202910a8c63107c449423d8c6208f233dc6351b6d0b161f382c4854f18e415345458d0e19ea198c7070a8909761fb83308447088c12e48859b5e3352440c42714350f6e1eb83da90f3388c74e486f88163daa433c3ff21451ece2e9919f0dfd00366ef800d1c51164e20a85910b2613bc3b987b307aa3f9a431cb250bbd218689487d0845f08b4117842507d521561e18ea4904b1034412484f8e122282426c5d10b1a14142fb48478c620132420cc31051231c2419c09d230120a61f9906c904713dc741482181d62c7a00cc1d3003116ce27d8bf28b0716ac646453389ea2fca208c40906b90d7e200870b074a10e2072c53301ca210420888230b661c24115822f10520d7c41082291066160c430483387e6104c88f918919bd20a64148833074e225a414c22b045e0d7c410c3df0dca0e4a2d9c4110a66039442084330c16002c00e861d0da205cc41085b2904714cc07288410866182c005801d0c3a208c42386d102e620864148cb71a56208484787051ad5211e20888410e12219a411c4110a66039442087091d4216ce305800b003a18743688173196e34ac5ca44118a660394420860b0016007430e87091046210407285330e12211c20885b319cd211e1ce83f3045e08a421c8cdf0f1a1b0c3a181ab028232dc90985b306c9209e361888090471b440b98cb7242516ce1ce840910de160e8b88cca8a6703944208827073a14cc1db85b30b064804361870907e6337a2c1c8b50c161874367884101ca209c29983f30b5e0e7438483b70b6610e43c6874303ea050470191b10b0608a466f8f9d0a3e303c43745b388223d8c42645338c16187436885331a56208c38288b51116328c6b588968a67160c2e685b30a6632dc0e98ebb091247d2413c6130c1608ac11491370cde209a411c8b52266222a174c5b107e610ec8c4908081cb208c420870901ca0ba442784170826211c8b88f94908f1a145ab8ead108d213e2d891c110dd0ba6072870905d2105c20988551d5a225a174c5b107e608b41148cdf23623e7421c80b10cfa1e341748743081206ac695814124050396384839d1176218c437886711160cdc1cf874f112e3ab4427885502fe0392431c5b123823f4c20b84151036218c42a486788120d7a411c8231065200615c86951002332a411c841104621e441d85b10e12219c4378409067a222a433c5b11ea2219a43cc83b0b620eb4445840910de1c247e98867a382206c20a88639d2221e2411c709003a004c0d684331046218c1ce884f1051218e2d883f310aa20cc20b886720ba2212411c709045a08a443181ab1f5e050405892170d86330440587951046336490a4823803a004c0d685b104560e748c5920d109a10244118c7f112d218e384801d002606b4219822b0e96202c7ca9219073a462c906840910c548663a5880b1f2a19f411682291936485290bc22906c6380c1ce9215a42a105c42a52158b620fcc41188bb10ce470442352139a5620848474b9590422e52701c22f0452380a411c82323831c248e0520d8e120d7a8ecc6190c2647647fa518d876a48328c4c6c30f1a46341b1435f845e08a41af8ba906b93a862d883f3045a08bc114840906be0d7436181410dda20243928ea105c13a9611782291d493f762da8da49d4b0d740b48fdc96af1a1443048638d0a218a165d21316ae0b2c5aa47298e520f5c752504f862a3a92822c5c51ad12dee2d48b7a99bf413c21c488f87e6337c778484d882e104c4264881828232da183c22b045a10b4183487d8aee411241fc5a9210120ee2188ce690631c2c461482190762084418483b907620fc440482d8b861772414c82d1051218e4318823074e2182414c87d111e0eb441450938466305a156c425055941ce2e290929b130ae46c447a18a0a1b52156c86f0d0a0ab228ec51d0f41367614186130c1619ba695cd2b11150c1e07e8306855b339c15686130506182c114822b0cde35f2695c6c711690ab642e8407055a34ac42042ad8c320ab43cd8bd89a57101c201800b003a0f146ce888b20e620ca413c28510b90aee2bb82ba9043209c0a78820907f051c41f40198ba2004c00c8ccd043610b40834b81885e34aa394ce1d0e522e0241dc149029620ea80cc5c90306406243fc3f920b920b643f83a3073e20b243fc827074e21fa439c4ff1c29213e115822f2311212e427884b01d221ca406c78b0b2220326afcd5f0879213e07380eb109d32a6654843ca4272f64165c2cb17752cb659984e51659328e1cf8ca281b3109c15e830d081a0fac1908323186e031c06c8020a423024c12082aaa41f195c6f7520d84d23542905c4fb09ea234a904c30d07320c1a903c4f50d91481608e87370bc11d963b281aa9f273e4c10652038b6611a468b85870b4614d28f7c00f000a47ba900c169196d47fe2d68782a3fb17447e051fb885a0e128fcc1830aea3fda434c5d710d147de6538d66a3df174466480f90431479631a8d10a3af1cdc08e51d18aea177a006c0f50019470e10e8daf1ce146fe2e09044a35f144c0cf8566a33f1b8436d86209daf15d47dc4d5f9abe177a672c3f51dae10ea61bc2bd060e339461b82e0a32b173c38784250dfd) (ReplayFast.packedGroup 6 0x205641a8577116d1ee61cf87628b2f1c2c2d4845908ae171420b87c70b2e1e2c0e091928a531a14618400d88620032229c523102a22dc40a84530e1616a422c84571d5e21ec7118857111a171479c44539d5e21ec22985c510ad114e45188b70b52114c22c84570b7a388c3e387a7111a1ee429448159a6639b47a488ab10ca33647de889f102a170474148ab9b3a286c2e088aa94371c2c0b185a90ade11a422c84570a721f1c50d4eaf917a15c445b4e2f90ea03542de8e2e8a53050436385289c5f057c0a98e2e9c87058472f8f190ff6066404081e498b31754285815b02da38247b881a5003a120c62c4e098baa142c2dd8219215238240d24d2f8d862222291ce430a46210a40ec1a5103715f482145dd909a086a291c8bd0bce148c77185dd103a3be445145dd8b8a16a45ab87d309f61772291ceb30ba6228c42b8407084a206c6d788b71a5e3abc2914eb39d66179a7b0c4310dca4132759c70b1d66170c4564f3da0fe341a455c5c311553036289819f02b23032771c5c51dc5335679d8cd49c5f08041ef8f3b042e42a40c88e2f0a613cee07c80f50039390e2f385c108ae11642d487071c853cbe2168263042d148e2d6852294533bec21485bb042e08740ce85a10ff628a46fe4efb81f23d82759c5a91d653b8e22c84570b521c2c7214eb388b2115c7214eaf8e0a3dca738c5a90bbd395669a8e289bfb08a46fe4e2f8b4228a269ac0f91a69385620384231035179e22a88c486ef096c1bb452b8bce16dc3d38e7d098214aa706c5031b49380e27985fa9b3b33647a44d3581ea08a443a482799621d0c0d58827198133e6115801d08e614d2291c45308b23874363852299930fcc1d68e0d1d4d22d61f988b4911f0e9c447445589fe115264bc5b7081a325c584c84d03fd11be0d2846f1ed91156584856f0b02161c2c68cf908aa22dc42b88bd106a210c2e88431199236bc38285ed1a5f0c1c4464cf98b1a161c2b788b719f220d2696c31b076e3c7a584c4551fba215a522c46916121b0c82591d30cfa29146b64d2b8d861bbc33e904a99f316c4229845903a305240e88fbe99e316d47024cc98ba216dc2fd47578f2a01ea2cbc45908ae165c3ab820c88ab11542e78cc58b6a34d263cc6e50ad11f0638785f888ab163441a85810b0e115445e85c9116e116422b91fe88ab160422a85cb0b9222aa22ac7c10ade22f422c84550306152262cc5d51d75164e2018d9487ab03ac20a84f70b86164c6b1857b07aa3bec3e84c4f85aa0d2a60ec6c32369303e131821e8f971f2c4a24bb5981e26725c0c7091a992d5e22b84590f052ce620086c8961316e48478cc1028220246788d3e8b2b15dc70e8e37101216543d8887c95472a8c1d183a7159d2a8e4b8839f130928a63fd8e2f015d230e57186c7163522862e888838a6e086a43cc42707723cea437c70b1e79205e7df8577102d031e00e817302f2031c886485d885e33e242ac4fb1eb5076e0ed838b0799213e0908ffe8f6718ec33980208017002c3d9400d80160032426c00b2155212e00591ee9077002c7c4483380163e3a338c00b0ce120c6005919e904b002c8bd40d98016036240dc00b23851fee00587fa8dc7002c58446d580163072310c00b1f0118760058f768c33002c43746138016468a305c00b1dc514de0058aa28a63002c664436f80163aca183c00b14510bae005887884c7002c757422f80161b8a116c00b1ce1069600581a48457002c6964229801634ba081c00b1ca9039600582ea8043002c310401d8016008200cd0cf04a5004e5e282871651002e009800b045208ac6be40139b3a002e072800b1c0617641b7400b91862174072800b0ba216dc11582290026213489b801903fe0f7c85a887280272174072800b1c0620ec6f0840b002620cc8ec838b060d004e305861d01ca002c2db85d11076102c3688de11c52184c1158013003a08a427f8e151bb22ce436a85170fee34ac3cf8c4f182e30b47bd8d230f32098c62c400b820614dc28180e502060354072822f020614dc2db85cf0bee182c30c822d04522094345800b003a1fdc662853109b514de0728e0306df213c82941039702040c29b422f90ba03941b7822e8a6f2da4425881a86df380c305822b0c3a08a464c91370e2221541de85b70da214dc695860b0c321a2c63a8b5706de13fc797436f845630b43098013003a18740da86e7176a0dbc63c422f9c0608ba29bc5b70b123d240b185370a72167c26485f6855b1404097422f909e2f82072c0e5055a101411743078bae10c418386190c261874419869b0796220c38140e59142039441880e520db10cc829506b88163eb282ed1f71a993fce3428c0a9fcf13d48f34f9d89ea1a54079859322d5306e2d8833c981713d42d48cb49673002c00e86d50b1a05e2420c841178514962928b3918160a3c60d4f6b87ea1c2c2d484fb1ec71a1465a4bf18e162fc279ec5c5217d3a962d4857a9d43172c74ec0e919593a0e27d91ea9ccb15c46b74e598812378a701c407045d377e2d6908090ab102c42a4dd98b023762690c2491de5187e30f821a8def132c37b4ce780d6396266fc3051a4133662e9850b0f3e3cf266ac219042e166483a4cb786a63992651c009000a06c2618c3ff0e1245c4377480d882e1c24844880d2381303e70e89a2972b3dbc3d78ed694af)) (q (ReplayFast.packedGroup 6 0x1c241ba891b05d60fd42c8837f8f16329451884171462400c58942eb81721d941bf82eb06e919262d6877a85d7246c1758eaf13e90bae54a85d10b6a0bac3cb8de102fe19240ce84590fee05043ed843d0f1e15840e5856f198919266f0879705d610b42198885036219241e581331c32131c5f545918b2210ea3edc3ad15c11d961bf83750e121d942098af7057a396464c89f50b620cf4570476599320af43b2864907ea10ec3c68c99086627d4679840919b91d9672c876513ea21fc57047658b6227d22c8c41714610dfe3b28375123602e41bf852b0fb62994505870900f647043c58591194a1ac410747db9236042427f8b1301d613e45ba437f8eca0dd448d80b906fe29943848fd30fb6270a1bfc76506ea02e4384891b1a9a1e343a187db1e72222c3f2837e9117189c4df47db8862174480b8dd71b951d961ba80b9157a32644fa87091a9a1e343a18ef10fca2c62229c4530fb5088e22982228007114c001460188a6180238cc4530e3119261d38af68a57105c20a8a0a86eb2654295837516150dfe7eb8fbf151d0dd605c89f512da1d943878d5d232a1a6436b8421123616c45898a310b9603a427c8649152a101444582bd18b20dfc1ba49cd89fe33c23b2c5b50ba225942e8891b0e0a13fc6628dd7162615bc8ef817f1f8e03fc08084211fa613e44e6908f170a1d94361882500f205dc021839d1c7527360a3814915b2275c54749818842101415e8d851b8125b64fa80b912da16d46ae91950cb63e6c6f6867709fe137451880b11f5e1d046528abd1ace2c4a4b6c5b50ba21c3c4b2c4ff0bf524be20d81810292471a3f2c4ff0b0e29123d1cc8f1f5d14ae05c852b16151ac607380e9155d198625686610f4519162058a1a8c4f1a540758dba886b16c475340b981722c7212eccb104ba360211dc3f5082a10d43c686850572097473c40b98172265208ec413154102e648d84fb125e246c08e870b0b5247042948f6b06621a141ec83b1075a201c3b487ef2076438c35880b90c4e08ec32287e4823b047464c8a9492b3170c589492f98622c2a30dc26321f50f56386869507a90476618861b12361c1c08e8981125e3f4c4ac85d7086237846d789cd12ca275c4c4896d1d4a1f4c3ee8337227927362d483f509f63db4451411d98621c1c2d4891b0c36175c2188de11c5236bc0718ab509f627344f08a8313ae0cf408e8ad2950713ec65c811d9d4a1f4c3eb87dd0e861cd43ca811d087a070c64349e18e0e2bf47e98ea515061f4c3a18f6f1596275e848875d0361273638385a913c227a41fa85c31d4a3a0c69487dd137e104c3ca89d7087a1d741d689cc98632c7430d8ee3186226527b6c5c3131130c66188b09880e38a46f08d070b7a2c22618c91b0e0e3db42028c3113e93db6383891b09f63ce42e18ea51d061f4c4df91b70e862ce440b91c91f5e06ac33e8a8f0d8602c40a08d2a9e7332e44f44f1987fe3fca618ccf30fa630c2771c61b1dc62652789c4b901623382771c5d708462ad470a8dcb202d3ace25c84ee956b2ad44fa4eaf9fa62a5255ac70712362c4c75287d30e8632c47d78fbf035633047ca80b102821b0c33e8eaf1a562ad2757c70712363a943e98cb11f2a19f43a18faf01623efc34a891b01d61c1c75287d11a2613dc2e184ef0972338458c4e978e8632c473ecfaf035633047ca8d9d8162050469fc6c30cfa34ae23490ba99733f4c5454c59a04e32e25abc4f31489186e58e891b1462186c2d4870b23c62c4a30dc61b16152a662e18a2694f334ac376486f87ea21ba30dcb1d12362a645188d3f1932171448d8b57123616a469f84070b8a1084700844b0e0a3164741861b14f134fe2e28d3f080a3af438285a909f617843e98cf313e934fe2e28b570b5217143838e83137e13ec2f087d10fa632943a18d691d4e29e464e8a709a5f45dc2c78bd49533246c5188a991932367254ccd3f0b8a16a401889c309f61c1c20085e10fa21f4c6528743196235a40fa8ea719822a840a08d2f1531186e2e284fb1d06101c54a82bd1102038c82a867d1fd10b46134861b01c60b426cec5c500623a0c5324d3f8062259266cc031157931660c084fb0bd530ce12d8c3286eb2bdc1ba8ae098633a945894b579d062562501ce83140514ae74b8e7d0b6e173c8ca870f1c0a436c260852b1e26169250dc5b71cf607fc01e88c5885222840528384917b107c1dc8e0086eb0dd46b448b78b1e3002456c4051bc60ecc117824b20ad22ae8ae8808914710546b1489f89ea47aa44cc05101da02fe3a180be911b107427a80f323d102fe22984010b6206ac0fb8131005202fa421caf51775179e2dc86e308e634fa243c661090d147e28f8cc088a7210c22985e70b5622b42e18b5723e1219637287f090af1c1422548438e0e179a243cd23090e20d60328fa8902b0ecc87e47839e760872327c3f3031217247c945dd88561b7438144558a22193a17cc695083a0be2229c45508a623122cbc4230baa177438b45238a024492237c5d5034a087a229c4531085116606480db0039115e234850123a61362229c52308a6205422b88350b7615bc2ba88a3117a165c28585d310ae37847148c591ee211ba22bc8150b7616a42b7845908ae34143d388350aea22f42858c590ba6169442b80a90b8a08a43c184830e9e3aec6b481a91131) (ReplayFast.packedGroup 6 0x3f1a7f5c1a51bc13ce62ec8723154616ac3c68743233a02c420487111f6635c43708f389f8f10ec209841515492a8e64c8aa30e463f1c690c42d057a1024714807d2122040407f82631a4245227e3d04319320f544e34eaf938e41cc4d349778a8a20c2391c723207625da391c7231932239a4bbcc990e46245c4bb88e71fe646f46464c819a1232324bbc90b0e473f1c64087231d5e16ac2bd87d30e8625dc8dd47238e462c027e3cc810e462c0475785ab0af61f4c3a18fc69d5f326439189e499032b3c391c4fb0e45216627b8ad68e47326439188590b563abc7f590030af61f4c3a18c80a00716cc5154feb8b5616cc515857b1fbb1f4c3a1912114593abe2d98a1490b321641f78c95134e3fac4f64aa39fba269a42cc9cb133a16a48f147238e4616ac551857b0fa61d0c42c8c81990e25de0a090f290b31c8c2d58aa30af61f4c3a187dd0f2a21648908f6f16ea25dc2c285ab0af61f743ca8b750fa61d0c8908f6f12ee06543e88d130b86175471480e31d5e2bca42cc723154617642d5857b0fa61d0c64381410fba1e5464088589d5f1b9483790030ad132062c285d919023abc5624c8187e6104c88f835f073a32045244aa395ae1c8c81d9133161d21663888aa28e471764826850b2086170c39187111c52038c5518d7120062162391c7230fae3a92826d043209a32644f885a70af61f743ca8b7507aa10f41ce83ab1366276c4e38269034e1b941cb504d99322742821cc9913d940ee5b88ba921e525de7b48976a0071a3423a84f09fe71f4c3a1912112313f764f691e30b4e27c27e3d121160d3e3e1f78fea9f1316ac2d389de954f039c5534f819b423dde06e8c309eeb15546f04aa39ed20f2c5518bee9723063c0cc8aa11b3e2e42479c5111b0123b646c88ed226623ca618cc31019600727b9c913120e417448b4f6b8b8a170c4784f399f3637b479bc2c105cd01f615e807c9e5b244c48b88f5120e03cc7a94f2b9232242c2ca88d69e3b0b9c17280431b3d35e630186070c0a0c9c6bc4ea78e223a9a760c5c522d13a9e6b58ec115473a9c5518ae89dc715ec5154edb92d215dc55c4ecf992a1782753caa31d4d3b066b583cb17dd3abe3888d6a9d4f25ec1d68ac49cf30e9c5784e639c96361271dcacf0d8e2c1a70bc3a5119d379e2cd8e629b7f242c70e89189b0f33c448c4d8586360e6a6c0c6890d0e0082618cc31003933c62bb88d699b344542594cb9a3ae178a647c4810cd612b2607c4a7093a012239bc42d181d16560a58594823f178c39b811e99173dd42a2447188e2361a618cd9f19212fae2ce80ae96eb0fbc6454aa183322a825b6cb0f0aee263258bc3e71b5e367a57ec5d5085a087410d819f04c52bde3ef85e095b33b3c7958cd2959713d44784abba24e2ad67658e309543063c00e4a99831e054c0f34a838b0a2a0a547cd9f07d52a0e00e883b1e6d29962418564944f1b1c4c84a0b8742252a501c3a3209d1c9e2e2872720e527ce1b7811893c345dc58e49d789fe11a42c384ae8fb71f6c4ca48b789ee178a3dcc54500411bde34a8dbe8d6345dc45b4159876a08fc18d8de318ce3b6c87782bf02b2007230fc18b02a6187a175c25b05ed0ba65a98f9a823b0fe40fb40ab823a0ba421086f701560bac48d85b50d6233ac3dc89d70b123c723dcc7051d5d1c663038e168d63047474f80aa8bf319f485642e9823a02ac17482eb0b6a246c2e7870f1e5a17e408486b10b121c643698b6c8e3b163466242e98156047417482ea8def27d4055811d05d63ccc73687190ded0ba621185d11aba1c748ca411d81560bac174811c86ff11cc29c42e992360ba45858b131d4228c2174cead16160ba42098af685d318843dc870917c210bc2e78cc507ea10ec3c687431f5e02c42d88ce50cfa3ab42c485f3216a0dfc26d804705d11ee6310815f13e914ae2c491f486ff2b8458c87b915ed04764f989e101560bac585891b07ea0474295837e823b173c4fa85b10b6a3ab42188e29023a339433e907f202e02b427f84dc93e71c2458549e185d602ac2e78f331236275c6448f4907be41fc08486b116d1275e369871917b902ae4eb843301551c6638c8ae093af2c74585870b20a50dfe1bf843a937f10c484147e588da136a08ec41502391f366658dc50f99046e2c88326815702ac08d8b0a8e331b1c58c411b82362c7237bce6d0fc9046e37b811b0e0e246c79c8eaf137d046e48d84fb0dee1c6448d8d070162046c4e1c5c51531046e38385a9140617843eb8735162603a408d471993860baa37bc7071236101464c86f709f616a44fa8cf30fa63a942f085c5144d1bde15e840508420bac48d8f251c8e3af467584fb07d62f4c31090c30012037482083271a061afc37b46018e3218024dfc5c3113e26fa4e1c5bd1a0e057c3d380c902a614c4797488b8af634c452047978b162912055cb0b01562c743cb891a8d631ac450580eb144d07c66f38f668157246c21180ab002a2aec00d8adf0e0a0fec2eb8e291622405c83f84f90d2a02b468389f30b6244cc65a8b170cfa3382055c42305d6175c714901720fe001c0558d071116101417081f105ce33ac760488b8e0e246c79c8eaf1116270a3b2c80f0eca0a324b6c8c30fcb1b4c5ee479799b228c23b2c6391771164630786150d363fd21bac7050e0e006a175c99506ea))) (q (q (ReplayFast.packedGroup 6 0x1b420285d3084a111464f82a3145e1b4c3f984c117a61f3e27a89168487090c64c8705047210142e984250f9e111468f8c9f0022001451788810da5090e11c8405084a111411c83bf078a1c142e98a2f0da6142c2dc8c8b04860abc335867b0d36334a121c3bf048618fc4bb8a08945f01b45b88f2a872f0e5c34d4a099b2e334a4f9c20301be3cb2440cb7121e60d540b94097812e214623684b08ecf039c0748ab28e471c8c55980e9141d1bd66cf82e08a8b109400543978582418a036c06d064b04d411c430f9f360c3a191c2bd064e0faa159c3c5056501b611c806d064a06647e282bd080a0c8c43880631b423c1c4bb8cd2864701b411c832503320c1478b8fc508420af420285d30de645341918bc901962a841718a0907760e5a191c23900da214419242e38b0a159a0ccc6910bfe10842028199077609c478f832306423ddc61b4199880a10842ff86910922197c15e82e31b0214441b68d0b03321102248c2bd1d2a1242171c5ff0d223c5c21082bd080a340c17180dd09220db412a80111af1124615e8cf704d60dbc89d8c308883174c379856c81b31a4413880d8864b08e403683250ba641bc34c8c9d084210146e083b9157632647b482bd0e0a354c44087e306de36042358f07220a40346d08b7109e6389c8d0859908810c9611c806d080a10846e08545057a0c947fc834b204e1a244f982e0864b101403e84211b8215142e982bd14120f3467b8e9512ee334c1b783250dea04442b6856700ca124424c8da120551bd63488f151861151615e8afd1d2a037481483cc899b410467b8976892b0c141cb419f88421b6c37986e1145e4102088c0611a7101b611c806d1f8a04242c28f3909e61c1420285d3084a326422285a91d9e1f443e98ca50e8604440cf84950ecd067e0f28141033d04460cc818f03ae30c406e811083a7161428590f302ce055c0e98a6518610dee879816702ae2a0c0078c3085b308ac0f6406d80da08e420282d902121fac86385d5084641fc2658b172052111216cc239080a133420f84450e2e3ce4279806d0e0a174c83786e51b2e0b642a2837b0cbe476a2a2cc791bb606a46f380dd022212a48a18d7c899b08e438b8f39193213cc0368705080a174c2128ad9088a0f3416c8c79164e323c2a28cd310621b6c3708689049635f426082e50926133406e909d0dea47940ba8ea2991f1bcc6cb8dda964f174c64c8b27022246842678ecb0cde092c31a8b711aea3a8a63cc4a7094a4682524c71321be066c63c495fa0ee1fc2260c4bf09820b923b3c089012a15942898c308b33252c2bb8a5c8a9f16642a74747851a1c4c25a46df87d204fc6cf41d59bda075230ec5d320dd14d625a84af0c6e362a265c4231f8a3da41e684448883252c4d9845f14910b662d48a430e4e27f2036c239080a01b4794403b807600dc29a41d59e6e1a6a0ddc05b00be3aea0cfc1ab1d5d022e36f802080db022c2be808b1e7208e42538441033e042408884cf0ba6176425381110982037426684a508820efc1dc8405213a30c403686d309c225dc1218fd480db427424884a70a9a16946bc806d0cbe1d9a0cfc4050baa1c5c6d7821b033e41fc8638d9f0c3a132c173408b993208e422083bf078a06ec28590f10116042486385d516be086a045c239078a06ec0ea850b21e20ee438b82d90116125469b874685b3142c2dc81110982119a0eac1bb0a1608e422083b9080a0754084902f21fe022c04b82a916e211a48788c310692323c852869b0fd20b6427d8c60837706ec08481bb1e7208e422083bf077210142ea901720fe0afc0568a0905ce132c2d241bb9e7213cc64c8239077e0f1438b81bb0116025c2548495054630c428985d30ac61b4c82d897683771c142d48bd5022245b405885c50e4e17843e887d3194a1d0c75781f703e60f4c1fc820d0376257a0eac4050baa1c5c10d819f03aa025c1518b17034a02941704f3989f62f4a761c5d30f9e346c8ab461d8846175410d861d015a15325e4c2bd080a3b0c6814b2f97ca2cbc1458bc89e6b08fc82b8cda9e5b0b843178f0785ce18f41704cf19aa636025b7d13b1b0128268a383ea8ecf14448a390a500411c8e07580e71455147e783876686b71c3448942398e0e0d6c11c8bf90e46174c7968f34847308e44898bf904723264504851f19e2300228fc5a9160215ec3e9874319622c1c4f2851f035528260848a0916dd2dae2ea81950e6d21f643e87af1f7d21864308c8c954f04245b58a0994122a9c50f4a0981d203ac504423997f208e489a82390e463cb674482bd2021385e2cd8fde9bcf06a40d08c309547239446f8d6711b108e611c8c99154646f45fc856f1e5a33c67ba8fb2847308e443d8aa31ee623d211ccaa30e460b245fc8c011ad6361c6788e1708d20a0c11f8bf504722f0a6edcde71eaa15a42b3909d090612046188d8101ba11b48564d759bb635d270bc3cf17de435470b88fc92ef1bcc4bb44718d9a11c2771c50b0ac601a43974aa395460d6e28585190e460ca416485d90e222dc42348bf5006615f4878835b1785348604f8f7895473b8c2ec8d21154616ac2d9872309f63b3c3ee87950e2235ac5fe871523313b8e6908aa30b660fcc79c8aa30b561e4c3d88d210b663b8a79cc8bf141d309612d8c249a433ce469087229e733da455183f31e72) (ReplayFast.packedGroup 6 0x3ff27d8cca316bd3e4e1448c2a82e700140b94f778136078a7bac3152129351634d8d449d9b0344097460183c6026472841578642055c76640f181e203b43004f739ba6393c0924f6b8136162c0f6463187660c6c581866f1f2219543184f458a02460a7a0c50109b53c7e04d8501024d17766cb85dc962317242e58b109be33c7c571439b9be20e6a79cc09b21193cde1f28f3587d20c7c9044f1981ea02640aa81e29c1338a42188fb31ae24014704443787ea0e7c12e843697cf0edc5f3456984d241642b483bd1e31331e3888cc69e631ce48294f2d91863d02795c08100393c7e87c8a5e998f175c2188fb097cf3edc18d8cc702c2102c83b8be69e3303ec07b92110039059604c812482ab05540b2801c88ab1d347f0422790621152112c225044e1dfa78ac91f0312249a492c3fb08022492778c56f0bed333e2e38f44837717540dd4bc98802333a5d4c3a512f517fe11f8cdb1e6a2ea463341198bfe04648a68bc89dc308bc381464f873e193a593c3d1164e0f3a731c4b70cae12ba3e5c7cb13093716384898488a704c422947fba3822572206c40d00f90b1e73182c68223378477d8e29033a1fec0888f3a8ef716a43bd46b18d0a0cc46e282ce88f30ee4358447788ee11e430048ad863622b42048d7694530b0c00e422d98b20fa48ee40cd9df628a407a822d1bfa08a41f080cd0ff614dc76647378a6e1cda072c5c123a1034e20680d301c93b3e2eb843120f13aee80b82bf1cb2404a720c3b31c813abe36187f09cc719e473146b1884a0b4488541fb8bb21ac2072cde11c52328c07281fa9d133ecc740c2e91ae135166a28ff49cc72d4c7fa4d7799621d0c6bb48ad847e22b26a8cf3b1f5122b62048fe5057e10ac18d90a50496092411785371fea398c7d447f18856102418d83eb057e42941d990ef115a3cc43f880671aa139ae6cf89069c13196c62c48638aea218a041c0d3076a08fc66d8c67057e182c041826f1dc105663ae8a0f02b2290a1b0c3e907c60d826f3cef111cd376e2f68b0699ab061466a40d981c603626e7c27310e1368667988e6825302140944d9f883a47e26cac78b2111363e2d491c09af301d465c47e98fd205ca6baccb10661342e11986851825335603a83a9039932f611982cc99371c344c24c7987e631e2647c3a7121d31e63ee8413074e32f2618c09d025d300640d8a2a945f28bc1b74beb877e442a5c8c0e916012c9e2138d94962f03dc07d801c95b301ec4db4aa3879e45945f74a8f8bb2414a4a2c945075e373a532c9fd0466281a524c18108361252517c1031e0d227e34a889e941b106440048ab82fe471a1bbc3a906ed1a0627d88ab0661088e34082229417385448c4a098fa632542ef49f392ba15dc54942418482132a48acb2916fa06e45cf48eda2f23002450c40d13e505662048158913f1c1c78c464f8836193a22bc5b908ad20fe385883e908f0a1c42340198c7a0062394c3ad0e510d5e3849050868f0d5c1a348818746282a427c571237d206e2e1889e8f9710cc3e54593883e164a3b2c429114117b62b985ec8e731c1c50646bd807602aa2ddc059109d15a615e8e808a43109c8c6451b9b820af421084052051133620b8f9282fb10040be435f88260d7a03bc1b700ed08661d38218892b051c8e3437b85ea13a4179432589ea2772191c7dd0f2a2e02001c73900050b8e1258c9a8487170c2e28a1e847315dc4f8421d882a422210cc3f3223d078606780c31fd506ee0d2821a833300dc092416b87e2360a091c5d50a1603047b880f9024637f2060c5bb0baa382406690a880db1754606806d019a030479d81a5043101b62ea8c0d022233540d28f3b00d90446205816b03f501b610e83e717d642a201dc239007601b475e40898ba641bc372849480db08e401d806d0a4208e401d806d1e2e3f1421082bd080a174c7928199229a363c5e480cb02322a8437983230a220b8a036c06d0472022401d406d82221b942e98239007601b44c081d2833f069c372881a822306ec036823900760af420285d31b8201f40f08d8f0222067c0e941e18ba617fc34886f3212e074e2be872e837701b411c803b0b72142c21082bd080a430c23384bd0376207474a84ca83770af437984cc80db08e401d806d0113108484890fd07660af4202807d1ff2067c3448e8919a501b603687051e5500ee192823900763f1408485d30112074c1bd4089847210942e9803b1f8a0424121806d080a23f42c28a49193206ec765866f0c7218cc0f087650112025424d8c31172239aa0f0c705078223b448381dd911a245a0ddc23900da090c01d88fd0b0a29242128405088a0f040dd91a11afa1b4c0ee91150a3624620ddcbd503c2468201dc325048600ec389870500da08e42e98ad920de1b9432f907d0ad21fc42be8f2a8077090c2e986bd1102142c2be8915037602842dc803a922b08e421285d323423b2c337863516e1220635e8239084a1c14121806d080a361c2d4844517aa0e7463c888100de384438b8f6b0bbe1f542b08bd3241613d464c81cf122a052447248818d7a090c2e98239084a01b46c38bd518f216a438291a11d96127c3378e311932136c31c8635016241fc5178f6b1d46177c0a087d10fa632943a181f315451af6121806d11f9130635e8a8e84870c9411c84051dd6090c04f87050472)) (q (ReplayFast.packedGroup 6 0x227c43e8a9285e72a3415c83fd19961ffc404876b0e4a302452a8aeb04b61064179477193da227c4e046b5817a01b42ec86b50e220ba235ac5d90e7238a407191631f121ad43f58b008d6b27744dc89d30d2a13d42e184190dee1ad43b8430f8bb21c440ea42e98bae10c46b88fb3061e0ba23f5ca870b86177c3e98743103e2c1a2fcc5f91602170c44f887d15011f962dc8743196206ac7d78cc11f2a050405886c30cfa137426bc5a309ad188e0d28fa90a1e3cea2fcc9dd113e26e22c9cfaf1f2a02c42fc455392ba3f4c49940718f4e175c218807100763aea26bc5b908d214ea132c07f0f5620b203fc4f701d613ba038c7d90bae10c47148de11d9e405c3f590c70b2602b480987f302ea135c38280711b0e01fc44741b391ba227c472407f8e0a2072038c8691c52038c21885d71b5e378427d883f13e632e42f18d7900e21f443eb87e50ed61fbc1df81b30aaa154c7fa8bdf0d1a227417b86af0c4601fc1328be2911f233444f88d290d326344ae88211265218e78984ee909312e4670483f8d022db42bb882113e120768de890311ce0ff448b85c30bbe1f4c3a18c0912311fee7658dfa8fcb16643408a3c8fb3100c2eb84311c52165c6f08daf1d9e1fac2c981b08f4f17647984789886235c47d98f9b0cb60b0462c42eb8d2a0baa35ac7b10f1232842ed465d8ae227c22cbc5bd0f4e165c10041a799621d0c2008faf03561bbc05881410cfa40c205ac1a7016a2a720d3c1a70866182e2ec8cc687ab1a5456b43a58b560fcc3ec41a78e1602d41d28971082a16a41fa81a710922b821d2c0b508661764753437b95ae0f5456e435f8d3619742b141598c162ab205ac0b502b241ac1af89c710f60dec2d58aa51566069c209870d09ea469a1afc15920d602d44e380b5074a1c344b48abd1dae1f4c3ee87951566206c1af8a688cc7206c4a6460b9036298a2f3c5ab0bbe3ee42e18aae874b02d438680bd0b5625a45598aa518f232320eac0d708123ecc6b8865b03a90446088860b0bae10c46d78de119463bcc714840b1fc6459c1638b8e86f710a418d8f65076e064c3318efb1e3102d605a8158845b13cc09740b58866176466380b5081210c421985d90e221ce46b88fb30cb608b47d986d71ae2196c06b8c990812175c2188433017a1b6c187905f1b0243441e783a506f6276c4d983a718650e9621983cf12f6252c1d28c3286f710545c088290f161e340a487771d722bcc52e8313074e3ada05ac41520d616a405a91c1138102d621985d90e221ce420a85a90ff60dec1fa80b50bce13cc451437b8b5235c42eb8431082a0c3c1bd91c115250c3e3f984bb061d18a6490889f1255179e2e085c323822a2a1dac50114890dee20a81491051088e28080f91e761b8c3f2421f8b823db205ac0b5043e069c835841507ea24cc4fa85a91091087e05a841500da0fd449989ed0b52170c6b7856f0aee179c4f840b5882a02d40d3821f22ee2c9210fc1431039069e2e08958828715bc52240b5882a087c05e80b50b862634587888f15e102d605a883e817b10c46d9861d1ec21b940d38d85076a392a05ac3f30b56105440e89f3057208744148d630f161dac1bd817d043a1e343a1919d016a02f43c582b907e610544c88af3210233940a1877f0c521ad4111421f87e616ac2eb8431082a16e43f9850b097a179c2b7881d0b862a3415c8d95210220a43bf86c302820c4c29d8473034a087a40ec4151649179e2eb87f3097a12ec285847110622074771889302e2179a41fc41516da2c921eac5c310f90d6e2d4856f0ae229e4496415986b62a74386835b120e0d6c1028ab31d4a1f4c3ee87430f2a0f5435e85d706be271c0ac89bf12d105664318fd102b22a921afccb116f61b0c3bd867d0e8616a44568c87233a2a940a080b106be3f3c52143d594d23d9c4e38e2310d10d6e1ad890b07aa2b5a3ecc5c309ea228a1adc7d9209a388c1fa843306b6105448b85a90b8620fc6b786c31b0e2dc471e4b5396a63822826c7d908660d6c20a8ff10d7a00ec649c5c107ea46f46498e3d1add34862bf81951a413fc648b881b1205324e2e083f5237a176441f8d6f0d863fc472647d9992642dc21985d90e72324c20a904d0d7a17042d483f5107e1f646b786c309ee15c47f88b0ea09b10541fa843b0f1a1e4c3a187b11d4a3f5e5468fd713d9324e4348c929a5316a41fa8d2890d33f8c6e5886899271054649870b07ea10ec3c987b10b52410e2bd89ec9927324c01d84310bae3aee75d8de099271c2c1f985ab082a10ec64987930f6215ec546502f87ea16a46b750119aa6145a592c5ab164920b627b882c90c7170420983f50e1616a41d3886283332d7c01e8198858f38b416383eaa01b108c1be838b08860fac33c8ff485b315fc16c4cc98b623322762c41d1d89400e162830899f316e467c4eaba1720b3267ec3f90572332c11986851d550f5e6f6860319f90ce61eb83388dd70fec3754ffd8ed2201c6654ff9831a44ba22bc46908ae35b244cc4171a9a1e2c3c68ca5041e22641064ff3882e3fae2d891c097d31a945f444578976136c86e84569fcb03bc02880be818334d406048838852220a12ec25d0f19386e1f08e1a9fbf0f8409f41b5801200140da4d4b80c2352c7d14fc78122021400e42a385463e8c092421f827e3cec10f40cf819e) (ReplayFast.packedGroup 6 0x23fa410c5a90be20772229c7a71bba114a40fc08d1e5520762c283750a02026c156812d0e1721340f544538f4e13c4024845312861c1c385903b0e0e1c2c5168c9510f91c2e77c89a68d03206c49e44538076114c503870711ea227c7e989a088a700ec5038fe30e0e45b444f868111e105f638583f30b8a105410e8d950f1a05f4652874308a632123d7c4010b8a3e1c7fb85df0f5e0f523fdc2b91e111fae0b4857f1f3d1f6620e85c5205d1eae2d4841d0b8a3e1c2ef8ff701e61f4c4ee889b0e8610041ea47898f261ec447a88b714551dce0958eb1025d1cee2d585a713451afe198899a8d13247c665893481db16ac20e85c51fee3e1c2ef805101da1f4c6588ccb017d19c66468a2a8c4713d451545f189f61c9a2f3c4fb159503be07780be89e300b454e42ad81360ab226fc83d0136050445581ea897f0fd42d485711ba111de1f98071882e3582016c02d1bba01c2229c3d5041d0dd62c2883c80e301c42d4802d0092283c2e283751556105c8e088bb14d2083c07180d71e3d0f56028845303e90dd65078aab120e13ec5f842f382aa07b215dc4a517ad00b60168a9c835715d417990b0805b1c1c01640b5831217aa016c049016a25a40d58ef9138e00b476d903b057500b60d58ef9138e16ac50785c50806472c2ef8aa5005a1f4a0d5c70703550bce698882c8357100c1798a0f120e271c2e284fb1d0616a42f08a690fa21f4c35e8ca50e8632c47f081ab19822a940a086c310710bce507890712d2171427d8e830b52178453487d10fa61af45988203194a1eec55c81411fc2149c7578aa4858f366441b41598b52231a05cc2d705aa136a05aca8f00e31c345554049816a01c40248a9d16e62aaa024c071016a02e454e8aab0846327c201906b1bc205fc0ac8049193a1114187905f073a25a438382bb138e179c3ea8561039a01bc8d08a4282b325a453482f320d6271c1fe85ab0846327c201881f03ea05640a082c70b7238a407a85d70806108c3f98623213611cc40e8d1485e71d2c08dc80b066102e60388a9d023601c405c42bb8aea2af2132c375138d02e64b484030bb21c1c13280b90aea1f6417985a901ca1f4c3ea8743196215844e391e1115a3ebc0d58f95198202c40a0867d0d863f3c69582ba85e7241c2ec80b90aea170438385a905e603948f08f5f0fa63a5c53142658e0e165c13243759ece29a2179c68113690aee4828a9f19aa28fa132c03b138e241c5348f5d1565046e03880b5155501c6038811b0493378471480f50a6202340c5815b8bae10c46d786e3055901c6038897100e2092408d8e2901c6378477c85d702b644b4382821713a216ac07a82650a6e07542dc847315ae323417987d309721d0c65885930b49099603882490236378477c815b042e27442ec8fb108ee163c15d8adc842f035c2028e2901ea10c40dd82170995056e124811b1df238a407a80e31bc201c41ba826502b60f542dc84770a6e034423987070b5612fc2e184f505e62ce425c84de897f29b456983311a12039223bc5b91bc2175c2188fb1110a049c25d8d450c1e446a1eac15b0bb205dc2c782bb14de227c568426580e2046c12485d71c5203d407184310376056c383826482b7056c4b542659df20dd47b485ab04ca1fcc25c8ad705e7170c34a84f5191a1eac27742659df203441798217811e0ab20adc89f129d049e2eb84310b72135c44240cd819a34d40ad821721da049a08dc4bf04ca01c405a8acf080a32fc6f0818b0862175c6d78e291d9e431c1f584c102350dd62f889b6864f1afc193426580e2242c13285d906e909960388971097e01c464c86bd0ce21f4c65887430d7a15d42e0826486f711dc34a84f084cb16a44e88ad707aa3ebc7ca837b04ca02c433e88488ce316a407244bf80e2242c25f807115ae27444108a748c1702c423490e08be3227c4e544bf8bae10c479e824980e202d4567421f850a393c1464071886201c4675860a82e3121c7158ff4822338a42eb8431200a19e421f8ff481a717c44dd40718bae10c405a80711c5237846d780f5022210240248171193e3274222905f194638b477290a5056e034c124821f1c52038c2eb8431131a25ec34a84f508321dcc25c85b9110909262ec91770b1e0922187c5d7086243d43fd8ff4849325ec612894a81a7378421885d71b5e06c409d8d47073a328c069905f225a1c140bf80d703aa16e42d284d71a8a32dc76591cd06f212fc6b2812f0ade01bc42b85ab1afa073452b85610faa177a0eac5d91a5d05c608880490812176438887888093102471480f51bc2175c218806d017a07540f0830f0376417c64f8249088a033c170839d0d120fa44bb8bb91fea365c02487eb0fe612fc4c6883f1295012606786890ce2092420482e107d21c140bf87eb0fe605c423984bf1be601242b7806f10ae0734374873a90af27b44d9883f89ea40f23f5c6cf06ca00dc15641118222263435ac89f12b9044621886b50222100c64f82c7993a38a407a84310bae36bc6f08ca3058e00347799036822304446f08e290bb21c446b882e907ae17e60ce822282231ad408885d90e7217e2088ce2901ea10c42eb8daf02211ad671480f50862175c0dd86b508061fac2dc87f30a1605c4239909b0a7620761a284448fd710c464f8403017a01b471480e310ae0bce3b882f30b86))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6c499420b8bb2082c3884295a0461a2a105c0bd052a32740d7832901da004c72d80ab1fc6082c1a1882105750d0e41587d10fa6329465886891fc211c215dc5c10b52177c3ea85610fa632c41ad833119aa23aa14ac5d904731c4419480ed0026073e87e8b7106aa43ca009c01317c1069640d890c80270ca4076842f0bb206943888403088a396c2cc8d87017a45b411c8b6d0b7a3f2c36680e9069a0d445b48d571776016400941a5865203b42ec81a51cb61c420d2c5d9034a102c2de8f571f960804058871108160ca4076842f088a0d441a68c9d017a2eec2f581cf210a355c00941cf993a17ac205832901da10bc2228351177602f40e785a911ea215c41641cf97aa190c0378295057643fa0d2c475073a11bc2f183430fa61f546588561034a1fc42a98075039e05fc0a08bd517a6129c48a4475865203b42ec90fd0e21119e2e985670ac6119c0bf8475097213b2321c4fb023d082e2e085a911f2177c3e887d3194a32c436586431fc2082c0c18946902f30ec5a1829718a917ae05e88f90bc61f443e98ca51962190c2e286cb0bd6083c20d8331146917ae0748857146d082e2e285eb149603a410546cd8b7a372c30c46818d0224d2365c8cb11ee35a44744643866227e22cdcd431bdd15162cd8ed48a4b0b1482044cf807245fa24ecb51213e31c2238c975119e249c7ae895088a720e452a436d94520db2183c05d01410856335866d004102f610a85d9017a1ce45f042b186de143415842158bb21c4405ecde1065203b471480fd1cb60ca40768e2902020c1c10a8403017a14fc2168445193a351c7168ca322961ff42298345024e01f4366835321ba36e45dc82cb234228f2229c45301790ac637986cb06dd050e4d6881b135102f619480ed10d602ac35e8143065203b405e82b101fe04040ae84710e0e11bc6314471865203b407184030b2e1c1411c846f0bc61f4c65887f1034a35e472d8342834b0cc448140bd8286100c2cb86bd065203b421682b101fe04040ae81a5105e3c6c05e8697060234ec2a28ee5049a1c1c2798239068631a425284a70a4905762be90f308e205720d2c4030b2e1c1419480ed04722f540d28de0868b0c148609032868708e42f187d30e86252c40b8fd710723efc4d941a5893a129407f8403085a06942aa8ff50602409c1f5844506de0d0c1a283410c86133c60745539f9a154a41cc81b1471205e47d881711b505760ae801c85631c5c0a1426d84da0ac211ccd8713e62db47ae8239126520be2018bea8f773d744ae457781fa10b415e840917ee035c8138c368ab70af42048f8a8a4f01a40b84203858632420a1c143065221ac076414384060ca407680ab028600ec64d87f084070ca407680ab0bb200ec3888739040511c628590c888df13d427d891684071754216821b22723ecc34b88ed0aaa156c005857708e22c3c40d8a92828710b46068f5704c643ec23740ed8e0e03b464e8527040603b41af84f100923be44a1841d0f7625ec7f08ca50fa216a40a147bb8a7e45dc2d4882f1fed149e101835f09e20124293894282871eec27985c10bbe050c49945278a4e32943e8882ba4161eea3f8c55311ad1eee2e085a90bc1149e7f09073119d080e383835f01da13c4024820286b70cc44ff420390ca080c2d480e50fa632c43a1835b166239f44d3435b8b520394191c7d319620cc45034203880616a407287d30f7632c4198832306360ecc75c8a07134e080c3f881410d86149c51643238a7e17642c78575035e0c8c1ad8a19030a2e8a1add1e1134d0c8e2d480e50fa632c41988c99140d03b61af84f1009203b41918c9b105620e44a184150b8205642b885a907ea2e0445d8bf10f1a3fbc10684f30e8632c405d83d506b520e64158c9b1fc620e47ce81590ae2261a41cc4150b8216a449f83f51cc920ae49d888d12f90c8e2ec8739105616a419180e4905732642d48d9f01ca267c3e991e108021d0c6588a2103ea07dc3778d9d0dd905be49d8fe112e503b61af85c109e201240b78839193603b420a83f508761e2c3c68ca519621a247f7820d082a0fd421d87930f62213c3c687430b52470405d83d5124103b664d85c10a7e1764494893b1056254c2d485f101da47ac2b78b5712fd20e62ec87390b52367c41c416f90d2326c422841d0b8214fc0b784bf1fc6363c4ab416f8bb2254c8f584fb0b520cc4468880902de1ec44bf85de90d321142ec873910cb16a46cf4845908a24ec49a84151b1d211638385a9107303943e987dd19621e546a68331140120be0c4897a9043060c5cf44538a7e07521afc4f100921e9c1af88211bba211451885a910c21af4087882f08a622a4076482f905e27a2410c04909e20d7c5188821152920be77c80aa904342bc5894453815617642b783b513c10d7e3d38ddd0f4e114c41084f10e0e3be408785d3107221a4079882f0ade0d7c5b6482f8b5210747fb817f10ca21f48e5892b105e03b243ec89101da2752434c5a90ba610747c3856f10d20d7e28585b919160d7a434c41d0b523e1c4308b6c86bf142c2e9847110620d7c6694839907240ec3b848578b5221262e28848907310742e285a9107227cc7c385df01e61f4c4dd8955235a2a2241cc5a90b8a20e40798b6d1093177c41fcd750fa520e620e8f87215e2db2410c4f10e0e2082416c8cd2396) (q (ReplayFast.packedGroup 6 0x270453e845519810d567ae8b0e86a715c454941a785e6244a08fccb1034e1b0c08f431f810e281a179cf1700250ac60b0840b06360edc7284155810e0552126c09302b3021c00981559e2e289208fccc1236a266a049c0931c46004a049c0930026047c0aa841702b2397c20b85c5237a0fd4473883b08761e2c3c68ca50e86083c8ce80e30162080a0accc93015505560ac811f87ea047c20b85b308761e2c65290b313d9047e08f8433010e004c2d4824d0866055418f424d8ade004c8cb816905e6269c503839d203605be3619068823f0fd408f91bd1ba2056604388f4823f05642198087023e02ac009816f02ab34b48b2411f8b8205642198093010e16a42ef87d30fba32c43ca843d073a45943bd8b7b0cfa1b0c27d801306363344037811f240a02c4071820302aa0d8c01c8e53003a42b48d940938026388c049409594ee222c53f4093849a024c0098095076e0f041ce85a906a616a42e2856f07ea464c266878d02fe1d0c0f28141190e239c8f189ec849b004c04a83c1073a021c17940938126004c04a83b707820e7415840938126004c1aa8e2304990d56009857f17a9093600980950782021c1ce824d048605be043816e85e7269c2d5831e849b1cec2ef87dd0f2a10f41794093802602541e083b7073a021c05580931fc616a418f824d06a72ba4489888b16010c7e4d388f5144a3d4450342f39402466c47742bb89ee03a476042b18b5217142ef87d1194a0ac4580891314822ba2158c5c51abd09b6515881b140d09362e0824d121e0fd4131c189099909368f1843d13d62bc2049c0ab0bb2024c2b8919722be393458784f717e1024e2d485c1049a177c3e887dd194a1e547f0809315d109362d485df0fba1e540498a2482df1e2421e4095a1fa2a3a049c43d02b24592043c86b1c52004c1268dad0bae10b48a780ff02aa021c0ca80950561021e1268dad002603fc0aa85d902de422c13685d7085a453c15d8a7b0126408c2988263010e14bc68886e706c2430a15dc16f049a36b400980ff02aa176484585d7085a453c17990231cee0d8c63386b705750bce65f801284db07646f0424d9c52004c12683c30bb205bc845855d073a10b42d487111f760c041a58a5914a614a451e424d8026093471480ff02020bca126c0131c46004c65f85d902de422c2eb842d002642d4126831f0c423bbc35b86e71d9609b218fcd2105623bbc68891e51fb509362ec816f2116004c714810101fe05542eb842d216a09341b18c670d6e161415dd0c30dcd09362ec816f2116175c216824d20462ee412680ab0b82004c71483450bae10b485a856f051a16a42ef82bb0fa509360098e29068a17640b7908b085a0ac436d86e1049a0b8e1b7900285771d0c51e89b31ece23f2158ce5f16d5021e84c8531003a021c7bc40958b0a02540f441fb985a2d3c1478c6e82df10b46758012817b29f44878f5d15e1004e009832901da0754019c32901da004c01980bd228a326a05ec013065203b43ae803300261af405e81fb007606bc64c832901da0ac45d5882b1e2a235490587d117fa329438a816f0b662a8a158cbf903f7004c35e803308120ca407682bd017a43f440a83bf114220ac3e887d3194a250c7f08cf3124d00ce3838013065203b43ae803283ab10bc848840903aa01f2019c32901da17641588711002610bc8488409059202f403e81d50d7a00ec0d781fb08d22eac28c8bf5030600cc551823f1785075620482bd01ae02bc2ad82e71e0e075400e42b180260ca4076842f21220af405e85d921fa3af41df88a10a36035c06e80cb1cc21af401d801d0de61a642ba81af1c4e0aec6d182b11b020b8a15dc1750b1e2d1a11cc42704e236120d2ce830349073e653807a8287274c2c18ae48027004c382832901da176474d87388027004c5f041299cc612dc33786350c66412a062c5010251004e2ec8013193a1c42009c143065203b400980af017a073c0d7850f044d02be16180f7097a031405742278a023f1c096812f01f61b8a0f9c5011ad9075607d8f34839f050c19480ed0bb2073c38841cd8b82270a0a1c14300262db428084f517a5050e0ea80130bb21c44280822708d6073431c86350c66136c058814309562f520a1c32901da004c1058c9d1cb6100c83585a9085e02f40968239206641048ba814114121d0c0f9814313da13d430441cd844e11ac05e801320d60ca407685d90e22396c87e8c9d041614043028607073a16a421781cd19a641041ad80e305fa0c7c037812120ca35f4229814305763e1c1e9841b178e251a18fc6130aa212da0e6c0bd002641ac19480ed0bb21c4472d90fd193a14041ce84030ba610bc3798239012202140e680f70cf23b920e6c085012201bc2d4812b17aa0db405884990a2615b40bf831f0b8a3fdc2ef83d308361f4c3ea87430ac207dc0e68926863f2f4c18f8faf068713d44f6431f8e8a1d2c2b0880b039a1a2211cc12d025e03dc07d867901a23b92113c32901da1764388820b0026327487e8e5b080641ac2d485d3085e02f45dc823919a61a5c1b7831f044e0d4c28083550686050c15d85c50bbe35dc3e9435b825a43941854355860a0bfc873812c868735f473b91a0857730044fc4239885e1bcc36d852484171a643708cd280272f842ec80131fc6082c11c80ab1c7a46dc2e0857509f6) (ReplayFast.packedGroup 6 0xca4043835f009200b42d480bb134e091c0098a25082a4702009c01302d20f047b540bb865202ec040c0bf0b52020205fc093013f3edc00940818652021c1af809f010200b420e8013012606dc05f83ff01e6050c2b783b513c903ce2e0816f01e5050e10e905d0f1608940be89ec81e7239c85f89e4817f0ca4043835f005a1074009809302d214642e081b702aa050a04fc5a90126004c7db8329010e0d7c2e085df0fba1e543e98743005a10747fb87d11f0e03cc04080930a32004c0db809f083a0ca400981b7137610040f4409f843a1eaa040c329010e00b420e8013012605a41af853f0092100c1e0809f0ade16a40b080bf03ce02640408e21235239420b0c0930652004c736808706be16a4201802d083a05a428c85c1036e058475a86c3028605bc47391b50e9a421a0a1c9c10802050c66041619cda16a420e81b702c205bc47382bb13d905be20e85190b820ff40a18cca82c30d6c0aac6c31ff5027e2d4832900260f042018093010e00b420e81691fee05fc04f860107ca111204fc329010e0d7c2e085df0fa632c4016841d22c2004c20180931cda14640db809f1d6a1b0c8da88dd10221eba04fc41d1fee06248b0815510261eba049c329010e0d7c2e0853f009200b404991970b52177c3ee8795013e3534512409f9bba004a049c16f013e0ca4043809306be004c0b089f1097e27920b0c16110e905be04f8329010e0d7c29f802d0b5205bc8b7886f22bd05be1948087005a0d7c04f85c10bbe45843ee89130f2a047e10e8902813f024c194808706be14fc00983c1013e047c2b783d302c220f208fc09f0652004c2d48087005a1074049835f1fee05fc0c4811f02c239a44ed409f8652004c2d48093010e0d7c04f853f1c460f4a04fc32900260f04043802d083a024c1af8f8722c23fdc07988e70312058405f809f056224320aac41d1fee45840c488e281270ca4043835f0a7e012404991970b820c8a049c0930b560ca4043835f0b8214fc0168013036e10740aa816f0ade15c4459817d22be0f0426f416f82aa0ca4043802d083a024c2d5835f00263e1c7dc8ff701e61f4c3ee817f0e861e548d2821d0282047c58041558652021c016841d0b560d7c29f83531f0e03cc0aa87d9160105560f78329010e0d7c29f8353049a1f4c3a1802d083a16ac7fb817f0126004c40c811f87823dda049c329010e0d7c2e0853f0092024c8cb82f3023d024e2d58329010e0d7c29f802d00261074049831b076e05540b7916f1f723fdc3e987dd02fe1d0c3ca91a5043a0504489840312bd05be0f8908682ab16ac29f835322c2240a08fc3290177021c0248a06812716ac20e809301760d8448740bb8b5614fc2ec81891fee0d847264093883a14fc1a991611fee062447f40878176004c04980871f6e269c0098093034a3edc05d80870b5605541db82450fd628c42e0811f0fa63ee42f0856f16ad05560b785ab02aa02ec0438a1d08264702179cf5f11e9091e2e0885511e9055600980bb02a905be05d831e82b302647bc41438ffe20246528725048d02ee2d480930026050c1db816902b23edc05d841702de42243c68cb108de15bc60e906882df27042d483f5082e1714194801302d214640db82f30bbe15bc83486c30dda05bc19287fe85e716a41fa84170b8a1f443e98ca50e8632141ea820e8287056420b8d8f02b20ca400980931f6e0fd420b81430176171428c81b70b5222ec1798c85041e15bc0b789c107ab21b41ea42f38b8a39c43e88ca50875056600980931f6e3c5c2e285a902b217842ef856f16ae27920a1c013012605a42bf87eb05e6050a192c1e9230905be00981690e861d2c3c6880b23262dec1ce816e85e7142c1ab878d19622dec3618e068287004c0498fb71e2e146454383ff06621ffc40487250f620ca40098f170b5217142f08ca5036e0c940a1824783d208320a1c41b028507a6652820f044a0f5205dc013012606947db8f17021e05a41e18099048a091c20b8d8f082e16a445d8c8502fe07a42b780bb138109161e1831b04d241646688245003a03dc7ec42478b521714543883f0bbe15bc0f4817f06621ffc652820d08362ba20f6c5a9082e47020d3c4fb1205069600981a71a02024a0acc83f05e5024e0498433151d024e0498158817f07b40f1856f2321024e2ec906d012615bc2e280bf00260bcc0d28f171c86457a0d2c1a71cb611d2049c1a5048e069421980930b8a02fc00985d90b521c442ef87d1194a2f9c21dc43b14f9069600980bf02c221d41798013017e058420581a7034a0f0c18d90770a41091e2d4846e812711dc21985d3002610bc2e280bf02c217642d487110bbe44d437f87d30d2e32c441890d90d86091c43a8092848f0f0c1238f4e88ef004c69680bf02c20bcc43a81a58b8a069c72d891316023d6420d81a488eb3a0c4894471991a2a3221dcfe1152902fe21d831f0876270421d85a908e22a3423b8c8c8177105c20085c50bbe3d4c7fb87d300a21d0c05d81f7014602fa238c43b05e50c8e2d483230bbd081e10384eb0a9111be2e285df08ab1d5c3ee443b8876021c600443b8876206c4f6445390362bea21dc0131e2e206c7f98b0087a719744fa43618b8a21521a9c353152909367dc884f1379069e1268093034d09361b0824d06db1714741436181260bce1798a8686b7))) (q (q (ReplayFast.packedGroup 6 0x5460c8815107a644cc0cac81b161d0646009818d90362b5a0a8c0031df2000c0a8818d078a20720c6c013011206342d4884907fe16a44d38a65066228b4342814f100a1b1c3ba8f4b1d5506362d48849142902561fb8dcd13b626cc04a8cfb0dd9059e77c800282a3000c77c85a90112004c4248a15145a28c405d89a6812b0fdc11980948007054454381510112000c1218e8280070544001891282a3059c0a884170b8a34a20a8c1510349059e0a880031205055e56b8e1d161d05460f680f68263323448b41078fbe213a07bc0891801028e40d8a10812b0e8419d40298e222f0a001c00301aa0ab2001c0030052004c0519133012a041c07b8a86820f13cc3cb40f78006022412191ea814729ac40d8ac6812b114c540405183d6078c2c5817a80532794001c02900a2171400180e3082e083c65288b48053069401480510112041a014c051000600a420b83f30b8a038c6554071831a055a014c051000600a40448a2b0b563234009808901ee285407d85ab0fa63f743a1822b03e24672028c1610b8a000c0718417041e32943c5807b1381000e04480030026028c09885ab00a201c44808a6b14fe02540d385f1191a03a41fc8a610fa6463c3a1817f224207dc0fa8a81016205042c58157040620ec0f240718112090c0388f5d122504c64f280a38006028c09885b30a66245a098c089034a041e5158f5d11e9028e00981610b8a028c46e89b71f1e26ea051c9ed07e2105c2e2807b09ea1e2c6b18ca5216646f2038c855122101465008a1f1eba23ba001c0030ade01c41da81668007000c54380710b562124028407180062792028c19500070144001816700e215bc05185331519028e2d5841700f62fcc414878d09e605043a1919d01624492038c0510026028c2d489b700e232344dd40a380f635d43c640298112028c0148a06814716ac338405182ce000c0b0856f076900a604487dd0f2a0874507400382ce079c00185ab0052014403885e309ea26ea038c3ef00e1014600185ab08aa0d0c2f1402980262b643c987b10322178a001c5190b8a177c3ee87950fa61d0c20b8ff71ea606dc03d810700a2004c56c885f190e4674014813102a2028c00141e782ce022431181e70bc61f4c3a18161190e46740a081f18162162c29141e78b5605820d2c089140d06560448a2482cf059c7c4819513be004c5648afb191a1f4c3a1811d01623c7a0cac1671f12279400981950fa6323458041958e8644845674193873e098a0b3c167032616ac1f98195034a079c54484f523d9079e2d591210e861f4c23841a582ce064c1f985ab00f61e345f9874309e611440fb4195802614cc56b41939382059c22a819313ce16a4646419388aa169c64689ec832313d44e541678112059c39d81611fba19c20b3c0131429058604489a6820f0fbc6e841019b563fd2044c1011bc2062c2eb84311b5e38a465f8fc5011209240b080130a4e064408f85a3020e18846dc8ce107ae3fd421f8294820f14340b384730a72443c35581952159040604482490bae10c40b080130202041c71441619e9202f483f4101820213ec0b041018322040412480ab0112176484584870e220ba462d8c690326150c5db41918b160222080c01301121764080908b090e103c21885d70349040600982490156170404485d90ade38a407f8101211608ac2f181e70fa1058604480130322058427985d908d2162c3308fbb0cf6454c82541e9a15a349a0c8c19102c2004c20782491bc210c41c690d283230584009840f011210c40f48de1032606441c6902307d636dc161822b06fe14c20f4c013049202ac0b091bd0b8202242b78e290bb603fc08087d10456079e3df8de10dae16e40bf81930a62152c81184730a0e36dc29d41a59bc206440c5838d023e1ff41f585a3058608ac29884730a7219ec86e8ce1032b00d4259417d8326445a0b0cbf91f65047e2dc85a5097a33e2083c11f0afe142c2ea81950aca01940838b71097a02943558ce0823f15fc28585d5032a15942168d7300ca03fc08f414390b2050a0aad12b0692349a08fc22b21e102fe3b889c6811302242ec8de1031610c42eb8daf10f638bc2de80bd0ea211642d28d050d76422a05ec15f017a062c30d8530817b10b4797821b02a6187c2cf8fde811302241248919017a0d5454940bd93e202261248155017e02247e28b0112263d745434089817e09242d383f30112012489087430f1a1f4c05e88bf0af62aca05ec11f120d022605f8155032a092471485a702c205f489087430fa615ec54691210e861e345ba85a71ea20e7404480bc82fb038c0098859163e05be0098a7482c306540b491210e861e345ba843d073a022448740bf82aa3f144f280bf0092092447385a720860fbc3e987dd0e861e540be40bf8492169c0aa8e29032a239c05f8161087a1e4c3d8904282c30e740448160817f004c4db89cb017e0fc42e1857b1ac61f742098795139210f41ce808882ab05bc1248013015617042b8884f0fa61d0c0aa91211ebe29d20bec8bf04c9055612480ab109e1f4c6588e1d02a905be124891b109e1f4c3a1801311ce448448541698026242a0b0c39f13b5055600989d0828713d448440f389f6118205fc8e109ee272a05dc14f013f15c471f40939b2e229a043c0af044d02061ff8f628027024c04f80810126) (ReplayFast.packedGroup 6 0xc402484f1142a223456b4031811201fc01680311df206dc07680b713ea085c05f40b7811200c477c89ed0b521c1c4e38861134d0226016807f0e0e3dbc3a5880b0e861f4c2d481b701da3234383815720762c4a03fc0310e0e00b45ca8ef9138e00c403f8e2901c61c1c0168ef90bda2e542ba808901ae0d0c2d485c10e0e176c4f889ed0fa21a5468980ba81131c1c018802d1df22e5405f407f805a00c477c8088806300b421280310bae012405b8f3d00fe1af405580bf020f1c1c0db8f6f0e96202c27d8ccb08be40ec4f9407f8e0e00b40188049016e16542d484250bae3cf45ca80e50fa21f5c68987350fde175c4e389f113da16e427d84690e0e1a54411807f0d5a02c425c867d215a169205bc0310bae00b402480b30d7a02ac0c880b70366237a05bcf6f0e96046c48140b38e0e16545ca8a0b11cd00c601884f1005a06dc07685a91216285438385f0806302cc01d80ab0b821c1c01685a907f617b405b808901ca037c3e884fb1a261b2433e8031145a283c3918a2b19c21a5475940318b5200c40d58ab2816f1c1c01d80ab172a02dc64c88d8816f16a43838e6a816702dc059881b06da28aa05bc21f11e902ce503803114d1027e48188e71b1a0cc2044c5a90e0e2e54115402d8e0e02240168049065202cc05b809f042e265205dceb303e502de0448c99011200ec059802d016e13ec2d480ab0b820124383893307f217843e98743196246ec0fb9121028202c459c86ed1a7e264205bc8d7016700b40248329011210142128707041e32fc6f0818b0bae36bc7148ecf218e0fac260859102f900b60168969005a250c446898c805b022464c80890166271c05b8707041e00ec05585c10b5213c4083802d157213ec2f087d30e86047205bc707041e241a059c5a90e0e083c044803b0156170405d80b309f6178439387d10fa61f5c4d0876b1a2632c439a87ef01d61a5441192050d5a13bc35782f7016201bc33e84b90cce0a3c6708999176a0f0c7d540b3811202ec383820f0b5200ec05585c1080213ec59c85e10cfa1f443e9876b0e8632c47d781f5198202c40a086c301661c1c2d485f1142a22247e78a2b0e46287417589fc81671c1c2e085a909f617843e98cb1198210043a181f51f5e02cc05b87d11a262ce4341867f0be205143628a2b0e46214c1bd40bb8e0e083c47a8707041e0772044c22d0092175c38380030026176404481911c2a163c3699177144e2ffa044c2470e0e000c0098925045a0124044895d0e0e027c19882b910361ffc33489891ed225d2044c22d00921c1c0018013124a02ec490913312ae1c1c00188cd09f625542e18ea501d61a5404487d10f4619f468988628177206c383800301763f4c469422d848a091c2d4822c848f1c1c001866312c1091638380030d0108b6383800310c22632113c05b0359087e4838903215e245a0fecdd3049e07f2103d1112375066e20081830a12052460491c70e8232943df8ccf040e3dfa05dc6291245027e107809f009225c42bb8012813f083c2eb80bb1932395422d88750282027c10f40bb90d608b40cd80bb041e26420cdc20f131a37841fd85a90652170429f820f09ea066c7d885b90bae10c444284b91c52038c4b481270d2a1b0c2778d410dd9066e0cd8e2901ea378429b84730862175c6d7819d0dc617741fd83290a7e083c4c289690d6a1a542028445044e0e2c7fa80890d3619f43018f1d0da242ea0cdc86b045a083c4c6820f033625a2121c4f5131908b610789328457269c6cf89c6819b3eb41ef887501aa0332113c423080a42947168444843f258c4c3889f12ad07c60f885e0843b02c4116420f8006080e06b82ac83e333cc3e9407f8b8601fa0f6c283043d07a62138d4883cf100c31841a7868a3c820d2c4190ff5066e38683a4832b456c83d4191880e165a0bdc5c5162105be2788a9a81db0ca4076413d827a0c9a016c3290059059e2178aba82c310bc1684131860a124207bc10f154d03ce141874681131c1c605400381ee171400185ab011216e4079411d8b1611a48dd811d028202c40988ffb0c7607a2079c79708d2162c27985e10fa61d0c65880f281ef03dc0d2400381ee000c0448e6d138104c62c58ffb21e2143436840f7811203dc098858b0b8a2d5c8f5413182c203dc1b6813082c3000c04481298136162c280812908ae0f140b08f448253140423481288263000c0448e6d11cd03ce2c98bc8812b1c847768f0d1ba64082044c095152603cc04485c50b4e0254009890309f62bdc53a40f382ce02540b79133012a2702044c089140e02560ca80f30b8a3a0c0c8801300060254098817b0b0a101c2de815f1a0e07fc05880c902a61ac400e8aa11d7e23f20c8c013012a242a0bdc0ab1216027c0a08e3281e7022400180950262004c2d38a1511ea03cc2c28191078a2a640bd419193fa429c35840f38156465c2e080f282f7057c68380c9150504c60bd85c51d0604c20bdc0950112004c47a817b2266269a0bdcfd3133904c604a816911ce169c89087430fa604c20b0c09b0e1620f20a8c4071e5102560018ef9032a05840a881910006004c2d391330b8a0cc43ff8ca502f60eec1e2809482f7026c79c837502fe063c0cd817b13b600f420d8f3f024905860448a2d02c205440c88003011220741fb839d07760f1450e8a651ee9)) (q (ReplayFast.packedGroup 6 0x1f1c25c85a5016e07f48498a52816f416413483bd2282145a038cc8907c63d24038842702be02dc3798e60823b39ec2638c048237046475688f5023232642e7809f084e16dc08d90db0bf61c042c484f30d1a240c48c85ad0101046e08c8c991226105c2e4809f12061a1408e83e107c6046c2c480711e9202c409388fd18221e441674127877a32ec22c411b882e36fc48c87ff0ec632941d5811b11f9047634285c90b9e027c21385b70a7e39ec64481ff016224640a985090d8e16b476e90c509720adc80885a48237109c13483bd07220e4c0bf86f319c6084208cc00315c6000c05f8e6d0da6230c04f84071e4a326457a80e72126041e0018a5e81db409412c837081cf000c54b40bf800602fa065c0031465027e04f80e71e662a74073853f019603b40738f33013e2cdc50a40ed81ce3ccc04f890a81cf027c06c80e58006005448e40d980062b8a04fc53f013e032c04f80cd96123cc2065cde1031610c471485b70ba241fc80b8f49015a169435d85910a2d027e04f80a38b9e1c7204fc0031466000c051906708660fec19480cb02c601fc0848abf0ece027c843839d21ae1d3c2158d33152e0ae48008753065e0cac19686dd16c218fc5b140cb80060ca446186d300fe000c55f80e716f102fe38880bb8036247205bcf491912058c0388459032e079402e8e1a816b000c07480e7156102ce0018abe8147028c7468aab01463a3451280a31d1a028c2e78dd70166039c1948e3b0da62de2059c0a31d1a244a051c0031466000c55f800300fe006c38280a31cda34cc05940a3814601fa059ca850c4e2bfa051c003083a039c2e4801b0e0a0fec5868b1b1c3a10943ff880b194a1dac812821115f205fc1dd83db0f0e0ae464c8a96813f105480a90868113000c58d407f80062472024c003161900ee0018afe806744cc4c840318b1e2e1a016c0c10199004e36181268017102411f8fc31b023f22001c7a70e0e00b4001820f10d63be4009840501ae0af40ea82e70cfa00c400585a900660124383874f0fa632345089045158100ce49b896b0b8a2494903400b8016004c01680030e0e035c15e840505ce19f477c80330b520fec3778c8113d900ce009802d00061c1c06b82bd080a0b9c33e85ab07f241247b7400b8e0e000c77c820f12661c1c001820f1df200b4009886b01ae0af420282e70cfa00c4019842507d6075478386b9027a0c4c17082310d0e0fe401d85d30416002c4bb83791ab6008485e807f0112220474a8131162e1a42044c3f90b52081c0a088b9144e147a03fc9751fce24e201dc1cd240e2622019c5c104862ce44994031884a022434c8dce802700c43838013031a29d2018c70700063be410780310486165401984f513da2c4c81d8b0e80671c1c5ca834280631c1c001802d1df221ac01985a9192a17844d780308067000c016886b016d00c68f589c0800700b40018f170065000e0018c990061000e01680030062050c01d80ab0b821c1c2d485e10fa61014024ccf313a100c601887070026000c7f88b0914ea1c1c40d8fd3139500c600180490e0e004c01840498e0e05a2018ca7506da028a001c0310e0e000c584802d036e01242eb8329084a01fc20286bd057a01f45ca857509f6178c3e98cb10b520fec2ca86ed0dde27c4361867d1a060374065809f027a1fa4199409f86421cda03fc003009201fc055810709f602fc2e189ec80ff1c1c2e08b951d062702001c0031932000c35e80310092170401684050e0e16a427d85e10fa632c41fd8cf30dde24cc33e8d0301ba1882001c04900621c1c001807f0156064449987bb1319012601885d700923fc405986bc809300b401880b5080a175c19488d7197e11746f08e291b82069c0eb8167234223f2018c7070062027c35e8b95005a0af420280bb0b520fec07287d319621bbc33e8fe9009206ac4f640bb8d7a15d43838b9511ea060c2d491cb05a6239c06c890e813f027c2038031017609b42d484fb0e0e00b42e2836d0bc21f443eb8ca50e6a2a3482280e914fa229423c8a3c81771f3c47a85c523d6240a04fc031017613ec04f40bb806202ec055809f01da027c08389a681db171405f40d387723c0c77540bfa3d6041c4e040bb8e0e00c42e08b950aea239c2f187d10fa6329465886bf2162034a018c031193202d427d80b7816e171412240b78e0e000c8f5895c816b1c1c00188cd1036234a03fc5c10e0e000c741895c806300b438380310b5201fc20286bd0b8224cc90581f080ff00c4383807f123e23247e9893480ff00c42e2870711ae24cc42a895c806300b43838003080a1af42e080310b52179c2f087d3009333cc4d34031805a1c1c00184050d7a170401d832900fe15c42d4803119ee0f1402480b509f617843e887d3194a1d0c7f089db023a2bca024d13f04d21b52018c707000600b435e807f0b52109401885c100760ca402486990de602dc05a84fb0bc21f443e98ca51fc202fa05ac5a90ade1c1c8b788e7121e2d5c05a407f805a1c1c001840500621af42e0807f09f6178c3e887d3194a3f8405f83c502c202ea05fc02d0e0e000c01884050652109402486990de602dc05dccf313b502de1dd8e8b1ff23e04044c2bd080a33c4681407f8e0e000c202802d0d7a17048de85df1b421f4a024c2bd023100c638380031d7a00b601681b701da) (ReplayFast.packedGroup 6 0x327c0838ccb0ffe201c3b587690fde02cc1dbc6850d2a0bdc77e8866875719dc26e43a9845e0e4a098c50302610e361c68a52874b0d9418d83ce87430f3c72c83d0873f10ac770439187620ea4574438d87620e9c52743858e1241721bfc2d303161074121437b8b3a1f121bac59d19d10dc62da91011dd10db62e787c082f3142c289817881df102c73d80ef1c5221346f042418b6221fa0f0ce2901ea10c40dd81e104810d861ad835f8e0a22c439c435b8e0a3ecc199886b1d010cce2eb84310e0a1c0434682051ad61ce4199808110d644b438b84010166039c0718679057210643c08313062a0fac20180d886ab1a140a643498d0a0ffc20983a71db1090620280cf04820b921a2d1fd0e1e01e603c815f8ba21e8203cc0791d222ae203cc0790a0a057c10cc5b51bb1057e7488abc80f301e47488ab280f30d242818de11c5217442188daf0b8e14fc28c83451d2216d48fe80a302be1c144428079097221d44e385ad0a121e143c9896904322a921a9c429070a174410d8f691d22140c0af43499d222aaa1a2c5d10e39052e2b983ad029640621a1c0810742036219dc0e704660362199c0cb05d72c2408042e98b62147a0e1ccb31f2906a6883911c8347180c5774083832a07da024c1f700920eb406c81b705d2005403f87110e72020c04e8b50810701241d680d9002a01fc39c8711036e0bac174839d038606f45d581a30196203419980e7049206840d480828347068c0ce808301ce1a140a6906b0201020e08180830bfe0402199c5c9082e20348e380e701060402198c4e705290cbe6618080865b062c195c25b04c50c9e2e78ee6864b2f1459491a1050e2ee431c8bba8007000c83043238006230a18fc0030af10c46001899285e7000c80e42eb800641c213ac00304e90ba60018b3c85a7000c81c42d1800640b2167c00312810b0e001895a8577000c53342b18006259a14ac00309f909b600189d884cb000c561426380062b9a12cc003131d093e0018b04849b000c55b424980062c72123c003134909160018a128487000c511423f8006260a116c003110d08ae0018a728447000c4b7421f80062b6a107c00315bd082e0018acc840f000c4bc41fd800624c20fbc003132d07d60018a0483e3000c54241e5800625220eec003148d075e0018a3a839b000c52641b3800629420d5c00313c5065e00189ce8327000c4f74191800626c20c6c0031389062e0018aa88313000c4c5418780062b520bec003162901de03b8b7e82d301a402d84b082cf12c42f984b282c703fc3b241618b021734662415f81ea149c21885dd033a14dc28b8fc7044621442d286331d9619bc339821482a70b1418641458ba20e147b888248287325c6f0413d8b9624ba093c6391b25005600180148223109468f4101800627da077c5b71f9503b60c48ca50eee03b205bcfe50419028e2da8e0c811b000c04680a313ee05147f98a3281270194715408d828602344fa8003163a173c3849133027a2c62046c00302860fbc087808d13ee2a5c4608739028a28cc2e4864f11322be455f8569016e2c540778f82811b049c7488ead08623784714818b011a103c08880930201049e0a181530b9e057c28185cf0e1214ac09391331525049e2e7852b0e12049c516814f0a1238dc2da8ef0824f1c241f7810f082e17243279133024e22cc58783ab182203be2668ca90f1a061c077415f8a061c24087852b02be28b470e88090e4a3a4c04d8de882bf1c242e491331166226455c41539382173c3848153134e3ab474889db138e44c409e89f082a7173c3848503082e14ac4f88763075626cc04c8ed2828b21ac6634143800627445708a7515c6050c50a808d90963784714818b1e76040c0468503025d050e0018ae30b9e172456b814315ba142428185b106ae2f4c3c58ca50f8e138c7f6414380062b8c09ec5030a5504c62da8616824f2bcc2b48a5c823b02fc03880ab0b9a1c7208dc00312d904660018a730ec62a4205dc003017502f659f8c3d022e2d6205bc0031be1027e0018f2c8037000c00d408180062be2038c0711e660392038c1191d1a020404f80bd00e202dc50a85c91d3a2b5a05bc071121502060388ace80f716b48e0407180e21c1408c858d21b501c608c8e8d00e204642db809f0a7e173c03d81630b1234cc6448f491b860fb405884f30102046c08e8127016e281a093c5c9082e064c8668af0823b13cc05b8902823701ec08c85b70b12370c2798f491a66058c2e78071013e14fc54380b78d0a02dc2648538816f1b0c6bd88070fde1ab434691511ab5020605e809e80f704642e780710b6e027c040807b016e02f451640b79c3a202c3ca80bd16ea287203dc3fb0b9201ec0c98af280f717241fd85090b5a38743ff880b0f8e1e5425c85a5027a103403d819314f90206038809f12262c1c70e87ff010202f45124081994a2ba45c8902480e3046404f80710232046c09386d319323ab42db8131028628b4363808103fa299460b40819d5a28b42d686850b9e027c21385b70a7e09a41de80b70b4a04741f083e3072633443e183110d1a1bcc701808082871a142e48417195a339407485ad161d04c65038a93082e1b1c6ef41278232027c09380718b1201c486d412782323ab451285c90b9e16dc04f853f0da62c1c71d8c990a1216b470e8a870ffe)))) (q (q (q (ReplayFast.packedGroup 6 0x7f4111814f04b1000e001806d032d04d62178ef482234714088824f1932080c03f81350e0a10140b781a70166032c080808107f216c415d817c834f1c14202810102fa33cc0409007019505be3828405032e091413285b10802069c0b78cf3200e061a0d3c2650e0a101416141118846044414184051c8e11142eb8e29229e069c12641118222041a161c18705772d9c27c86951e1e02c47548cb4856337e46c5425d8636107c163424f84060392126c425064908ce2018e4083eb37840308e2883e3005406c41ef83ea2c244e041e5830202020edc41b0efe0adc1b941b9885e0b8a07ec0fd1e6202ec2eb842d0372378406983c3201a11141f083e31e0106e64c08de083331a7c5e9418d878a45ca047c08f1ce504965d081b91705048e0c18185142d01f603e81198e1e173c7e0407d82461134091807d1d7a108468c91190dca07c464e811903ee076c0804119871244640808119024a393c4208df50c6612ac0c68c6903320652091c07d193a1c1437981ef07120eec43881e5024507be0f78bcc843f47cc5de42178d0a08aa0fdc68501cd07c6069911283df0e7422680d3020e07bc60180cb08420e7422283e307da11343828dc11c0201f464e80e702020cec37286f304920c34665868501c61ffc4038ca50ed20b341ec8fee83df32740eec0d903ee0ebc0834095812a407a03ed19500f90736635869f18d9066625583b4824b127473f8a5880fb066409283bb193a109c0ee81cd088601f40f2c1e503ed07861aa80e6839b07740e6819903de04941dc83bb193a3af408c81e103cb036488480e683c3088c1618095183107760cc812507761c1475e81f703b71c146b5886b0b620ee41ce8c9d01b2041c065824906760ce47da41cd833204940e691950112327419186d303de0eec0bb81491711073609283bb232a07da0ccd19502473be4080407d857a048c03e8d530fc60c845178308832305dc3698003171104962138e01089a04943878100824b1134092870f02f90496226870f1b82039c09288791b360fb421383e1072a0f8c5918e99032211340bf80e30332172c382868519961ffc4038ca50ed208441ec8cbd020d0666226870f01950646226870f193a0362092c125089906361118d0b058504962138e01193a366c1f0840507260e5413483051ee602bc38781250332041c0c6819104561a145ec8bbb22a647ca0c8c3af177a2dfc119814713810636111901f058504964198ff9103e04920c5cc4318260a4c635416b81ce407c06c415ba3e62eea091c4271d9104660eb81e5032244240ee40f983062eca07ac4270735033e1df835c81831a7c5ed408d991e244a036c149043d004e714800902b600ec071808d001221ac0ad818b019e07c4009873900da3da40d58a0d04c502366f0815b0012004c046906b035502360ad8009007603e40b8836101ea038c004886b02b6062c34a80cf03e21a1438f8ccb100213cc3ff880708321dac3b487ef04c60edc35485370366199c04788508027002443580cf011a1ce40c6801305860aec0f8822b082a0eb4664811901822702009c009011a1ce443583ff0d0a004c0c5820b0572048c0d58f950ffe19a47b4826282470024009820b039a023439c8f6904c6280c060824e80270734342818d0012023439c886b00263da40b58265069216b4091821e82d73da416883ad02d61d8c1268123824600b20e6c685031a0024046873910d608fc15882231ed2105415c8437040d063643d808c80271a14009818d032e0eb40b5c415057209740b5408d811a1a14004886b019e3eec1eb8bd8811b002443580cf057607c411584150e1202347178e5505860eb408c408d845607c404689c118360b0a0ddc5011861033e004873901ae38a407a80e302b6002401d8c99035610042d882ad10d610c46f081db0cfa17e40e681bb19da033c17983c71799076e004886b03161a543778cb50ffe13cc3b5812f05ee027404881b30a6e0caa0e6cde1193206ac0c5823f01ae17e4131905f19462f14006825b16fa06cc0a390d10415056e384800920a5004e2d8870907ea1bbc0a6880b028e1e545c0816e8013076c00481cd05d6108c64f8de110d62c240ad80e71a3e33bc10b839d1f6203642d88081049207dc2f681470112004c76840099c5203d46f080090a6d056e1af8332801300240ad41db83b6041a0adc09102b5076e7148de110d6175c2118283065e0d6c1e1837d080a0784222852703f63fd40ed838b079a0c3c04d8cd9077907ee211832f0bae3784714828307860df4202844506b621ac6fc8d971b161b441de91150c5e095401f803903f642ec19143c39a7a392c381437d86b638a46f085f9039a039a1adc86b06b644b41eb8d7086b70cbc1418de110d6175c211835b0e32068c1eb8f0d20fa3fd41be8ab505090df67148de10886403426586e686b70cbc1418e2901ea108c2eb8de110d610142228f99156a0d6c0ce837d219e3f1c42d435b84060f32197c86b06b6327482f832e877b184442d435b90d602ca0e6c86b016638a407183bd06b605f434a868507fe2c2438f84f3078610641368265199633f440381cd0ed202746f48ef687871a1415c88010dee065c375876c877b2c2419483bd02010cce38283331d110ef6164886b01b2100c1de870506662d4c7d943bd82fa21ac71480e30846) (ReplayFast.packedGroup 6 0x67c65f82dd01fa02cc00d81f103ca02ac0a683370cfa1eb42dc817d09f2171c0758f430c161e8a063cf31001201fc5848cbf05ba039407e80bb03ca38a40d484431bc207d45be819d201a431c06341a980fe03940ee81e5058606a207ecf310bae03f482341a9967e06a45c640319e6232fc00980e5161205dc0368f69010600c20a2c3230b1e020c17c411d8b9605f206dc0db00262c2405f80db961200b408e8b0901b6286c099c3cf062d036e584840b0266036c46283c7062d04ce27f840b1c320f7c2e8821b026605146da83e3005a0aec64c85bd02c20c3a016c50301aa3eb40168e2f10ea04bc1ef8dcb006e209218bc223179905166a7852d02890c3e26d84d909761e6c3a8859b09610aee15d805b10063ffc3fb42bb8ba2333410d805907be22520f2c1e50201090e00d8242847728745748ea115e1077e2048de3057e04bc0ef80910ec9077e2048de3057e04bc095805903aa04320cbc1971d1a173c2818fad01aa21d48358ee91f820fb409781410ade077c382806f16161f6c51882bb1329065e7178e2901c603bc74685b71d0a2c2c3ed8709032e10541fa8d830f161dac187823b15290c3e56986f714e10c362d685288597172c7ca874d1ad109661d283d0829305244f241ef993a3cc20cdc5b1033507960a381f082ab12f43b940cd80260794065406b81ca01fc43d81f703e201ac7148de1109a0334879819080d721ec06685d70862039418187f30ea221ec06685d702aa01ac3f980e5060505567b4887b0092096466e406b897621ec0728afd08da3da4066801b040a0c0c5b890f30afa0554021806b21ba0b2c81d81ee86071b4c036817706462e2217cc6d300da05dc5ce41718a4e20d40b84033806625c2179c2f30bae33140fb42f38b0e07da16ec9cd03ed0af62818d4b0259002e15e8409204e002a169c5b50b9e259215cc2b90f990b3e1ef86d885332f542a08bd0849b093426d407782ee01da136cb0101d22892038c0710155098e3da82948053006c01441a183420be212ecbed166606f45d34033806624ca123c2f31655029e81f80a709b906967298e2505be343a078c1a5062e0c64078424380922fba120c503064d08fe2858e06844b0894116c09b00fd089611283c10222393c0b5c16b020d089600a83c881bf15fc06f41f383e63102105c3b304b9081e281837082db10ac1d4414582da0512067c403019d07f61948342822b045419841db836e25120b1c16323f500b67de802c80f301e400941278cb2049a0d5c10f0239065e1a2801283131c2411d4173802205ca0c3c36716bd0606122822d030e06040cb40b785a610e43c58225031202dc103824104d902de18a80b683130b3c1208246816f1e2c0ed8189016e07f201dc243041600ec131823f0356172c52441938b5a16c40c941a19e163b120c7c4011b12332a08fcc3d17d2310a06fc50b1dc61cbc0c7811e8117140427f807e80d70af4202842107d5011e02380df0912123c035812d00fd011e023848919ce022c18281a1039901ae03584890cca086469141cd98c20c340e641a18cca37bc26884c301160bf4181830501be011c3208665065e155c6ad859f061e068412b82dd16dd068618e83471e4d022e06f8f7d0532011c33286411a360684192808b0986382c2ab83330baa39242d288f304ad0cce045810909aa06ec7be432b9ffa219a045c6411efa037c0d083250912122c3328def1a36199419585451dbe13742b384bb01150cae03580a51f4e0432192c5b509a60c920d0cd1b0cca0cac0d08dee8657011c06f84891efa1994035801d014a0cac7098def065f15642af8378865716d4192c1bb00fd0c3e035801d162e02b403f82f70b49037e244848f01be40aa17acb4516921a845a640df821e011c332806b0c820bd4052801d01be40d4187879f0e7a348a187c5130a2a024c3dc40df85ea134c03580a501be1864390430d98c21a843528c7285ef199403585cd1a450bd6247848921fd0bce61f81bf175d0bae1d6890a85d3016c87687f9035905be0b78bd68207040c37a414982922c1a0e4c1c9037a2ec2171c6650cb212c2168c017002204320f9c1f318790b3662086a718790b1e60a8b4d050e30aa12dcbd904062f5a0cccbd903322f6a101c6a517a507ce3508c44830302dc1ab401b8e7210943828095020e3c44382801b00fe004c04a81071d1e109468c80d9019604040be81f7086a172c52487410102329403e8d67016502560c08425003601fc68c801301b2032c08085b1012a01f46b591190166092445781f6812b006c03f8013019606040be85cb01b20fec2128d1902020a0c1a18081062a29240fb820301ce07ec19d844d05d2025419141818506109400d807f1a32004c201847b0892111c06581f70202020420d818103e6075405990eb04b62eb40d78f1b0ba61a3437f86d706ee1de43be87430ede3ebc17a80b1056e40a20f9c01b00fe004c21280cb089207dc23d80810302106c68c8101080216c40fd817d0b9608348e3892f0e9e0504044874319623ebc37880b10d86135c0f9419186460642161c075020d0aee20b873e84b321ac072424f810207dc1d180d8849b314c172422384460e445d4898484470e344a5408d811a235a0d3c33b020d05be5e986a117b502de20b8feb0f161e3465285cb082e02dc7f6406d8006)) (q (ReplayFast.packedGroup 6 0x36dc5b8405180a2009601d804b053e0092028cdff0095008e0f78f3100961d24025803b04d202cc45e81010002006c00980cb083a0144011857d05ba00f40a38217041e0bbc7ca403d80360782011c03b094a125c24f804b05360a84141800102ee01b419186d316422e645cd8b97007a2e2c027802280a300041818101003600241da807e8097002403f803b0cb2012c743827f0022021a025c03b024e3cc40f3816b00761964798800900fe01f40938405072e3cc40f3800900fe00ec77c80010cb219bc03e827d02e6473c8dc86371aaa18740a28539094a04b2014c71101750096047800180e20004004807f00fa3cc2000c0a900e200ec32c80011cd23c8c1dd802504fa41f4008800500a10096038803b04de004c004807f03763d1416886e2800300ec025829f050600243888127015206dc00d802916a2311c01280010e5a34343ac833518f61cc4628849f18d2020c2468c7d063e316a041c66d00e200ec004807f071e47940ac8db680970024388803b024e02a403881b70cb2006c389907d0cde38c45db863718ee00a45a88c5b18a202d4148804b188e0e2463e4071801201fc1568083007601c4004807f1e621094675829f19060444094800900fe20740048323016205fc080801b002601fc7a280e3198200f43ff80ff194a05ec108841b0101020e01d80711e62002403f842519060a7c675802b03c607ac0a084a50b1604bc19180b1007b040400d8193007901c6004807f007600ac891806b8a0204b201dc08300e201ac009800900fe00ec15380390c72102405b8111193a10946778df51b162ee41a08e6719a602142cf81af0dbe0faa05bc083007618e405b80c90e2210ac37e40c98106012205bc0a900d500ee798806b001201fc038803b01221014042810300fa02cc00982d105e2194c1cb403b80e200ec0888405010601ac009800900fe109467784ab079a126c0488085020602dc2e98513156a15942b18d371bee3a8a05bc01305ba0c440d78ba30a1e065201dc0711932020c035806f0152040400d8013001201fc13a84010dd21e34064842f03aa00ec05b81808193006c009837f0872402c19681b28107002403f809d00d501c6035800900fe0274038806b015236f4009800900fe02142558083035e34e469b8049084a174c5dc8635047e03241e68e01060503262018364817f15ac23f408380d612ac251849b09522d9403880a900921094009854f1c2e2ee42b2863506220b7482581951761012600d871100920f3c623407180d636f400d80710106414c41b816a8107002404e807e80e301ac004807f013a002403f80710e2201f403580a90026079c25184ab07ba02fc6d885390646020c63240bf85621872054c009045901c60bf8f310026002403f807d083e11ec88c8d19016604046b580cb05ba05f40bd841d03421254115406b801201fc7988ef900d6041c08080711e62100405480bf022202cc1ce8013001201fc1dc83bf019603640fb8081019a0c5421a82090e8102fe08080b30cce039c00d800900fe1a1415c821d038502a603880bf01520a940648fc9080a3cc2064c0e7017e006c3428c07001201fc34280a90cda01c42178711088619ac0dc80c92276021a064c0a90cda01c4004807f0e2219ac0dc8e5b07d2032428885d30db61b0427086d30cf215f409684930ac503260548071017e002403f8711078a01f40098311035e2e9205fc633019202fc71a885c819318cc004807f017e035c0dd40bf83461c640dc40bb8036311a05ac00900fe1a148e681d680e301c415580a980d6041a038c00900fe01c406b808b025d01c6004807f00e201a46ff8f30811f1c4412140718c72002403f8e7f04ae022c047406b8506002403f8bc516520a1c5dd80698a0204bc06b8e5c80cf0a1417d828c807b03f46604015983e0a1c5a040138012004c03f4009801207dc03880151e460404088801b1fa6039a00ac0710222039c00a810100363f4a00ac07103e20ca40338e6d06461b4c2128b4f1c020f1411240099e6201ac03481e5002a00f40db8b7d019600247d88de080d706dc034810f040a00f40558183002a07945cf818716f901a601e81b71612039400a8068807b00f4065810f00d500f67988205021e00f408480b516d100f601e810f0176005406981a9007a1b9400a81b703e205f40c880e909f2142c2dc857d08cd00f60db8015003600f408081f12076064201ec5bd036e00541028071084a38040338407021e02ec2e9820103fe00f40bc85a50152131c1e6811b1652369c11482a91796017c220869c80e3043c05f406781923a34087806700e22c240a883b901cb0c440d78b9e81933a34087806700e20b0c0fb4067821e3a3407280670afa3a3408d406780ce3a3464e8069917a06a2033ce8d00de101c5848c991c661f240ee80c91a6e019c034820d02f205441e681f91e9a0abc33d8b34841b3a3400a40c99d1a043c0728e331a0e3a3406441bf97aa06fc5cf40c9819207e4369822909062efc36941f997ba2dc419141dd9d1a39b4711811a839301bc0e48246839f147405541a99932069c2038842833f098c23e40ad815a029468b4143828638a203cc079120d03fe122814f145903f667a81f881d7105c0e7820c818f03fc6fe403181320b62004cf31018e0ee45e68f31001201fc0188b090202) (ReplayFast.packedGroup 6 0x450a0d9c3071af906a614c8bde834f02a402540fd80da03f20d2c6f302dd0686054815c832f0204069415d81020572068c0d101c5048e0918aec82c7058c0554195895603a20c9ce4b0259007e5ef801f173d064604f85be82d710a40b5821a808b145c3cf40418082011470c418f884606ba0c6c0b3016a021c0588732820b3dec3ad823c80c7018c082418b80da16920c3c00f17990606036808e82ff02a4011417d850e2eea0bdce791601024e04c809282f307642d2854d027605ce0a38f3b044d00de6d88fa5006e05ae214819d0f0502de3508c4c811302dc2ce8f550de602220b3cc29050e2d2a056ccd71ef5000605680008287050c000416583be00020b1c197000100b6016800082c30694000415f857a00020aec36d00010566169800082a30bdc000414f82c200020a3c2e9000105166878000827b38940004135a3aa000208cc119000104c632280008253081c000411d8432000208dc37b00010446193800082130dd4000410782be0002077c0ef0001040e0b180008203059c00040a38146000207fc131000103f638e800081e3231400040ed904e0002074ccc50001039e6ec800081cb39d400040e3a32a000206fd1fd00010366439800081ab3a7c00040d39c0a0002068c7e70001033e6eb8000819b36d400040cb9b8e0002064cda5000103166e480008187357400040bb9a2e000205bc5cd000102d62f480008167161c00040b18b020002054c58d0001027e2e8800081371c3c00040998a06000204ac4ff0001024e2fe8000811f17ec000408b8bee0002044c5f50001021e2f78000810716dc00040818b6a0002024cee9000100ce000850317a5008e0008161132a000412082dd004637145f040238002008c281816f0b0e0204041816100fe2f4416e87050de62f7c2a380491d8e035c0ef8032810700042da835281030004281802302de058403f8bd101020b742da806d1f821be43798bdf0a8e2e7c0d78885098e06ec09940818002008c281825a80ff1264049812c80e30b34623406d8b9e0002034c135000101264ae8985101a250a021c0010cbe16d41cc83ab0041008e00082410002008c2818bdb00862f4a011c0130002140c24f82dd095604b400080d701aa03440248697085e173c58b8301060a3f04379802300d201460878bbb179e2ca44238bc48093000402580490a06127c00d404b84820002024c0010a062f4c5ed82410087043c255849716522f44027803d89ca192c0cf40318d423e4a014cb431676009602b865104cd008e10a913b217a103c1ac834f0555006e00085b50ca637ac2f2869a80270004281812f0956128c103400f83b61f2a004c9d70001000e74680018046003c00081b70036004c004807f00620404798807d0166000c0a280cb083a009410791590e9e022c3f240258b6200047da8248800700c401e800f000206dc0bb86d30646000c5c94023801e00040db824f00460f2c0144023804610940128cee807b006c81d8100804b008c000800900fe00940668b9f007a19f406b800f000206dc1e68023080a004c004807f1a060b9c17282bf054500f6007801b0002004c08080cb1f2a05343ff8147194a099408e8d68801f008c004807f01ae003c66d83e7193e3cc2007c01b20a63274009800f007a010c7d1800900fe3be40808001036e06bc0658023001201fc06b800f000203140ae817d010204f404440438046010c16083e7007a002403f8049041620dc1d9872b04ee1b741178d8104964732024c00900fe00040668b9e8087002403f802301ae102402482e0801f002403f8043001e005c0118409000e040c15f8049884a0d2c677404380460afc004807f0812030c66d8001036e378c024403d804600240ea807e8047008c004807f1e6201f4018810103f6000400d8013019605f416580808047008c059403b9a3a12c2011c0130196039c00d80310202332c3ff876b00460cac11a823704421a141fe841d031e3bfc0a6868f0d26050407882311e620cec11980808047004c01881011e62039c00080cb007a041c0a0814700460362018c0251e6100060fb8001001201fc7118fbd0062006c388809e80630004012c0091df201fa000c00103ed008e00d841d031e0cac1898231019d00060808f310222000400d800900fe039c01183bb00fa39a4059832b04623d1c0d34023822207ec01183c11e2e37fc01281068047004c06580810836006c08880e70012332c3ff840100fe000406c8315031e1dfc05982b7084200c401d8099078a008c15a8257008606340f1803f036a15540b28305214100ee06c80e7020e094480f40318842020406c83150026032c20d801b0222039c0048ccb0ffe329403f80310492409407680e306863d1408340318076180c210808101b20c5400d811101ce002466588070ed220143ba840103f601fc00080af009602641e28023056a09ac118803101120c8c0a7833e8097174c06c9041020e1bcc0fe8f0501be0c8a01dce8f012a041a012c001004a09ec13c860303460014129818a804b0004004807f01360a32011c001001201fc04c82b2800300ec025829f0026008c0008025035e0c44028824f175d009601d802500a2008c025829f0002004c2128e01060615f42858ec304d601b469b90f280db012c3368025084a00ec0008051053e380418185d303a6))) (q (q (ReplayFast.packedGroup 6 0x394c88a86a10d4e21dc01a8c2a80430a0c0008b4b05be008404a8e53222a127c16b828d06960bd480780358df21272010c01d00022d0c0108029812a12c2010cb3b00ae008404a8b4d168a40ac01e4021850638d46c58b4b185218e40be4015812a02042f2854f003a0004258800f003603f4141800707a20ca41e780211776005408282c9014e10ac381834d07162452010c639073d003e04a8001050603f400383d1079e109c18d87ed003a12c400784db1cba0bb41b48bbb002a3dec3cc810b00520a1c5e2400f81fa0a0c00383cf084e000404a801d096218cc02f40098d462f6a003c021000e0254000801d001200fc007827304e200d41418038807f0254000801d0506005c32f827100720a0c00b8e4b0a6a049c24f8bbb13f60a4461e8c3b187202b408a40398962395c5e040358506049c71887bd17760a4412f8c3c801f109c146880f03d20c2431c8655058900260108007012a000407e801d050600d4004828d101e18e4337860d001e0c6c0b6400f901e0a34141800f0eaa02f401bcc3b009e00fa004c0070002007400480fd050600dc7c88f850022001401c8186807f30ec61e803d188900e618d90f71606102c0ba4037806a0084000801d012a12c401b8817009e07cc5ad829717f6045c01e8c6c806f13540e64035800200740048095050614d400b8df900da02c43f08d8b0086004402284b080430004594401785060a34737880e800f0a0c07e83168003020407e8283012a001c00b91070002384407381471f51005e003809f00020a0c07e80950102032405880910042005c44190091bc200c406983ce80630a0c04a8081019202c404880210272027c01b84a109560a1401585bb01ae033472881ec805704ac0658213003100860b98d50800f0254088800701fa1284010802b05060254040808f0236153c05d803505be06ca015c007012a06940a78021015603f41419107044e007400f4021850603f4250800700020254087802121d2056437980250b760a0c0e682df177600ac81e402182b20464010402b80723dec3ce87b7052a00c45bb84e918d9008604a800109420094003825b050603f404286e301ae02d400080810e360b7c26381a3239e16940108284804b05540a24007812a12ac0884001812a000425081108003025404080d30092007414180fd012a00ac04080010a9e136c01a85bb1ffe0c1c1858169000e03d437980c4800f0f3c111811e8003012400e828301fa025401582ed000e016c02e80590002450c2168285207a0f3c1b4806307c60d3c1848bbb007e3dec3cc810b06d600941448c21185a191c35388410de61acc6174025804a3152031c01d050603f404a802b095a001c024805d00b2450c142853d0166096431d86ce80bb03f4141801d0056001c02d8049059e0c2c02e83cf0636018c05084cf0c760dba031c28301fa025400e802b000e01741e7830b00b602040b482390de61bec062405d800e0c2c00e828301fa00ac142863d06dd016e14183d100cd001e00e828301fa025401584ad01620124055800700b60a0c07e801d0056012402e83d12286056a02dc05d0a7a450c02d836318ce18ec9048f3722f9016e14e83cf070e007a003c28301fa0254024805d1ffe05142d08307000e14f48a1801d0056018c17e805b00d60f3c139828080d70d8c86187b280b70a0c07e83d1001e087a024c119050603f4099828301fa02540578fc70122007401584270642012400c825a80930a0c07e801d005601246be4025804a309a01fc03f1891012600e828301fa00ac5dd8049053a47ca024c01d050603f404a802b095a01242dd8bbb015e3f1c19084270122020403482ff07d601b41b780e500b6131c0bc810f173e2f7c5e98bd100aa19340cf84e716d1016e1418fd51c7247ca024c01d050603f404a802b009201a4182812a8093008c03e886b095a02c4141829d1a7a05bc3798bbb00e20ec41498b0b01f22892015c095094601241b7805b061600ac32c842702a5016e2dd81450b420652024c6330a9e136c2dd804900ba0c2c02d8633027a153c2558135010a022437981ce809300d405084ab0091017e0368bb8800300046574047873e0f3a01fc289183d00e605b8c4880430f3c09d81371c36096200ec021003a00e424c80e902a235f201cc01d007202c468e885a8073008400e80e902a2216a010c657050619bc24b848d012a18cc2a780e8803b0a0c00e8129091e011c8d0401d850604a402f80950042180c24084850c5e007416f80bb0b4612f401f84b701fa00e40508e771f8e0bec051831d027e21dc1c181ae807f199424c91a0803b18bc04a80810196153c09e8e17007e022c25e825504a602a400e8341189e04fc1c1818f079d0086141809501e604a402f8081004218f4065854f05b6022c05484990162348c6f781611a3a01ac05c8691164d01ae31e80cb012a0a0c16d915506a201ac07041618506025409480f302c20082070c7f501c1058614180950c7a03cc34d81cc81e702040794129812a020432b848d0c720084079c4bb0bca0b7c0a2405f812a0a0c0db805f02c2035c0da80f3091e04a20b0c10902c106d602f81a7036e025414180d7049a3604332828d021206d202fc2830386017c07e9142838706dc04a84b7008e0a320dbc4990162347414641b5812a058402f848f01fe) (ReplayFast.packedGroup 6 0x2e04a8bd2800b01b400280e8800f000403684310152372c80b814301b607d46f08f69033a040c0b88459001e010400884bb0f36032a002c001000e005c4818c99000a10cc38480a911ae239c05989190e523efc48587430f1a3f445c088fd001601e200bc001000a1c2400380a9002e000434288d708660c34324808d05d6202409887251bcd001e00080a9000a235c47a89170b9602c4059891b123246ac0a58ca512161e2c00c801f1fa2240c47e800b070a001a00cc709000b008400240178166246200ac5730335002e217800a802705ec4c64011812a025a007c095112d00360d081aa800f00044834005922600060a7800501322ca40428001093638ac0b7400180962f440038b9f00aa0014594809917a6053c006817f094212ac5e78bd700020da40c281231baa139c00d400197a200440028b2909562f5c3238007173e015404c8bd300020bb40878267178a004c0078b688027001459484ab01320004182816e8023001459484ab17ae12845e7809917a61d7c3b08d0d0f52387c232801a800f2f440028b290122021404e801701320004176814f002a00340d38db1035e06b45be8369084e0c8400c8bbb005e001c05a8087094212ac0bc8bcf17ae131c323812b0c4a05bc3cc8cdf02162f146be8260800f00340a781a7035e0da45e8800105da2f540038bcd070e0e2c5e281a900ae194405f8266800f00340a781a7000a2ca46d88b7d038e008a000c14f002a00340d38007013a000400880130956126c0118bdb179a2f5400e81c71b622df200ec033029e069c5e68bd517a22e7c27281c10a862622009c099002a001c0b78011801a02646f6806d034603a406b84a10049000608c804b0002001400a800d013200cc52d8011025a04bc05284d5021a36a40328e35165900460d38015094212ac008867507420f5c0094011801a02640124001802a069c04c804b079e0f44003800105be05948c34001800e12ac6be8001239d001e0028b288003183c0004005829e0054014809900de04b400380050022007490780330c6604bc26381a7021e008c02580b309aa2f3c013802d00da00ac30a860d0a2e19bc2d28283010636440ba8124805b00a404c806f025a005400380fb1bd62f6a003c015013201bc096800d025e029408684d5002a001c0148633005a185430681b8805b00a404c806f002a18cc09784c7005703fc3454029813201bc09780150052135425b4029813201bc096800d025e029400a84d51b52043405884b100fe34940344007813201bc0978015000e00a405884d5007500a604c84b5023a3472003c01d002a069c32c8023000e3e840e44007834e008c00a8633013201bc097812d014a0034003801d021e135424b8f8d1f2200cc5e7825d0506009c6c88ba1037a2f8a00ec01500de012c0408099025e131c0d3812d00c2003405881ad0276062a00ac099002a04240148bd7003a128c09e401d802a2f5404c812d025e2ca400e81bf038a21345be402997b2026410140158132005412d401b96aa04845b44015806600540608bd8802b12ac59484ab093e2f645e78099025a04bc052800d000e043c3158051178a013431c82831b15004e04c816e801b00a400a80df029e0204435809f034e02640fa8de1086238a40b881b10276221400681210f3e040400d8034801b00a400a80df013637840a781a703ea06c409c809910d6417c00680a302fe00b4083812f002606ec2508223079e3d0401581f3006201dc20883d6806b02642638198805302640488ecc803f060c075401d834e008a00bc099002e2f843538bd2802f024c2558bd6801f014c273819e801314242d781d0800f0c147cb40018002002400e8095096a12bc31b800f01fa0a0c03685350cde001c3068046801f0574004c01d00020024014809501fa02c400780b3002e034420f8c9d010205dc72284071a0e04dc22584c5016a169200bc0010012003c00b801f178200d41c480e2806b02c4068800e803f003c14180b3016211ac88a86cf1112034200bc00100124682007c0090002468407e8283000e0f3c058800f015600741c38e0f003d005604f816a801f0a0c0048001025e04b426a80d71ca60a0c42d8e4b0399002600b82830166000407e849f012a02c4010800707a20f3c01a8023006e003c00a801b0c6637d401c8d850852002404a8081025e04b404784c705a20632004c609016a002452c40399afe00e404f815e807302042d284c7025d00de07e82830042001c01a83cf012a127c000838905c60e04718854f03261c0a01ac0350506025424f802101fa001c1e78017000210ac02f8633006e1824007801b1776059c34f82c6806f0e245ef4035850602c401080ab01fa001c1e78095093e007436b806d08561c0c00d800f1ab2007a010c095032d005e09380170cfa18e4141849f0cde032c32a8e5d05aa038c07e82830742001a00bc021003a0a0c01a80170072315c6148c6b009e025424f86391b16317c26d8c4b18e6440c013803d18ea18b43d24017800203f400e8017012a001c59782dd00ea01cc01b828b184200f461540398506000400e80391ca62d940144039850603f416b80391c6a030c1d040399b020b5c14182df01fa007461a8c5516ba025462e8117007a31b432d80e3074100d60108001003a0a0c333828f051a00a404a8c231852)) (q (ReplayFast.packedGroup 4 0x1c58084f90002002607e8984800301b400080071c5227940a780e9012a033c055856f02922c1c004814d170a118c6f0867d109a136a005c007161203bc567800500da00344c2814f019e376c0b1400380da0014003800f1932000c580826d144a2a1c27c8dbb00161a346ad86d7029e03a406781630ade113c58340038006003e003800f004200144f28fd3150d003e00380d513ca2c04512806d0002172c0a780cf01560054583400b800a025407b400780da001c007800b193200445468013145638a4098842903222b5c6d7819d075a062439484591566031c587401380da105c03d8016800f0014007800b001a2634750894305e6001c06c400f800a002c006800f131a25ec75084131932250c4ae807b05e62642007c06d000a10cc005800f18fe1e3c2b0878d19620e9c006814f01d2025406781630ade06140e581411bca0f2c0ab84f917c9003e002806d0476053c067816315e617b40778ac48017001400780050866002c4f68fd3151a03f400d801901ba1d0c078878d002610f200dc00513da3f4c54685b101fa263400c833d0e862b5c3c68d4d1fa22acc67f8a5a803301b44c68fbf002f033c587400b80020fd400889ed145626ac3c687431f5e002c86580ab01da03f45878c091319002e002811300150046002800f89f2) (ReplayFast.packedGroup 0 0x4080010e0a02540c040018002000c00380210011000601080050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27120 : (runProg 6 (evenMask 217) (s27120,get4 s27120 0) p27120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h80 h88 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have good : Claims4 f s27120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z5211,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7473 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2505 49)⟩,⟨⟨Z172,Z4442,Z172,Z172⟩,⟨Z988,Z5457,Z988,Z988⟩,(R u100 Z1799 100),(R u62 Z2743 62)⟩,⟨⟨Z343,Z4802,Z343,Z343⟩,⟨Z1190,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1190,Z1190⟩,(R u102 (R u100 Z2069 100) 102),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z518,Z5006,Z518,Z518⟩,⟨Z1391,(R (R Z7192 u16 16) u80 80),Z1391,Z1391⟩,(R u100 Z2273 100),Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4050,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5261,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z7569 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2521 113)⟩,⟨⟨Z188,(R (R Z4542 u60 60) u124 124),Z188,Z188⟩,⟨Z1025,Z5526,Z1025,Z1025⟩,(R u100 Z1859 100),(R u56 Z2846 56)⟩,⟨⟨Z380,Z4906,Z380,Z380⟩,⟨(R u93 Z1292 93),Z6761,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2156,Z3333⟩,⟨⟨Z554,(R Z5065 u103 103),Z554,Z554⟩,⟨Z1415,(R (R Z7298 u16 16) u80 80),Z1415,Z1415⟩,(R u109 Z2319 109),Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4178 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z921,Z5335,Z921,Z921⟩,⟨Z1639,(R (R Z7637 u24 24) u88 88),Z1639,Z1639⟩,(R u113 Z2558 113)⟩,⟨⟨Z275,(R (R Z4697 u60 60) u124 124),Z275,Z275⟩,⟨(R u93 Z1077 93),(R Z5590 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u102 Z1954 102),(R Z2942 u125 125)⟩,⟨⟨Z459,Z4932,Z459,Z459⟩,⟨Z1335,(R (R Z6819 u24 24) u88 88),Z1335,Z1335⟩,Z2197,Z3451⟩,⟨⟨Z575,(R (R Z5099 u60 60) u124 124),Z575,Z575⟩,⟨Z1451,(R (R Z7405 u16 16) u80 80),Z1451,Z1451⟩,(R u45 Z2383 45),Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4322,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z958,Z5420,Z958,Z958⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7663 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2615 113)⟩,⟨⟨Z294,Z4755,Z294,Z294⟩,⟨(R Z1142 u88 88),(R (R Z5640 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u102 Z1976 102),(R u127 Z3042 127)⟩,⟨⟨Z497,(R Z4971 u103 103),Z497,Z497⟩,⟨Z1356,Z7039,Z1356,Z1356⟩,Z2235,Z3505⟩,⟨⟨Z611,Z5142,Z611,Z611⟩,⟨(R u93 Z1485 93),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2459 u16 16),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z5224,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z7489 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2509 113)⟩,⟨⟨(R u100 Z176 100),Z4452,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z993,(R Z5481 u103 103),Z993,Z993⟩,(R u100 Z1845 100),(R u102 Z2779 102)⟩,⟨⟨(R Z350 u103 103),(R Z4830 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1196 u88 88),Z5738,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2084 45),(R u62 (R u56 Z3279 56) 62)⟩,⟨⟨Z531,(R Z5030 u103 103),Z531,Z531⟩,⟨Z1395,(R (R Z7199 u16 16) u80 80),Z1395,Z1395⟩,Z2281,Z3613⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4074,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R (R Z7573 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u65 Z227 65),(R Z4625 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1035,Z5537,Z1035,Z1035⟩,(R u100 Z1863 100),(R u56 (R Z2862 u24 24) 56)⟩,⟨⟨(R Z402 u88 88),Z4910,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1307,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1307,Z1307⟩,Z2161,Z3341⟩,⟨⟨Z558,Z5073,Z558,Z558⟩,⟨Z1421,(R (R Z7305 u16 16) u80 80),Z1421,Z1421⟩,(R u62 (R u45 Z2332 45) 62),Z3649⟩⟩,⟨⟨⟨Z87,Z4196,Z87,Z87⟩,⟨Z926,(R (R Z5349 u60 60) u124 124),Z926,Z926⟩,⟨(R Z1655 u80 80),(R (R Z7646 u24 24) u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2579 49)⟩,⟨⟨(R u102 Z282 102),Z4734,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1095,Z5601,Z1095,Z1095⟩,(R u102 Z1963 102),(R Z2970 u60 60)⟩,⟨⟨Z472,Z4947,Z472,Z472⟩,⟨Z1343,(R (R Z6823 u24 24) u88 88),Z1343,Z1343⟩,Z2211,Z3456⟩,⟨⟨Z585,Z5115,Z585,Z585⟩,⟨(R Z1461 u124 124),(R (R Z7415 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 Z2395 45),Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4344,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z967,(R (R Z5428 u60 60) u124 124),Z967,Z967⟩,⟨(R u102 (R u100 Z1749 100) 102),(R (R Z7672 u24 24) u88 88),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,(R (R Z2652 u36 36) u60 60)⟩,⟨⟨Z309,Z4768,Z309,Z309⟩,⟨Z1146,(R (R Z5660 u60 60) u124 124),Z1146,Z1146⟩,Z1987,(R u62 Z3169 62)⟩,⟨⟨Z501,(R (R Z4976 u60 60) u124 124),Z501,Z501⟩,⟨Z1360,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1360,Z1360⟩,Z2239,Z3531⟩,⟨⟨Z615,(R Z5166 u103 103),Z615,Z615⟩,⟨(R u93 Z1493 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2467,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z750 u13 13),(R Z5239 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1553,(R (R Z7506 u24 24) u88 88),Z1553,Z1553⟩,(R u113 Z2513 113)⟩,⟨⟨(R u100 Z180 100),(R Z4481 u103 103),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1003,Z5489,Z1003,Z1003⟩,(R u100 Z1849 100),(R u56 Z2793 56)⟩,⟨⟨Z354,(R Z4851 u103 103),Z354,Z354⟩,⟨Z1200,(R Z5823 u103 103),Z1200,Z1200⟩,(R u109 Z2121 109),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z543,(R (R Z5039 u60 60) u124 124),Z543,Z543⟩,⟨Z1407,(R (R Z7233 u24 24) u88 88),Z1407,Z1407⟩,(R u45 Z2297 45),Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R (R Z5300 u60 60) u124 124),Z883,Z883⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7577 u24 24) u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2532 49)⟩,⟨⟨Z247,Z4656,Z247,Z247⟩,⟨Z1039,(R Z5561 u103 103),Z1039,Z1039⟩,(R u100 Z1867 100),(R u56 (R Z2866 u24 24) 56)⟩,⟨⟨(R u1 Z408 1),Z4916,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,(R (R Z6787 u16 16) u80 80),Z1316,Z1316⟩,Z2177,Z3372⟩,⟨⟨Z562,Z5083,Z562,Z562⟩,⟨Z1430,(R (R Z7336 u24 24) u88 88),Z1430,Z1430⟩,(R u62 (R u45 Z2339 45) 62),Z3686⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4224 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z931,Z5368,Z931,Z931⟩,⟨Z1659,(R (R Z7651 u24 24) u88 88),Z1659,Z1659⟩,(R u49 Z2591 49)⟩,⟨⟨(R u102 Z286 102),Z4740,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1119 u24 24),(R Z5625 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u102 Z1967 102),(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z483,Z4954,Z483,Z483⟩,⟨Z1347,(R (R Z6828 u24 24) u88 88),Z1347,Z1347⟩,Z2223,Z3463⟩,⟨⟨Z593,(R (R Z5124 u60 60) u124 124),Z593,Z593⟩,⟨(R Z1465 u124 124),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 Z2412 109),Z3758⟩⟩,⟨⟨⟨Z146,(R (R Z4360 u60 60) u124 124),Z146,Z146⟩,⟨Z979,Z5437,Z979,Z979⟩,⟨(R u102 Z1755 102),(R (R Z7677 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2708 113)⟩,⟨⟨Z317,(R Z4776 u103 103),Z317,Z317⟩,⟨Z1167,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1167,Z1167⟩,Z2002,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z505,(R (R Z4988 u60 60) u124 124),Z505,Z505⟩,⟨Z1381,(R (R Z7083 u24 24) u88 88),Z1381,Z1381⟩,Z2243,Z3542⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5175 u60 60) u124 124),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z7445 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2475,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4032,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z5251,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z7511 u24 24) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2517 113)⟩,⟨⟨Z184,(R (R Z4503 u60 60) u124 124),Z184,Z184⟩,⟨Z1017,Z5515,Z1017,Z1017⟩,(R u100 Z1853 100),(R u127 Z2831 127)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4886 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1267 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2136,Z3325⟩,⟨⟨Z547,Z5057,Z547,Z547⟩,⟨Z1411,Z7262,Z1411,Z1411⟩,(R u109 Z2313 109),Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,Z5320,Z906,Z906⟩,⟨(R Z1629 u16 16),(R (R Z7633 u24 24) u88 88),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2552 113)⟩,⟨⟨Z259,(R (R Z4664 u60 60) u124 124),Z259,Z259⟩,⟨(R u29 Z1044 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1871,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z446 65),Z4925,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1328,Z6805,Z1328,Z1328⟩,Z2186,Z3417⟩,⟨⟨Z567,Z5091,Z567,Z567⟩,⟨Z1444,(R (R Z7398 u16 16) u80 80),Z1444,Z1444⟩,(R u109 (R u102 Z2360 102) 109),Z3707⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4288,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z936,(R Z5392 u103 103),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7657 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2605 113)⟩,⟨⟨Z290,Z4751,Z290,Z290⟩,⟨Z1131,Z5632,Z1131,Z1131⟩,(R u102 Z1972 102),(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z491,Z4960,Z491,Z491⟩,⟨Z1351,(R (R Z6971 u24 24) u88 88),Z1351,Z1351⟩,Z2230,Z3489⟩,⟨⟨Z600,Z5133,Z600,Z600⟩,⟨(R u29 Z1474 29),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2435,Z3762⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4410 u60 60) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z983,Z5448,Z983,Z983⟩,⟨Z1783,(R (R Z7685 u24 24) u88 88),Z1783,Z1783⟩,(R u113 Z2720 113)⟩,⟨⟨Z331,(R Z4791 u103 103),Z331,Z331⟩,⟨(R Z1172 u24 24),(R (R Z5699 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u56 Z2040 56),(R u127 Z3246 127)⟩,⟨⟨Z509,Z4997,Z509,Z509⟩,⟨Z1385,(R (R Z7115 u24 24) u88 88),Z1385,Z1385⟩,(R (R Z2267 u36 36) u60 60),Z3574⟩,⟨⟨(R Z696 u13 13),Z5193,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1506 29),(R (R Z7460 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2484 u80 80),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z722 u77 77),Z5216,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1527 93),(R (R Z7478 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2506 113)⟩,⟨⟨Z173,Z4444,Z173,Z173⟩,⟨Z989,Z5458,Z989,Z989⟩,(R u100 Z1800 100),(R u62 (R u56 Z2745 56) 62)⟩,⟨⟨Z347,(R (R Z4810 u60 60) u124 124),Z347,Z347⟩,⟨Z1191,Z5732,Z1191,Z1191⟩,(R u102 Z2071 102),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z519,Z5007,Z519,Z519⟩,⟨Z1392,(R (R Z7193 u16 16) u80 80),Z1392,Z1392⟩,Z2275,Z3594⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4062,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5263,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z7570 u24 24) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u1 Z195 1),(R (R Z4543 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1029,Z5527,Z1029,Z1029⟩,(R u100 Z1860 100),(R u56 Z2848 56)⟩,⟨⟨Z383,Z4907,Z383,Z383⟩,⟨(R u93 Z1293 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2157,Z3335⟩,⟨⟨Z555,Z5066,Z555,Z555⟩,⟨Z1416,(R (R Z7300 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2322 109),Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4179 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,(R (R Z5337 u60 60) u124 124),Z922,Z922⟩,⟨Z1645,(R (R Z7638 u24 24) u88 88),Z1645,Z1645⟩,Z2574⟩,⟨⟨Z276,(R (R Z4698 u60 60) u124 124),Z276,Z276⟩,⟨(R u93 Z1082 93),Z5593,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u102 Z1956 102),Z2946⟩,⟨⟨Z460,(R (R Z4934 u60 60) u124 124),Z460,Z460⟩,⟨Z1336,(R (R Z6820 u24 24) u88 88),Z1336,Z1336⟩,Z2198,Z3452⟩,⟨⟨Z579,Z5109,Z579,Z579⟩,⟨Z1453,(R (R Z7410 u16 16) u80 80),Z1453,Z1453⟩,(R u45 Z2384 45),Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z959,Z5424,Z959,Z959⟩,⟨Z1712,(R (R Z7666 u24 24) u88 88),Z1712,Z1712⟩,(R u113 Z2616 113)⟩,⟨⟨Z300,Z4756,Z300,Z300⟩,⟨(R Z1143 u88 88),(R (R Z5644 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z1981,(R u127 Z3043 127)⟩,⟨⟨Z498,Z4972,Z498,Z498⟩,⟨Z1357,Z7050,Z1357,Z1357⟩,Z2236,Z3517⟩,⟨⟨(R Z612 u80 80),Z5143,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2460 u16 16),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z746 u13 13) u16 16),Z5229,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1532 93),Z7500,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u100 Z177 100),(R (R Z4458 u60 60) u124 124),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z997,(R Z5482 u103 103),Z997,Z997⟩,(R u100 Z1846 100),(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R Z351 u103 103),(R (R Z4835 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1197 u88 88),(R (R Z5740 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2110 109),(R u62 Z3280 62)⟩,⟨⟨Z539,(R Z5031 u103 103),Z539,Z539⟩,⟨Z1396,Z7212,Z1396,Z1396⟩,(R u100 Z2283 100),Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4077,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7574 u24 24) u88 88),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z232 65),(R Z4627 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),(R (R Z5539 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u100 Z1864 100),(R u56 (R Z2863 u24 24) 56)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4913 u103 103),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1309,(R (R Z6782 u16 16) u80 80),Z1309,Z1309⟩,Z2166,Z3351⟩,⟨⟨Z559,Z5075,Z559,Z559⟩,⟨Z1424,(R (R Z7306 u16 16) u80 80),Z1424,Z1424⟩,(R u45 Z2333 45),Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4198,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,(R Z5355 u103 103),Z927,Z927⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7647 u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2587 49)⟩,⟨⟨(R u102 Z283 102),Z4735,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1114,Z5602,Z1114,Z1114⟩,(R u102 Z1964 102),Z2982⟩,⟨⟨Z475,(R (R Z4949 u60 60) u124 124),Z475,Z475⟩,⟨Z1344,(R (R Z6824 u24 24) u88 88),Z1344,Z1344⟩,Z2212,Z3458⟩,⟨⟨(R Z588 u16 16),(R Z5119 u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1462 u124 124),(R (R Z7417 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2397 45),Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4348,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z968,Z5432,Z968,Z968⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z7673 u24 24) u88 88),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u100 Z2664 100)⟩,⟨⟨Z310,Z4769,Z310,Z310⟩,⟨(R Z1147 u88 88),(R Z5680 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z1990,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨Z502,(R Z4983 u103 103),Z502,Z502⟩,⟨Z1369,(R (R Z7074 u16 16) u80 80),Z1369,Z1369⟩,Z2240,Z3536⟩,⟨⟨(R Z616 u80 80),(R Z5167 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7439 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,Z2469,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z767,Z5242,Z767,Z767⟩,⟨(R u29 Z1554 29),(R (R Z7507 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2514 113)⟩,⟨⟨Z181,Z4488,Z181,Z181⟩,⟨Z1004,(R (R Z5491 u60 60) u124 124),Z1004,Z1004⟩,(R u100 Z1850 100),(R u56 Z2794 56)⟩,⟨⟨Z357,(R (R Z4856 u60 60) u124 124),Z357,Z357⟩,⟨Z1254,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1254,Z1254⟩,(R u109 Z2122 109),Z3317⟩,⟨⟨Z544,Z5042,Z544,Z544⟩,⟨Z1408,(R (R Z7235 u24 24) u88 88),Z1408,Z1408⟩,(R u45 Z2299 45),Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4110 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,(R (R Z5304 u60 60) u124 124),Z894,Z894⟩,⟨Z1606,Z7587,Z1606,Z1606⟩,(R u113 Z2549 113)⟩,⟨⟨Z249,(R (R Z4661 u60 60) u124 124),Z249,Z249⟩,⟨(R Z1040 u88 88),(R (R (R Z5563 u60 60) u103 103) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u100 Z1868 100),(R u49 Z2895 49)⟩,⟨⟨(R u65 Z434 65),(R (R Z4918 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1317,(R (R Z6789 u16 16) u80 80),Z1317,Z1317⟩,Z2183,Z3393⟩,⟨⟨Z563,(R (R Z5085 u60 60) u124 124),Z563,Z563⟩,⟨Z1440,(R (R Z7337 u24 24) u88 88),Z1440,Z1440⟩,(R u109 Z2356 109),Z3688⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4241 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z932,(R (R Z5370 u60 60) u124 124),Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7653 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2602 113)⟩,⟨⟨Z287,(R Z4743 u103 103),Z287,Z287⟩,⟨(R Z1121 u24 24),(R Z5626 u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u102 Z1968 102),(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z486,Z4955,Z486,Z486⟩,⟨Z1348,Z6873,Z1348,Z1348⟩,Z2224,Z3464⟩,⟨⟨Z594,Z5127,Z594,Z594⟩,⟨(R u29 Z1468 29),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3759⟩⟩,⟨⟨⟨Z149,(R Z4390 u103 103),Z149,Z149⟩,⟨Z980,Z5438,Z980,Z980⟩,⟨(R u102 Z1756 102),(R (R Z7678 u24 24) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2713 113)⟩,⟨⟨Z320,Z4777,Z320,Z320⟩,⟨(R Z1169 u24 24),(R (R Z5690 u60 60) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2030,(R u127 Z3242 127)⟩,⟨⟨Z506,Z4991,Z506,Z506⟩,⟨Z1382,(R (R Z7107 u24 24) u88 88),Z1382,Z1382⟩,Z2246,Z3543⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5178,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z7450 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2478,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4038 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5253,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1565 29),Z7556,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2518 113)⟩,⟨⟨(R u100 Z185 100),(R Z4521 u103 103),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1019,Z5516,Z1019,Z1019⟩,(R u100 Z1854 100),(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4891 u60 60) u124 124),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2150,Z3326⟩,⟨⟨Z548,Z5058,Z548,Z548⟩,⟨Z1412,Z7269,Z1412,Z1412⟩,(R u109 Z2314 109),Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4138,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,Z5322,Z907,Z907⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z7634 u24 24) u88 88),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u113 Z2553 113)⟩,⟨⟨Z261,(R (R Z4682 u60 60) u124 124),Z261,Z261⟩,⟨Z1065,Z5572,Z1065,Z1065⟩,(R u109 (R u102 Z1905 102) 109),(R u113 Z2933 113)⟩,⟨⟨(R u65 Z447 65),Z4926,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1329,(R (R Z6806 u24 24) u88 88),Z1329,Z1329⟩,Z2187,Z3433⟩,⟨⟨Z569,(R Z5094 u103 103),Z569,Z569⟩,⟨Z1445,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1445,Z1445⟩,(R u109 Z2362 109),Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4296,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z941,(R (R (R Z5394 u60 60) u103 103) u124 124),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7659 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u102 Z291 102),Z4752,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1138,Z5633,Z1138,Z1138⟩,(R u102 Z1973 102),(R u127 Z3037 127)⟩,⟨⟨Z492,Z4961,Z492,Z492⟩,⟨Z1353,(R (R Z6974 u24 24) u88 88),Z1353,Z1353⟩,Z2231,Z3495⟩,⟨⟨Z601,(R (R Z5135 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1477 29),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2456,Z3763⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4412 u60 60) u124 124),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z984,Z5449,Z984,Z984⟩,⟨Z1784,(R (R Z7686 u24 24) u88 88),Z1784,Z1784⟩,(R Z2731 u125 125)⟩,⟨⟨Z332,Z4792,Z332,Z332⟩,⟨(R Z1173 u24 24),(R Z5725 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u56 Z2050 56),(R u127 Z3254 127)⟩,⟨⟨Z510,(R (R Z4999 u60 60) u124 124),Z510,Z510⟩,⟨Z1388,Z7133,Z1388,Z1388⟩,Z2269,Z3575⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5203,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7462 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R Z2485 u80 80),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,Z5217,Z724,Z724⟩,⟨(R u93 Z1528 93),(R (R Z7480 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u100 Z174 100),Z4446,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z991,Z5459,Z991,Z991⟩,(R u100 Z1801 100),(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨(R Z348 u103 103),Z4819,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1193,Z5733,Z1193,Z1193⟩,(R u100 Z2074 100),Z3264⟩,⟨⟨Z522,(R (R Z5009 u60 60) u124 124),Z522,Z522⟩,⟨Z1393,(R (R Z7194 u16 16) u80 80),Z1393,Z1393⟩,(R u100 Z2277 100),Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4064,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5265 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7571 u24 24) u88 88),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z221 65),(R (R Z4544 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1030,(R (R Z5529 u60 60) u124 124),Z1030,Z1030⟩,(R u100 Z1861 100),(R u56 Z2852 56)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4908,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1299 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2158,Z3337⟩,⟨⟨Z556,Z5068,Z556,Z556⟩,⟨Z1418,(R (R Z7302 u16 16) u80 80),Z1418,Z1418⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4180 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z923,Z5345,Z923,Z923⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7639 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u102 Z277 102),(R (R Z4699 u60 60) u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1083 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u102 Z1957 102),(R u62 Z2953 62)⟩,⟨⟨Z465,Z4939,Z465,Z465⟩,⟨Z1337,(R (R Z6821 u24 24) u88 88),Z1337,Z1337⟩,Z2199,Z3454⟩,⟨⟨Z580,Z5110,Z580,Z580⟩,⟨Z1456,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1456,Z1456⟩,(R u45 Z2386 45),Z3729⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4327,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,Z5425,Z960,Z960⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7670 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2617 113)⟩,⟨⟨Z307,(R Z4760 u103 103),Z307,Z307⟩,⟨(R Z1144 u88 88),(R Z5655 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z1983,(R u127 Z3044 127)⟩,⟨⟨Z499,Z4973,Z499,Z499⟩,⟨Z1358,(R (R Z7056 u24 24) u88 88),Z1358,Z1358⟩,Z2237,Z3527⟩,⟨⟨(R Z613 u80 80),(R (R Z5145 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2461 u16 16),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z747 u13 13) u16 16),Z5230,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z7501 u24 24) u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2511 113)⟩,⟨⟨Z178,(R (R Z4459 u60 60) u124 124),Z178,Z178⟩,⟨Z998,(R (R (R Z5485 u60 60) u103 103) u124 124),Z998,Z998⟩,(R u100 Z1847 100),Z2787⟩,⟨⟨(R Z352 u103 103),(R Z4841 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1198 u88 88),(R (R Z5744 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2115 109),(R u56 Z3284 56)⟩,⟨⟨Z541,(R (R (R Z5033 u60 60) u103 103) u124 124),Z541,Z541⟩,⟨Z1402,(R (R Z7227 u24 24) u88 88),Z1402,Z1402⟩,(R u100 Z2286 100),Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R (R Z7575 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2530 49)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1037 u88 88),(R Z5559 u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u100 Z1865 100),(R u56 (R Z2864 u24 24) 56)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4914,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1310,(R (R Z6784 u16 16) u80 80),Z1310,Z1310⟩,Z2171,Z3352⟩,⟨⟨Z560,(R Z5080 u103 103),Z560,Z560⟩,⟨Z1425,(R (R Z7320 u24 24) u88 88),Z1425,Z1425⟩,(R u62 (R u45 Z2335 45) 62),Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4206,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,Z5358,Z929,Z929⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7648 u24 24) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2589 49)⟩,⟨⟨Z284,Z4736,Z284,Z284⟩,⟨(R Z1117 u24 24),Z5603,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u102 Z1965 102),Z2992⟩,⟨⟨Z476,Z4952,Z476,Z476⟩,⟨Z1345,(R (R Z6825 u24 24) u88 88),Z1345,Z1345⟩,Z2219,Z3460⟩,⟨⟨(R Z590 u16 16),Z5121,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1463 u124 124),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2409 109),Z3741⟩⟩,⟨⟨⟨Z139,(R (R Z4357 u60 60) u124 124),Z139,Z139⟩,⟨Z969,(R Z5435 u103 103),Z969,Z969⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z7674 u24 24) u88 88),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u100 Z2670 100)⟩,⟨⟨Z314,Z4771,Z314,Z314⟩,⟨Z1148,(R Z5681 u103 103),Z1148,Z1148⟩,Z1999,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z503,Z4985,Z503,Z503⟩,⟨Z1374,(R (R Z7079 u16 16) u80 80),Z1374,Z1374⟩,Z2241,Z3538⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5169 u60 60) u103 103) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1500,(R (R Z7440 u16 16) u80 80),Z1500,Z1500⟩,Z2472,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z768,(R (R Z5244 u60 60) u124 124),Z768,Z768⟩,⟨(R u29 Z1555 29),(R (R Z7508 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u100 Z182 100),Z4496,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1005,(R (R Z5496 u60 60) u124 124),Z1005,Z1005⟩,(R u100 Z1851 100),(R u56 Z2797 56)⟩,⟨⟨Z360,(R Z4876 u103 103),Z360,Z360⟩,⟨(R u29 Z1255 29),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2128 109),Z3318⟩,⟨⟨Z545,(R (R Z5044 u60 60) u124 124),Z545,Z545⟩,⟨Z1409,Z7245,Z1409,Z1409⟩,(R u45 Z2302 45),Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4111 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z895,Z5315,Z895,Z895⟩,⟨(R (R Z1627 u16 16) u24 24),Z7599,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2550 113)⟩,⟨⟨Z255,(R (R Z4662 u60 60) u124 124),Z255,Z255⟩,⟨(R Z1041 u88 88),Z5566,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u100 Z1869 100),(R u49 Z2902 49)⟩,⟨⟨(R u65 Z440 65),Z4922,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R (R Z6792 u16 16) u80 80),Z1322,Z1322⟩,Z2184,Z3395⟩,⟨⟨Z564,Z5088,Z564,Z564⟩,⟨Z1441,(R (R Z7340 u24 24) u88 88),Z1441,Z1441⟩,(R u109 (R u102 Z2357 102) 109),Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4242 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z933,(R Z5390 u103 103),Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7654 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u102 Z288 102),Z4745,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1127,(R Z5627 u103 103),Z1127,Z1127⟩,(R u102 Z1969 102),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z488,(R Z4958 u103 103),Z488,Z488⟩,⟨Z1349,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1349,Z1349⟩,Z2225,Z3465⟩,⟨⟨Z595,(R Z5130 u103 103),Z595,Z595⟩,⟨(R u29 Z1470 29),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2421 109),Z3760⟩⟩,⟨⟨⟨Z158,Z4396,Z158,Z158⟩,⟨Z981,(R (R Z5440 u60 60) u124 124),Z981,Z981⟩,⟨Z1765,(R (R Z7679 u24 24) u88 88),Z1765,Z1765⟩,(R u113 Z2714 113)⟩,⟨⟨Z328,(R (R Z4781 u60 60) u124 124),Z328,Z328⟩,⟨(R Z1170 u24 24),Z5693,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u56 Z2038 56),(R u127 Z3243 127)⟩,⟨⟨Z507,(R Z4994 u103 103),Z507,Z507⟩,⟨Z1383,(R (R Z7110 u24 24) u88 88),Z1383,Z1383⟩,Z2249,Z3566⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5180 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7452 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,Z2482,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4039 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z5255 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z7567 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2519 113)⟩,⟨⟨(R u100 Z186 100),Z4528,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1023,(R (R Z5518 u60 60) u124 124),Z1023,Z1023⟩,(R u100 Z1855 100),(R u56 Z2841 56)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4895 u60 60) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2151,Z3327⟩,⟨⟨Z550,Z5060,Z550,Z550⟩,⟨Z1413,Z7275,Z1413,Z1413⟩,(R u109 Z2315 109),Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4160 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R (R Z5324 u60 60) u124 124),Z908,Z908⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z7635 u24 24) u88 88),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u113 Z2555 113)⟩,⟨⟨Z264,(R (R Z4683 u60 60) u124 124),Z264,Z264⟩,⟨(R u93 Z1070 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 (R u102 Z1906 102) 109),(R u113 Z2934 113)⟩,⟨⟨(R u65 Z452 65),(R Z4929 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1330,Z6817,Z1330,Z1330⟩,Z2188,Z3434⟩,⟨⟨Z573,Z5095,Z573,Z573⟩,⟨Z1447,(R (R Z7400 u16 16) u80 80),Z1447,Z1447⟩,(R u109 (R u102 Z2364 102) 109),Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4302 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z953,(R (R Z5400 u60 60) u124 124),Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7661 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u102 Z292 102),Z4753,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1139,(R (R Z5635 u60 60) u124 124),Z1139,Z1139⟩,(R u102 Z1974 102),(R u127 Z3038 127)⟩,⟨⟨Z495,(R (R Z4963 u60 60) u124 124),Z495,Z495⟩,⟨Z1354,(R (R Z6976 u24 24) u88 88),Z1354,Z1354⟩,Z2232,Z3498⟩,⟨⟨Z605,(R Z5140 u103 103),Z605,Z605⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R Z2457 u16 16),Z3764⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4422,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z985,(R (R Z5451 u60 60) u124 124),Z985,Z985⟩,⟨(R Z1788 u36 36),(R (R Z7687 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2734⟩,⟨⟨Z334,(R (R Z4796 u60 60) u124 124),Z334,Z334⟩,⟨Z1186,(R Z5726 u103 103),Z1186,Z1186⟩,(R (R Z2052 u36 36) u38 38),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z511,(R Z5004 u103 103),Z511,Z511⟩,⟨Z1389,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1389,Z1389⟩,(R u100 Z2270 100),Z3577⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z5205 u60 60) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z7467 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2486 u80 80),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z741,(R (R Z5219 u60 60) u124 124),Z741,Z741⟩,⟨(R u93 Z1529 93),(R (R Z7482 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2508 113)⟩,⟨⟨Z175,Z4449,Z175,Z175⟩,⟨Z992,(R (R Z5461 u60 60) u124 124),Z992,Z992⟩,(R Z1817 u103 103),(R u102 Z2770 102)⟩,⟨⟨(R Z349 u103 103),(R (R Z4823 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1195 u88 88),(R (R Z5735 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2083,(R u62 (R u56 Z3278 56) 62)⟩,⟨⟨Z530,(R Z5029 u103 103),Z530,Z530⟩,⟨Z1394,(R (R Z7195 u16 16) u80 80),Z1394,Z1394⟩,(R u100 Z2279 100),Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z7572 u24 24) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z226 65),(R Z4624 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,(R Z5534 u103 103),Z1031,Z1031⟩,(R u100 Z1862 100),(R u56 Z2857 56)⟩,⟨⟨(R Z401 u80 80),Z4909,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1304,(R (R Z6780 u16 16) u80 80),Z1304,Z1304⟩,Z2159,Z3339⟩,⟨⟨Z557,(R (R Z5070 u60 60) u124 124),Z557,Z557⟩,⟨Z1419,(R (R Z7303 u16 16) u80 80),Z1419,Z1419⟩,(R u45 Z2330 45),Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4194,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,Z5347,Z924,Z924⟩,⟨(R Z1654 u88 88),(R (R Z7642 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2578 49)⟩,⟨⟨Z281,(R (R Z4700 u60 60) u124 124),Z281,Z281⟩,⟨Z1091,(R Z5600 u103 103),Z1091,Z1091⟩,(R u102 Z1960 102),(R u62 Z2965 62)⟩,⟨⟨Z471,Z4940,Z471,Z471⟩,⟨Z1341,(R (R Z6822 u24 24) u88 88),Z1341,Z1341⟩,Z2209,Z3455⟩,⟨⟨Z581,(R (R Z5112 u60 60) u124 124),Z581,Z581⟩,⟨Z1460,(R (R Z7412 u16 16) u80 80),Z1460,Z1460⟩,(R u45 Z2393 45),Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4328,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z962,Z5426,Z962,Z962⟩,⟨(R Z1736 u36 36),(R (R Z7671 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2628⟩,⟨⟨Z308,(R (R Z4765 u60 60) u124 124),Z308,Z308⟩,⟨(R Z1145 u88 88),Z5658,(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z1984,(R Z3049 u124 124)⟩,⟨⟨Z500,Z4974,Z500,Z500⟩,⟨Z1359,(R (R Z7069 u16 16) u80 80),Z1359,Z1359⟩,Z2238,Z3528⟩,⟨⟨(R Z614 u80 80),(R Z5165 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2466,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3946,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z5232 u60 60) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z7505 u24 24) u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2512 113)⟩,⟨⟨Z179,Z4470,Z179,Z179⟩,⟨Z999,Z5488,Z999,Z999⟩,(R u100 Z1848 100),(R u56 Z2791 56)⟩,⟨⟨Z353,(R (R Z4846 u60 60) u124 124),Z353,Z353⟩,⟨(R Z1199 u88 88),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2116 109),(R u127 Z3300 127)⟩,⟨⟨Z542,Z5037,Z542,Z542⟩,⟨Z1406,(R (R Z7231 u24 24) u88 88),Z1406,Z1406⟩,(R Z2291 u124 124),Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4089 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5298,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7576 u24 24) u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2531 49)⟩,⟨⟨(R Z244 u77 77),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1038 u88 88),(R Z5560 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u100 Z1866 100),(R u56 (R Z2865 u24 24) 56)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4915,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1311,(R (R Z6785 u16 16) u80 80),Z1311,Z1311⟩,Z2175,Z3357⟩,⟨⟨Z561,Z5081,Z561,Z561⟩,⟨Z1427,(R (R Z7332 u24 24) u88 88),Z1427,Z1427⟩,(R u45 Z2336 45),Z3684⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4222 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z930,(R (R Z5360 u60 60) u124 124),Z930,Z930⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z7649 u24 24) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2590 49)⟩,⟨⟨Z285,Z4739,Z285,Z285⟩,⟨(R Z1118 u24 24),(R (R Z5605 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u102 Z1966 102),(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z478,Z4953,Z478,Z478⟩,⟨Z1346,(R (R Z6826 u24 24) u88 88),Z1346,Z1346⟩,Z2222,Z3462⟩,⟨⟨(R Z591 u16 16),Z5122,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1464 u124 124),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u127 (R u109 Z2411 109) 127),Z3756⟩⟩,⟨⟨⟨Z141,(R (R Z4358 u60 60) u124 124),Z141,Z141⟩,⟨Z970,Z5436,Z970,Z970⟩,⟨(R u100 Z1753 100),(R (R Z7675 u24 24) u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z315,Z4773,Z315,Z315⟩,⟨Z1160,(R Z5682 u103 103),Z1160,Z1160⟩,Z2001,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z504,Z4986,Z504,Z504⟩,⟨Z1380,(R (R Z7081 u16 16) u80 80),Z1380,Z1380⟩,Z2242,Z3540⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨(R u29 Z1501 29),(R (R Z7443 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2473,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4024,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z771 u77 77) u80 80),(R Z5250 u103 103),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z7509 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2516 113)⟩,⟨⟨(R u100 Z183 100),(R (R Z4502 u60 60) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1009,(R (R Z5500 u60 60) u124 124),Z1009,Z1009⟩,(R u100 Z1852 100),(R u127 Z2828 127)⟩,⟨⟨Z366,(R (R (R Z4880 u60 60) u103 103) u124 124),Z366,Z366⟩,⟨(R u29 Z1266 29),Z5838,(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2133,Z3323⟩,⟨⟨Z546,(R (R Z5048 u60 60) u124 124),Z546,Z546⟩,⟨Z1410,Z7254,Z1410,Z1410⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4112 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z896,(R Z5319 u103 103),Z896,Z896⟩,⟨(R Z1628 u24 24),Z7622,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2551 113)⟩,⟨⟨Z258,(R (R Z4663 u60 60) u124 124),Z258,Z258⟩,⟨Z1042,Z5567,Z1042,Z1042⟩,(R u100 Z1870 100),(R u113 Z2921 113)⟩,⟨⟨(R u65 Z441 65),Z4924,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,(R (R Z6794 u24 24) u88 88),Z1323,Z1323⟩,Z2185,Z3399⟩,⟨⟨Z565,Z5089,Z565,Z565⟩,⟨Z1442,(R (R Z7342 u24 24) u88 88),Z1442,Z1442⟩,(R u109 Z2359 109),Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4243 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z934,(R Z5391 u103 103),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7655 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u102 Z289 102),(R (R Z4748 u60 60) u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1128,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1128,Z1128⟩,(R u102 Z1971 102),Z2999⟩,⟨⟨Z489,Z4959,Z489,Z489⟩,⟨Z1350,(R (R Z6941 u16 16) u80 80),Z1350,Z1350⟩,Z2229,Z3467⟩,⟨⟨Z599,Z5132,Z599,Z599⟩,⟨(R u29 Z1473 29),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u127 (R u109 Z2424 109) 127),Z3761⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4404,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z982,Z5443,Z982,Z982⟩,⟨Z1782,(R (R Z7681 u24 24) u88 88),Z1782,Z1782⟩,(R u113 Z2719 113)⟩,⟨⟨Z329,Z4787,Z329,Z329⟩,⟨(R Z1171 u24 24),(R (R Z5695 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2039,(R u127 Z3245 127)⟩,⟨⟨Z508,Z4995,Z508,Z508⟩,⟨Z1384,(R (R Z7112 u24 24) u88 88),Z1384,Z1384⟩,Z2255,Z3572⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z5184 u60 60) u124 124),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2483 u80 80),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4040 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z776 u77 77),(R Z5260 u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1580 93),(R (R Z7568 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2520 113)⟩,⟨⟨(R u100 Z187 100),Z4531,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1024,Z5525,Z1024,Z1024⟩,(R u100 Z1858 100),(R u56 Z2843 56)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4904,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),(R (R Z6736 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2152,Z3331⟩,⟨⟨Z551,Z5062,Z551,Z551⟩,⟨Z1414,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z1414,Z1414⟩,(R u109 Z2318 109),Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4162,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z920,Z5333,Z920,Z920⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z7636 u24 24) u88 88),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z270 u38 38),(R (R Z4684 u60 60) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1076 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u102 Z1953 102),(R u113 Z2939 113)⟩,⟨⟨(R Z455 u77 77),Z4930,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1332,(R (R Z6818 u24 24) u88 88),Z1332,Z1332⟩,Z2189,Z3437⟩,⟨⟨Z574,Z5096,Z574,Z574⟩,⟨Z1450,(R (R Z7403 u16 16) u80 80),Z1450,Z1450⟩,Z2382,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4317,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z954,(R (R Z5409 u60 60) u124 124),Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7662 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u102 Z293 102),Z4754,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1140,Z5638,Z1140,Z1140⟩,(R u102 Z1975 102),Z3041⟩,⟨⟨Z496,Z4966,Z496,Z496⟩,⟨Z1355,(R (R Z6978 u24 24) u88 88),Z1355,Z1355⟩,Z2233,Z3500⟩,⟨⟨Z606,Z5141,Z606,Z606⟩,⟨(R u93 Z1484 93),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2458 u16 16),Z3765⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4426,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z986,(R Z5456 u103 103),Z986,Z986⟩,(R Z1789 u36 36),(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z340,Z4801,Z340,Z340⟩,⟨Z1187,(R Z5727 u103 103),Z1187,Z1187⟩,(R u102 (R u100 Z2067 100) 102),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z512,Z5005,Z512,Z512⟩,⟨Z1390,(R (R Z7191 u16 16) u80 80),Z1390,Z1390⟩,Z2272,Z3589⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5210,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7471 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R Z2487 u80 80),Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27120 ok27120)
