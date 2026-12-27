import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s40516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 134153572876356) (lf 57349)) (node (lf 90068884478223274941366282) (lf 1144021519950659638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 7084333437505344225310) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 82472499068936) (lf 16577847527) (lf 16577847527))) (node (node (lf 22541129293831) (lf 3178821) (lf 22541129293831) (lf 22541129293831)) (node (lf 12282388627) (lf 864785690750451728) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879407054918) (lf 1008911876090232872) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104127590573) (lf 101164465455116) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250834952) (lf 3375485) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772813353) (lf 117658348077086) (lf 31339772813353) (lf 31339772813353)) (node (lf 65426781003847) (lf 8265060175009817395246) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329415253) (lf 134149948997646) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 999903581552427150) (lf 15033172035) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292335) (lf 138550679928886) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 9150593966940080570422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440393785) (lf 130852890460196) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1335435) (lf 3440927) (lf 129756331606096) (lf 1335435)) (node (lf 11611234469) (lf 1008923977362178134) (lf 11611234469) (lf 11611234469)) (node (lf 936859236700815496) (lf 7896071241543333707806) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136905372803303) (lf 7674674271766769500168) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476770955) (lf 3408207) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573477) (lf 819754091852234768) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 1135023662652096552) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960495) (lf 127552744914956) (lf 7449960495) (lf 7449960495))) (node (node (lf 12147925125) (lf 548880) (lf 12147925125) (lf 12147925125)) (node (lf 136902151184567) (lf 16107044904) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553951382) (lf 7822239241346715402292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028053) (lf 90170020102166) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 55528894341157) (lf 89620801191966) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581241) (lf 136352864600136) (lf 1581241) (lf 1581241)) (node (lf 1990885) (lf 8265105220901695832128) (lf 1990885) (lf 1990885)) (node (lf 136905708339384) (lf 114360350015526) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 10000343173) (lf 3457321) (lf 1949806) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 14362001424) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 9371954882630858309662) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 8707908112678497615880) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567463469188) (lf 3375457) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424645268) (lf 954868679756480528) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131955422757064) (lf 9371765739143089799212) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144045712696983726) (lf 6789149494732342476814) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12282159251) (lf 13087522846) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 139649520484396) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 7896125296833490157620) (lf 1810525) (lf 1810525)) (node (lf 69827109511255) (lf 135249997512726) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 56628003282983) (lf 107214463729704) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907840344261) (lf 123159664394326) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 9298113888429124780108) (lf 7852597349) (lf 7852597349)) (node (lf 1720444884563640382) (lf 108863999754296) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 16174669997) (lf 1116979577059786768) (lf 16174669997) (lf 16174669997)) (node (lf 121509793800333) (lf 900818886352863272) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 90169349013516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3154370575) (lf 3244397) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 1144030862041055248) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 7527091332868290822190) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194321) (lf 7674737325460087685134) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237129) (lf 12886237248) (lf 1237129) (lf 1237129)) (node (lf 16980091053) (lf 112162266251316) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 7527136373262611120182) (lf 794719) (lf 794719)) (node (lf 136905775308983) (lf 107763145932836) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 57727112241189) (lf 1008913530458210348) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007083520135) (lf 810734797835272222) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 9298276029010826690656) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 127555697705016) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3522833) (lf 127556637229126) (lf 548883)) (node (lf 11745452171) (lf 1144021520621748288) (lf 11745452171) (lf 11745452171)) (node (lf 12101532530700077006856) (lf 9150368773764572102686) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577781927) (lf 90169080578056) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740061023700435124228) (lf 3293509) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339638464533) (lf 1144008871808172048) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920488879407022094) (lf 963880277192015912) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 9298240007368016167084) (lf 108861046964236) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 138549069316126) (lf 66524279136297) (lf 66524279136297)) (node (lf 12617996332616565440534) (lf 8265105211006091182126) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528306044981) (lf 101165002326036) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15033958558) (lf 16107724912) (lf 15033958558) (lf 15033958558)) (node (lf 17114325167) (lf 116561118134336) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818512) (lf 7527172407557188288576) (lf 193520556818512) (lf 193520556818512)) (node (lf 13872496543863466164280) (lf 8560118003799113007142) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 1704016) (lf 7158066364012550996100)) (node (lf 11611185293) (lf 1080987068958376032) (lf 11611185293) (lf 11611185293)) (node (lf 1044949476249731208) (lf 9371810767442782191646) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132506789388489) (lf 107761266884616) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 909820592747806859) (lf 3244369) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973625493) (lf 1080962874132037648) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 1135030259721961512) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523735087) (lf 6124994650483552600078) (lf 8523735087) (lf 8523735087))) (node (node (lf 954862087049461892) (lf 107214061027344) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622837) (lf 95669054717996) (lf 16711622837) (lf 16711622837)) (node (lf 761939) (lf 7527136372163099492404) (lf 761939) (lf 761939)) (node (lf 136905641074869) (lf 91269531746326) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 88255274414891845003001860) (lf 900827138461597726) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 117661435084876) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 9150666030031676768320) (lf 1990887) (lf 1990887)) (node (lf 1711436585662906428) (lf 135251071254566) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 11074117765) (lf 3440941) (lf 130857453863016) (lf 11074117765)) (node (lf 11745452175) (lf 16912449552) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 9298275992726942973982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 130851011411976) (lf 15772246187) (lf 15772246187))) (node (node (lf 112161729912964) (lf 3490145) (lf 112161729912964) (lf 112161729912964)) (node (lf 65424767508519) (lf 1144019866924613648) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728595) (lf 8265060173910305767468) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 8560036925811680657422) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429708439) (lf 11544059948) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 109962840309806) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 9371864822732938641460) (lf 6241820749) (lf 6241820749)) (node (lf 69826975162455) (lf 7305658340891777351716) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88859811120682653817520134) (lf 109962102112296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 139652339056726) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 8855446073854818779212) (lf 7315693637) (lf 7315693637)) (node (lf 140204243271902) (lf 8707800052675719594040) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 16107552940) (lf 100059182333968) (lf 16107552940) (lf 16107552940)) (node (lf 8707800064226900869260) (lf 1116991671687872552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 7674593209172499939340) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86871016292486) (lf 3457393) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015642742935) (lf 1135043453861691408) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 9371765740242601426990) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175145169) (lf 8560226076996030562318) (lf 16175145169) (lf 16175145169))) (node (node (lf 1515669) (lf 13691543628) (lf 1515669) (lf 1515669)) (node (lf 4362592303) (lf 131953475846196) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 9298023804341949300790) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 108862657576996) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31338833158153) (lf 1135014320159031342) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 918821190502776862) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 6789032397843495747592) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 134152767569976) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 135253218738246) (lf 1204357)) (node (lf 1417261) (lf 1080973874818842696) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 7822230222052832739358) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 90169080578056) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9740205152083120300036) (lf 3293511) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 93089501971846011145191444) (lf 918829986595848208) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7583965261) (lf 954875276826345512) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 114358605185036) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 12080021544) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116164807) (lf 9150593962542034059310) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187076642734132) (lf 108861583835156) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1351843) (lf 16912449571) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 136352327729216) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095056) (lf 9371846814931498893376) (lf 123709958095056) (lf 123709958095056)) (node (lf 136905775554793) (lf 8560172046994641551398) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630585349) (lf 3326245) (lf 134154378182736) (lf 4630585349)) (node (lf 15906218125) (lf 11543085072) (lf 15906218125) (lf 15906218125)) (node (lf 13758980235) (lf 9150503881753393463326) (lf 13758980235) (lf 13758980235)) (node (lf 1117024664621465828) (lf 108860778528776) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740152582149) (lf 3424599) (lf 24740152582149) (lf 24740152582149)) (node (lf 134702859460773) (lf 900819985864507408) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843385361) (lf 7895990184446622285868) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058031) (lf 82472901722126) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836371463) (lf 112163272884240) (lf 47830836371463) (lf 47830836371463)) (node (lf 499755) (lf 109962706092076) (lf 499755) (lf 499755)) (node (lf 1558297154291384394) (lf 9150449850652492824628) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 134705544077493) (lf 108861718052886) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 810742502000967812) (lf 1008913529518686238) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 138552156323916) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 8855355999663247949896) (lf 1925315) (lf 1925315)) (node (lf 139104664527037) (lf 127554489745446) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 783713199668314128) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 864786790262095912) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 6789041407241773760524) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 17043571204103) (lf 3195235) (lf 17043571204103) (lf 17043571204103)) (node (lf 93696104730989123407855654) (lf 1144024264971190288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151123) (lf 8265105209906579554348) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662171728) (lf 91268994875406) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 100615985488019) (lf 13087653934) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 123156980039726) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 8855446060660679245876) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672243) (lf 9002758795676143108132) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005338427527) (lf 123158389325864) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 139653010145376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 9372062994310682837068) (lf 6778560549) (lf 6778560549)) (node (lf 1148553160883421374) (lf 129754720993336) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 116553870016528) (lf 1466419) (lf 1466419)) (node (lf 7449747531) (lf 918834384642424872) (lf 7449747531) (lf 7449747531)) (node (lf 130307900154029) (lf 7305739392490930634764) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 3309943) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 94568603549726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 8265006131814288850990) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 127552879132686) (lf 16443662547) (lf 16443662547))) (node (node (lf 1288063580368977934) (lf 14227767363) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4228309023) (lf 105565330604086) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 9371846809433940754486) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968363734) (lf 135250937036836) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10920724715757726105608) (lf 1080971125033140276) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453701) (lf 1144001175226744862) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 6124958618387998687240) (lf 7449927751) (lf 7449927751)) (node (lf 3178761) (lf 114362363281476) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3293463) (lf 129755660517446) (lf 1204359)) (node (lf 11068532865973856059428) (lf 1144024269602144328) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 7084369466302363254814) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820872) (lf 91268592222216) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1138699) (lf 3457357) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 1080959575597105168) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436416017) (lf 1135019264605519912) (lf 5436416017) (lf 5436416017)) (node (lf 8523751535) (lf 134149814779916) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182981059645083369476) (lf 3506559) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288719541) (lf 13690830888) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 9372026949020989390894) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576213) (lf 130851816718356) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351717) (lf 17046683683) (lf 1351717) (lf 1351717)) (node (lf 175926223028280) (lf 116561655005256) (lf 175926223028280) (lf 175926223028280)) (node (lf 942147) (lf 8855392024062220468288) (lf 942147) (lf 942147)) (node (lf 136905708437736) (lf 108862791794726) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 135255500439656) (lf 2483200005)) (node (lf 61026049810471) (lf 12885426192) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 9371909846634584522782) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621449416) (lf 114358336749576) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 1116992771199516688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178579145) (lf 8264952087519248678956) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 6789140487533087719438) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10256777044239291965458) (lf 138551552344080) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1414164371881738282) (lf 123156845821996) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827027) (lf 8855337974269622157364) (lf 1827027) (lf 1827027)) (node (lf 9150688575524852891828) (lf 127553416003606) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 8412526040113556504708) (lf 1135014319085289502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 131955623329876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1597603) (lf 8855446071655795523656) (lf 1597603) (lf 1597603)) (node (lf 139104060407996) (lf 7674728341350577111096) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 900806791724777488) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 1116988373152940072) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 7674521151578461880332) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3154255887) (lf 3309929) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 1144026463994478608) (lf 101717107957911) (lf 101717107957911)) (node (lf 16309215443) (lf 9298167914032467279916) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107217) (lf 8560117990604973473806) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118208171532423) (lf 12215148598) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 139649654702126) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 9298239976024551850036) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672215) (lf 8707691955289546227748) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1035927981061849222) (lf 139648916504616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839069255) (lf 138555109113976) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 8855446079352376918102) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 1507384) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 13355901063) (lf 13355901063)) (node (lf 3691405331) (lf 138546786926608) (lf 3691405331) (lf 3691405331)) (node (lf 7449698375) (lf 1135007169977434152) (lf 7449698375) (lf 7449698375)) (node (lf 139104396091597) (lf 8707691942095406694412) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1224988445433233416) (lf 3506553) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651826838) (lf 105563719991326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 7527172397661583638574) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16309182643) (lf 135249460641806) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960982613777367054) (lf 14362001475) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341855) (lf 117659958689846) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 9371864823832450269238) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957162926262) (lf 9003056033251550101540) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1400875) (lf 900819991971561526) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8264916051025648255006) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 8559928836122088685576) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 134153572876356) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155655) (lf 3408145) (lf 114362497499206) (lf 155655)) (node (lf 11745468587) (lf 900825483422728227) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 7895990176750040891422) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 6125057697579801018376) (lf 16040911047) (lf 16040911047))) (node (node (lf 40133315338247) (lf 3195205) (lf 40133315338247) (lf 40133315338247)) (node (lf 16308953267) (lf 1080958476085461008) (lf 16308953267) (lf 16308953267)) (node (lf 12322848423588385046542) (lf 1080969471201902632) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 130307497500845) (lf 107761535320076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 123155906297886) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003799) (lf 8855355985369596788782) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329415221) (lf 82473304375316) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1581215) (lf 15033983072) (lf 1581215) (lf 1581215)) (node (lf 12819292319) (lf 139650191573046) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 9298167919530025418806) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440295481) (lf 134151425392676) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597579) (lf 3473695) (lf 130855843250256) (lf 1597579)) (node (lf 11611234445) (lf 1080981571400237142) (lf 11611234445) (lf 11611234445)) (node (lf 8560226109437932765320) (lf 8265006123018195828766) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 8560117987306438590472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 3457359) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 864790088797028368) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418185) (lf 1008923970718318632) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523735143) (lf 129751768203276) (lf 8523735143) (lf 8523735143))) (node (node (lf 14295408773) (lf 1597456) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 16643981352) (lf 16711622839) (lf 16711622839)) (node (lf 1108003719927611542) (lf 8264961099116549947444) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028021) (lf 7305658333195195957270) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88253503491431971867082756) (lf 878297595452440606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 138551887888456) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 9371909865326282195008) (lf 1876163) (lf 1876163)) (node (lf 136905574121656) (lf 127554489745446) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 11074084997) (lf 3309867) (lf 135256305746036) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 15033171984) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 9150666011339979096094) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 9003056017858387312648) (lf 15906726059) (lf 15906726059))) (node (node (lf 112159649513604) (lf 3408225) (lf 112159649513604) (lf 112159649513604)) (node (lf 1499191) (lf 1080969471201902608) (lf 1499191) (lf 1499191)) (node (lf 131956429430988) (lf 8265006130714777223212) (lf 131956429430988) (lf 131956429430988)) (node (lf 1974385) (lf 7305658328797149446158) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 327715) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 98967723868206) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 8855355988668131672116) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511223) (lf 1228822) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 56628540153895) (lf 100060054863912) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713432342661) (lf 131955757547606) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 8265105227498765598796) (lf 7047258181) (lf 7047258181)) (node (lf 1720444884563509310) (lf 108863999754296) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2617434119) (lf 3473719) (lf 2617434119) (lf 2617434119)) (node (lf 16174817455) (lf 1134993975837704208) (lf 16174817455) (lf 16174817455)) (node (lf 130305886822541) (lf 918833285130780712) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630434348) (lf 9002749775282748817420) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (node (lf 100617327796375) (lf 1080987063388209168) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308438262509879364) (lf 7896026214343152943150) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507057856721) (lf 108861181181966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1515671) (lf 12885450816) (lf 1515671) (lf 1515671)) (node (lf 1135012671898681516) (lf 116560312827956) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523620447) (lf 7822284278442500816950) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421719) (lf 8781532974780047196196) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31338833174537) (lf 1135001675037114412) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023044231) (lf 819741997224230942) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 9372081019704308629600) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 8781713129760258621496) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 129755660517446) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 918844288233209928) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 9297942726354516951070) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 8560027915313891016712) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864357) (lf 810743593928343568) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 1080973869248479272) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 108861046964236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 139648580960286) (lf 35737953542185) (lf 35737953542185)) (node (lf 12618104422856248672278) (lf 9150548926545760272430) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528305913909) (lf 107762072190996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 303139) (lf 16644333688) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 117660629778496) (lf 17114325151) (lf 17114325151)) (node (lf 193520556802128) (lf 8265042170506912530496) (lf 193520556802128) (lf 193520556802128)) (node (lf 1693419988264583224) (lf 9002839861568947552294) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1089541) (lf 3195173) (lf 127557308317776) (lf 1089541)) (node (lf 15906218149) (lf 1144046259834699888) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 9150485867354883948574) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 107761266884616) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 1116991671687872528) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 1144037459110920232) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735787) (lf 7231799294908138962958) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 98966985670672) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 98967589650476) (lf 16711688377) (lf 16711688377)) (node (lf 761931) (lf 7822284277342989189172) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 101165136543766) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414894044026257412) (lf 918841536971112478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 123158993305676) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 9298276011418640646208) (lf 1892547) (lf 1892547)) (node (lf 1711436585126035516) (lf 1359910) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 134156257230956) (lf 13221601413)) (node (lf 16040452267) (lf 17046683664) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114897932) (lf 9372062969021915398174) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986469458493610) (lf 134149546344456) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 918844280247222288) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839167571) (lf 8855355984270085161004) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 8707610878401625505806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 11543273516) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 112161863598126) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 8265096207105371308084) (lf 8389369941) (lf 8389369941)) (node (lf 69826975031351) (lf 91270471270436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88859811120685952352403462) (lf 112161125400616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 131956428636256) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 9150593979034708475980) (lf 7315693605) (lf 7315693605)) (node (lf 140204243271870) (lf 8781587028970692018232) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 131954281660588) (lf 105557411561488) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707854109071898132620) (lf 1135006070465789992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 91268860657676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95667109314694) (lf 3482023) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505322663) (lf 1144050653250650128) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319253) (lf 7527136368864564609070) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587536) (lf 8781587005880947834894) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1515657) (lf 13690830915) (lf 1515657) (lf 1515657)) (node (lf 4362592287) (lf 136351522422836) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 9371810780636921724982) (lf 6376054815) (lf 6376054815)) (node (lf 140204310323383) (lf 114360215797796) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 57728185999397) (lf 819754099167117364) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 1008893184392364062) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 7674476113383164837896) (lf 7986815079) (lf 7986815079)) (node (lf 3514795) (lf 135252279214136) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 1622086) (lf 1335429)) (node (lf 59926403964965) (lf 1117002669690388552) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 8264952079822667284510) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 6789149491433807593480) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13490004103) (lf 3342663) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337380) (lf 954858784151683088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436448785) (lf 1008918473160097832) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 127552744914956) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (node (lf 11511308769138242404404) (lf 12214255656) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 118211661586583) (lf 9298167915131978907694) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 114359142055956) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368227) (lf 16912769148) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 138551351017536) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 7896125303430559924288) (lf 876645) (lf 876645)) (node (lf 136905775554745) (lf 7674737338654227218470) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 129757942218856) (lf 1409392645)) (node (lf 130303739076749) (lf 11677319184) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772246155) (lf 9371864810638310735902) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110461640) (lf 114358336749576) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42332338626565) (lf 3490135) (lf 42332338626565) (lf 42332338626565)) (node (lf 134702859460757) (lf 918834384642424848) (lf 134702859460757) (lf 134702859460757)) (node (lf 62128917192721) (lf 8264925065921484406828) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735727) (lf 9076473702282449567758) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447049751) (lf 117660831105040) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 112161729380396) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 9298023803242437673012) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513108) (lf 108861718052886) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1026919682631049378) (lf 1080953531370700830) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 9298077857433082495048) (lf 1925283) (lf 1925283)) (node (lf 139104597410012) (lf 130853024677926) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 7231862348606289805445) (lf 3457327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819226767) (lf 810734797835190288) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871749) (lf 900815587817930792) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722662957) (lf 78074720927756) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1140973575) (lf 3309923) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407855638) (lf 1080976068271767568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 9371909854331165917228) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662138960) (lf 7231952417295469838350) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118208171532435) (lf 12080930868) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107765) (lf 131953073193006) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 9150593965840568942644) (lf 16980386013) (lf 16980386013)) (node (lf 136905775538391) (lf 91270471270436) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 819750800901554310) (lf 131954482479144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670170696942895236) (lf 136355548954736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 9150593983432754987092) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 130854232637496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 123151745089552) (lf 3691421747) (lf 3691421747)) (node (lf 7449747527) (lf 1008906378532012072) (lf 7449747527) (lf 7449747527)) (node (lf 139104396091621) (lf 7674674273965792755724) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361898509) (lf 3342711) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 95668115193886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 8855301942174068244526) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 129751902421006) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081172555022350) (lf 14228676692) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8523341879) (lf 109963377180726) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 7896125297933001785398) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968363702) (lf 1343524) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10920940888539839889416) (lf 1116991674574110772) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729259987013) (lf 6715389548831227346974) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 6789041405042750504968) (lf 7449927719) (lf 7449927719)) (node (lf 3211529) (lf 127556503011396) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3326231) (lf 130855172161606) (lf 1335431)) (node (lf 11068532857727317475340) (lf 1008918477656555596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 8264961087021922041886) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 8560036922513145774088) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1006739467) (lf 3490125) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 1116988373152940048) (lf 101716973740181) (lf 101716973740181)) (node (lf 7584096337) (lf 1144026463994478632) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574767) (lf 135249326424076) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147925139) (lf 3539327) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 14227767336) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 9372062977818008420398) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 134150351650836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29140078370853) (lf 17046986878) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223011896) (lf 117661166649416) (lf 175926223011896) (lf 175926223011896)) (node (lf 106994141370981130044981282) (lf 9150539929242110165056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 114360350015526) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 1900648) (lf 4630683653)) (node (lf 61026049777679) (lf 13422362640) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 8855446048566051340318) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 127552476479496) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797121270128132100) (lf 3490139) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 1144014369366392848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353741) (lf 9297969755648862617644) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796782) (lf 8560027918612425900046) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256777044238822162438) (lf 139651063988240) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564861) (lf 131952938975276) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 9150485879449511854132) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 129752439291926) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368103) (lf 1144021518340046878) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 136353669906516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 9371954905720602493000) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139544861982818492) (lf 107764488110136) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 918821190502694928) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 1144009971319816232) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429613) (lf 82472767504396) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603750411) (lf 3342697) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669491) (lf 1080980466318344208) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134419) (lf 8264952088618760306734) (lf 14430134419) (lf 14430134419)) (node (lf 16175194349) (lf 8707691943194918322190) (lf 16175194349) (lf 16175194349))) (node (node (lf 118209782210711) (lf 12214362166) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 100067638165556) (lf 16980123837) (lf 16980123837)) (node (lf 1135030266232471756) (lf 9298276004821570879540) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204444672183) (lf 9002839860469435924516) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8486322024707295297670) (lf 139651063988264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 139654620758136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 9298167937122211463254) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 8707908139066776682552) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 139646432772112) (lf 12282405043) (lf 12282405043)) (node (lf 5033746447) (lf 1144014369366392872) (lf 5033746447) (lf 5033746447)) (node (lf 139104396091565) (lf 8781478918390379118604) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 109961766567966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 8855337970971087274030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1108019665060905138) (lf 1163278) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10671546511) (lf 14362894422) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 123157516910646) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 9371900852629469298742) (lf 14967038111) (lf 14967038111)) (node (lf 9372058511608756486326) (lf 127554355527716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3154485291) (lf 963877534855512118) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 8855211861385427648542) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 9076437670186895654920) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 1605700) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286727) (lf 3457297) (lf 9076734941847163109446) (lf 286727)) (node (lf 11611234443) (lf 900825483422752832) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077023300) (lf 8264925058224903012382) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040911015) (lf 6789140484234552836104) (lf 16040911015) (lf 16040911015))) (node (node (lf 22541129293829) (lf 3227973) (lf 22541129293829) (lf 22541129293829)) (node (lf 8929043885775664726162) (lf 1116987273641295888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920481182422974478) (lf 1144019866924613672) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104127393965) (lf 8781532961585907662860) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 131951999451166) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426780905495) (lf 9150539919346505515054) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 90169885884436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1843359) (lf 16107462768) (lf 1843359) (lf 1843359)) (node (lf 17114325175) (lf 109964048269376) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818524) (lf 9371954895824997842998) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528306077753) (lf 7674674288259443916838) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335443) (lf 3490079) (lf 134154378182736) (lf 1335443)) (node (lf 15906218155) (lf 1144031966183538774) (lf 15906218155) (lf 15906218155)) (node (lf 1044945627757707400) (lf 9150449838557864919070) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 8707691939896383438856) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476787339) (lf 3490127) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 900818886352863248) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 1080987063388209192) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438291503) (lf 134149814779916) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295670933) (lf 107212987154448) (lf 14295670933) (lf 14295670933)) (node (lf 12953526453) (lf 16912449576) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553853078) (lf 9150404814656219037748) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205973) (lf 7674593214670058078230) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88255274414894044227608610) (lf 810737553727979550) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 139651399532616) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 9150593972437638709312) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 129753513033766) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 1998964) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 16107044880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344237589254090412032012) (lf 9298239963929923944478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 127552476479496) (lf 16040943819) (lf 16040943819))) (node (node (lf 112161729912970) (lf 3440993) (lf 112161729912970) (lf 112161729912970)) (node (lf 31339772796967) (lf 1116998268757737488) (lf 31339772796967) (lf 31339772796967)) (node (lf 131956429430984) (lf 8855301941074556616748) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946281) (lf 7674593210272011567118) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 1335336) (lf 10671546503) (lf 10671546503)) (node (lf 1466539) (lf 100067235512366) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 9150503893848021368884) (lf 6510321741) (lf 6510321741)) (node (lf 66528440148023) (lf 134150485868566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 56628540203047) (lf 107214597963816) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377215173) (lf 136353804124246) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 8855401037858544992332) (lf 7047258149) (lf 7047258149)) (node (lf 1720444884026638398) (lf 114361557975096) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4764917767) (lf 3178809) (lf 4764917767) (lf 4764917767)) (node (lf 16174817453) (lf 1144001175226662928) (lf 16174817453) (lf 16174817453)) (node (lf 8707854109071898132676) (lf 954862082686615592) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623227781164) (lf 90169349013516) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 96217938911367) (lf 3375473) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418983) (lf 1135030259721961488) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262509879316) (lf 8264961095818015064110) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16175177961) (lf 108861181181966) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416376969) (lf 13087801408) (lf 12416376969) (lf 12416376969)) (node (lf 1564735) (lf 117659824472116) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 8265006136212335362102) (lf 6510338079) (lf 6510338079)) (node (lf 140204310421687) (lf 108862657576996) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57728185999399) (lf 1135014320024813612) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575462789314) (lf 864777994169024542) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 5239505895649074839560) (lf 15369543845) (lf 15369543845)) (node (lf 3416479) (lf 129754720993336) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 130855172161606) (lf 1106053)) (node (lf 15771984011) (lf 963880277192015907) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 9371729702649489375262) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 8707601867903835865096) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205152082650513412) (lf 3211591) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325255864341) (lf 819750793317302288) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448841) (lf 1135017065582231592) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368015970476) (lf 114358605185036) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161436819) (lf 3539325) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 11543085096) (lf 66524816023605) (lf 66524816023605)) (node (lf 12618104422856248573974) (lf 9371909855430677545006) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329169461) (lf 108861583835156) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 319523) (lf 16643981379) (lf 319523) (lf 319523)) (node (lf 9371810785588483047582) (lf 123158187999296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321425) (lf 8855337980866691924032) (lf 15101321425) (lf 15101321425)) (node (lf 1693419988264484920) (lf 101166210285606) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 872488965) (lf 3260709) (lf 129756331606096) (lf 872488965)) (node (lf 12684992653) (lf 10603446288) (lf 12684992653) (lf 12684992653)) (node (lf 630859) (lf 7896125284738862252062) (lf 630859) (lf 630859)) (node (lf 136905372803273) (lf 108860778528776) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 24740152582155) (lf 3424597) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702591025301) (lf 1135006070465789968) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 1117024657037197352) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 7305586271203111387150) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650327059) (lf 107214597963792) (lf 30238650327059) (lf 30238650327059)) (node (lf 1116998273120780468) (lf 100067101294636) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778315) (lf 8265006135112823734324) (lf 778315) (lf 778315)) (node (lf 139104664461493) (lf 101165136543766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413499013) (lf 963877533244899358) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 131955086458956) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 9372062987713613070400) (lf 1892515) (lf 1892515)) (node (lf 14020088509751603462204) (lf 8707908129171172032550) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11074183301) (lf 3506477) (lf 135255768875116) (lf 11074183301)) (node (lf 12819226791) (lf 86864103194640) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 9372080983420424912926) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613))) (node (node (lf 17043571204107) (lf 3539297) (lf 17043571204107) (lf 17043571204107)) (node (lf 65424633159703) (lf 1080973869248479248) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933395) (lf 8265096202707324796972) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992464) (lf 8781397854696597929998) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429642887) (lf 13087637548) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 116559910174766) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 8855392017465150701620) (lf 8389369933) (lf 8389369933)) (node (lf 113039213253971786519593014) (lf 8560036937906308562980) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 100617059360903) (lf 117658683621416) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172896167502018) (lf 136354475212896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 9298167931624653324364) (lf 7852564549) (lf 7852564549)) (node (lf 140204243140798) (lf 114361557975096) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 11208302727) (lf 3473723) (lf 11208302727) (lf 11208302727)) (node (lf 16107700398) (lf 109955994943504) (lf 16107700398) (lf 16107700398)) (node (lf 8707854107422429315212) (lf 864791188308672552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 8560036924712169029644) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95668115988618) (lf 3277173) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802505322647) (lf 1144052852273938448) (lf 135802505322647) (lf 135802505322647)) (node (lf 134705007206597) (lf 7822284274044454305838) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 9076734911060837531662) (lf 7986913395) (lf 7986913395))) (node (node (lf 101165137297544) (lf 13691805772) (lf 101165137297544) (lf 101165137297544)) (node (lf 8523358271) (lf 138550545711156) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 7896107283534492270646) (lf 1040479) (lf 1040479)) (node (lf 140204310192311) (lf 127554355527716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57727112224777) (lf 864790095440904244) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 1080950779504033822) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 76974940848136) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 9003056051943247773766) (lf 1597573)) (node (lf 59926403915789) (lf 1135017070347386952) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 9150395795362336374814) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 7305658325498614562824) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13490004101) (lf 3457353) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 963865983540641808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223433) (lf 1080976068271767592) (lf 6510223433) (lf 6510223433)) (node (lf 69826572574827) (lf 129751768203276) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801122309) (lf 3441023) (lf 46732801122309) (lf 46732801122309)) (node (lf 11511308765289750364200) (lf 12885426216) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 135804116164759) (lf 9371954891426951331886) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641320661) (lf 114359142055956) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1400995) (lf 16912449603) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 139650862661696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 8855355995265201438784) (lf 942181) (lf 942181)) (node (lf 136905775456441) (lf 108862791794726) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 130857453863016) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 12080021520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 9150539910550412492830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1117020816129425608) (lf 8560226073697495678984) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217707533) (lf 3539287) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322458773) (lf 954863182198259728) (lf 134702322458773) (lf 134702322458773)) (node (lf 101553901350691461164236816) (lf 7084360466799689891884) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140203773485231) (lf 82472901722126) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256632915856606773254) (lf 123158389325840) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516139) (lf 116559775957036) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 7527172400960118521908) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513076) (lf 114359276273686) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1026915284114751620) (lf 1080971123556745246) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 117661971955796) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 8265105225299742343240) (lf 1990851) (lf 1990851)) (node (lf 139104597409980) (lf 134151559610406) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1105927) (lf 3506479) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 819741997224149008) (lf 16040452239) (lf 16040452239)) (node (lf 112713566560397) (lf 1008901980485435432) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 8559928838321111941132) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 25840603766799) (lf 3342691) (lf 25840603766799) (lf 25840603766799)) (node (lf 93696104730988573316399126) (lf 1117004865827602448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309199059) (lf 8855446056262632734764) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792527921232) (lf 7674674275065304383502) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782145171) (lf 12080144436) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 136351119769646) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 9298167918430513791028) (lf 14832804045) (lf 14832804045)) (node (lf 136905775538359) (lf 101166076067876) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1035927981531652258) (lf 136350381572136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 138554572243056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 9298167936022699835476) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 134152767569976) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 13355835527) (lf 13355835527)) (node (lf 3557187603) (lf 131948911853584) (lf 3557187603) (lf 3557187603)) (node (lf 5436399631) (lf 1080963973643681832) (lf 5436399631) (lf 5436399631)) (node (lf 132507057823949) (lf 101164465455116) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44531361898505) (lf 3424633) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 98966650126366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 9150449847353957941294) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880275) (lf 130851414065166) (lf 16577880275) (lf 16577880275))) (node (node (lf 1288081174635470870) (lf 14362001443) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228243487) (lf 112162400469046) (lf 4228243487) (lf 4228243487)) (node (lf 17114603743) (lf 8265060179407863906358) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968232630) (lf 8707908128071660404772) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10920940896786378440712) (lf 1135006073083625524) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 40136939708425) (lf 7527046288075924013086) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 7231763262812585050120) (lf 7986798631) (lf 7986798631)) (node (lf 3260681) (lf 129755526299716) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 134153707094086) (lf 1597575)) (node (lf 11068532865973856059404) (lf 1008918479804039244) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 9150404802561591132190) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 9002758780282980319240) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885787659) (lf 3539277) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025331) (lf 1135002771930857488) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223377) (lf 1080980466318344232) (lf 6510223377) (lf 6510223377)) (node (lf 7584210991) (lf 1146892) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295408787) (lf 286736) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297269) (lf 14362001448) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108007568553951430) (lf 7379517383576880857140) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 134706483601589) (lf 1212436) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 55528357437477) (lf 17046683715) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581247) (lf 123158724870216) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 9298113881832055013440) (lf 1892581) (lf 1892581)) (node (lf 136905708437688) (lf 8560226090190170095654) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 4630814725) (lf 3375401) (lf 130857722298476) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 13690830864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 9150593953745941037086) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 135249057988616) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835723) (lf 3539291) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 900825483422728208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353737) (lf 8264961094718503436332) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374702) (lf 9076536752677232869390) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10256777044239291965446) (lf 10940039198) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548467) (lf 136350985551916) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 9298059832039456702516) (lf 1728715) (lf 1728715)) (node (lf 9298276040562678857908) (lf 130851950936086) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 30239724216359) (lf 94568939094056) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 138552693194836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 9372026963314640552008) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 8707746009480191049784) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3522869) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 954849988058529808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 819754091852234792) (lf 130306155323533) (lf 130306155323533)) (node (lf 59930162339885) (lf 6125057699778824273932) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 2080497675) (lf 3178861) (lf 2080497675) (lf 2080497675)) (node (lf 105015777091735) (lf 1117009263874179088) (lf 105015777091735) (lf 105015777091735)) (node (lf 8929188018558074372242) (lf 9150395804158429397038) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 101164599672846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551422750854) (lf 13087719478) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 105565196386356) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 9372080995515052818484) (lf 1826911) (lf 1826911)) (node (lf 136905775440087) (lf 101166076067876) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 31338833174565) (lf 918841537910636588) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023060679) (lf 139654889193596) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 9150666047623862812768) (lf 15906676933) (lf 15906676933)) (node (lf 3293443) (lf 8781695115361749106744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 783720896249823248) (lf 12148170899) (lf 12148170899)) (node (lf 7449698319) (lf 900825483422728232) (lf 7449698319) (lf 7449698319)) (node (lf 132507057627309) (lf 9002839847275296391180) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1225023080250851340) (lf 3187075) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1515577) (lf 112160789856286) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 9150485876150976970798) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 127552879132686) (lf 2007157) (lf 2007157))) (node (node (lf 14966579351) (lf 15033172003) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 131953610063926) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 8265105215404137693238) (lf 17114587295) (lf 17114587295)) (node (lf 2039929) (lf 129753378816036) (lf 2039929) (lf 2039929))) (node (node (lf 3020251147) (lf 1008913531129298998) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 9150359766565317345310) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 78074452492296) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 127556503011396) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548871) (lf 3490065) (lf 114362497499206) (lf 548871)) (node (lf 15772000427) (lf 1080971125838446656) (lf 15772000427) (lf 15772000427)) (node (lf 12101532530700077023240) (lf 8855220868584682405918) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781959) (lf 7305649318299359805448) (lf 16577781959) (lf 16577781959))) (node (node (lf 40134926016521) (lf 3260741) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 1135001672419213328) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407054862) (lf 918844280247222312) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298240007368016167116) (lf 107761535320076) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 136350046027806) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104422856248672326) (lf 9371900848231422787630) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867061) (lf 91269397528596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1843393) (lf 16107044931) (lf 1843393) (lf 1843393)) (node (lf 12819226783) (lf 112163071557696) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 9298276005921082507318) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583272) (lf 101166210285606) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 1597587) (lf 3522847) (lf 135253889826896) (lf 1597587)) (node (lf 12684992677) (lf 1080987066810892384) (lf 12684992677) (lf 12684992677)) (node (lf 1044949476249747592) (lf 9298023791147809767454) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803301) (lf 101164197019656) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624270987) (lf 3539279) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 954862082686615568) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192781) (lf 1117015860944044072) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927727) (lf 81373390077966) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136283269) (lf 13086556176) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184565) (lf 17046683688) (lf 136902151184565) (lf 136902151184565)) (node (lf 778333) (lf 7379562419573154644020) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 91269531746326) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274378863047984037892) (lf 819744752982736926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 116561923440716) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 9371954901322555981888) (lf 1925351) (lf 1925351)) (node (lf 1711436585663037500) (lf 130853024677926) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 2015350) (lf 10000375941)) (node (lf 11745452199) (lf 16643981328) (lf 11745452199) (lf 11745452199)) (node (lf 100344827885064449117683724) (lf 9372026940224896368670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 129751499767816) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 3473761) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 1135012667535654928) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080987069898653896) (lf 7896125292435443646508) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 91268994875406) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282224791) (lf 1597480) (lf 12282224791) (lf 12282224791)) (node (lf 104466222563498) (lf 105564793733166) (lf 104466222563498) (lf 104466222563498)) (node (lf 8389402717) (lf 9298077846437966217268) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260759) (lf 6789149506826970382372) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88859811084653856798556166) (lf 105564055535656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111478853765) (lf 138552827412566) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 9371909871923351961676) (lf 7852630117) (lf 7852630117)) (node (lf 14093884494345342271550) (lf 8560226100085774745656) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4765048839) (lf 3211577) (lf 4765048839) (lf 4765048839)) (node (lf 12886327468) (lf 98959536488464) (lf 12886327468) (lf 12886327468)) (node (lf 8117504253868195217548) (lf 1008905279020367912) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 6789149493632830849036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 783713206178758790) (lf 3408241) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 1144046255204073488) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 9150404811357684154414) (lf 134704470319301) (lf 134704470319301)) (node (lf 16175177937) (lf 114358739402766) (lf 16175177937) (lf 16175177937))) (node (node (lf 1220745) (lf 13423370312) (lf 1220745) (lf 1220745)) (node (lf 4362592311) (lf 123157382692916) (lf 4362592311) (lf 4362592311)) (node (lf 778327) (lf 9150449851752004452406) (lf 778327) (lf 778327)) (node (lf 135805995245751) (lf 8560181053094384680996) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 57727112241161) (lf 1008913530592428078) (lf 57727112241161) (lf 57727112241161)) (node (lf 963880284776317062) (lf 900806791724859422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 6124949611188743929864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3449251) (lf 130854232637496) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 134153707094086) (lf 1138821)) (node (lf 8633859947400709554314) (lf 963880277192015939) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 7379508364282998194206) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 9002749773083725561864) (lf 1908841) (lf 1908841))) (node (node (lf 9740205152083120300038) (lf 3260743) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64324987297813) (lf 864786790262095888) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 1144024264971190312) (lf 6510223437) (lf 6510223437)) (node (lf 9298226494919463764140) (lf 9076734909961325903884) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 945853788350218387) (lf 3359103) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 66524279119913) (lf 11677319208) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038389123694614) (lf 8855446057362144362542) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 112434676557187077582258228) (lf 8560181044298291658772) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 352291) (lf 16644595832) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 9150485886046581620800) (lf 15101305041) (lf 15101305041)) (node (lf 1693419988130267192) (lf 107763280150566) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 130855843250256) (lf 2483101701)) (node (lf 15906349229) (lf 327696) (lf 15906349229) (lf 15906349229)) (node (lf 15772262603) (lf 8265060166213724373022) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 8560181037701221892104) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42332338626571) (lf 3359063) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915996881045) (lf 864791188308672528) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750363153) (lf 1135043453861691432) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 7674521152677973508110) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47830836371475) (lf 109964249595920) (lf 47830836371475) (lf 47830836371475)) (node (lf 516157) (lf 105564659515436) (lf 516157) (lf 516157)) (node (lf 680011) (lf 8855301945472603127860) (lf 680011) (lf 680011)) (node (lf 139104664330421) (lf 8560172038198548529174) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229502117) (lf 1008895937332641822) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 136353133035596) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 9372081002112122585152) (lf 1990891) (lf 1990891)) (node (lf 139104664527069) (lf 9003056034351061729318) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3522861) (lf 134156391448686) (lf 13221666949)) (node (lf 11745419407) (lf 774706000279355408) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323595) (lf 900814488306286632) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 6124958620587021942796) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973579) (lf 3162467) (lf 1140973579) (lf 1140973579)) (node (lf 93694038668630720082395158) (lf 1117002666804314128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7718232147) (lf 8855392013067104190508) (lf 7718232147) (lf 7718232147)) (node (lf 13577312605488510992464) (lf 9076545759876487626766) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429905047) (lf 11678277678) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 117659421818926) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 8265105214304626065460) (lf 15101305045) (lf 15101305045)) (node (lf 113038991888536552793096246) (lf 8707610890496253411364) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 127005875364007) (lf 123156241842216) (lf 127005875364007) (lf 127005875364007)) (node (lf 7822338331541218279556) (lf 138553498501216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 9371954907919625748556) (lf 7852564517) (lf 7852564517)) (node (lf 140203706269886) (lf 127555697705016) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 13355786375) (lf 3506491) (lf 13355786375) (lf 13355786375)) (node (lf 16107700396) (lf 112155286634512) (lf 16107700396) (lf 16107700396)) (node (lf 8707854109071898083468) (lf 900819985864507432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 7231952416195958210572) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95668115988614) (lf 3252619) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968320663) (lf 10603528222) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330671253) (lf 7896071250339426730030) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 114358739402766) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 139650057355316) (lf 4228309039) (lf 4228309039)) (node (lf 778271) (lf 9150485880549023481910) (lf 778271) (lf 778271)) (node (lf 135805189939383) (lf 129753378816036) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57728185999369) (lf 1008913530995081268) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 1116979577059868702) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 6051171642093026263048) (lf 7047274535) (lf 7047274535)) (node (lf 3383707) (lf 114362363281476) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 127556637229126) (lf 1138823)) (node (lf 11068316684945203691532) (lf 1144024267454660680) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035269) (lf 9297969747952281223198) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 7674593206973476683784) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 109960357789828) (lf 3391821) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593222676) (lf 1008901980485435408) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965257) (lf 1117004865827602472) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574823) (lf 130851279847436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1243022085866012676) (lf 3473791) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11511308769138242388008) (lf 13422362664) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 135804653068487) (lf 9150666020136072118318) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 127553281785876) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (node (lf 175926223028284) (lf 112163608428616) (lf 175926223028284) (lf 175926223028284)) (node (lf 843843) (lf 9150503900445091135552) (lf 843843) (lf 843843)) (node (lf 136905641238713) (lf 8560181054193896308774) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 134155988795496) (lf 4630618117)) (node (lf 1433647) (lf 12214255632) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9298113863140357341214) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465800) (lf 9076734907762302648328) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 42334217674757) (lf 3359067) (lf 42334217674757) (lf 42334217674757)) (node (lf 6936804533563976614036) (lf 1008906378532012048) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 7379508371979579588652) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 6125057700878335901710) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256777031044682629126) (lf 131954482479120) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 417835) (lf 117659287601196) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 7896107282434980642868) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618382004) (lf 114359276273686) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1026919682161262724) (lf 1116982328389730334) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734143692805) (lf 123159530176596) (lf 46734143692805) (lf 46734143692805)) (node (lf 1990819) (lf 9371909869724328706120) (lf 1990819) (lf 1990819)) (node (lf 139104597278908) (lf 135251071254566) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 864777994168942608) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510062301381) (lf 1080959575597105192) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 7674512144379207122956) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2080514063) (lf 3211625) (lf 2080514063) (lf 2080514063)) (node (lf 101717107957927) (lf 1135019264605519888) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 9150593961442522431532) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 101164599672846) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488007) (lf 13087703092) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 138550143057966) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 9371954894725486215220) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672231) (lf 8560118002699601379364) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1035923583015338118) (lf 136352529055784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1630279) (lf 139654083887216) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 9372081013107238862932) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 135252279214136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 11208417415) (lf 11208417415)) (node (lf 7717953587) (lf 136347495235600) (lf 7717953587) (lf 7717953587)) (node (lf 7449747471) (lf 1116992771199516712) (lf 7449747471) (lf 7449747471)) (node (lf 132507057823917) (lf 8560117989505461846028) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361882121) (lf 3449251) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 9371810776238875213870) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880243) (lf 134149948997646) (lf 16577880243) (lf 16577880243))) (node (node (lf 1288081174635470862) (lf 14362632278) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523341871) (lf 116560447045686) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 9150503894947532996662) (lf 15101321375) (lf 15101321375)) (node (lf 9150697582724241866934) (lf 8781695104366632828964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10920940896786378424328) (lf 864791194952532022) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729796874311) (lf 7895981169550786134046) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 7674485120582419595272) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 130855037943876) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 127557308317776) (lf 1204363)) (node (lf 11068532865973856010252) (lf 1135019269370642508) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249747652) (lf 9371765731446508404766) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108807751456828358694338600) (lf 91268592222216) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 1144009971319816208) (lf 99517816152213) (lf 99517816152213)) (node (lf 7583965201) (lf 1117009263874179112) (lf 7583965201) (lf 7583965201)) (node (lf 8523735147) (lf 8781695091172493295628) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283283) (lf 1335312) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 15033172008) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 7527091336166825705524) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028069) (lf 134150351650836) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29140078338053) (lf 17047249022) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581245) (lf 131954818023496) (lf 1581245) (lf 1581245)) (node (lf 1925349) (lf 9371900858127027437632) (lf 1925349) (lf 1925349)) (node (lf 1121531563521933496) (lf 8781587019075087368230) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9463472261) (lf 3424553) (lf 1933420) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 14227767312) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 9298167906335885885470) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1114120) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 3318163) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 918839882200645648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 9150404810258172526636) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144046262788341934) (lf 90169483231246) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671546515) (lf 10603749406) (lf 10671546515) (lf 10671546515)) (node (lf 1548459) (lf 138550008840236) (lf 1548459) (lf 1548459)) (node (lf 122060556353738) (lf 9371846808334429126708) (lf 122060556353738) (lf 122060556353738)) (node (lf 2023543) (lf 134150485868566) (lf 2023543) (lf 2023543))) (node (node (lf 25841275035655) (lf 98966985670696) (lf 25841275035655) (lf 25841275035655)) (node (lf 117111747322053) (lf 139652204838996) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 8265096220299510841420) (lf 7315726437) (lf 7315726437)) (node (lf 1720444884563640414) (lf 107764488110136) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1543626759) (lf 3359031) (lf 1543626759) (lf 1543626759)) (node (lf 12953444525) (lf 1080950779503951888) (lf 12953444525) (lf 12953444525)) (node (lf 130306960629957) (lf 864790088797028392) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 6789140486433576091660) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750407) (lf 3195245) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802505339063) (lf 1135023662652096528) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 7084369475098456277038) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 107761669537806) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237141) (lf 12885426211) (lf 1237141) (lf 1237141)) (node (lf 16980091061) (lf 109963242962996) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 7379562420672666271798) (lf 6510338135) (lf 6510338135)) (node (lf 136905775440055) (lf 7305793448880598712356) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 22542605918217) (lf 1008900885470511148) (lf 22542605918217) (lf 22542605918217)) (node (lf 118210990497927) (lf 783713199668396062) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 9298240000213807661152) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 9003056044246666379320) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 810742494416699408) (lf 16308936883) (lf 16308936883)) (node (lf 7449665551) (lf 918839882200645672) (lf 7449665551) (lf 7449665551)) (node (lf 139104127590605) (lf 9076626823570268815372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1225023080250851336) (lf 3219847) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35737953558581) (lf 116558836432926) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 9371846805035894243374) (lf 1761367) (lf 1761367)) (node (lf 66528306159669) (lf 129751902421006) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14966579343) (lf 15033720928) (lf 14966579343) (lf 14966579343)) (node (lf 17114341567) (lf 136351656640566) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 8855446061760190873654) (lf 1843297) (lf 1843297)) (node (lf 66528440393833) (lf 9003083054849314373668) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154468875) (lf 1116992774085738550) (lf 3154468875) (lf 3154468875)) (node (lf 44535120437257) (lf 9371720695450234617886) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 81372987424776) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p40516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442a7d4c60b1d5b064c0eb44ed8c16064c02a84ed03ad31de37484110c6d13b6127800500b2015c75840ef856a04a2002c00500b601740778f9889cf139c276853e8a3315fc0c440ef800a3e4c02a817b01dd074e0c985ff03ad03be12780ee8107007c07440059d5a03dc02d80051f4102062aa846a800b3ab402d80571d8e058c75683ad03a603dc040805900b6015c02a817b221a20c4002808307da181c7c38fa30f063ea2041c14f01062f8c2a0858f0ade31cc1f3d07b02e5020e28c9110800b01540bd80e90042007c0078ec304aa094c41881631d5a0eb40e980810106016c63b83ed07ce05742ce860708160bcc13d81b71f4e3e8c7c780051e9531de02a883102c6146c0a787a118ed3c9613d82f29e470d3c1cb4eafa182219a756c05521aa182c1d6814f07d93aae5d780b516791fa61a6905888af02d459641d3858603dc02c805b00ba015c02a87e903a63aac75684571e453aae161805900b6015c02a8eab1e4a3abc8724eab85863aac02d910b80b23c9a755c05900ae015430590e522163aaa22bc24f220d074e22b81d3222d44861d5819100a200a288bc05b00ba3e5263fc4d30a7d074e16180550326074c63f8457a22e1fa407b805b08ae3e6a88fc5dd08be0f3288ec40d0fc5446e2ee845f07a9115e02d80571d8e0eb4161805502f603a4886800f003e057428c85131f1e102c884859d07a2115c29f5119a226187a88bc2c321ab015486a511586ae0622889d0c111ad442e2059108a1f3179402883d0911322fc4444ee18dd209b23f4c7e90586016402d805d00aa3b8487c8f23220f064c0e950f985861fa4770805900b601548728f269dc33b847618f92a18323fc4154f9380ba015c7714ee180aa439402d80571d8e3b0e0bd80ec9d6b1bbc3bb483188221f8e2fe9108800b17a42e180050002430430f80b511b6069c3f1883098ff017402b824f1dc509361268247068d1fa616191071d6a1fa40c284bf221631fa75ac0f700b6017402b8eb51d863b841278f929d870154884860b1f353ad61d980f700b601fc02a90f91f351fa63f48c7f80ae016475a805900b6093c79447e9a20e1fa4040808302c631fc2c7858d162e0ecc161805b00ba015c03f80552226445487c8ec2a22b016c02e824f1f31444e02a805b0586444c02b8ec707660b0c03f805521f1444e074910d003e0574888c5130a7d31fe1d982c30102016c02b807f00aa12fc26186e70dd243e42128ed1058603a400f815d0a361e8463f84431f4931fe63f8c97060e3e32886c0a701d1441e161910d220d443e1d683e69d5f3abc1278f24a21b02040418b170766016402d807f00aa442c87c8f28a2170ecc02d805700fe01540bd90f91d8d44261d683e8a20f0ecc16180f70102020c055805b00ae01fc02a9107162e438c25b843101d243e476251078fd2062287cc19321f144061d69100a1f307642ff860b0849207687c881ca1db120c867d0d1104541ee867881c9147064c0ec47e9830643b407b80810fd11fbe83d88a28fd3061c02b805d00b22bbc58f81710aca207441187ef0fd223044518483220b14ac2c350ed810243b41b38b149d57093c755510383b6181430487d0a203182c1f450ff8c12076287ec19303b543ee0c28af8913f227c87cc911118143de08e8123005143d62d78734a1e7155427a50f18c0e43be1d683eca1db060c1b88aeea1d7432c2c350e9875a182c1f650e783062c2a872c1930c16076a871c551096e119a870c64d0da143062f490c0a187170c86150df9222227a407c8e3101d238647788e0a1bb1bbc399485d8aa2119a3f6c7ed10b9436e2a990d986be1ee286bc8ff110543560c990d38c160762457c911115d43463f488a2908f241442350cf8fde43364608586a19741bc46148b3919622ca458c7e71161432658581831729431e44488bf105d43162ac846ca187172436a50c1800e00042e183b90c3e42fe44188ff11ad42f638383530f5142ee31f8688921f243c36850b990b623dc48350b78bf618ba31cc59d0ee518de31b859d0c7142d62d485af0d7142ce2ce859f0d71239e48186570fca239c36a50b18da6243e487891111c942be09383cb09f923a63f488e8a15b417448050ab8ada42a634c87bea14f0bec852c34504b9428e0ca8197068d416634c9058a14310c429f509f86c21a143dd509d8c261b4a84dc069012e003c07450998fd2201407e4807a10e0e4a3f5c7eb100d425e43a8859920a216284ac3af076214fa849c4cb09c9424605f81ad046941c683886d4a11f09ec844508d869e2e8a845c0d70ade41aa844c20306ba0d1a843d06f10e9416e1aa86570da2239447387ef0fca227c48187ab0a4e416a842c5e107a51afe47e88328d7b1af42d386bea107035c83140ed81da005c077508190e60e4a83fc91b119f0e4c43ec7ed10f9215e3f688568fab1f54467859aa0fb41e43e2507b91d6245a83cc91710a723ac429507784862394428c91110a141d626984f6a0e71b443d5907191ce41be4828902a0db01a4074506b86d60e5c834c17720cf21cc832c9111039418e2b7869906f21f14830c17720bf2464412c8cb10494176488890ea0b714ac243505986da15b43e29057872e4156487891110e5414e24d839b8ac2161a1ccc39b065e0e62828c56506d605d22c5c42f08c916262c585270b11) (q (ReplayFast.packedGroup 6 0x10d20dcc191037106de0c881b6836706440d941b5832206d21e7c3ab079d0f561d583d487d70eb41f54285832e0a1226ec3b109b906c60c881b087a30eac1e843cd87560f3290ac607242947c603991f0a2930e148a450e580f6439287cc3ab21f1427e2ac909ea48f116c1e8524589a61472921c13f00514906377877aa47f0a8c1a341d780da064c12781d6a47b103c884523b80de442291cc01f018148de3019108a46b18fc34351ef8bba47ba919c26d211209ba847c381211d20ee438883aa3f307948fc5231886211aa16bc2d7068d48be2bc9110a45b180431f85baa37307948dc522b83260b8430481d483b3064c0ec522989c6489e46188ab920a22aa912c0310119488e0b78188a443455c29f810b09b913be118826e89d313bc27450ff80ee064c17790fea43f063411d81c687770e8c1dd41c9831a07228fcc18d0bde47e290ec35f068d486e30091da83b701dc0c982ef03b5486603a90ee83b318240ec50e980f643a246dc7f911b6187290bc8db0ff147ae28b91eaa42b0eb403c851b07d546de03191b6a24b155427b48e38ac6449246fc5f90dbe18ca434d2050c6520ce47f88de8123078c16488330121205e488886906711fd640b88e30fe9484e1d0826ea423092c1a3520f8dde1dc240dc871103548362e9863f0dae1a2a905c28d09c20462904c5af0d75434e1af82b687d30eb42fe841507d123ce0c990d28e9f1d3c479883a89fb1d8417b44f989f214d427e52078ec2148a1e9c3ab07a548162cf86baa40717ec31852018a7a14ec28e51ff8b421dc28fec13b1102204e47e8812a3f7011c09451f9858e07228f7c3ab009647ba048c18d012147de31d8660901b23fc4068116a3eb040c09d51f382f603a28f8c24f03a547368e688909107220c47f87f3011947be23183d0a3db0164046446188c2115429f51eb8a2214fa8f4c047018505fe0bf80e8a3cf1d442dd51e58dca18c28f1c2e505d60d1a479c87111e5234647f88d10b350896343868b0f6208928f0c5fd081a477e2eb86348447011c0508223018145ce2e98630812317d48b9408f811e000404841d985c207628eec3a300620eea8edc63f0d75476636b85f90d75471e8e38686a3af082c1a35169a2d2220a8eac18d0bea0b340e451d384a2074a8e8c04f02d946e61638785051a20cc8dc51cf845a088c1a351cd917e20e28e5c53b08c947262d786c0a38f16bc39945258ee61ad42dd45238a4614e4292510180f644028e2c4d30a41470e37785e10b751fde3fb813aa10b0eac84247f7a36a223a02ed19d00ba236404682f9917e1fda17bc2f706820be28e0c5d50f2e18d2432c18b10c946fe399827f0d2146e60c691b8a37b1f3436051bb831a078c0e387f1011946e62f7806303910f961d683e4a36f063408182c7039204ec41bc837236b238c40b42c180ea0fa215ec2c1067a0af28d9c7c32363417c0ba50d380f6434a8d7c149197715ec2904cb5997634cc1aa8cb499770d3c1a5834d197546b629991ab870a1f328d4c75b1021469e0c8804903611cf61b5856522751cde06b80d917bd1a4639e85a10e6d1a36348859f0d19469619d87cea34712dc2a8846ea343153405a91410cbe08748cfc909109723ac4254d9d8e0e1c2c6ce484f90fe213a8cec5ed0c3d466e0fd8242a33317940dc44e989d214fa82dc49f20b5465e04f80c0a32b1bbc39a42df8dde178439a42db85be0b6c1a3519387020bc28c8d1911dad46268c4901ea31b127c8c651919de21e1477b518f9f8e3f2c3628fc8a31b036434e8eeaa0fb41f4121518b816a2eaa46dc87111b53a6674c87851d25069e0c58035042a069a8c4d0250f0a3f128c3c09f01cd461685183470dee0a123bcc6ef0e711dd63ba85a90ef1076e30481daa30703ac102809f046946061d5854f0aa20f528bfc655205945f6169891510c323dc430517b813e030a8bcc4d50df545de04f80e8a2eb06541028028a2e70b240e45171803616ea476d0430f0a3f5a416c82d11c623b28b7c27b068d45b63c08fcea2d7064c30285ba8fe31afc3f84adf95be2ab43828aa695bf1c1c3858ade905720ac8b4c8ff0fe5459e00c8082a2cb138c48388ad91ee22b28b1c5f90c6145860c590c70355240e1b483928fcb240c3f288c30b0923d6483878b0fcf1f9c47a515f869e1e9a1dcc3a3077145760c581a6a2b70d4c3d351598746170c1fe83b8844b08941a351578de214fa432c2890b8a00e40d44833862a20cc47e8864a2ab1cbc3db5153885a151422251518292453e2bd8180819315f41c587ce818b031400780c8a29b12a407e513ba27616128a5c555077e119a8a4c5790eda1f328a3c37501c205da791c3691e45451639587190b75450e3a087bea2830d5432f87aaa27f0d3c2a3855f227b161c89dc39722732324465887aa26f0dfc2ba87cd0c020d6c2a987b90c7e44b2225c5752265111e223852b089544d62ab87210f7541ce2a6865520e544ce1bf87cea263142c4588820a25f15643dc512d8f6e1ee437785db0b7544ae02783ce8fb31fcc3ebc00b0fb21f5a894c64508690fb603c83eca24f1d443e685390df544962c391238f8a445e82e88c087db0eb428d860707d944461c487d0a217175c1e644ed8bb218ca002c00500b213b402e8f32a1ab0c8c3d04811870a1f2a3efc7df102113b602d84ed000a) (ReplayFast.packedGroup 6 0x15bc1bc935ea70b0c2c1c953838d361f129c0c27b05754dfe29d846aa6fb17741e9486d90da242a9bdc8070f514de61c990870f554dde29e846aa6eb0d849b9c5530f6d4dc609284f6a6730d4c99c87a882f30dc42b581330e8a05e4169936f90c220829b6c55326894dae2f083d0a6d318140ea53678e861f0c9948788a6cb1804896536389ae043a9b0c87d11f54d7e34c87c4a6bb41bc3d4535b8e821f0a9acc56f01c205e29abc5df036d4d5630986d4a6a723a4369535189a6147a9a7c1bd05a14d362168486a6971a6c487530f8b424c3a9a4c4ab20e54d1e122885310c54d1633d87b8a68722942c0490f921e1f129a0d0cf090d42d630090b4908709cc0de884310a608fa830c37920c21f0a99fc60707c9140e070856f0d52121c45088a721a221ac413891702f2140c3e3533d8fde120299dc6a90f894ce685c8294a66f41bc85e53358f8a1fbc243533389a613ca998c54b0e0a1ea2997c52d08914cb62b69322a657197c5ea53298fce2452993c86d123114361ec850ca64b1d2c3e1532386e64c863a187c2a63f42cc976485790ae229a98ec8b312314c6e303923aa6331cfc3e1487190e2242a98bc5e303654c563f3878ea62710d429f5143809e450a988c5db0e6a4c3e2d78686a61b01340d8530b82561cfc17a53098cbe3a8a983c5d903654c160d981b10b3a0034756530380f2443a8a6c0b501aa05dc8a69301900a208a16bc38105ae097297fc5d925fb010c0da48ff882a23fa97dd2c705160c520e3c5f7038d487639c873304f6487287ec07321f9023e047808ca5f3214c42152f787161f3297ac5750f994bce03a9236922301cc48852098b524822978c6dd0c654bbe4398396a5db17e431952d78bca4b5a975c6f305094ba62f2805125414b9e756908f11454b9602583cea5c7179402883d4a5c3191c10752df820e137296ec5af0b3e1ce2047c005011d4b6e02682b5251d4b6615581b6a5af01441e948db91b6022a85fd0bf07714b560078434a5a7113429f51f380e247ca968c5d7082e2352925c04f2495235602588d4a56f175c95b52cf855206da88ec07b22394b1e14592c6a59b0be404452cb80f21f8a964c5d107714ae62fe92b8a57717cc01680f125754b1e2e781a8a38717448e152c58dd2105c31952c3824a0aea960c42f0c954afe2fe86329d5f09ec17a43159d5e0c5295ec3ef25454aee11d808b0fe2071a95cc41105814ade20683d0a56b08841a352b3877242fc30e528f8bc606da8cec03d07e606a4889919c91af4a3c46b52b184f60e0417a52af8a661482956c59d22114aae0929074a553050c08752a78bb206d2952c28910ca0c5e7578316a54717448ae90c707754a864518ead036e423c0da529f8bca06da94ec41d25371ba43195299808a106404b52978bca06d294ac22903690fa603783e8a527010c0d8529180de1f8a947d0c10351496e0378415012d11be022841b012d11a6234853708dd43f612d860521f9244612d8910a2db496c7904037a2da00da946c38305e94a2e38985baa513161443588c2a50f09ec15b52858c123ab2941c28322f14a0610585baa4ff176c3d1527d8e521c9c1ea527b89e20f5293cc5a70d0d49de1858aaaa4eb028410751378c0244da939d0b322c549c62fc85d30dae18c275ac5fb1d6949be36f9162a4db17542fd87910c6142d685a877aa4d7154c3d952698c0643ba8fcc06323f1499e2a784f4a4cb154423251598a7602a208fc11f021d00de01b9158a4c70cec17d52618bae0f4292fc5fb0f2a18d292ec03f012d496e2828f70a4b314e42c852578bf61e4490752558502043a929c06d215d49464138530a49f0c8c17b524d80da025a925c4f121094926037910e91ff01bc47f4a73892a29ca923c7770ee20e0c910c57d0301479621880a8a14f0e0485351c3887e0ee28ddc5d30dae18ca8b6d0bf22d946860518455225145b62e1861ca2b310fc8ac51538f461bbc3d051438bba0f4289bd0b50ee1440e7b283f71ed943ee29c84f6a15f0944488c6051d592416407800a87d7182c1f548ff8bfa0faa112c5db044923f684a92208a4b180429248f780b646ea02ec3fb00b9024602d809091df0d548d048eb8326440a46ac3ab248d234e2e991e491970eac8e148c98efe45b245fd137089522f62b491429177123c8a948b9830e43ea43fc555215d06960c581a48357062c0d541a38316068a0d4c18b03510ef61d183bc839706340e543db874a0f6a0e3c18d038d209e43f8826901321fc404486d919621b2452c8cb1191226e46588a490e3232c44d47e190e21f823fcc8710ff11f7645f87dc912322fc4484819917e20623ffc8bf0ffd22664758898912b23ac44a484191d62102402c8eb1009216e47b885a907f23dc41f486b920a21aa3edc9050fb5225e482889690df2444437485f9222217a454c8ef11511ff647f87fc8fa723f43e9459b91aa166a45bc8d30b3514c645e853090df22dc298486d917614c2435c8b90a610ce64378338908721b419c47db90d60ce2100c8430401002e3ed800a8fa71f4c00547dd8fba002a3f0c7e10015466630183e485830eb416045cb832246620d3c5cb034d46962ba91a4a2530ebc89451478ade451a432c1eb10c944ae1d5912aa23f0eac88f511b8756446a885c3ab2215083e0ca820e83ab064c0ea4435875e))) (q (ReplayFast.packedGroup 6 0x40ac369923302d21a4c14e87cb09f20f14a3054f785320d1aa7ac57d07161f42a79c6b70b7553c63b285baa9df036424980fea9db02d49cfc493273d53ae26a84f2a96b197ca5a54e9816a03f2a73c207258153961b38806a9c715ac0bb54e186d605daa6fc0d720d5537635a92c0a9b7035c0bb54d98d260322477c34f274a23bc486833529af21f41cb54d587060d1aa69c2070c954a560249294a9a3036412154cf826653362b58174a0e3195425590712779532e29e8464a77b19549de54c9877e531e09284f8a98b09ec0a382f4a9870efc27c54c18b7652dca5fc1cf05e552f61a28234a97708d4101826ca973190c1a354b78eaa1d7c2dd54b5816a0872a59c2432963214443946b18d5a1ac42dd514d86ea45329a5c37726954d9e1b99366a95f15649695379869e4de2a04c561281151ce2a184e4a33b17448ce403787fa00da95dc06125754e0e1bb9382a817173ca394d6f870a35ba83ec56d20f94ec62ac940aa58b0c3c9d850618ae24182951c5d72589470e01a91c2840300f4951418f831e0802a53c571294d4c961b99324a9130d7ca4452c9807a4b220e3c067038d50ae2f1942aa713152c9c453a786aa4e9aa56c5d9036d234e2ff88d291db23b43bf87831fa904161518104a4f7178493d529780a24a5a9ecc35b27b10fae03d83ea8b9701442e5522d86fe44cc91687cca9574e1c88b9052a95315142538586a75f4ebc10b54a786f21f0a992c569264952963aa875f285146ae2ba91aaa947154425d8590a9430d341c8549f8ae2419482e817505961f0aa4ec5630b09526e13d81470636522ca4cc45f04b60322a4bc6b3019144c68988174a92b0c141cc411982ee4c0407f4033813600cc08c54938b0a524688b87c2a5ef15f497b548f885a1524298548d8a6614e49b8c72926e1522e0a3838305e1522639187b4a90f0d3c9985485895603f2a41c7590f395206342912ea8ff0e2435987caa8fb15bc3e687c906ca1a4c9a08176a3cf1d5c8f35221871615f406487cd0d5e479a22fc38b24410b161b381fb07220ce4162823c88a7114c22f853ea8f715bc8768172820b0414975527b809e49eaa3cc41b252151de30488a2a5d301b430492e8a8eb0ddc12151c78bb6471aa39c28f035151c639087b6a8db1744a36546f82c21482a36c03d28d9457601e85d122b945c600e9170a8db0ee4863915ca873102ca1c546ba1d61eaa119c049046551a602693bea8cf01449df51db8db6476aa32c23108ba0312a31c76d05f5476e302825123b508ce2ef8233036951863ca9202a8bf010c9df545d8dca174c95f545b8c021aea9dfc22b277d51661eb8424a5b3178c96c40ef89e203baa2bc5d92535515602380c0a8a70954076545180ea109a840c57102ed3ea603d8fa8920b41948404119920a0462a27c7590a3951362fb91b6a897036460154498b4a00a2a1ac5dd008a1064a1a54478646053c3b082f4a3b318fc8ec54458e261beaa21c14f02d943d687a8688a7db01349f65441802a16eaa1fc7f30111023e3fc808ea87b16bc347408f805a023aa1dc3ab075a1092a1cc5dd286950de31f87cea86b11641e8543383d20232a18c5a70d1d45868b083b8a59b4b34417542f8aca4ff2a16c36b072945562ab835f22a950ae15581b2a85319a433a85baa84f0ec41d6851ea84b17742ed84f2a6f3151c9bc54238af61d840ad8520a843218443b541f8c8a14faa0ec4b9078610a20acc15302b200a2a00c4b90cf2156426983bf280213cc2c59144a837134c27a53ed856a4fb2a0cc3ab075e1192a0bc6730cce16eaa0ac71b0e5a16eaa09c5632642504688b8584a0fb07ec06c907ca81f16a42ce8738a81b10a421085fd21dd41f61bb86a920f9502e33c846ca6430dcc990540981ae12740bb9407903a1622a02c58901fa202640488cca807021c08054018c460f7420f53ff8a7a14ec29053fd82ee087e40e85848437087c198821aa7f70ffc9fcc3fd1c893ff67f88e2b08063ff29fbd05d270d4fd68df82b6a7e7183c3cf53f18bb61a249f7c5af0e754fb62f181b8a7d70e249f4c75927cf15e43e651418a8a43ac8a053c78d664f826b7c76d278d34ee6b78d3b060e34726b7c30d05fe35ba9f2c73f0f994e6e248939aa7c715d49f0c3890f9d4f7e3548242a7631c1c1aa86570f4e241c484885b10964ec29eec39327b741543e153d98aa61ee29ebc85104794f5630481d4a7a7151c85e53d189b6043a9e7c0b51d454f361ad87b8a79714d429053c980e6441a9e3c14f05e94f161bc85710f891fb63f6878ea78715e4899429786a2066c1878296a7830d545d153bf8bbe06d242bc24310ae121a9dec54d0f554eee37a84dca6531e2c99487c2a76b4ed412153b98bbe06ca9dbc75b0f994ed64128854a76706f411e50b9a1720a4a9d8c19b04324ebe19b8292a75b214412153ab8a8616029d4c1b30bc6177c3dd53218ac64c829d3c65f0a9a1eb29d2c54d22814e8e1998292a7431acc8d4539f885a11229cec7230f6d4e6e1b6869911f715b448747ed8fda23ea9ccc1cd23254e5e3ee88b6a72b19dc33585baa7270db49adc56926b54e461b687c2a71f0c2c481535f8ada4d7a9c5c61327154e3625586d0a7170b0c0de83091f124da47ee538986a61c343d453658aa60d842ba83850f721f343e7866f26c94db61b0936ca70f) (q (ReplayFast.packedGroup 6 0x1e9414387bd053242648de8b50a1330e2c1ae90a3143615f435786ab019654240c091512a8a552c09f92ef04fe42649eb85baa5df0d741a382b7035a45d28dec38b2a461abc3558693069e46f48a8839706ba428c439887910a2201412181f9068e09fca909581015603f424c8b9ca37b548c1a792ef07160d74851857d2a461abc355869310a2090c0fc834704fe42648de873f13a216ecab9c7270c4e1e8a4e8c9fd2b1e27429ebc1af0e4e0af284cc27f0d5e1ddc97b4a1bab4e286c13d8d6f213255cc1a7839716a221cc832959aa13309eca4581470376117c0658b5127ae2ce250dd5a703120d7413d8a1a909b426441147eb81fa1fac42655a78312565c5bd8b5129ea548c1a7839710e61cfcac78b1eab4b04fc9b155a3a42a05b2ad0c49907b2120aacfc39120ce05d2ac7c85f10a206f4182958eab3b2faca928ca2ab372c0ca928bc0ab33021c30b81f6ab2f03645a85595866e08e4168559386ea05da47bc27d21110b5616a82d3038623daac4c23d066e0b52ab0c0e52ac156160d68121057955fe7d08f37058e3f32438d3a510e23342abdc2991719549606a837529c554160c48a1b870a522c0a3834708be081403980ea85330a645b38bd12a0a286cabf81892b0a5624a91834f072e21d483795252af55596ac99565194d564e18883051b0156465bd8b1f037a563e9a783370479563658f958b86222f32ac4c38b06ba428cac280c925ee1aac35786df0db61b84ac4827f0dde0d1c11082b8ab131ddc8a8835d2a4206bca2855878eee54848a855858c5a1e8c39380c90d56260c4bf9220ab071bf43d4558186ba19dc0d78234aaff55fc0c453d786d23c8c0fd93d710e555fe13d948b070a051c17a876b08be55f60398eaca9331ccc15d4a1ba932286ca82957d16cd3336617856f199954d660d856f183654d40bb557d869e098459c88ef16f60d9c1cb887520de55eea988bab024a53241df8555097243cc37e853d0f4e19342325565860e31caa4ccbd105322d9ca4c8188aab34194977553d877e11a2a4cc27b2916051ca4c54db857a51fe94b84f8999b536c6174a1da9b62fe250dd50517a20a645b38ccd04c251fc3ab86b327c2157429d9497235254cc91783892ab218b4480890920ca2264a9e8cd1291a1e8c3938a1b0dce549ca7e83ab07aa559c334942922e2559250dc6eb143a12e450d4cd18a9a197ca764ccd84c251fc3ab86b327c21574a4b91a92a6648bc1c495590c5a52343d186fd0e4e33346684a1d8dd612e450e95670c9616ea668ccd12a4e53f437583ab07aa25fca144cd189722eaa666d3a719a254f46669579904e55de265948eaaeb04ac0b6557386d20dac602557181aa30ea475c1db11d601cc22f52058b3a4812a82d50504d943f687e88eb00ee0602ab7c2f505e655b6302956b80ee3ab2a9eccbd19a254f45fc5569878253f2ab3c345067e4a02ab2c021032603a412e5563893e03faab0c0e3005154165e88b6705325412aafc27f0df5557697b8188aab70ae415d804d036928a61b38396944f289c51485baaa0b5414137555984fe1c5c89355578dfa1ca43d4950b8a962edaa82d5052a1555563d59553a9ae2432aa8d0ff04b948be3ac922eaa9f09f40145549a6a621e2a82d50504060d741c495490b46169434181af046a095405f80bd031215f40c092432a9715f40a28180aa931ad435b838913065532a82c6b507120954a8286870456176c15e81892a8b15f4aa455058d265514101835d2a0a553c0d785d5046a552c15e554f8d6a1adc1c4954caa0b09542619505031155361ae9089214609fc2dd5545869e5512a82c3890afa4bdc0c083ed2a09552e0c48047071215f48bd954982be0602aa2ca292692287214cc299171955062aa83bf299613ca9dad14706ea4ed214ccb670532551432683292a81551e053809f08cd5516326834f05fa0e6443a906f0f56550e2a68baaaa830d3c17e839910ea41bc3d386fd299254c2a78c76b29e1549ea7e800d008a43bc213429b8fd621ea14ccbd116ce0a6c14c952704cd54fe2178431041d54f60998174aa77082412e553987121dac3b29280aa4f1acc1a782fd27c20324299853b06520c6ca99839110ea41bca9384b908ca0efca98d5311799549e17e9526a503428c9408346aa6f0dac06b8118aa6b035c60d553386d60d9c60d5531a90e2edaa91c3692a4554bea4b8188a9b70daca6d552d80e60762a95c1bb03e954a603988a2aa4f0e6443a8bab2a4b41bc9d28b3885330a6436d950aaa470d9c6725521a2e216ec01180eaaa3f058c22f551d84fe0d1aa8dc0d502ed546668880d51879545e2d0859d0eed545662a914717d50a66a8582610dbe1b840c4835d0afa0e2c14c816328a20602a89c07711d5544606c80d71809543e6889147187954366888ca71b020da49d9550b81920622a84c0d913cd541e10280eaaa0b05842135451a3065144034918285330d7414c92b4aa07012c1ea55018dea16ea22ec45d098553fe034845e85370a6c5c654fd8852107c03790eea9f701b4883521ba5ee486c064423f866e08fa14dc329053553e61df8464a8c302941074dcb81ae15bc0bb429b869e0bf41cc887510f241bc474829b04d936fe97b945b01910a6e1c48bcb1b7e48cc14e829b179a4cc4a618bb69b7f4ef46e58c930986127c99886131b7e) (ReplayFast.packedGroup 6 0x56ecade835f2902563484795651796130c24f8fccab770984ac6c2392b7a572cac6836d073221cc832905d04f60d7c5a88bcd2a364d6cae6871b0e5a56ec58155cd84f60d7c15c81af16062f04a4583832b76454403985a91d59572eab2836d07321996439905d179a2dec3a186638ada1f0a2c9c6650b26198aae4c3310721571e33492c0ab8b1ca4ae1c125057952f61ae94bd056d55160788e26a51b53ec7c6521b84f60c6c94642398472486cade8bd106be1c8c19494890f6e14cc2ac93e12a8a570690687a2aa8b1c8c1af87b70a664f8435a853529120ca43409544ab670bd40a38188ab3b18b4213558b8d6e4442aa6c75b235a1eda90dcbd12b7a08e4a44954d24360622a1bc2bd0576177c1a094370d155536ade82390e460d7c3db85330a6a522419486730cce55164c1897f23ce1f243cd955f0bf216ea910c0c90d564882a9acc050d3a30eaa99c7cb0af21ddaa82c49f2805370e2558dc2a84f01c4034816ca807372c06b884c999b1294a0149d18e7e1f4212bcedd27923e3211cc23913a233345e78bd1063609ec1af81890702051ca45834704ae117a99dc56b20d532a6ace8c5493a3274411c8ccd267632a4a138bd106be0bf45e58bcd16722c7c1cc887910ee062447487e72a09548e84a912ca84f08e44e88ccd267632a45e8818907120d7c06492f70afa422435b86b5053a09fc3da87770d020524a13954caa0b184c17e857d093e4d54369864d0cb21a4c5d591110ab21cfc3dd86fd0f1132a66f18d831bc2377c65483670c2652544398879093e41944748dcb0da6536461f533b847233345e78bd107120d7c0c480c925ee1adc12a91512a8a1ddc13f871b057543f633f87ba91d70e2c2be936911d653d2666c9d104d9287624f80fc93a3274418d95b32a09274611c89d121fa2f4413082fd0d66525c9f095330a665424439887520ca225ca9a8a1d2b160d7ca6891550f722edc666864d016a15249cf50fd93a20bf4a9190fd17a208e499d8188ab7f0d0c11a550593a209eca8295bd06be2f440c48385028e03241a3845f0d565182adec239179d54164e8827b06ba541433d87b50e361cb4ade550586ba08e44e8827b2a0a378aadec1892b77051ca458383068e0bd4304820722e23ab24e8d5b313a1562e1b38de31bc23364a4b8307294230fcac3c8732b0341946e550fd97a20624a8480c90d2643f2a84d4a1167143f6439885116a243f459c54d18cf244ba99dc35d0716032497b90a30d561abc5e7867b0f6a1c6c396958693a32f345bd952304720c1c4e8839910e621440c48bd101920e2c34986ab0d5e1b6c99d835f0f6a428ca4dc98328294cee6898cd921fb07eca6849d1860e08e40c4835d073221cc5e89523071615f406492f721461aac35790fd0db61cfc7c6932d0f6a50544f3950913a14cb665481bd1a254c66349873f29e90a662b6933a847308e414c832905fa0d3c1b6839510e6417418d8bcd265a2dea14cc7a5050e0a6411c831b06522f4458f8b9d2b165604065951e9b7705740b6423984720d3c6dd827b29360db498c55b986d6372aa4dcdbb047256bc581949b17a156be1a7908a9b7736ec1a795a70f4a0a1c14c8bd11b762e74262834f16f62f2c25895af163d56de8808522ab6b05341ef8522943b2fe42b78a1cab0354cc1a78b7b173a2c0c06b95809b7708e41a795b506da36ec13d9319872e0e04439906520ba4c6458185712617529c9858174a63321cc82e9318a48714d429e846c9b7756d41b68239069e0e5c439887520ba41bc6dd818906da0d3c1cb887320ba2dec9928bc1070e4544065856d0f864c8c39f8bcd24862e74ac0cb1f09325602ad2c12504fa5692adad5b30471562e043849901fe201443c958b073156cea978bd0ab631d643e655af810e0d9c18295811c42032cad6c16108be0622ad5c1972a9d54c61b69530ab5309ec0c493198702051c17a856d26313ee62218fb8943714cc9bf4239943608e41a795a7a0b22f2a6ddc6fd2aae1ea45e6852726462dea50dca1b17a108e65a88239143636eaacbc207068d54361ae81af0e4e0ae26ddc369069e0e5c439906520ba2f44a8695111b75543613d8383028e543417a423984722d42a8dc5712a3508e611c8a1b17a2564683e8b38ab030c1404383912ae30a6c07f553192022434a4f88ceaa431cfc9f952438c5a1e7a11cc239031136ee8408b02847308e45a84db5828a490a11cc0d916a2548c1a78f2310e621d48378239024a2deca989557163e563c651c73f0f3908e67918879108221d4837887320ba0d7450d834f2a4208e4aab958505760af41a081991b7655c45bd9325194606f46da5571a2a205240b6954b80d2025a6dacdb519460c14aa54dbb9b0a36ec6558305037a552e04381f08473286c11c8bd0aa433c8c43a906f10e64174a91834f0f4a0a1c14c82390c5a555c3cf950d8e7e1aa43e042399e4621cc42f88512a460d3cab28edd02f64f247968f8d2a4208e4a868b7b0e865642a90c87520de21cc82e87c51fce1f0429386df059a1ea47f0877f1b0152c64298244a5df566c5a851bdaae2343a50dca1b04d942660b382bc9437286c3499099031209eca4581470376117c0658b5106d20914a588f22a133565c5a88a1b21321a4ca918f2310e6214412181fb167142661ae909904f6541284cc1891436)))) (q (q (ReplayFast.packedGroup 6 0x188436f92c10b7502463be807f050e3ae475b960101221e4475e41c590024194581951b17a100de0c182390bc60ad40da800f001a010c1ce801505424a5c0c880e7006e18641349511038a1d7c75686050ed61f2a3afc2f30eca53c439986ab226614e429984f48c3300dc2f18239036a003c00680e700860e7415083572a2207143af86191d591d7e11c916305e6053c37787710c33169c0e9c20f068d07160e28ead03a61d7c3d041c585e61e4476b8ec7163e07940f18df8806f178c11c81b5001e0034073804300920e748838269006e0714a888b510c322decb008ed91be63b040f38b1e8c331b7c89987cb0af23ad20e2c26919522d44a888b7b037a3b0465586e91bed00de11c85e3036a010c024800f001a039c0159297220e09a436186190dce1b945a8951116f632acb0081c5037a3b647288ed3006e3b5230cc77d220e09a43618b512a222dec6fa96011db63b647288df31da63b042df85ef0802186422190be9beb09a43748df51ca23b54b01c0f71be5580658f8df7837a3b240f78df09beb441c13486e908d254446558b1f03c606f46f28df71bea10fc6ba4cab9c9e3b1407b8df0995332ac6398beb0e6e32a465355fb8afa42526bec5f91af957a624995e781b203f2aecc6090f354e2e3a29335899644c62b591309a03077c7344c3b8ada4cd2617c371023128860a5939893a34bdc064857d0c02548a11cd5b1064a08e24d7c5ab0b621ae211cc25f03062c7c11c960113ce0d741bf8265290226bcafd95f7144230ec61789d118792886b00837f04720d74a40826513ce26bcafd95f7144203545e58bcd0c2603b4261849f1dd128866878d111a02274630984ab01da54442618ee8935f08e4b0089e706fe09944e889af1362301461d95352bce57dc9c58c3c93a30b0caed823913ce2744afb8a2101aa06f4af495d91bb957a60de8bcd0612184c7c44a2186ba52046878d111a020c2430984ab09863f1a4f3c35d0e5a1a043da49d184720d7439193e92bd21edc0cb85332bce279c51080d5037a04cc4e85601960609945a88bd106ea57445e555fbabd2065c13d89fd2bcd57be2ff8630abd30d74391948904560ae2af3c35d0e465224340866f04560ae413f87a30b7617ec3ce51b38ae20de413d82f322c61cfc09591b2abcb17ecaf48772a8ef148c036947698471d0483042398472308c5c6557b8c421e82ab1c4d90ea61c5caaf551f82c2148a611c39d184553fe87f94f4a56b0954a8f4c23984656c2915c0d72ac5308e12f8c22a2c709ec1784eb380d653fa6d0c7330571362e8b186311afb17ec3e84ca98e864182611c239195235f41d0831b19e248ac88393c91aca01dc1948da521ca36843a28d8b184603540998eb29b1733c46b2836f037623ac83c8da69afb32a418d8ca9179e08e41438d7d074233c46b2836f037a05ac70f80871b16579cabd4d7d995208e41d08c80995356c41328d7d032657ec13d8ca92bde4ad417a86091d5a0074039806d2bc957fe6f78df303d637e2af2c27b06ba57fcaf28631035e175415c55e584f60d74acb95e4abff09ec1ae95972bca57e41a391bd2a3208843098e451fc207a47bd55e584f6579295ad5fb04f64ad2abec6092af932a613d81bb04ca0d7462a8ca52bfe1cdc5f583752bea32ac8a48ca91046214c11e81f9068d57fe0dd95ff19564bdc06490ff1222117aaffc3772bcd57ee6be95b104ca07549b493d529f64f242ff95ef2bf657f6a8895f8abf71f2caf955f99bfa3bf40f78edc9afb57e46be5545aa8a3a02afcc27b05e24ad61ae815f256a0adaac4c1bd1f1935f658f8d7d2bde2decac48b50abef18c48b185fb0f95576618495dcab1306f47c683092a3257624e8c37102e2208c410885310c20914ac4869313a157b6afb8ce4abd7137429f4d7dabde56c41328b1f2bf24fa46be8d0f19ca34246028371026615ac0ba8823100a03b4a88849f1dba57ac7684d7d9f564fa40de8d7f183635f406a95251046201407695ed1db957e65a88fab037a57da8d8c56b06f24c9409991b0abef35fc60d8d852beb0dd4ae855f398aa32946398beb19560dbcae855f186ee4d6aaf7c1832b6157b624f95eb83c603faaf4c5a10c610a7e14f8346ab233e3470f81e91ea541e6354856d2b2241e43e355e7ab2241e414c55e5aa1a52daaf1c27b0eb60bcaaf0c6930f9d56c611c8b8ca9630354a8d869b2962208a9a3c0d506e24d1c6f095b12bbf208c429869d048956c606a952502ee376c2ae95b0abbb03b4760534786e20c240bc8ddb0af21f343e7873f0d264d1c9a755dba6d24f543e555d981da3b42aebc06d2509575603688a2a51b4a3471355d387de187a11cc38f0471574634d951b20be4f12ae5c75b25ed56f61c39088ab231aa4ac855a98ec2569e0ad82f4a1cb4f54872910700ee148aac8c0d904894cb69968d82ab1b0d3c3d455658eda1f42a84c84b1045199609581748473563411c956505fa0c6c194836d0cca5422ab2c2392b1a5594ae595a6aacb563411c95912b960db41cb887320ba56a4ade958d2b9a2eac59c80b5018a3a04ab287232912573e37287a2ab9b0d7ca685591ab1a564411c55cb869a2ce2ac8d59116a15636ae595bd2b1a56ec11c908f06da2dec58f8bcb292a21cc82e935eab9756f4ac6826d2b7719eca44558dab1a08e418d95caab1b) (q (ReplayFast.packedGroup 6 0x5e65818037010a26c4391872d13fa05e435b949a82f300dc1be91332c4615e412e80cb16f62f34b1c8179178127f61be85b10b4e1ad4a99922c936300dc042837d06be08e4a4487b5279a44bc3968533231644cc3e686b50d6e149451389b12c1a27f26ddc037010a0d7cb1792110f6e08e4042835f006e0df4b17963d03061c8c38d90a3068e0934125824922661f2c2bc87772366004400681211b7546ce303963d2c36057c08d807d236548461be8533242244cab21c1832c1559060118015018158fe2b8837902e9055e0c18157160537761af872f0aae1eea61ecddd187958f60b39610ac7700fc926508186f24202b1ccb1f16f60c245e6563782ce517c15e563584c600da093c3cb024e43cab09c55508da14f427d4db9893e36e2b08d61b00860ada6eed60d1bb9555e2d48630aa7701dc12e4085979e0214ad851b38b561804a9d8028810b060c0424e1f83ca387a70dd2110191021604281888123035c77d4085806e098c042831906ae0e0413d8b031c362f348d9914901222f2c32b8b1f1782184c2b580d7093e1b5412688e522c641940958172a36708e45e68037070209ec5e88b3923664c2c1aa82511202584499896129c3700dc1c0827b0472386cb1a8037070208e4aab8b38ac6b578cb19c251235158c61ee8426a8c30d9c1c847a784261e9a042d5b12c6200dc1ab832506fa098c0c18085179e0244b058b7b1796195c5e68b1f0612184c7f28fe10ba657da16ad5f703a717642ea82bc810b2f3cb0593e901222dec5818355006e08dc1b89609103e2084423906f10c22f2c5e08657163e04cc042808703a61e7416a946083a71bf40e942d58e7e09c416a5631ab62060c01b826316062decb048823100a48ac5e5562f830600dc131960bac162c0a991c36d0ada0e5482a9322ac5b0d3c82c4c2f8ade035c24f8c2eac5716bc2d38776ac53134cb13c3bf21e536e624c8db8ac4b176c3445623a7c21f2c2bc86090eed576631095d8ac43035c830561fa0fe1f12b0ec5790fa10b3e9b782ceac370adca9f81b4ac3301a48bb56178e961f1ab0ac27b0e4e1c5ca605613857604945db561186aa09ec01b86fd179a25fc5e88983160646cc98581cf12024e9499887a717562edc32687310e3a16ec10592c0aaaf0d5413d955712024c2c5e848fb8d32127c47d560f89a615541df84f2ac1b035c24f884d2c11582e5e88157a1062f2a0a8c15702a200a2b04c3711b95581e0238049057958161af939c98ff155463f518ba3162ce2970c0a525c100dead88325006d58062ac912f0cda2742afcc6ef0c721cca98ed31d0a0d578626d853eab8f0d341cb55a9a2ae1ccaad3c3832b514c2e2b8837920ca417498553b7870a4edaa9fc2b70bc60aeaa8ac2c71bcd535613d94d486730ce4a8d550f8d2644caa85ccab1afd52e60fd8caaa8d3124ca74546185720d1c0cc81f904310ce64128338a6030ae42ef955aa17f02d432f821aa0f354fc1a34e7f80fe03fa111d30101f100dead8823904d200dc111835f0f6e14cc3da90bf044600dc1af87b50ce608e459c87b70ab22eac05a80c516a22f443728b1f2ab609ec5bd81bd20f21e6c5e68743061239fa83cc3770e7e41e29efc5590cf21eea8cfcd0f2106301285fc6db2265088e11195b09db706ec1794ed382b6458a111c357179e08e459c835516a207ec01b8ed317a20dfc0c18b032a22451c9da83751952207c34987db108a44cc13894b50a6614ec15c82bb068e2eac94b9469044611b2769cb5106ee08e459c81fb03062c0ca8d882310a6384a767c36d072d0a661bb82989d9707ec10b4ebd8eb60bd275ac56721be22bc243852f0a153aa631687a29c370ae415d8121254e1e8a01bc0372b61384e1bb80d927bd380e13d95a69bef0d549d3919f29691f662bd815b030100de0c1803706ae02445a887d9160607ec06a8bcb19571a749da4ca986ea4194428817704861574af047d9a9a254445818bab228e124c05a884c8ebf1d1426581330a15074e3d687292a1507163ec808c812308e459c4037847209a40c181c5006e0d5c048827b056e04941bd823902be458c17a876b0eca1d6c7568733002e167c0e941c581220dec5a88b1f18820714a88803706ae09ec15b812502ce057c8b182f50376064c7d486090dde3ab400e8ca919561d7c39994b70f2252e43754ca989161ba46548425097249ea620c37506ee3102048c0ed012137d6a30834699571a4c1228b0310aa2f44412951a995303fc0438b9c8ebf176c2ea86ea8c0b384c70181eb1c3502460488037047254445a88b7b163e18140ea85ff29f657e2302c1bd0c0a3b0475b8e4f1be20c240f581611d923aa437282cb1d963b3c10a879119ad02460c18239006e0d5c1ce809104f60adc09080c1002e057c8b1928505e902461ce80ab006e544404895db01da2d445bd88d70ebe4fa497748d79046201407c8605163d1d7ea8a950f037a0c2476046198d5e1f2a050c6ab2b8d02461ab80372a2208e406280ab16a22dec1b781c501fa03e4050800f002a0034009812101ce441c15b8605068a09fc0488ca8814302ac11c8b5116f60dbc0e280f901fa03148cb80c1002e008401180a1220e18146548717012118160de8ec103d23ada048c07f050e1df43938091005e1814b008ed91d8207b42f785c50806235c30f46058dca) (ReplayFast.packedGroup 6 0x3c4079890f0d2609740dd91e31952241c41f81f30c1e1e82654c18f22b52116422884b20ba2424a53915b0e7e063a620c2630d4130fe02181b68d4f32e41878cd68d4b0de46e546a183061a8403480370d4a35546898ddf187e0354afa8de32292376ca928823100a214c915914b061e078c6f082410d2646a2352c6a100d20dec687835316a22f2c58195f517a21a9c3528bcc8d4f2d448a4959b1046214c4028b032a221a9c3ad91a904e21a4c12080ed1952207c411885910a609040dd82f702c21e746f986fd188109160f18241848a0cd41204d518e0e184c7f48fe10baa57da6a7c761029e13f47d485229a1f00dc66d8d511826035468786a51aa6353c8a5c0ed1dad353e01b91491a9e54944118853100a0dd406a91a90d260914654c1e324551a9e3ad956f23511a968a3849f0d3a208c474909c8d432f3c132806906f6060c034803716ce2d444c0897d167254445818353033607ec1ba86a517a24524654959b108a207c41193b5042e08643ed88530d421a9c05880ad0cb609dc13a914b04791a961ba81fb03360d4ca8d881f1046211c3ed8853042e086413b827528ea08f405880ad0cb61944352914b837e4e5a768c4b92a7918f60f48eba84af589c29e914a831f1bf43ce409d96ce0c3c5e64069963e2f3c5bd8069006e3b441b182111086095c11b834906760cf413091cf045e089c6968273171a2f2c1b3839510e621d483793bd1d023f947ae8817006a027405d863d0ffe063a8d9c4c51ed5467e3928715144d462e021816ca30f175439d425780d200dc768836310860cec19e8b5116f606f48e782571d013cb639287a29dd31b7c064425784ae03c49464ed1873e01a270dc57b0292134c39f85209b070dc4a67406980d22c7a46bc7570c6501a601b80691086062446b8d7f171a2dec1c38367292a21cc82e8bd1264a2f040a491511e5a093c7c682cd0cc535fe1c38e1b01924bdc12a86f708be345609f828498370dcc9af406980d22f3a430c5fb0ef501a646b837d04c601a460d818316f634b4139960b1fd22c0c3838371179a4fa45e09609026620844308ca305a5235e5bd8b51037a235c01b88431f1a210c0ea91070bfe167400681b71eba4a34684c1ed1fc13366028929e91af2f3c5bd88d700d2306c0c182691a5a3fa43838cd9037a095c6c18f8c99b31c1c01b8cb31a22066c3d193071eb9235e5bd806919b2060c46b8d7f0e0e09cc1ce82651a2a576c68481bd2a225772684cd11180a4fa41b8879d1a121cfc710c1330ad60b4c9b781749a2b34540de928d1f1a01fc0ea93c9286d34568cf8d149b075464aec81d49aff09941ce8183006e336c0de8c1301aa343caed95dc99b301a446b8fe89883077c14948d7806e0c04184818319b6304c6a9836f037a0354132839d1aa2343c9f48d4f2bbe5492034cb1f16f600dc034931711ae310466c4d658722425c1494cd9806e210c6bf8d2c988334b41808c411aca3362620c6fd04c634b41808273006e0d4cb218c4116722c0c0cd83711b960a4c42d88209aff2ce46b2c19b1eb9235e58f8c1b006e2dec46b958916a134b601b8b66983700dca4d8b7a80d301a40c48c1b163e2f3c01b8843070e080c1308c4116ce0d4c1a386f325d604240088f2d251e3d746c18f8d1a5a36146bf90591ac9360e479824f1aaf09447e18edd08fe3f9a696c2cd03c23fac7f087910baa1cd2620c3871c3615f406492eb021209540c04c1b963e00dc03488d7006e210c5a8958916f5235e9ea81d50bfe16a42ce87a10e69210e4218d2306163592421c301060a34b2034c25f03060e740348b1f03f2099462095db1086235c689484383f209945a8884318360354a85484383f2099407681bd06de355c1a983011d82210c06a95349aaf06f401b8c1301aa3b42620d18b2bda2d4462081bd16060354687823d06a609cc97c4069873a09949088069046a2c7c2ed80371aae576c85183470de60414975810d02121cec00f802700220064073922d2a2205b4299809709ea3884b139435010a3b5477481e51d89355e01b95ed241a441c5a881bd2366035468783011d820d1c073801f25d5343e01b8d572bea3542034cb1f242202ac01b94b11a1e461c03448d7806e35546c1932d187e377c139934680d301a4aed88d716f606f4ac848d780d2576c055803702ce00fc04b834725d6043400f80c32c4e1a445bd93e92a22235c9774d0f99ca3014b068d0ea9e71c942dd54b180324bac8e74069abe657b45a894b1037a4f248c380692b2152c601b95ed16a206f4906910723660354760949b86022d9a906c03700324832a1bc5ff2bf9484601b928f002248369758346a367304c1808f8ca317344c6f183771a264cb46f18c3f2962377a710c16708de13d26e4c0210026030a388c53b08cd1c3e0248047056d165638885950e1d36ee7398e2101e23b526dcc36d26bd30f61a68218944f1ad4a7949fd869a08724d8c3670e8615b49ed8398806f56c41928036884745dc03a8069084508e67738e8d01e238ca0bcc2bb009a0ae2042c49f0926372201bc03706fa02141af82392c5e05e413d92110f6e1cb4126916305e6057ca9c80152c3505e6042835f2c5e45540c19635047236ec0cb8271068a09fc4d881790f6e58dc2998559226650dc8c584c3241a048488d87a3085236e48c48c3d1b01))) (q (ReplayFast.packedGroup 6 0x46da67cc4af095233e2aedc4a9190d4d3e1b7934ea7fb15941b593fcaae30aec3779499aa7e5262ab7c8a50b112a1e1a6834f150d5516ab88398aa33157c28355118b6a16ac3bb55018032003409454f38e2a53caa20c36d20fe4d6a95ac38b2c01343e2ab8d0e990332040c051a7a52e4ee48d38468a30b155c8a287b6a1eb0b9412650bb8ba6176c3cd4dd58ba642ea6aac34f20d5352e6a58dd51aa9352e3838d4a9dff0d3c99d4da5aade57fc2dd4c8182120d1a421c25923090b9e4218c7318ce0bfc640410985ce04226bfcea301e23bfa66bd5451db9020e038808302b91de60078cd683e7003c00680e882af1764afb406982ae01a40f992b504d907ce1d08068810b4254a80853e80d335fc0f98157010a089c115877904da01a40c44779806e0dfcb2493cd0f6a14cc2ab85e30ef21f32042d0f5010a062204ec30b061e3692042d0f5163e07cc0ab837f04be5924a40809d0f9a1f2c29993cd2a22514c26180852cce476cb31409da1ea055c1bf81f3163e5924a40825f013a576cb3551bd83ba3daa04ec157163e07ccb24876b1afe43d412f94811a5a51040768037013a3b048de95190c263f3aaffd1710046039aa20cb1f006e3ab400b800d00da01cc06194410c7a54641878c1301aa336a31ed5ff03de18f2a20ced9237a54643098e7701e2388a76cceb91db207b4aff50f583e6055c0c1826d00d343d40344ec19d823ae40f08ed89aff055cb32826d1afe4ad695a81888de7064437992d9a5b2178ca20555d8bc21cea95ad2b5019135fe0ab96652aba055cb32826d03e61d6c0c48069806e01a41b08d7eaccb0e840c181f306b2055c1bf8b1f006e5924b3296692cda08ac11081b70f6a0044389966f850a0d1ab36c15703e60dfc58f96490306599412f95db290259ae076966b2a22130c0429662acd707ccb2494812ccd59a6340871f0f69599ea8884c3010a3b52b32d48102ae097c3ad91a9235a4f34a8880ed098602148ed822b1daa598e7b581dd1d89598621284c4acbf4c5c9dc87b283e707cc1375601a1465802696c37f06b657dc2ea85d30f6907ce1d08b3902ae09a41bf81f306b634b43e587cd049614cc9e687b72146598c1a34d2d963e060cb2f815704d234b40cd803703e60d6cb25837f0e7e59943e7825516062dec1809660accb055c2bc965f163e060c5818bc116f638861b8830104e63882b2fc3a102ae09a40f9835b06fe597c40891ad04a24f343db82f32146598e2ed86f31306289ab2fcb3902ae09a401b837f2cbe1f3c12a8b6702ae1d6c01b81f306b62c7cb25818303362c0c04e966181ae3ae2b2fc1570eb600dc0f9835b163e592c1bf8533279a1edc2ed95f717962d9c5e6809d0336184c7ab4109821259720f9c1f304dd597637b8284acb709cc1b88e2083e707cc58f560b8ada0364b05423f837a0c2411f934eacb3155c2795657a0fe4c92b2ac72925851a9e09986a682af2f4401b815716cd20de41b81ca82af2f2c0ab93971719594e0b587a09c6b078471a413986e604e2a8dc3772a355946867932cac9f15ec8e241f3874207cab26d3172772469c2e5930d2c25352e3828d4aac974c5c9dc87b4ac9307cc58f564786b64d1ab22c34b052907f60fe80ad0439590e1a5834d197158e61a58396ac6f0d3c3d5561f8ea6587ab1ac75309b21472b17c7530eba4e52b0fc75d2851585e26583b509c558360fd83510fb5582e354932cabfb0d4c3d651c98b524722af9c81f10b20a52af6d06f2779456e065915a9db7207c41187db10a609c476d823ca9030d84a4055df84e60d9ca30942105a157761b087130f6d57668339460ab630d841a3559b814e54962aa846d2a4a11aa90ec5e12439562605e8234aadf008400d80e6aacb1d143c5553d814e10d2a85c38b2146542c3dc5535803e006407555338eb24712a92c3bf0989542e33789d0a99f0b7c27b4dd58e163752a58c5db08d9526e3b691c4a8eb0444148547184e60a4a920c36d2c3d444e3d092410f45186e889861aa86f007c00880c2827b0d2c96241398ad2585a001c13d000604e29e4c1470ab215ec26991c50ede14fc2179144a7631c8484f4d6584e60bfc6b25397869641629b7c7610f414d1e2ab9470a65b10b42498486a5f303ac0c052ef807e030a970c28105e94b161b6929f861a0e52946c6790f654a2e24f8480a4730d9c1b68d84a297419482e9081278a032c8a549e1a0ca2782908cddb23cd48361d583af2c824ec28fdc45309e5376e2ac8ddaa2fb1c843ce515b82561cfc34990a6a2971a4c12e50f5819237ce12a8de3828e117a306c7750c19377e37787729bb719fc6a8c71f0f651c261c295648dff156489787b70cda19fc945459b8dfe1c242cd4d138e421e8a687c7210f65335e00680ea8fb30e0c3ec4cd5808e48e48fd4ca98dde503c3b94c41a0ce360a4f0c8732941277e39f91ae908b0da4a50483f89ae1354142425984b24b82353c3730e9645f499246a18bb643d20f9c18303e507e6141871522f107ce5e78c410d4201a41bd803704be0e7c0f986a71a5a25fc4c18bcb03f24b145e646a799aa32e44ef89e103f21a9c6a88cd683f31d6c8d4824b068e0a0c513879d0baa1e820f9c069160634b41a98bcb16722f4432b92c5033615c41bc8bcd108a086c10c81f903e64204830881f0e7e41bc65441f38196) (q (ReplayFast.packedGroup 6 0x412c7f28f7d1ffe0a2c01e8317258d324e6438c95192612b4b8ac4c720515c4e3c885d32d7a2c92b88c55123961642b5ec35b0f695ade2a79074aa430cac75454558ac60d3c1b685871182230c466905d20de21f49c887a9072a1cfc37e82fd0f3d4b0e1a7949d2926230c466906f10fa56343c08394a15309ec18d92c291eb23d4ac6507f89361a6482988b38da223a446346658a4e5adcb5e8543147e51543328a391166292c1b690a9148e1c8484f8a31069a5be4522907f05fa5c44326839710e621e482e88e92722548436a5711a0fe5af42a18a3f0cca28e46ee8a35061628ba83fd6bd2d6e150c51f90a9148e1c8484f8a310cca28e4b7c907f14895be633c8d0ea0ff0d34459907ea58b0d2c962507f94960db483f935e9167150c51f96bd123e248cb5b88b3242242a452352119a1e4bdc3369210a153199451c90a9245b0e641888a2ea1535154b8648b38cca28e4516836b28aa5af44598361146232eeb8695c691675af42a087b70cca28e4516836b28aa150c51f96bd0e5e1c8451a8a4706960c34b8683948ccb51542a18a3f123e248cb5e96b70a52149c2a0852b06b6591cb7f8a470cca292c1bf93cd290245543db92b50cda28c451a86fd0e3228b49168579148232ec3e5873f29e228dc0998303116532ee48f89230d26289c51981fb01c20dd442b4665ad7a150c51f9647148e42a426996f90e7e1d0c51b8665145a056c65d4665ad7a5adcb8790a9148a1a64b7c873f28aa149c2959387122e434424083d70cca148ab7cd6bd2d6e5c3c52290ab12322294b5e96b72e1e5be452250a9ad7a150c51f9647148e5adcb878a4528aa149c52087412e0a42a2b87c35b29a15c36ab7887aae170e243e548f983363daa459c78b0a1622cc47c5709861a5b0ab83c5fd07c94b162c4913925895c1688b8588a7bb0db49ee54558a8628fc48f89232d7a5adc2a0848b2e0a126c24a8a45147619e41df969d08d2162c29e8431228a13ec84f9454ae0b5c142458543147e5adc24d8495148a28ec1df8623083d5c162458543147e247c49196bd2d6e150424d8495148a28ec33c9401077e11a42c597050c064514877909f2dad5c1633c846929a20d84b6b90ef0bfa1baab81c34b061a5102b80c66d25815bfe33f872b0f755bf61bc935aadf70d2c94f534181c24d02b7cc49b0b11199648c882506f2158c33256f78abe161276cc0e1195518f631e8ed8adeb0ddca4955e3863a578a3afc56b0ebd59a61b09668a9bb082ca6e55438a8e550aa05c03928155bce0178f6a858b215416253af86a24eba281c3790a0551ae2a3946aade30f1c08f8028addf0dcc66f51238ac6448c2c24c85990a31b48d88be4addb0db41b4836719d14fe6b59968727f238a2ad4c55b2b515bae15c924b056d5ba61aa87a8adcf053c903547f824a1ca4a3f95c4adcb158c2b28bf0a89350eca248428aa6354c49d256e3a74a2cbab70c6070ef5571619495c4a553046c95456df92e6265c382898eadbb158c2b2855f18715b6e2f083d4ac930354b2456d98ac615945324a95952a2942ac9c0d52b255b5e00b800d01813e267c48586aa07118ca8156d5a1fe1472b69c1ed03be3e72106c20d0c955b462b1913cad9f14f429b84f6ad9b0d7c3dd5343a6862462b65d4910b0d5b262b19390ad8f0d0419d82b8ad8b158c1b6913cad871624b60d13907315afe1b688e2ad7b151c52456bb895212bc5cb411f89ae047ab5cc4d702b95ade2a28a3cad6b4b5c1148468ad675acc7f983f520115ace1fd84011fd95ac61a78ece95a32b642508ad0a553136c95447f58fea04daaedc14f22c529be53795db14d95a662ea85d905712b3eb4c8acead5f175c1e956ada0ce571ab55c34d16795aa61b69552ad4f432c3d456a59e563f5c1668f86ad4715142a18ba6ad431d0c5bc569f86be50543dd54938ac6524ab4ec55908c957ae13e95eaa87b1684a1e569b8ce619e41ea55eb84fe57aa1f3c56507cd5a662508ad4823f09f408f45df8bbe4bf2954c27d255150c62ce9430843f159410f8172aceb0dac1cb4a95951a360c54a42a9855259d2b4bc5470a8a2ec2b4ac34122f15a4e94b84f5056a13cab48c00f001a039a6c4c4a91b115a3e15e82bb06ba06d2b46c4d90ec61482b45c5470a862ef27dccfb91f9135861848d60a89351241ea5689978a360c5bf5687a006407c1fd8e32ad0b17741e655038bba540ab31c34106760afab00d6012cc62fbc1838be2ad0704840295681869a0d3c59f54f780de41a602180969f1320740ba4f578aca087c0ba4f4d945a3d1e05a8afc9c470dac8344e0ba9e21f42702c0432a950a9615294f68c0b382c7118e0503c207b43024e239c1607bc0f286049c0b38140f38f469c17382c71181dd03d21812711cf8903be388a705cf571e9a078c705567f82f605b2537c4af094229ba704d67f1c1207840f68e189c1338240f38f4aacff3db471d81df1f4559f62f08732acf705ac15e567984fa046c08740738292147a038c07100e6458a4f1c34d069e278ab3bccef1b06337ab3ad0f9055613e2b39c4af1b65553e851954f068d59c62d4859d0e6536860c881971b41554e1a795532b1959b630b878e9b4316dc2d28da0acd7521c1a78806accf15941b596658b0e20740bb566386220c1460e564986ea50bab00cbe5184a0c2460c55ff8be6) (ReplayFast.packedGroup 6 0x496c926846f1f32407480c806b0b8e0a2c79981a5058e0c523eac3ef0c9e1a5c968804107a634e43c8925b203a401ca3f828b0932299a34bc6971a711c06a3c8f688d2f496c9268f9903ba071c7b4464f87de01042fd929d2052237c23990408be34a8c81445959dde11fc81743b788d614f49b84317808217ec235933f0fc610bc3a99170838f08a494b4041874620b480987951fb21e4482285d90c4e0c5c02083a30bf6175c7fd83b710521afc3be8f73007a09b411b92fb038e0b0c63a43b78bb2189c2eb831700823fec137821122ba3dca1d1c5d71ff638fc3ca862b03863f6402085d90f2200c41fa877d1ee6411497d82c31a9901062ec87951ede1e442e985d700823fec1d18d39076e17642de85fb1ee6411481f818b03ba00f414586550c9e195c7d581ab24a65754414882f20821d8444488ff077a404c38085f10fa901063ca862b0bb216547b78fd91ee6077434b8041249a3eaa34bc5d70f223fec82284e11e3916563c887950d2e1df42eb85d90b7a1652416c62b25211c0e01e81aa8b2b3dcc7fd90451fb200f41458595105a06aa34bc3170c4e084413741c3862e18ac5c281c3076e174c3158697191a59a46ed8c4f0e06321a34bc7950c56174c1db81c319961a5c69e96691bb632dc69a87038cb240fa34bd4891745070e1db83170bae174c31385d90c5616f43ca87910bf6333c5018a050386318469783051a39070e50285fb0f221e5431585d90c4e174c2eb8317076e333c501834f0b7a1cfc506830b03863efc7f48fe51eba0db41d187030caa193c0c59385259221cc440905d0faa1a5c3e04a0d98de0bfc7df8fe51eba195432b946c838728141db85fb0f221e5431585d90c4e174c2eb8317199e280c2de830b1f7e3fa47f28f5d07461c0c32a864f03164b2444087d5141e3e340e18a0d09fe3312507d52911e6355c9ea4a0d83be17dc71388ff1f8528161db85fb0f221e5431585d90c4e174c2eb8317199e280c39f87610eb628145068ccb191d283639f87910f2a16f431585d90ba6175c1db85fb0c4e0c5c6678a030ec21d6c502834f06da34dc6448a0d141e0c2c9c28fbf1fd23f947ae88730e061954327905d25921f0444086970fa934de2fd87910f2a18ac2ec86270ba6175c18b83b7199e280c39f8ae2940b34fc5718d369407349c6b6875b0b3e16f45018d9121661a647c0828b209d280e6c88a0514063efc7f48fe51eba1c0c32a864f259222043ea86970d723f9a6b6cc7d1a4e357c1808fd8999f333c5c24d2f9f7e3f947ae86550cae00f48b04ccf999e2c5c1828fd8999f40fc32b8b3116e609eca864cc5998a1d843ad8db6998b35b43ac8d7095c70db42b493db2d610ede313862b173e175c7fd83b71a722b8c3c887950bb2189c18b85fb198a09ecb639232998b3dcc7b781dd18eb57547d543b7998a0edc69c87910bb218ac3138ccf1c7e0fd46978c751a9b404c90a88f31a873d0c1638faa9a5f1df4161904525f63dca667c7910f2a176484c8ae2998b17643138ae32b8a2ee2571c62715c62da264ec56326864e42571c7910f2a17642eb8ae3193a13e40b38f6e993b189c5904ae38f221e5431585d90c4e174c2eb8317198a2b8c6678d2f193934e63ca8fd8999f1e443ca862b0bb2189c2e985d7062e33145718ccf1b3234be3869044999f1e54665c30b1fb13316a448d0f2cd2376c6658d951a5e33146c68c831b320ed40cd8f6099972e7c5908ccb061634e47fd4ccb9f763d5469c819b199e0ed46654d399a9a0ed46a14ae586760cf490a83eb05e12b8e3138bd4862f2b8c31387910ba60c5cb5e8bd4862f0c5c7da87910f2a18ac31385d315c634e4b5e818715ca12b47e843179f6a1e443ca862b0bb2189c2e9831715c634e4b5e818715ca12b48d981e91c7e4264822828b15593ed60c38fb49fff13148144fb58c4e1e443ca862b0ba62b8c69c84b11f6a3f462628fcc9f6b1e4431585d90ba62b8c3138d39096246cc3c887950c5617642e98ae30c4e0c5c69c808709620774b8d8fff218e0a2c2638e4b1fa23ed2b8dd0991c7d3ffe3c885d32d7a2b8c5b64d39ad7a2e8a652c5650b0e445ca534c939ed638cc0f48fc495c73ffcb8d8ae30bae3fec1da87910f2a1764313831719263dbc84c8d431fb23dcc0ee819b194a3eaa571c7910f2a18ac2ec8627062e324cb8d8f6f15c642643868d3895c71e4431586271926061c5718fff098e36c4812571b862e17643ca971b1edd5c8629e853709e55c6e64986272e362ee2b8fc57326a15c762a7925909e536c66d88acd09422b4a6d8c4af095236c2571c06915c55c6e2eb879102ce13e2b8cd6d724b95c5e1b996cb8ac65b2ab8ac55509e55c4e25684b31595431e7b5903105163f32825c3eb0ec223ca7b7cfd91ede3dca649cc931fff0c5c2ec87951fb23dcc0f481dd1c7e3eac7e8c5d70ba6189c315963b08d2061c2624c93862e17643ca8c930caa195c7ec8f7303ba3eac6528f6f83d238fa652c06d250a097c5994c93862e174c2ec87950bf63dbc7e88c9303ba38fc7d2806d11464a141cf90f499273dbc0f48fd0862f1e443ca862b0bb2189c2e985d72e26324c2de877d086e3fec8228ca51ff61c347ec8f73071e00f418b81a8994b3dcc8228fd9007a4b1c86383bc9927061c7ff8c8b1926329425097149fff324c32a838f0efa))))) (q (q (q (ReplayFast.packedGroup 6 0x161c1bc95811181259e1d683ab135524d6788896703ea259449a893b1312060c49189ad128212cc4f7ca0311fe254412f894c93a725744cf932512f524d60fa817f075a0eac3168425083e24d403f848b0a8e25941318183135a161c460906513a62504131895113b703541ba811893a724948a38928938b230c837938893830c2c1cc49ab8916126c20f862d131107d60fa817f130625ec2a3855f135621ec45285849357251c1a789ab136b0c14a3049ad8aba158c2b2855f13dd26ae4ae96b1069e267cae59675128120f61c295e283eb20f46db893b03ea267a49dc17f130507d60fa893b05fe0c144e0493b8ac6151c1b3834f075a0ebc1d583b128c24de4439887b0c9a419482e88a52722161c39f848b0a3a46bc29185330256119482889aa83eb158c2a3834f065207d4ac686fd12765184439905d19464e4249dc305128d24be254858683eb0eb4b738db71202243443e81f5107a0c144ed836720ba0ec42b1949f27221cfc8d78940907b0eb4b73895c83eb51841ca836d140105fe0bf818712c905fe504817f097a07d42ba85910a9e431c80e862d107907d60fa899e907b16d42d185b98e665b7c82241f586da05fc504901d0c5a263c4a383110ada07d448d887d072a0d3c1a6899726da25320fad01d02fe2824316898f06da0eb41d8939126b61cfc4dd897a82ff382c1d790690aa60eac0bf8467004600547458685018105fe2d885ab20d2431c35c85531e2216442bb817f03ea284450c8a0b125e26a434c84911dd507d683490c7203a154c2c885730b62168c88e868b06c21edc92b8015075a0eac210807f0c1e16ac0c3816b02c218c4414928f1ee6251c2dc82f7037615dc2d885ab0d7207d48278a07061627c20fac57703ea20f4832893b145624dc35289b4927724ec24f8491126124ee49d8fca8b7340741d683ab084201fc83485530b2205fc2bb8573218e16e48b0893313f6288c61789ac8b7316ac00e88a30b621ae42dc81dd138a11fc2398ec4927715dc2ae8699127527167cf84751d9916e62d5801d1146168c318877d0b7216c41d685b522fe07744e289d3124e127c802517f875a3e624e2c1dd138945861d6915d9fae3f042828f2aa23b41a42a993d90f720d841374503885a124c28150c78aa642662ba8590a0d3248c83489891c1615d42c885510b62168c343899712da127c8bf504f80460074074899f1282413c4915069931206144a089232106267a827c49f0d323bae06b8eeaa03b0eac1d68a091c16107a504cf1112cd26ee2b9851c9277282449d95371375406685694869fd31cec3d14fe78ae6147a4e2c2c913893c4678883ef003a005404b4fe58aa63f462b9859082ff0074011817e9f6b141472d4f89aade242a799c5790a7d3c7e39083ab07625962788c3ab075a01526dbc5791b6d382e1d783b11c153b962b283711f113a2e2a894189c17163c2c6853e9b7b0c6caed4a0386ea280a6dbc3ad0762513a4f7c3ad076226b4a2789ba926b24d401b89ee80e715ec03949ab924a12a44d543bd89c20ef26ccc41d1b231ba431b408981e202226c7c059005e50ca6c6c72f215135c61aa86570a8e1eaa621cc4317da18445f74d6d89ea4dac27b4d5f8f0a31a26abc78525f5310e30a86171885237e20d85d711bd35362ba84c49a7f181c4654d3d8eba147269dc3dd0a3934de20792489a6b1ca43d14a75893a29d267fc6c723ed32b60b0810e93af0ddc2a3949293a7275c4e98cff1959275e316862313ae16ea23cc47910dd34be02692ce9a3b1a743548dbc99ff18942dd4cfb8bf24bc2330ca6901ae2f8a31dc63b0d8a1982667c54728a9332e69d8d5f1a4e0c0c6c7488391064772077c05101dd022e01680f70115331667f869919f532de200922499134b5c25b92e2990f0d6c3db4c7580da41a2637c5e12d6d313e253865528d5187e2f7861e941f1e448ca4a0d86da151c9614a0586d20e5c19882428d371a6c4714a038966035444049c381c252e247fc3550cae51aa440c5650a8e5992416c3811c1520ae06b849d2ccd070e31b81c30bf618ca414c35f0aa64e723eac30728c11c06081803b022d015602a90128d2f20ac9634517858e27aa1dbc517267d00ce01983b7009e01143ca85fb25460fbcad1864f9c7e404c1fc90288be356440f181dd1c210ede019800d0bf60fbc1db9109062b0c5480943b7808217ec1f7929a862f0a241458f1e806701042fd83ef0c6600cc18b86e91c7e3fec1ff9028862f1df42fd8791008234e401983b707de18cc1e983d10aaa38fc8229013223a48547d58f4303c60b1c37285f109160c5c0e38f73005e4bea2f8c04107a60f442aa85fb0c6634e43ca87910efa4a8c372900720620c5c90a911d038e55fc7d096f31ed6078c97d43b780aa38fc1fc85f080ab38fc1fa8ffa806701042fd803300aa4a7418acffb07e240a202ad0130bf60fbc91d403387de193c18a8032806b10bc235403380820f441e985fb0c6634e43c8877d24b64934237954b1f323b9480e8e8b00aa01ac79982c700664bfc380803503ba4bea019cd39058e0634745855500821e442fd877d0cfa00cc0ee8701295a4a8c1db4033a03a00cc0db8701006a4bea019c4df050e0d7409290a91e22270c0818032862b193c18a81c70e010c561f7864f0d2e01041e884631a721e443be87d50422) (q (ReplayFast.packedGroup 6 0x17bc8db497b8bfe5752045d1c322d2022a30dc5ef0c3525b6b06887492cb3474662495d8bf61dc24abcc5d18be0c1c63449518b3a1dc21cdc49d0735253679190672a35251e259913c92830dfcb0e493b868a0cfc15b43a38c6e17ec1d18632925b066c10d45b98b7224b4746843d1d0524b622084431fdd16e68108e95087e3fd227dc29920be451a0fac31b256105fe1888398802b05fc0fa801503110ec61a59384875f0db4ae341f583ea24ea1d6c36d227507d61d685b9125a267c0fa898f141a265c2ab90950af625ecb8184fb12ad07d61d681f51e3e265a1d6c92d030a16e41d6899f06da260c1d78eeb293a524c46088cd0e7e417443e897b13a624bc1c18147131e0c8c757963912ad0eb61d683b100e524e61c1814706363aba497c741272111e62b484cb0a861604460905d115e1efc23c8506925b00544b2492589665b0a491c36d0ac61a6e2a3892c8d1712cc2c445b98b7203222dac5750f9116c61c287ce803b0dec00e45ab86323c922d1c5632705039e259802786ee1a6a00ac01504be16c42d585a30b6a060c6d289251df5008e2b1892e803b0c647574015830e260c2d585a30306009c00a854712da251c4cb970f0c6200744c44015924638ac0118187130600545158988802b00542458187130615942c388c120ca008ca8d895104c62622011c9470306009c2d585a30d8618c400ec5b9075a0074011898f0c26412480b80e908fe3bf2013c1871306039c4cf801503061a2c4a081871306591c775848b0ac6161c460906506560eb41bc8ca502ea1cfc0958523004d24c60f781eb1c2124a676081dd03d63b22345c187002a122c0c1898301ce1a2c1318f11135a07d449c8a15097226e2367c62d0f411a2e4c18989133e158c36743af8ac6157c51243aba1d642f219cc3790671031e1bf87ca802b00546a1818713060eac00a96410ac211a432683af08ce1504b8785851186265c83787ab06aa253200aca0907560eb420f893113ba0eac1d6842125fe3dac2d885a30d1600541d58023205a031c4ae89291d21277613189310046007407585b9075a16562ca9006935338e40ef8fa09263061c498898293470ddc35480d9187524a610a89dc924b249449480d71345249607080d9124916e649d86931c6216e48b0896d2d7e25948b085b91c621a4c4d449b993d2287c4f2914d137145867188931893a123c49845b9945616e24d4c183135128ae515899ea0d30dcc4714ebd8afe12fa718c5b920d216e4515899f1d7a1a4c4cb854711c60db41bc89651c57060c4a049af9c5626bc7184fcb86d6571a4d7c3f31c8922ce459858892e74fec7fe45b982fe260c00e802312e6248c4d780e70b7257ec4a080e9012116e62d185b50ab215542dc497382fe130c0bf8983135e039c4b98a089b6f21340bb4d438b62168c1d783ab2c82119c23485590d1126a64b688e306f225024b9c5ab0b460eb41d58631083d24b61a7913a90cf0bfc1a595d91b051b3e4a688ff132d10ee107966e862757b443a40e7945626247888a2b0afe0074011892d0306248c25980e71352131407480d71dcd039e4969161030626b478f8eeb09663f2c496818312824584496832b096623a4073880506fe0d6c515857f075a0eac915807f084a1084307879109861f2c89786930c9a1b3a073c35b0f465af43db860f0c9a14cca8786ce804f26b478f877d12f60e3c77585a3004e00544b984cb1fb24a24073843b06260a1c09481b71e3a0a247b9443b8b56009c00e82c3114605746a140e7875a404c00e802310ce435c21d825f01ce11ec77d443b87563fec78885a3002a59040da8e9d1ee610ec964492d9b6e25ec4b2855f22c23c7c7758585119a21f44a39161145615fca4a818904de572ca40892d22ff130c814516183ea265a775c54312e536c66d884a72e2528061918a009d8b0daca044a2ba2c23bac762838f0afe0074011949701d656b45158a08a2c33b141c78518a273226446348f5861a1c1c39f88f4a23b44e41ca509386d20e5a775cec5071e15fc7758188a0d35204906505186c21ee2827c3070731407624785869dd74bdc7758149028e5442802c38b27d13f2e46385829f3f4cdc4614ec59d7a248c7cf896512821584011801d01d216ac2d1801504ca098c0da8ead128e098c06b8ec502320dd44a84ec580fe3f2c76283a10dd218127e5c1df03ce3dac3748eba9f3f060c4b24eeb803a008c2be838b292e4be2766c0d9265924b624e892c9d7b1274491496d8a8a25b2745c3832989388639494c69c171c2c8494ca386c219ec3da4c2f86c24d1227dc12509f528ae316943a919f0c34383834f217a4ce44868333119d288e23686e708cd28660fd80e127692846833839894170c341cc4a07a10e50b249bc357126d280e2ac9604940309ec1c28ebc89f70eac1d8872f0aae13ea4fdc70513e30d3c9bd480786a6201c9c449ef8a0a3cfa4b3c55709e925767f884431d2124de13d8319057524d62479140924f0db4a4941f583ea25940bf8927130524ce37080c8924f28240c189ad124e259c49189ef1281249e0c189f10b46005449a8287141206dc19585ab003a008c49389471282262431687a101d21d6c06b895d11460c0476049279b6e24dc4938925126618b43d0873f0eb6388449649f19412060c4d68547133e259c49189411357) (ReplayFast.packedGroup 6 0x16942db94c113161e244bb814f10ee24f41b58da10e6a254c1868e69140e25fca3189f1296f152c4b781692d6d518e4c98877127a1e244bb814f0326065c6b791931336253c4a6891e9b43064c0cb81910636458c19d8da0940f151c47ac34f061a281c85e48778f1225dc4c994c10326065ca45818528c60bf418d897f1336254c2a3836d1cd227c23c4c9932982262c0c981970f1224f4a458185028e0e0c18d897f05f6254c2a388f48f13264ca60898b298e0c6c4a98e6929e625fc4a282fd0ad60dac1a78193032e567cb81942d0256266c43a88770aea0e1483787e705f61ea439f854d0f1225a430994b6a9e7151ca5294f1a1965bdaa63c56b09fe264ca60834f298e5002a60c99303260c8c27e8977032e522c49e856b069e5304a63c12b06d65316aac8174a983064c0cb82f105ee0e1439f8ae3133552e6486887d2d61278e4bb899312de152c4a489e312b20d9c4a28305072621cc43a905d20de4c949d29637133625a4a2a8575296f528c4c254a58a8e56329c5c1332715518e1c18193032e056ca31528d8ab24a324d3c36b06ce269aa4fc96f2cd6264a781cf031e7e0a3c79053618f164d841cc549d8a8e554aa3cc38b214551b61ca93610f1951661aa8657095a51aa959c4b929f1368615b81251b411f163e286c70b0d39a64c98707131539661fe92b29caf0c047ae4517832606447b58e691ce6396472b82890a2d26fe0c98191137d212e484890d109621f44fe8335072551564c98657129128762a784d320ea1e4c2904503923e061c2818961143a24aaa27c2ff073128761b595872c7127d606b8a1c9257061449e45038a0624ac4fa8187030a27b4ad789a4a877589c884543980360084a4b80eaa867153c2c849bf8c0a26faa14d36d26fe505e4a480b512d1372625b85908a07061449e8503123d24160098021018252046e44503803600840c280e912a6140c48293fb1dad241648f832322da0dac1a58959120a58229bfc553294612ec33c937ea2db061c4b045b3a2da3d92281c93d0a06254c2d98361214516ce0c385b3285127de180830b13ed16ce0c382fd0aa6064c0cb82f105e6058413785b30f221b943d945b385fa505a281c9532866061c2d990c712c20cec9a3895305fe50e4a6889590702266c4b7891f129e25a44bb85490a0516ce19d93470b6e0094a1984dd0aa61ee42d980210b1a14fc2278434a8730d94a1491ab070226144cd891f2ba2253aa19c2fd0326061c27e942992c20bfc4ac44fd829e13f2a0cc72120e9505e0c981910c0a2512a0ac5792a6550062d681930b6e065c17882f7070a1dc29fdc0d71279388e7118398a7b70cec17853c98eae1d446528d0ea76b0bfcb2d539d8cce4e743e785330a761ee419f864aa73b0cec1a187b9272b14dc32548119d2a20429c2c76924794d36248934ca7071acc3e852ab8e5e4aaa566c49509362b329bdc0b516814de626184c5082e11b29b8c37128114d9607f88090b0d030e00b800d01854d1671090f92b894d0613d9398a6730494b5b533784f60c6c15d52fb8a9621aa97cc36b2ab2564a978c56709320f64244489984165c02222c65f252103ee2168493100a226486880fb088a120c03f83b328b14b460958170a59f175486e52c78d4a20741cd52c3901203fa8f3d1e70f994ac62af916a82a7136c0a98520a5471da43b185baa5371594ac95291869e5552940c693018d1f962b185430fca4e22913c4cb0b06489c27252718536040291ec5790f9148ce2a985730b22343c39096b726664d440279438a44b0d7c3db5221a0ca451a908c5750aa61f348f387cea3b34d048a3408b87fe022a65bc5fb0dee16ea30fc8df0bf2174c94e861e8d13025404980288c3f18fc2fc86b923b20e2493885d30d12187c38887132146289a388c7b70a661f348518e2a8d131a1c344822f0462428c71587cd0a661c4230fc22f06b609ba02dc5c300b6079c65b92170c3d48362d3831d04f616a42ce8d42a3db0d84aee96690f7219bc2dd51e78c021ee431f89e8a3571d6c8d551bb8bf246ea8eec075221d470e31f86030b7546de8ab84e70e75022602b802d0111467e23485cb1ed546169a38d0f067a0cec89387cb0d5e329286ac75b21a945d61a79674a2d7150c2c251699fb2411c1648faaa2c3132c2af8508a29b035c216849328f545162b99244802b0054908482d802a20b2896c0152de1446600a969ea1ef0054ad55095802a553a82fc0152309412600a94f282a300540a8502d802a4f226dac0151b69405e00a961ea00f0054b1746ff802a1bfa792c0152c29289e00a8a269e3f00548cf4f11802a558277ac01525013bae00a95669d8300549104e95802a53c2718c0152a7138ae00a91e69c230054a524da5802a4e526a1c01529811ac600a86b09a3b0054a5b4159802a0562662c01521ed329600a941698bf0054a004c5d802a50a2515c0152829289600a93648a4b00542924a1f802a45d250ac01522d5282600a9144917f005445f49e9802a44b22ddc0150b7500a600a8028935b44242d3843489df1b9427747f580b2040c3fa89ac93cb15e43ac87c888eb279477a84752019279623984771dc52776037923c8b8b171488c8864808f011c8cb49d3808a0f3a4dcd28505ea441a4d6c02f23d9267e85694a6932f1bf4b54498f90fa262617f94609307))) (q (ReplayFast.packedGroup 6 0x1c0e2ac96fe8ba3174438149f78baa283a4f9c3431dd527b62ec8c3e93d719c4a7342c590f60b1211fc36f047d27661c08d4293ab0bfcaef49cf86ce35924e6c3892c45272e1c08f24939308acb5a419183224b624d8c3071361271e2b395a0937f0d54a5a49bd816a33324dbc36f2b2926ce1949654934f0c8c9b749a586c2542a4d0c57922222264951499b8af24a8c3e649938af226161ad837f12fd25be14186fa92d312bc2598c8a9293151458c89490d8624f476289689293252458e893d290225bc49e85270a822c3459092ab16220d44009908301ae270c593906b161e15e41c48b1506b625fe8f3913292df150c58d496996425c3c58a49498a8a2c642a189491635253e2c491172df9252649e89492e1e3b1458a4949929e24f4009854112920d6cb7f8b21164612cc2c488c120ca417494d8d83161e2c4cb7e8b270f6e1ee438c866d144e20424a4c94f127a252484f872f093a2c8c588970916292526590894912a712ccb86494f82de24f42bf9647031125265868fcb162925161bf93e8927b151c592490586d2149c295848710ae229c19894d68d4f44742c245b7a44223022d6c2810282464a28bc54d2c6d140e13986a683270bfc13996448027004c1b090a3073a064a0cac5632695064e0c9838704da004c1b08195032219ec482823480430354b33401b8696251a009c0130042030400d4025893a579a00dc01b004a25fa239c16909e9009624e89490a0611cc28b8025069a16b41c390a306be15842db899b06da4164b628397130a150c439896f20ba5be49c88e1b12a516de2398517292e09ba2d6c51704cd140e28b896088e7145c0c940258a2e00920c9c01b031100962818473003609bc1338189292e505c4b48267070e09bc0c981950a8a12a401285ad0dc2097406580fd100a231c1cd45ad832606446f58d011ed500964e3802506da2762281c01b12fd11cea0b894502d6059c281816108e6145e1ad8a2888e7064c0098197032209bc13391930b5a399c72f81e11cee1ba492d86df0a2e39c42398e7a8b5b27dc4f6830513d5140e0cb819121a500964e789c7137a272c4ec834d0a8a5b4200dd16d004a24144a7801b28523a0200dc94f0a064db4012838f04ce0b4c1cc8873032606540c2801b065a266c1c0914b127900964a78503004a006c4c9402585fa253c0c98197004a0cec17985ad05e1009600d85030aa61ee437286e71fa2428ca00838502c2009200dc35f003516b628185ad0b6e053c3b885750f9e1b848634993932627fc17f89f29317137498940258326064430289bf13aa2764b8189cc8037154c3dc86e70dca534428185ad0026006c012802122aa5a6c4c582fd063605ac863944922124fe45098a17136227e24c5c5ad0326004c00d8025032e064401082b702ce5124302910927f227224a7c1850a0639a42ba894f06ca0dac3e789b713661a4c24f898b073221e447486d30c2626824c5c36b032e064417e830d134e26940af90d2929f39a40ca8197127a035c6e5906510e60e5c1988349068e26141c48cab129d25de1c082fa92a725844c5895312ee5c0c4cd45039052140a734c93d130a266c9fd90629c5f03547114e158a8e4a42487c6990922243a6d0ce1503c238ba6a7c3231a9d28a61ce90a2940f0c141ca44fd864613f24fdc3831da5278e9e58590934f064c0cb836505e2269a4c9c30d060e27aa4acc6e704691e2636086ea888b15d4a5142d38aea4f1a14ac91f13f625fc14a85030652264c3c48959088a0b4c4b7854b06ce0d3c0cb81912aa64a441cb86fd10ea0ae4837835d129251544f193a5130a15cca51896893f7264c3c48959052a1114169896f0a960d9c1a78397125721ec43bc8a507350b4e39f8367069e0644ae2850312a625fc17f82730a8e0e4c439905d10be5b24169899b02561d644bb855f026624f422f913d123e50e42598984888b1e244ac8295088a264c0c895c50a0625fc1a7836712a60bfc1c9854710f622941cd891e8b4b0bfc1a794e50f5111164c9896f052a111437e870d12a60ca43ce4445932625bc2a5878912b2264c1a787a9121a21f451442958f1225641b3898b060e11147eb874313360a54a4f44458f1225644c5830713260d9c2d685b70ee60a54b35896e852b11144c9898b0f1225641a78191052a05bc49587d512fe21d42a3906f294a42f437e95c312a50a566d0878912b2262c1838993069e16942db893d10ee1cd44a98e6904e6281c4bf96b702220a5442c88750fa921de49e8da1088a262c3c489591326064409282bd0dfa21dc4bf84d30af20c1c4c98367069e16b400d89fb0a4e1534acf8969025650ea7ebc4450f1225644c583071fad36863c4895913160c1c22285ad0b6e1ddc4bb87451fd511164c9898b0f1225641a785ad0b6e11144bb87770faa21cc832905d1b064c9449e92f7133511160b1844493f70c1c4c98367069e1f54a4f88752d6e41bcac1444593261e244fd897f0a8e36842a3898b12b2065c0c888770dfa1c144b78125057e0d744a484d312b20d9c892844512d121de1a78877294927ee4c985ad0b4a006c2db857313f6152c2a694b712de25a439a812509a650eea1d935093f71e244ac898b060e264c1b38da113f61bf44f849fba67227ec4b74da18f1225644c58993069e254c85e8877921a21f43ea47899326) (q (ReplayFast.packedGroup 6 0x151c4ca800712c615144b5970f130e12cc1d483a500125464050c8b1118a1622004d0ed1302150c4b88547132a591c4c6835b0a821cfc3a08745133a256c063831f05ee476c3dc4007a1da26041d283a9253e22bca8c855f0a1204ac05089870d16233443e88b50a8625c42a2896b0a8e26544a585990012001c2cb89250596256c4fc839712aa04d41b6830d103223c43a640a18e7e43b44c08547132a150c4b8854512d613fcb7c898d263a1d14a68928d12b60cf419d833f0e561c643e582fb0142285294fd0ed1302151c4ca854312e215144b5887311821a2c4c386792df237744c68a0b12a922d687689810a8625c42a2896b0a8e26544a5855f116a0dac4ad89f912aa4a7c4c68721213e535a4a5c34b069a2554a9c894aa67b126c99e54f18a8e53c485e55818aae2612ab7c41b2011559e1d483a725114f169e28477210155861ad866d13d1556621785baa63b267498e8978aaab5b5c887554f8ae64712aa6ccc500520f2c27a55398e5e427aa9bc7130d6154ce0259084a67b15b41d283a7267954a63bf8506aa470f94887859d001a0f42a88c3d113fd53e61f2933f29f1450e2a785910a721c84687971d228613daa87c87d0279542e30382c0a55b0f3c1e6800d255953e635785b4a9e70f34b4285e10f65539e1c49210a8370f1ca0d54e582b61db4b27531d86da0ea41d285690e824c749ad54c184f6569a876c18521d935be13d831b1add43b6876893ea96f0c1cb35549b8dfa1eac3269540a51715b41d283a70d324a2a876d4b721da526c45f8962a1db52dca4d90c7091643b406b8920a1db0dac1d283a70ade43b40bb549ba936267261dc699093e30eaa4dd4c112d652dc490948106f2372c83288732936535eae3894aa98f5ab46e554c1a982248299ecdb90d324cf2a60c0d70ae2420441190d1074a0e9c2498482a85b0d3ca1654b7932a526c1a7856f29be24826e4c5511b9152d63b68522a93f10c466251658e0a152c8b29486916b0ea41d281330a1222d44138d82a2631d141b881332261526e0c38962a8f30e1490854638af64d42a2ac35f0e4655329d6c0d901ae301a4eec60713b9241606c8369093a1584482913d07360cc49d688c0a20b441424352478fb2491aa24cf11030150ee2478ad69f633f8472281e31f613736b398dcc9b1b363457a543981ae501c0b949a3a82e14ac4d153b386de4eca011c54d004550a633685ba9bc318b425c84289ba75b1c8b14d4b9a96354c6e9870d1bc142de37190b6a8331164b42541786ee127435488e2a8030da489e49bf8a8a008a3f5c0b503f61fac4df53fb869a5b124bfc37f06b615644bf53f99f560b347a153d199b21ca496b53cb841202a29e4c04d29594e2e101825ca14b0d0485247c590f62294439905d06da158c2a387c51c29444632a9110a7074d7c24f90b0a6df17ec94e80411b313f462ed86410b75004e0098fd09cf7004c73d4cb7802632da4bfc01312fd261600989849327004c4c9499b8026266a666c0131999268600989a09023004c408468980261a228e1c01323854a8e00992a2a3db004c8f6521180264842906c013241934fe0098d3e802b004c00a482d802620b2896c013225944660099118810b004c042505f8026417a824c013209105460098150a05b004c8164db5802636d280bc013202d401e00990068dff004c37f49cb8026272a513c013144d3c7e0098f1e9e23004c7884ec180263b0274ac0131d294d2e00995229c57004c7154e11802638426d2c0131b49276600989d88d63004c3584d1d802634720acc01302b133160098cc4994b004c6524c5f8026317a62ec01318b928ae0098a2a944b004c512452580261492465c013119528260098a08917f004c45f49e9802627a22ddc0130b7500a60098028a3ab018c8ea5333867a1ec437d52d9991614f4b1352b383364eba50cc6a914314a861a596c4a4b715cc87752218a8e158424a83aaa3cf1d64a7a518586d64a428b6c35f0e713ff64d48f6a92e73ff44b9902b080238e22f8c5f11f1a3d740ef8e26a29707747d8511d9fc23e340f08f5ca22f3eac7b981df1c7d44462a692909bd715cca5149618aca43ea1cfc0d70ade388a14ac54f1bd5004e1cf8013052a2582851c54707350e7e1ce839f214543ee25988fea1a7151c8759388923f0e1cad840138026247a7f5d297009a13e27ebc8f32da93f461ad86fe9e5b15643dd4f25835a43da174c06d0086178c95042e385d20b8c1a347d38206017c3e94d8f85024f4234bcd8f03d21a5a35fc6bf23f134be2f28d2e8b8b07ac2e24eeb88160b02769c75505060bd2740c59102d243ea73dc5570e42343c33986670f6e1e6419e862122f216ea73bc0411e5939c62a6842d0a6139a63ce80330f45397e2ab8e1b8baa174c3d94deb897a16426eac32b063e1dd2441c03111053636584938915fd359666c84689a870c3435341658a4605942124a298af228a2680c7291d524d12666d1a906461d6c35586af20921e7265bd3c90e4246124eac34b13a9273e1a589ce93970c744e549d1a8f22742655c36f2b1d322e2aa92b28c3f1b6c30f4c3f86e24e2a497c563125d0ef601d83bc8c7716fc31d4a29829e526a50bc54f1fa1065e0cb8cb68daf1b5c6ea4a138aae50620a9c57b02a5283e1c493828b570dec2d549ff8a9e4cca4fcc35f1b19) (ReplayFast.packedGroup 6 0x29044a980212d422ea425493fb166d00865c589530ca6587c520849d04c25a84010952f2d8a56ec5b2552f8ac61ef42c396c5118223345b2905d10fa5b241cc873f2c3a0bf474549539716194c4a996392a5e2f22b1cca412bda03140108bc9019212743708e909a1b38acb85495384c22904b0f89531482587c0108bc5093a5a84b1c8b651a1a4bdc651873f0dfa59049b056398b12233443e839917920c1c1c5963916f1254e24e96a12b7659a45b2826100423b046864021893a0082329cbc11786254cb0f8b8b0ca62cdc1a695dda0b22f22329d4810ca52d961a58b648ca75a849ce8bc88343194c0d0821a833f067c0d0962e92a72f0caee961f14822e2cb638b372d6a0d344a98b010aca537a4a9d6d112a65952b68c0c925ee376c22456c794822e2caee961f2d8e15042a196a10eae2ed43428ddd2c822492b63c20306c220ac1cd8b01119a21f41cc96c7178a590418394d516f15b1eb3480c908924bda427c103109d5776aee8bc2ad6b2cdc10e8ba880435a845a7802116015ab600281c4abbb2e2c52095c9169d22761a6908a8eaf59a48f695dd144e1d5cb85484f8276002e8da800a88931d44513421d869a12cc2a280b50cb25ab4a54852d0892227443e884f04395ab61a688c3119a211c43e821d843a0cd4ae3421d816a196410e44dd8d3a466a085c6f502161372b50c54517515a7e340866f0b7559d634e934c931f23341a5898eace718243bd561fac3e2f1ab37c6590da1588e07f86d526aa001430881c4ac3f587c0c39622a7eb17849fa566780d60572b2dc79d0f464dbc1d141c38f3a39a40e187a2acb30f2c27c5623ac3e29040c28b8b069e422c580561fac460e3cb0f52b3861e4acab11cbc103122e2c5209623069e151c5e4849d2d8959565e2839906222c72b22c3992c832d941868bc4ac4759045c5962306ce03246f98b78ac47588c5205641ac822f02671c36919c55906b0f8a412c6e588ab1cc14708be0d7418d94d52a0f01c4a83563786d22d3ab11c34f2b8a0e5ab0fd61f1716098c5e0825f2c4558be3ee88b6ac4715845e188ff166d3e7e7cf839a903b2074b04561f9716060c5e08a41169e151cb248b00ac3b2f14b508bc8ac2b1594580560d8c260c3c3c7446d99b211b2a25c0d72895387e0f78e1eabf708841138346abdb2ea405a8b36a0f7159483d929a9b8712cc6e1484d8926035c426559586d60d3c1cb959510e510261d98408aa57183ca9555e79b962c02af1c10f0051577e1b6836b1871560e74a92f68fa7560c1e94007800e1f4a0e2c0070389166e003859a8017001c00547e1800e1f8245bc007116d234600388d08fbb001c3ee47d7800e1f5a83bc4bd2131300e1b58369180541ce06c869d0caa12ac83986d106620cbc83b55db8aa212dc84c484d909a4202aecc41f0c0e53f2997c0d501fa20044019065112e4cbcac94d0dad8a57646864ce386ce338aaecc5612801572634e890484870da446088cd10a221f4ae48242a9670da40fd94b3294157462a293faab8b151c495534f84e64d3a3f7d60b0fde0a62ad5d597190254d41424dc5896612a46e255a386a6313aad0c49d1345526ea4d87a89357151c4d55595a0ca1a923f6c3792a3603540fd90610e7e3b6a14bc613052e0c3c3f65275a4ea0d1aac8c19b1cad42b699890ad2641433e2b790ceab1f0d8490850cf8d3a03848a390cf2699560e00884dca7af0ca49eb556786da0d3482b8298aa334cc4865916aa9af123c35496bea73b126c9c2c6992d7d23fe24d88fe857306bc15c488186ea126c0708880a67b0c1c353531d83624c5c7f547c58f8a5ac2989c26303114a7e095801ca517032c8a84d518c0e35421d4d2a3075147ee26c85baa1db15e487651db8af2134c2ab87b30f721cac876c33b1336507c3e750978bc20f32701c621194937862ab8a090f65354687783ed142b01d422f41f9a0921e6c31381f90b7526763ad93b70a7226548d691a90d5e1aac6528d510b7526561419444931b558ca448723065232943ae879c930f5814a44835f0e4614d429986730cce1c4471583410df61f243578ca4930b39ec339866713031d743a985ba92f3155c3db87b3067a19fc3368e95102245e4513497189b2557a4b5c6410f71258e355939c92b71a043dd495589a615f4290494b8292505249fc569248105662bd81590301248610382052625064e84b819291e31ca4a6448b5877e378235dd2a3133648f41c486030d751f2e2ed87388e9b117ca318075014e3c440754599861a24922cbc6af27090ea60ac964e874f158449a42fb87161db470142cb89a61c848fd913480131abc4f24007924243b44c080090a8e26542a2896b000e127416589632e1e261c17d928a859724848768981093a00242a389950a8625c42a2896b000e4cf42c48987119a19e4b7c887d1bba263409e8954801343b44c080070ac6559a003c00712f243b44c083a9074e26742bc8009127e15941658963251243b44c085410a8e26144ca42cb933a002449f836b21da2604a04892080130b2c876800913010b2e003897921da26042c488c121be0b2c1d2c38b22a10bee44f85888597032c1d283a7014315842414009893a2482003d0ed1302157cab3892121da26042a389950a8a25ac2af83a9074a001c4b1970f130e12cc004812b01421422004d0ed1302)))) (q (q (ReplayFast.packedGroup 6 0xf8e4d191a4806718ec019966f07c609842e3948109c62e5231dd66f04c218ea35fcbdb061a2dba31dc57f07c618eca4084be8c7759bc01983e30b8e05241b0867b0c761f64b5a87790a6a14f426c87bb0e72503c84285d505825a74b51954b2c465a1ca25463b8c765a8cb1192a113462d0a31dd09f0ab232a49ff969d2a6611aa2e3c3a518725ad21f1c0330d220f8c698904487c700cc0a486912d1659bc361816f042213fc2bf9029097e10dc33e82611266162481f90451e86230c46685c720de21f469082c300062054419859323ee337479196bf1a0d06463b68d9a806712742bf9029097e5204b45966f0afe40a425f90050292098431d8b85172a00cc2b18587118241744d390eb11c61f0c349873f13d646bc29187a10f321364880966500de0f8c0c88e091346314231dc261029219f421b90052c8a00cc4d3863a8067189c31080330dba46bc4f591fa8c77084437090e50b1240fc7a1903b20823eac466863b10fa237435f8398ad8b4424a80816c98730d8429a84d90f6e30e43dc56b5829215ec8d7950b0a3d5916b459644ad671314b50c49d205159be24e857f1ffd247e101891eaccb44243f185a90b3a1d7439d8798acab4a845df565182f6148a6a0cbbd217a2eea271cd410b12230c45584e316b9588eb11961c89c75a8c5c48b91168e2e145c3870b2dea0ed4271873f099246bab11c8cd10fa2dbc5ac962317b559165d2944ba5422d7a56fcadf28953486b768d2119ba2db4b7d8bd899bb0d3c791933127123372690cbbd2b1a3c8c6908d04ac8319ec6875491895241ea6e6d6971b9a35045ca856329213736b4b96410ac64e4448c891b114a21f46e68586ac832d645b78b27170658e60de89d4a923161c8759490aabb05248d792af0f3e1364aae84649b9b15fc2548dcd1e4633e2b1bc3c70849512ea258adcac470da4b7d44c78afe131aaf3ca350e16291aac4c143029a2d9450f9588abbf0d3c524495b86c21c7c4ad51e9a3d205b26b9cd73017a00a2a9ec49b091e2b4a979c34b28013bb635585bb035e1b7c7044e8f86d65bea6d8ca612cd6298a550c1630f412136550884d14cd2a8618583051541131e2638db1205138de2b296649b3b3a3c71b80f11dd9366e29194f525e6117a61ac6452a792ea65d48c349b2b035c6054d21a17a0d3c38287d51a4134c66958d311b561c346cd4d2b9b3a34cc3828d2a8cef12cc2548d948cd70e2c335867713355776355864aab0f04f4529552fa73a535c54c5509a73a2b4aa63d6e709fb440427e54c1863a5302a28d4d715394abe29a92aea8972ba43868aaaa893192c2dd540394ba295c530948714c54f5634186710b754d5e46584249ae735cc01452bb9d3a3bec7d58e3f1ee641040ef92ba88db4d5c23651718ede1d9c8b85369a95a4d1e66c84249c3f387c7d8532f8e46427a961d2c30b114c5638284e4a45f0f5497185d70bba51424b2c6bd12ca40ba156c799055a1e828d2ccf52642337a875c3772ddd388e312862b0b7537661c394489b8f13642904dc58b1220240804681ac9e1a0489a4dc38ea65a7a4d7d6b3135d368e66b8ccb095e08e26c9d41f13d53626269904913020f24b8a4d73943e4792340c6810cde26026a0c4af1b11338e26c86fa99a71cfc49341f5829e07d25b2c14d16c9331e38696a898731a0439c4c2da71212cc8754c21850256c2601c3d70a452fde21a85af0b4e1dca5e2c34f2d8925069b493d512812ea6386870518291ace359922e96cb050c0144a25918a0c3c3099314909b0bfc53440b38166099401040b38042097c4f0857f1482587ca4080b3098621324f0c183004125d671586af018d2136520944b01da3bba059cdc31b8a3762010c0212c3e02cc426950912ea4db4a68835f14822e2c51295df13c128961af936d05a6300c4f0cb372c822784af349758aa619e43d984bb26da376cb7c871326fe5c4402583d30c5a1bac3588266909b54245b28a412c3e0084059936d2bda2ea4aef8975144a2134a638c2c909b4db4af6884d16012ea66c98c21109a368a5b2d61f004202cc86385530dc21b9c8d287b8944b331c4268bf692ef073c4bb49759b8e30e466980b50926500a0b8c0d71b6d02cea848b8b148202ccb0f9481166e227458040b39786008452080b3175206145e4951b160102ce5d4961f004215d43de8b8b148205c405994e727c20d7c1b086932c8a12ac43c88e92cde2cda0b8cbc32c3e00845c5817110522d94aee41718042587c5208b8b02e2154c3ab826e82e320a45b295dd10522d948d58ce302e235046b982ff030a0e44ac38c2c82e306145a790cf160104b61b09346816704b45e48b8b18062904255961f0042154c5e2826b06c228944ba8b4f16021ee45bc80d50c9a0c1c059412dac3e00842a9826b134a2f22059ce230732149c4398879265e419440288e9015e02cc0b8812d2c45546e06b856f0d4a1a64b285509830a00860108bc0a93f5424a8d5139acd238aa768d139088d00860c4952f171600841b68a41166e32c6ae38c8b90f62294b0e46539da2322c96c96d7293d0086a9780211716194cb0f8a4117925344946949725ee03241a486ef0d261abc35585bb1bb6545c0a3845f019632c4b1b839710e621448cd8b4e99632414658561d893a1622a97c6532c3e00841b094d092a727ac2dd40219716) (q (ReplayFast.packedGroup 6 0x53541c195070fb1306e69d95c9183534ee5e9830716f9313e2bf818900665a8c1cd88c7100a127462790052b763374b5189a38736233443e88cf2b42268a627c39b118e201424e8033189e33761c392a9065205248a88f110196048473f816c989f40146278c5f96a64e745ac4c4fa82e30eeae48bd68d0352043408a0e93cf15ec1c587cd0192279c35592a298732f6c1838b8298372d541838b448d03233c3e28680941f2f547918b529347233cb588b56919f2d647918bdc8d032f742d18b568b4b156488c45998e0a554a039d0551e4500ce0398a390afe00cc0c442cb8ac210b4247848280670b2c019859900e6169452386811492233c466887d289e04f451b94e51495233e2b0866520a640745228c5f14791a062b08665217a233c4858111114a58a44d145a585961584019859909a601cc33286812846292451b85a5289e1bf443d960f114a268e80e8a3c8b3301cc2b082cb0b32291c51f830d2d8245aa2ccc57f031200cc16580730cca4014525939d148a18b42cc8261290228cca6b8a3c8b33199451f900514964e745228a490e1a333c2d2848b091e28dc0a48a3d0ec20c8c9ff867d2ab90b2e0398a3482e7126c554407380e6306c2cc8561093a2be406b817319ba0b2c2a29481170d05ce06b85611346230483286a502e62e54095941493470e6c851854517264ec45c345998ac212742bd80331836134c507807313462e4466e85570a7e10ac61c8b9529022e1c2a2901d1182417486f93210b322dc261cc0730066283c60d89a319ba155c4d249a38ac212743408b931a76428c1a988c320de1ea437e960f170e313c5c79005172a268c61d4c1b80e6306c2b0849d17122be42a180d705974b1c1cd8e3707ce2e544608371025615e486f82cb16e1306e60d8073141e158424e857f17122e4466e93ab1182231486f87e71a822e544d18b4704c230e26a0c57b074a032c6a08b7102b60b2a6a0c38b0e160c0c9f2878a983701cc5078561093a00cc5c4854307362304461905d21be41bc9c48b93240e40145b88b951836268c5c78c3b84c22d1a507c07316b916663ec815b0196488ca314073893a15fc039818889fb289c4d042cb8eda373438440738af60b2c0198c3b0b32134c27e8a0f06c2155c29f8073235e181c4b5c96b2695283e269856100e646bc1eb86070e7e283c3ec80cb1a8214ac2a3848317b22f74a8788a69a830e6c46088c320ba41bcb648bdd217a2f6a507c73f1bbe583cb4b839b1182233482e887d2d92513c5c144fd8b32134c61d85610af60e94a7280cb09fa155c29f842b00e60f5ca408483114e434443e88c7289e0e6c35fc54516e913f62cc94e509a630ec2b086bf074a032c06484fd00e51afe45390d110fa231ca2790a31701166661d82cb0b32283c6a085430736233443e86bf134604f41308b548d7f1afc1cc4d41977e268c1308b4c941f0b2c2bd8c3b141e15fc61cd48122fd1666165857b1876283c01983a507161664a4b95350ef24bdc61c91491d86597428f95b107be287a2ccc5990a860e6c466887d07320c2c1868b228b332eec2cc8bb8941f5a2c1cd88c3118a233483787e710fa35049c48bd9061a5bec09e870b0f160da45ee89250e7e2d5c5078bd4987715ec1658b6b23ee2db48d28b6309a6155c29f842b258a2dbc1b689a316860e1c1308b6f16d24a2c61d52c58af60b2c5b591f716da46945b1855709a614fc21583a529ca032c5ad8307073221cc03990df24470f5c05051a585962dac8fb8b6d06c2150c9118b6f13464e748d252238ac24eac46090df074a032c9118b6929a22d8406486932659488e49291fb86222c428fbc561069e428ca8c88cd16c621f426987d5141a46bc5ad876d16dd0b2e24e857f05960622340c36102921a02165c57b23ee0d2c01991fb0a8215142a18d3b06c2488c4d19059258a59041658baca58b2d341308bb8a44740142bd8bbf05962eca69dc5410af65a2cb4b84d32c1e364c2718d3b209147ee01991f70ac20e6c46088cd20ba437c43e944f23f640149038b8306da268c9af8b4504c22df2903c76107061f640ad9423240e032c9ff92af09b20f5c1ee944712b61224b4f85bb068a1a4c32551fb873615848fd922325422f72911c39b119a21f4a2788c320de230482e93892caa134ca118b8306da4d7c667862d16f947ee46090df21d547de2bf91f7031143ae1d280cb21d547de2bd91f70a82151c2a2854316da2d845b18361059547de1cd88c120ba40145b7836d13464d7c8d2cb4304c22da2875c1490eb253d46e6c52309fb1a4c1eb8488806700cc51c80331a4213f252cc49514b1362626994229a43125451d4d07892a2a9227ec57f244600cc27e8665146a28b4523834b061a158435392c506ce292c51b819182b6064227ec0330cca28d451685610b0e233443e944f146e1d843ec84fd2ca133765ae8b93172232a69e98c51a196428a46ec54717251ce626985790eb2505439c923c8f77150c5c440338afe00cc0c447398a3a053491b4033893a00ca2e3c4e32c9d00ce01984d32cde15ec3dd85c702925ad48d79463074a1f648a8873f0c0e4c6c1c38ddf0e7237322e3d66f00661eec269857b200a508cb5a91af22a21cfc1c385c71b991eee2ab8c2e8e731554b8a853f0c77118422682388b8f15546c984e38eba3622019c49d0065) (ReplayFast.packedGroup 6 0x5a0c83f84591ffa320a568c49d0afe45fa565c57f000619dc8bf42018402098410093eb000600cc565866515862b2424d8699295641a452b94c1155d2b2e10080330afe06241c392a9065227ec8a881212cfe0254b594201800628e4019826d2b76000c2bf820113cd283e0708e36941b129c01349fb8af605246ec49e7972a5a2ca0b8b4681f70e6c07d88c68b6f16dc82949a98aae4aaa493c0d701b23002419c41f008a109a341c579278d19ae1ae90908b27123c56542a98a6a532a0e5ca33228e28b20d7ca3d076a28ea0d2c1252c51045e1b383691519000e2bf818900060e1c019915104060d740a492a90af637640d682a9017e093c6de951d046a4f5434186710d0a09843ef8117034a1da44c081ae834b052429183dd0bd5000e001873f034a045c3328d3a80070aa4136867d0d8615fc0198437031205240b781170cca084427f85230cd6440481f8fab208e3d0c03185f5059a000c40a8819106620e42c981cb069e0da4475c561227519ae0a492af27fe19f425c95b508d626a4954835d22a235cc1a19090835f1cfc33295f9124e41145708aeb0e0a2bb20d2c57f00660aa40c48117074a35bc475826d13ce1da43b1866b02920d74143821101923eac7a186ab00c64a8c2de81af23063dcc7598eed1c7e069401792cc93cf19ac0a48d9b255e4ffcada84b908d626a605e80ea8bd715fc5668ffe855315fc0c4814900664aa42bd85eb09a604948e2851f0c0e0aa41c38dd922a2003c00682c10d1244b40b684f9053a56f2154c57f031205242bd85eb09a6147c8e280330d0204941ae89a913ce3ea41548a0f063627ea154c1490af64714269851f0c0e5ad498d87d922a205b46ef834105520afa4f3c5eb135215fc0c481490af6471439f81170cca130ca9e86bd193a30e481749a98afe062401989a904d917ae60d8261183615fc0c481170cca279c2458a0d0bd61cfc64e8a4b11b724cc0c445eb87de1b0c0a491af0a461364209840b08220f747d48da5208e38fc7a18ffb20763eac81f80590b9200c42f581e711b5283675e89e798362b5c2bf81890292045c332803315a2279c506873f199e3f644938aeb062229ea667c73f0cca0d7417e816902d60c6c66e96ed1bbe1dcc651827f057e4b8c214860f205250ec1a7892728da2baa506d2af0a4630bc7d48ccf05ee40a4a1d91691572283455d4ccf85fa0c6cb76902928760d3c82386a727f2158c55d49e78afe0624019835d074a279c06492f70ef248bc2ad86ab186a4a8c8f58629083d2b4660d8ad70afe06240a481170cca00cc6679029159e2b441b6941329262acc39f921a95672ac42508ab295b3123c56c4d3b924e292a66ec6070bf6109a667c3a50cd61de41e7917b189f16e451e4c1b8afe130c08b953d20512b5e60d82610066306cadd857f0402045c3328ccf091612fc3168c4f15ad333e019857f0312530410096ed183656ec19481170cca333c75486fd293a2b5e56b945115d9333e2bf80330312530419490e50292045c690957f146d313e6678a4a983715fc019832903120524954857b022e13fc60d83871bb24544261953d035a04847b58255049e3f3479b8f15205e3e840ee95fe983715fc261857f0402045c332953d0d7a306c817952f18732b9c60fc69d153d306ea848ad8840340140c44117806615fc08b87df0401287e951923c919f134c28e807923891f7e2aa84d3119e0622100c57f03120804130811704021f7c4eec03309a604940a491af28c63ea44d489dd141e09ec18d948a941f181c1ae87731bbe16bc13f82bf09f21b040d692b7081608ac37549dda35e181c2bf84bf2d765ad4884931b018608e24d4c4d3235e0524a31860725520d741d2866b0ec61de403a9183143e1d340d795dd0b75080608b8201134715fc0c480330aaa134c467c57b1b26134c0928149235e43cc8928d3f28c508062bf811704da0624019857f093a0e1c26188f70af6134c26f8211029246bc8a894631bb20394b5a8607035a0f1c04a92e707de3dac7f889a904011f7e2bf87df03111ce63ac87990c5a1ce23efc11700661a0626981251c420ca40a491af28c627740b642fb86da0d9c60f41a3a63209020cac4b30329045e2bf8189022e00cc1ae857b05f6098434081a30fbe150c1cd88c1119a417443e8c1a8fbf2efcad08b4c83475344b45839b11862334837887d0fbe2d5c48283990d261c240d1468184c24cbc802968b13450bee08b82fb0d02204ca40968b0736230c83788cf141e2f749ce8bd4941f2834a438bbe919f2f4c9ce8bda90270e9412a80c88d0300cc17d8117093a4cbcb45839b118e201466e42fb822e15840198813119e283c8b588c1119a417443e839905f61a02507cbb92b922d3217dc2fd060e0bec5a295c916f9233e5e995c916a9204e08b8561093a00cc997968b0736230446690df10fa283c9ce90eb119d045e2bf8189189e5a8c1cd882b022e0984b51839b1056313c08b88cd10fa230c83788c120ba00cc3ef881318370e641ae82fd1a7630e4ad096c916aa1d0c5a2481393ce2f64405c17f16491f7e791958d16aa1c145a641a397b20c1c5c041178af6233443e849d00660a1c10884ff0afe130c60d838711ee05246ec8f37005606b40908f6b1e2a040c08b880b0fbe204c4178003292a068a60dc03306ba0e6417e8c1b1a77))) (q (ReplayFast.packedGroup 6 0x169c4ba4fa18246596247fc40f2add1a5e2b088fe8ba7174c85b402f805e1a5a100c34b04010bee1b582fa8167000c05949958eaa26527cec791259d3e361c0920c877b17341de4f858bc246da162c34d0589212e1a6884a9cb3170c72c4f538a86489a79bc36b2b3d355e0f58d569e4b07ac9524f1581c250ba776c96306be39fc51585350f6a19cc65292a32abd3b0e1a78bb095b3127456c40338066279273fc35f14561eda70fc49b171d00ce00486ab006538562a28b4a90130da44044a0f86ea283a6e6d70d072d202632f8e148b07160c4048cfc9b330da4ae34d8f96a636e45ac4d4f968a513c5a14cfd816a57a265ad6e3172531de1af872d0f6926164c28d0e978b151c5e24c598a8a5b2a55fc48f157d1db6ab187270b750836219820c80b75a041008cb4804f100402d40038006097c0134709891e28f212dc5790e121db412d4027800609940134c5389f628ca565ca9f01c229924a0c2830b7517ae4769036844b038454d41a59c1228ba0abd1471535009e01380030cca060c0ab8d412db206942c24157804e000c3328183044a000c1bf85790f9e37342cf820707422514afb8645030603b40138a2f02ae316c11480430bd602a40db92a90d1108961128a4b09f628b2236c04507a90d6678b81e51e0d0ae69a38e08844b2a6452881cba9562a7a0d2c8c120ca072a013c00304be314c00182651cfe520411281a5159603b404a8093093a35cc95481430742009c0b384db00fe58a46c7968b073653ec4638805020202ac81484131b32147c62d85330a7611b20d2cc530006099473f9481044a060c07683a1093a5a84013839d04ca0d640ab86bd13d606947d490e5029e353c0b685232c1e4a141729501057245c20d2cc470be231dc11582210452176431883470b5234f42fd814f029a050c9008e1f0509055e8a48941188e055c2f84027830624f40138c590af20dfc3e687cf28b6167c9378cfd034a4654b074cfda1ba411481d87851fb1314e0018265093a15fc26282250c6e39fca40902b030603b477793ad18a6184c30a80d919f9260e0f28982999f333c2914c0981b2035c6044ebd9a7a18c2759c9311c8903461bf899a819b034406687dc9cff000c2bf826509865a8271cc51b02d9387e0548f250469373635e945b27cd370e0e78ce09b371514963425b84b60bda6b2c70b186d353e291860924da4d5a6a0cfa921ca053ca5a496789a6259a69ec3dd0bf6148a69dc5332395340e2bc8708991b136422946398b4218e24a4c94915dd314e49e8c590c22314c5f388811919316662c907b17dd33863b782f6999f13643b94c07ab422dba56bc205015126e6035806f26a125963b385ba89c713642714739a2024c6c17b466b8a6a14cc957931b0a3d05560aa8d8e89c71d9c4b742258006097c112415981ae0364606401f803e0044a9a815887cf138c3d14225800625141ac826507ce1af41d08ad7044a18948f6866b0f6a370c3ce466b8a6e1c4c3d794d31c45089613289450d7a2b5ca409669192a18cc3ce85a70bfa1c8c291866b279a0e746a7814325d60892335c5350a6634f2271c41f1906109a1f3c3e7000609944a286bd159615fc013866b13d626e427184c50c4a301a271c0031596251413280270d7a19ac4f589b907ce138c1d0879d0e2a412471185fd093a547c4b2466bad2e19aa1f3d68b000609944a286bd15960d642bf80270cd627ac4dc860f0e72122c26284111c4658d43a985330a76157429185870256231c1f388e90daa19349bc8229017e562239cc00304ca251435e89eb13720e846a790e5199e388c3a995630e7217c411582291ac9333e24e89c91f4246f47e649b98742353c3d087a321ca26042f18c5a8cd7000c4a282651596009c07686bd0afe130c24e89dd1dde161c9d689b90742231c06c8d4f1f9a23a4872866b1f42183c0f186d51c7219540b0957f19c132563ae80410c65320e02296da98b744745768c5783ca07ac7a94c479f62387c71381e71f1930e67b58c1b983607ac0ee8f9c98373f1c0f08f848cd73f347d0866b03ca40aa603d60f13d64122600cfc503ba3e6a5efc6c51f652bb68a58f7a95af59a43d091530eba2604b4f91ed040e4e52568d2cb0a39259632789649597060c0014739882a547a1f3d3ad07ce1ce460349dd8ac61594585466b8cd62772013c49d004d279e2ce927893bf4afc2914027adca24f4013858720f6230462b93f718b52776b4b802720f62c3a4dcd3ad231a36520b2c3dd02ca1e824d1d1531fd1009e5f88bdf004e2fb2409c9810f411f7e8ab91868e7356846234681896612a4681466b896612a464a43e392c64a8c2dd86af247908061a98b9280e342e4afe4033a0921ce2001c033000628e2019c071006615fc3ef857f0312080413083e300e2277410043e380661a040384201800628e403889a3159501c60018a390afe062440994810cd60804001803304c2277c038849d2d162e542b1934307c501c613d815b07061f6418d8dbd00e226e24efc66b093a24cc81448138afe062433582611025236e3828b909027000c24e96a30cd6204c4f38c2f0a6a2d1c5ca89df2de9204e335857f11b640a2335c003147215fc0c48ad129025a2c001826d0066204c5ca849d0ac6161c4638805070e080c95489fb22a206b405f866b0196193412780ff00fe) (q (ReplayFast.packedGroup 6 0x3aa45ac8e1519f24fea4d9c7651366301a121cb6f2b9632dc06492f70c322d6c349873f2d46090a603c38f180e00845b48b2b210e366465b887b16c64b8645292b0a10f2cac5b78d9910e621ec82e88a5264a4ac45ad921b16c5301e8028c0693670da41c789b3130e4014b028b3b004215041a6855f093a44f24d9c38f1366008484385412c09421e8438b3b24162f5a843c55f0e460ca41b4922714063aa4b5d8587227a23041a6905d14ff2d049928b2c93672634ad08bd68ecb1d944d98a7f016628d45a184b306d244fc5b64a7f8eca26cc9708a7f155a2a2c6b890871b314b863b289b32b922d0a4d9c9b31d164b849758a33069e02cc2af85472633126ca0052eb869e151c059855f0966251ca0092eaa5c32924ae48b5693671b0c1c7826a8ecb1d944d98b429d170d74194838304f63a2ca8695971a3926ce5a98a3306524b844d952eb86ce2d124d9cb5716b212745e24765a5d602cc98c8765155a02cc1b4834f0a8e4c523b2d2fb0abe0da434d876490c30ca439489b321521e8c3ce827f10c14c6698c8eb5a5d629243328369069e4c54059424381b212741cd88c10486214475a82c704814c6697580b306d24c6497392cf17a94c662af83690d3656845ee53158abe44ea97dc0c90d262412975c38f04cd4b9e19492e1aae63b0244fc39b113e4bc2967c49d227d06561c5871081cf039c0ca85410c9a4362966c55f00411d96ad08d5c81031dac3b28c5d01014a961ba93588f4f09cc1a888750f4e2164a3852638aaa55323d3c87310ea205c83787a691a31a7c35188d0a33f3dac9dc919e9d6f079c75b4fad82824b82167c273037a360c09982ce9c3b0c8c0b6408188d202041e495589c1f38747078f7903ce3d427bac33d24c53d66008800d02b93d3e12894fe9c870d8c1a34e418db6032270ece4103c207b470e4e419f5e077c7214e259c4a07ac0ee8fac9c4b3dd40f28f4e9c1b383471281e903d63902712ce2503da3f6a706cf591eea07bc7065127809e0f42609d5272db52fe690492050e7525c65fc89711825440e8818f6aa0cf05a4a6784729ddb18042dd4de18eea377c30394629a1b04cc3a593348c33156433c87b30e26534419d8ddb12c638ac30c85ba98cf0cf49ed4281850204749b14beb92c64bdc06486011bc126864b192851dd90c6618c827b2d3218c4af785fb0b5525e62698f3290231c8427c472d8e5a25e4336867f0e32289c408497183362faa396d4dd12f2378439586b710211c6e83392f68b4b11a423583cb086200a227ec5a50cda19fc27e92a30e3625c22d2c5592d9a53742d2872d0d6e268204ec38f01391bfe1c48ddb18ce1bfc19e8d0d144e22642dd4d0d8e26449a633c5a70d6e343204ec09d18ce354a833c66d0cfe3a5280cc56b17813fa61da8fba98e700a46628fe89337066c63943e392c642ec1f1899b25461c64b4a4eed92c63784504867320323292653d067228d165e2cb8eec98ef258c95291ad0ed631da0e0c36d2cad06fe0df81c12c5d25b64b6881e813b02741868ca6a507148c95791c30f7148462b780e12ce9481e3eb943ea273046c09080288eaf0e243ab853327c21f3435a9138a177134c90347afa76e1d6c8d483230a7214cc35b86b5132a16ec38f90bb0f651bee29a866f2d3e1ebc89c86faa0333a549414c678622319a743c56b298932ae265931490db132c4369330987b06b40144a07876a3a1a4fec36d20324d6a4b6c4cb25f5211618894408a930c441c940db8a92036a3eec35f24211f6e2a784f6827304e46c145cf995621cc162c369140d09e60cd8e6483531c6c65240df994a1ee206dc4cb264e4d6a05bc96d0cbe07ec1a78369103e4194412884720de1f6c43982c513fa30f49d38279108a037c06d80b70b9e1f74182882f03514b163a593b4a57f0d34a98496d86d20bfc139896d10893086101838118414ade21485fd08414aae3ac85b4a54b258c73f92858b3a4a12945c49d287131de3b28e95194a31da942c6af1021488e4b18c2f194659a489c85332445419e8338844a4f34eb454c522fa35220f4ab68a00a44f0d7c3919489063a09ec9804139904a246409c52238e261f2435785ba8e230d7439194892cd219bc388516f9946258c97b80c90c0228aa507c48f141d42ae104916e82a309ec1c195b1040a0d74acb81509d5f0d1419f82ba82a30c74391950d02f234740a88eae8a0310b434c90ab09021404435521b9a1e39ec33986671a390bce3d082f505e61884ab5520d8e261e62905c49d27f530ce1b6836b186542b61aa90aca40f155ca1291daa3ef1964a7651cbad82414a8dec367227946de1a6834b14fd46962ee85e12d79461e26c9444a28312a48a0516f870245ba22bc457146d312e1b68c4aa3070d3c584517b869a2bc28b8c8e926a945a6253865926a9452eaf080288f7f158c9a187bea25b129c2548a98a23319649954583895215842c150b9a1725a5a7c4c4b31f1235c2875c56121cb0d54a8c50b9ac8e5a8a85bc6a9092a238a848c0b515e141fe25f8e90a0d30e842f8502f946602d4594501da6f6292a7fecb530d522f5a7f4c55728352b2ea558d1a957f127455f415982b22b2a7e6c54529ad3f1e2ac95609f67151480e4a1d8ae628727d8c03b24153d4e2af8f52992b325431b4acd893a2b32157c49d2a790a7e157829e92eb) (ReplayFast.packedGroup 6 0x1f223c6c5652b764cbc6798ceb295223048328d070e460ca4a2a94832ced054623e947f02a10026194800929062794355876c82a3008c23e8af316ae05444c69227130e2d3c5ac91b1168905465a381511b7e317a0a8c7230652520c0a88b4e88fb2d54011847d21962bcc3c6880906ae02cc2a396f7118241946c188c320de28cc5a290a90dfa1ea41979408901302cc00183250a8e5bdc46188ab0aca0d5c3d28b4d155233b4655832f04f604447ab9571253d1e36011847d21962ca4579878d15e615942a38a330b0a0d5c2a388c11186419483796e90dfa42a4b048b448f1b2ca42b28355140d165e309874506121e3223ec02308fa2bcc5ab880922aa165c4bf8b548b2f455463b8597169e3b945aa480990122d548aa8357169e2d4c7728b0f0632184c81d4809935236fc40489f91596345a4fcc9a912ff36fc2b28585118241945ac83792826524cb1f801d8e7e04ac00e8b44901315e44bf91330d26000c5a98b4b1652129c32c88b288fb2a440118c8b15e62d5c66f88091a1611f42a191551a0911f61b5856527fa3d5c0998ce718ee27e468d8d052246132c23e9288901320248aa8dbe9013337c1b58cef169e20245ac4cef98ee4554676cee5169d337e67a8cef19be2304958915519d9337e832905d1b065bf466f8c7719ed322e0118af316ae26a45a38dbf0006322a6dfc5431699322e2b28dbf0b0905460a88c8b1699432e01185189dcb2d3461f8b449d170c6c0a7876f05ee182c2914dbf919a21f40a84d07a95633da548cb5316aa126c2c488cd10fa2a445a3432791820c9c1bd827b26162d625c5d5bb244d2aee0998ee482a33f2c5944023804605440c18b4695532d54503d5191699008e01181510df3060c5ae42858df20a12501cdbf040e56aa4dbc697155123ae5b68b2b21f62da242acffb20763dcc8ce90128fd70f6480144dd893a341a121c5f1260e311a11fcd5124d253d2011c183004609b2073d09d14d5008e0a880230fd6008407392e709ba45bc5c8855f14722dc45c98b15093a03643a28547047e4332073c1830046054412184dd1472036407344dd84f60c6c0a38939291655f422f43b394062e3a121c15100461fac9738855024a00842af8a39165e2e44475849d01b22e4c2c484dd0a8e0d54a0288c11186231c05590df115e41bc44a96e90f561bf432694c92c262e141d9824290ab23ac4db47eb8306000c135900503060e9406581492552000c2be85970ef226dc3a68c7f157e137651c8b93165e1fac5c340e7971e2cbc5b8869d093615841b784dd01ce2152501cb93165e2e245c58d7121964ac24ebc6292ad126de5c98b2f172243ac5c448f1965a3e245be4877893a0364243485783f6158406c849d2336215c42a852b10ed226e3a28aba847f217c4288309047e26dc9d9402382a2060c01140e7914a226c882402380462e542b18b911472039c0018b8b2be2246445288f122aa2e2424e93aa91e32e445ca8b8b0e82275c5c940e7972a479451c402394722e540118a0311e2039c5c748f1970e1c8c1af8a39065256ec4c68861291258147548b2f018a2e2488f8b85016a281a011cb9514722e4c8f280031d162e2c5b89325123222944788023170d23c67458b71264a245c868874b0d52127406c847925e22e244788b84a3cb41f4597411f82f6047a896c7410e962ae286cca45149235c45185087a0de526a298c4a7193911c6238853087530f2c1e483a89d6b0c1c68f4cf986ba218265bc5590d0a4362645d2e110f5301e1828b26880b08148f2424387b2271c202852f2a5105460a8824314650546121815116aa1274b618311161d2a460bf8b0e8487090c51a8243120a568434980c916dd2a2e2a38b6c8487090c0a88a8b06d215845064a8b871e000c010855f0cca1614466887d245a291a506c66522760d3451848098e82524a121c8090166090c0a88a0d15161274b6183112b922c82545d5c917a528361b4916f141a1274b6185890622230482e935b164d2836ad08bda91d703241af89630d5e28ac72087b49013090c0a888eb10122a2c97d8a0c951727e424e96c30b120c1c4638b75165a201467e480986d20e3cb55849d1366202489e89a9259926ce2a28bae91d7090c1af89b329a223ac2a18a8a91d723acae48b3a91d70da41a688ea951757245dc4a0d9516150c5064a8b86d2158489d834d2b422d02506d5a1177d26ce1af838f0e5e4f7c1354809ad561d9449590928ecb150c5dd468195d22a144048ad484873ad41b48151048602cc9678bd9093a5b0c2d1c3111649090e1b4968119160e5a0cad0a317b905463b285a30166090c3408a8b2b764cbc0a881950cca2a4408b8a8d153e44b460346818486168c3b28a352b764cbc0ca8665148a28f45068a4a8487168c059876504862d0cadd932f02a206543408e152dda2d146038b588487572405989b316d2568412149b386d202ccadd932f02a206545eb8bad093a2df42a28c068b471d944d98cf9146628d45188d9910e641742d18cb7149533e64d987652b922d0c65b8b290fd22d6265bc72306be0ca406492b52b8252224d9c765071e26cc65b8a991516489c4c3898d0cca045c5468a9f00421d2ca494cb793661d9451a838f0cca2914518898d069a00841b49314980f1d2cb6549b38eca26cc5a183290e462d4c59489871406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c2e685610306008415d87292d160ca42c288c120ba1d14065817b2cfe01fc3448043221e21fc7ec90131e863dcc0f585052076495c823487f94da4b0c515474583060e1c3a28161008a00fc0c085330a76288c1374745824e158415d87292d161614006818306523f648ce81ef9c7e3b940f788a30bfe40ea2e6c329070e05248a883bd024220340b696b52e32011429a853d2486119c26290170dc61e821ded2a913f504de9928a36824f049c15d8183077a04dc3a282c18ac21dd4010968b15c2161482290471182417477a87050e822f7209bc3bd024e10dc1c3816f09fe05248a892a913f60484160816b0b9a04dc53645cd82920e1c8a892a913f6048427f843702de0fbc1e18137208a3c747a18e3f1ff601642e684e111050ef609383bd0e8b5694092887f224a13e429c92971bb2058cae143bd8576060cb4583bd00421dd42b085871182417477a90470e821d146608bdc9deb2f6c9928b7e877b049c0c18437070e05bc27f814922a24aa44fd8121058205ac91681379e3a3d0c71f90450206016409b881521ae0ef47fd92971803093c88b42c1824205b44068e050579049e97d848b0582569409281271802095e1df962704ae14e4b6b940d02c202546ec4c01893a3482160d2fb0dfa0aec0c1968b2bf259c416080210ac2161460088c1118a233482e87e710fa48a2160c48b070e15ec0a49151255227ec090922f053a0a9c95785230a424ffc16084d907863bd42ed8464a5f70aec0c1856125d64bec0b5829d05560a9c814826f049a1ba470452fb83060aec2b092eb04de4bec8148fd90dd240ec0f781e503d638fc7d58c751ee54bee25c9028a5d724f4973d19d0b0d049ead2812713f548be40682c1199d203604a816c85770d7c406827b028e0c6c51094d5232608240e7913905752ace1828ab2901b2034a3f81830e46462c0108329245e5a8c97592e7055e2b6455f836d1d52524c3a58ab2a5cf15fc391832925ce09ba975c49d245e203439183290afe3e34973cea9259b12fc814522f83062034391835f27be09ba8c5c3290af605249548dd90242462c15e480d83062034010922f25ce4a2656c8abf0abe12743329411251133b6010855f2d46161496684a919d94b9e917880d030600842c4919d22aa32fe466887d11824174b5192e7264a2dc40bf93fb197d4b9e5ed817f17294b36460905d1472292c944d325125e2ae2914d22917b605fc5b883092ac948a69928b71125e2dfa570c49d0cca2b7455a941315c134162a192b1099648a2600c55f233a45ac58d480d9f1a060c4d4922f2d46300417e816b101a2b6455f836d0ac61a9c1a68d04901b4a2414392a913f600ac1c3915101ca038c89c814909fe05bc7898f35101a38ca600cf8d245e4a241c3915101ca038c89c92a913f605240c1816d0d12010c60092b5891e5aec51e4c019ed648b41278c00a5134aa41c3915101ca038c89c814906be15fc25f868902da4a2494fc6e70f694a261af8387053a09241a3522fab9a3e32916c589233b233443e8b13162a2c3459383732b8d456e2bf9123855e45fa88fc167223e44e2406c10300b204dc40688149f1b060c1374d7ba246524ca17915b1ead2766358827b063a3e344ec8c5d13e64b0269ac62d1a6933066bd90e5198145ee3828b7ea2e31a5c584516fa2e2231a88fc1d100f944165e38d83170143ae2af9614a19b23cca3b50cb8c12148a125c389144e092ca8e49cd84a22732527ca4f14c5272e7c687270e2e272c4f98c5d0d624b02856c6e90dc255443cd411f823e3c42854c727144e03227ffc3f9201138f671e8e010a0a38b278ac53526ed3a461a2833f1d2105e61a2833f02f13b967d581e31c7d3a46b4c955a94eb126c53a48f191e22e0268dcf350a0a400a68cc49d1491345e62392a70be112562bf83ef092a3ffa515ca69264a29ea15dc38723ae28ac15d4a73964a2c8434b8b0c94db15fc24e8a7314d90ea626985551e6610bc1d44ccf999e147a686c079047d049e26981269a17126c5eb4d078b4216743bd4cf599ea2c2a682cb2d28262cf267acaf116122c1c57f90ad15ed33ce83790d899df10dc062857f091e130c7489091145933b65d98baf28262dd2675ca49147e28c48728a4699d329245038bd491cf239c6b84a5da58216ea52cc4af14b1293e5308a4f21d62972673c0d91df5337e5828f8914592aa65548b049957188462e4c8b89f62eca507c545141d317e1ba8f14986f151c5844c0da2f644ea565c54315fd2aa65788d7116112a462a38543186d281e259907a940b208c832885310e628124bfc54317711a6e8a3849b280d11f658485610d350c9e24e849b14bd05465a1801d88fa008c0a8897f140e099457983271522151c503801d01650c9e5488a07181a34642b2854701662a7c259858711820c9c8328d8319d12a465038b5915e61bec0598543003b0de48d88f57003a524a503ca0715e6151c51992c716b1281e5798a0716ae26349138b590df62d3c5a283791a19281e5798b5916a61bec4fcc543295525fe23e802315e648bc519937116891bee5ab9647169905460a880230df52026090816c8f1b151c96346fb95e62d1c1a785470e79054623e802302a22d5c9978e1515e61e3419486fb265e3854add8c5e8df71c8cb028711291259a429983410cde1bec715879b0bf2) (q (ReplayFast.packedGroup 6 0x3d1c5fa424b86d615947628a0c82f7157c124817b0f76161446090651b062dc20bdc17b073221ec9708b7684932b2c2c288cd10fa0e6457c407780ee0c9415d41ef86e204cc89885291ead05ee5088d8282f3127406b8e36818f23cc45185ff084d01de017857f222a05ec0638077024206241be8d17048e0a7c0bc82a311a61ed203bc16d0582031c2bf802f222a06241248077029a07ba124c27b063221fa063c57f005e44540638249024a074414e424982f6031c160802f0492092a13ec9490cc9092e0179155053909260b6857f222a09ec5109287029e4a5c0c48319049243bc0e786070b5505ee15d837d05d205ec0908d17048e0a7c7b7417b85d215fc16082a5005e44540b6807702f6134ca6d8731049617c462396930c6249b429985fd2489092e2698fd72bde14ccb4982a280ef3d64b0d8d1704fa01dc0ae417b8afe00bc88a82d502da0ba415d837d018e0b04152824b062a05341de85f1188e1764939863102f609721dec57f11e6094445185ff084a13145668594862b3d6468b807703dd0ba61608a7285ab4a5c9fa82bc85631bf4b5342a791e6432c45142a385463acc71342a3854634247ae42a383d224c47bd424b849e07cc68b41ef83de3f62124c9af084a2c5a0e8c27b144242ac89c40c7871200bc2bf9115054e0b540c4826303a20a8c090815f1a2e29d406384fd278603142619453047255fc53440c782be0e2406395172c56092c8998533190e39fc0bc86070412092488f42a385aa15fc01782a70312445413180c702da0a8c53a82b109fa45fa158c3891eb2545cb0d824b068a09f4158815c85ab0b5409082c1054e15fc0179115071229cc0e88d1685ab0b04153857f005e445453982a387120a8a160c263057715fc01781888563509ca9d42a78afe00bc88a827b144242ac89c953f054a062471880c6854b15fc017827b222a4c4c28c831910fe29ca151c1d105aa311a14ed6e5163645ac460905d16462c4c9908b26818f0df406387cd0d6e1ad42998e7e83a3091ca8e89cc82fb5a6431a417bace23aba093c7172151047e30b8786805f060c1379497005d046e2b0858480ab2c4c1838b14805f047c18d802f02ce015408d82bd25fe1e8a08dc287023e09ec01780550636051c8c995a721d21df45108167039e24e417487910236025c1f78fd920263dcc81d8f1d0bda171208dc0451fb23dcc81d81eb10a9015613d831b02ce051c8c981cf1272015415e804325fa0ef48ff405584f60c6c0a39193039e24e437781d7248d00be08f893904f60c6c0a38a2103060e1c0178ed302da046c09091391bb23c44104853b015205e406287a300822764137402f823e09ec18d81472326073c49c812702da43a43b8920f024a04842d081b51fb238fc7a190451ee600bc1f783d300a905e6159923e824f052440483bc823f047c194812702f205ec2e6817b024e047c2b0818306520aec1c3857f0f461e74137862d1d2234e425f81d1053e05f455f8a6f2d762aca0e8c3872cfe05b487f86df04b905f6b4b8587192646720bdc127023e05e40c1947f06520aec2bf87270e2e05ec64192fd02fa12fc924831503a240a20bed69702fa18b420e82af205105f62b087a12ce6576462d848b25cd05ee0c182bb024e047ca3f81790e4e1c5c2bf855b06520e1c137817b023604840af82b305463c448eb85bb068e188410487a10c0e447a0bdc7270e2e1ac4a3f8329070e59fc0b6814502fa23f40bd893b04ba59ccabd88a282f70e1c15882a1036a475c96a4179865215fc0a483bd0242203425f92b52051047e15d8183024e05e40b1816b02d2047c0bd82c12b4a13e414e8dd90a7214cc27b429d8afe00341e384bf221e40a432781d1ad76164a0bdc0c5070e45441de817b00a6074426983c72d6907461de80c50afe060c137838722a205ec02981d1097e442cb4282550dd507461c3915102f613fc0b783ef1c7e3d0c78e8f7318021fd20bdc38704920a9208fc17902d205ac0b182fd024e060c1c3829d05560a9c8eb817b077a288cad287310e3a047c6ec85bb0a7214cc239834707a2082401481d107c201f20bdc6fd03060aec062857f2d2e003c0068053086a17840bd8a23078e12fc88790290c9e2b6455f848f1b660db44f84a23804233b4511922c82f715ecad48de1238905e609382bb030605e40bd83bd05820494a6d42c18ac2008416092eb144732fc2c4417bad2e048415e80431fd605b40a480210ac20b042c28cbf25d505e60c1812702f60ef40bc812502ce0ad46768f6f245905e6093817b077a060c0bc812702f60ef415d81830afe00842b09697018a122c25f858725d632fcad28731023e06d449d8f6f02c21a248ac8dd882f70aec0c18127070e04840bd80210ac2456c0bc82bb030615fcb4b80c5091612fc2c392eb012a32fc1e3968305620a84374887f849a311a0bdc57b0292454440696b509a659c4917417980424a248144127824e05ec8c5832902f217360b382bd008617320bcc1790576049ca3f968b02f6462c2b08183065216148ce8f6f0b9b06d49538d070f3d05e6093817b0652060c09081792c0e0af494b838702da59fc13790ad2b9e11a20bdc1830576049c19487292d1615840bd8727036a16148ce85cd0e8b3f647b981eb03ba40ec4bd8faa8b9b06d47b7417b82420034008800f0afe) (ReplayFast.packedGroup 6 0x1acc43d88a522d51ace4e08a2e8d07292c1cd82a7919a21f43594153803a150c0c185cd070e454407280cb029205bc0a98b71219228e41b9839b093a238cb6588c111861a4c34c873f0e86437c8378b8f17224e248d78523172613641eb82cb170e22646ed85bb03660a9c58a86210f4205ac70441538a8600740a98a31165a24aca2741538ac205242a1868310e621d443d905d20de22949c485871a32193c9c8873f27fe054c4fd858709160e6c3f48fb3148a348451e867907865a72327c49d149511e60c183870a8605bc00e84ff2562230446188cd20ba41bc43e864f028e17349c486b7219228e45978b93093a11e439f874117220c8c17b82f5162a43a419e819b2c9616ca35bc01d0a86060c2e6834b0abe0eb400e854303064ac4466887d0b9a1ace4e08b268b9b17345ae464f94fe1acc32786b48b9b173459546b5972a4c945b846b396de4c945ad46838b9a193ea2783af170517365b7859527f517169929055289d16ae17f830d16fd123e2478b4a8b2f126c5ea4595893a28d22c9c3032ac9156e1918ed305ee0bd448881cf067a22642dd871f21f914a614c8d8e8a13301c5c1447d93e6192a23dc4af0942296a1d9c75f170500be32c84a722de160200ec287005e008c00e83b301da339c51644099b5e46c46b443b3850e00bc00e83b306ea502433243bd965a07bc59e43b3850e00bc62f801c864b184c577431996122c1487d8a2c80ab2f645c081ef178d00be017947f00a9065e2598bd280ef41bc5c08d7116f900be0178077032e2bc216acb3b13f22d02125c17f161901de03b802f032e2b2c125802f04c62be416a8b070652261c18c8cd316150b56017826315f20d3419282d516150c961318af90d0631dc8758af706ce4cf2125c19700ee00bc5828a2d0966162446388e9064a01520cbc07706be092c02a83290e462634913898706321ed468386670f46065c980437da362358a18cc35f0e461edc29a87b50f36557c701424b84960c645df8bb9210628fa18cc24b00ee150c02a831917ae0de40bc8a448633150c2b283190966161c46388e9064b1c8c19494890c9a1b5430787a2863352ac525424b80ee01541c483290e46581437f94890a6657043e74077849601dc518424b80ee00bc1258a2c85ab158c1b68c0c84975a2c03b824b14920d54131873d1471092eb4585650b0a230c837807721b1087e34b8a4482f71a5c5614077805e15fc989817b00ee5a2c02a8b3505aa15942c288c1115e419401783192c3e360c26588f110de2804095850908f6087a0bdc0772d160c940bd8263049505ee19280770aca5a2c2c288cd10fa3f2c460906500aa0ca40bd961f0766360c1be88f104f64c2c5ee8f8917ad05ee03b805502f61594b45858511824194b0488f0864b01dc2b2968b0b0a233443e8fcb1182419402a832504c61acc9d08b7106af360cb0f432580ee1594b4585851182419402a802f0632587c6c188f12c6620f218cc57f05d325140c442d5a58e2d02150cbb921f62ef214fc78d17ad092e41592c7172907de17d839682f71d840fa407780aa00bc5848af119be098c57c892316164e8457b836708f9015603b829f00aa04946ee872f0bbe59ea02ac05500ee0a7c0bd8a47064a0d7c1508a2f05aa28da0bdc0550cca05ec2b28585119a21f45188fcb147105ee02a802f1459015602a856503ee0a7c1af8263062a231c40288c120ca01dc150807f2c1205ea124d609165907de02a8077053e0d7c150824b26e22dc202ac05500ee0a7c1af82a100fe00bc565851904c609242b08b070b0a231c5778af7160a210447483090966184c9aa81f7042a3712124c02f17fa2fcc5fd941309662ffc6e284fd0539015603b829f06be0a8401782490aca01541928263062a2304832968904c601fc1748b1d05aa2de218ac5890b0a12cc4bf42e99182231c83288051b0605ee9158b7c80ab00840bd805516fe2c8c1828b9080ab0154188830916e10b561848fd8854309ec18d82e8849300bc565824904c60a845808b072dee23145778b0515ee1f9c2cb42498042157c1248aef160e0c4457c42bb8a8e2cfa152c17906e22dda150c32506ae0b5403b429f85420a9401782bb145a28e45248125064a19942b28585118641bc14f8a3085770a8415d82c18aca33aa15dc02f149e0a8615d8125054a01dc01782c106ae0c94b08827b062a0a849b88b808543159409283250a8e1614461906f05420a7e14f96e8854304941ab83252c2209eca6d82a10e8a2c3218ac02f161200bc03b82bb054a0b0418a826319bd0c560178af08583049403f88dd15f215945c985851186231c8378895165e0d548a096e90f562e1c58a8b910dfa1934a619719170a584c30b84af08110aee15d8565054a01dcb458585118241941608b93064a0c541be831904f635bc9858bdc86331594b45858511824194b048b80862b4414192835706290b0615d85652d161614461906f054a01dc16083192d16159440e858486330c941ab85652d161614461906f06325ba437e83bd03a224da1ded17b16ed0c66596831584f60ba60e8961085832cbcb7488db17110aee0178b0900ee0a9415d961f005e2be41ab832505820b5613d963c85832bc47c48cf50d062c1215dc02f1522157c2c288c320de00bc57c826315510a961c782ba853f1bf4a6d429da122))) (q (ReplayFast.packedGroup 6 0x147c2ab91eb099e1f6414096b500ea029c63944cf8af605248e284d30aae378427b8123023a37641334479808e292c39880010042052408a857b130a284c091811d1bb211e2023c183022a00041588555003a00842bd814909a6147c8e284cf0fb20a04b5a8075077e589cb079263008e40b48ca84312961133e08a8001004215ec0a491c509a6147c158855514963784b07971523d65ad424e931b0c750ac64f082a78aaa15ec0a484d30a3e47142e3842f23d5095e62e865281a712740698d2910e234ca069d3fb178a15146a34001800212740698709000300040698b33168215140c1801d16564a8459740018306000209ad6970abe2ec41d58bae80030a9c06980c50abe045426f816f003a095c37c82b10f1e0b0c0a3850d170e257c5c88545016a26fc3a088c11186231c3df8897100a10b49cf88bb0d3e1a8c437865d099e134446888b7102a222429483bb000204d472d4529937a2c52286d70313664fea158c52917290a9e0c180d31f1a157c08a801d04ae0a9c1589697059645045d993fb170d0b2e5c993fb17b90ac61a8855f1cf61cfc90d82b105962e1c5b885452e2d0b2e2e286bf27f50ac65d98b95170615148de42a78d66292a12bcb6116ba57445b740d381a6095c7c68b41093a007459581150b9a5c0c59e96f9178a2cfa08fc5470abe39a4158858081a7060c12b849d1f1a157c08a801d05960a9c3af80d30a8e0eac9fd8b9081a71d7c08a8f8d04ae007416582a70abe05bc3c782c30e462e4c4af8b910cf21d042c48653118223145c2905d21be22bc3f388bd07b2143434f86a30a0e14bc26889c701a604d458a881b0b36047a3c7c78f2e0a1ad23c7d7030b8a2dfa3afc1151f1a007416582a70abe1d7c2a393fb0b0e230c83796e90dfa3e8458a81b10f17066c7b9475f822a5be43918b92854f2e54294855f2df22f742a382a70b0d0b2e5b78b5d06da571c89f887316da4174b7c892f16d5095e5188f8d0ebe1e1c525818309fe045400e8a390df2171451b814705020b2c2458d21116a059c12b4787803a28d23afca4b03061ace00e855f0cca161c466887d0ebe1acc51c475f8cca4fec551473d8cca157c51a8a4707562922398cb41176621c45ee46f9949628d451c9703148d160e5a08bd721f62f72294d70917b511e637c80230b060d2c23c839710e641742948c3b16b11c8e1b68cba8e2f1554007800d02460f2c931816d0a7a00fc04a84c508cd1be65258a4514621fa451c46b78c0e48620b9c49d02e5165666296268b071adc51c425b9702591c5b8421d8d521a6454c415389362a6208ac1150e2e054c10e8115147e008c393961c82a7087408a8153166a28fc5a68d9910f6229443c88052b9233f41cd8bb9174e1864b45421d822a1c5c0a98115043a00741d293eb0b0605245b1825b093a5b0a2c1c01d0cca2a9c56e830d2396525c56d421d822a054c00e89e10abe087451f8b6317760c3449294971771087608a8153147e525c59a8bb921f608745de96d1174d156e54d83691b325bec5424115822a060c0a985950df2401400e8b5d17221c2c51c8b47165e0e9406585430ac2160c2ad46f9822a060c00e859516ba2cbc51c8153074a032c2a18561093a0e6c461889720de4e245c987231722501438580b50ab5165608a8153074a032c2a1859500461be4802839b0e4f0d2c466887d0732424c1868b548df3008c00e8a3114660da46cc887310a2466c34991e729ea340caf38a470e7e16ac9b0459582a6150c08a83a502921be42ca900504b624ac1cc425b85fa096c2d54595803a2cac2ca834d0ac20e6c89e88cd06ce21f45ad839905fa096a37cc01d146a525c8028a45148e414c341c30d2d81045634181150b9b060c597436f938a2cfa08ac183022a008c34185cd0a86054c0108b470abe4ac446388c5100a1f9c1b78b910e16164c5b8814708be032c5c88cfd0ab7156c5c3436fab962dc4064836f0d26215a08ac6830b9a054c0c18b2f003a1be42a1816f0042257c95888c11186231c46288af112e22ac837880511d21f9c9c48b93292e2e3c259872317221c2c7058d0502260454861859316e2051c22f80cb01fe03f400280ad016a1f5c3f08815111604d41dc83d922c1164e38585928e47525c5c796d123ee2e1a38ec367128d1a0e1c780212562233443e81530d06008c1a5944f0732424c5a2830d2b962d52341c38f00424ac4466887d118641bc26585430d064e24a27838f0042157c0a989c107320c344358b232b962e0421696d116e91a0e1c780212562233443e8153003a2cacae3836716b6572c5b5817f162117362e68a412562233443e801d0d6628d2050cc030141054e0a986830e2f060c5c4468382a62efc51f8b3506da32c20a9c68302a617340c186b7972a47945a345cd830628e223cc36906da2d62165ca4b1462559c51941538a8600741c3818308f200840a491510ac217340a9868314720e6c46287e705961cfc3b08b910e161e2c1878b148597150c1cd88c320de4e245c988c7100a230486f849d165e032c1658b910e16156ca748b868ab70e6c46287e7118e201424e8b2f003a2c540cd830f26ca03f43c780870156184c5c2919f09722e3a165c0cb2dce4abc1eb855b05962e1a341c183003a150c2e6868314622d0424e92a08d0700742a181830b9a158434185432416) (q (ReplayFast.packedGroup 6 0x13340438615080d067e0e18347065600747ec84c70026067c3ae87a1260e17f47b985230512057c78e419f868e0d6c263912f0c9a000400e964b04d23dcc37f819b06a2150cb6e8585163a230446188c720ca417442388e9145e2c845778943164e25a40fe86d11b060de4b1f94a70e921d1c34a8b131af604c4282812f07d6067c7b441c38b36070a2e3d04527e240fa0e1c01d068e0cac58881c327e24c5c81f8f731ede0854b8c8e9c8b4b23ac51a459b868e131c009835b06563f6400e964b04d23dcc588859503ba073c7d545958e8a3dba2c0c99f0f51156e5b18b6f133e4cc2266cb21164a516458b44a7895202d426641a1895202d432c9169094e040407e81a100ae220a266c0d72809044e38584cd022651ca294c70b2c2d05963ae8164894f129c76894a88a1b15944d544658ac611920c9c19313110e6e2af8d4281430de406b849d1b960e6c83088230a561cfc86880a089bb12e47b544d1861e566223cc9c5256111961b686a688a70de41ba8cf6868f000428c42cb8c2a239a140c14105010ac65c0938916ed09668418b94841f0ddc85b417ba0ca41749e2413f827e2dba0a4cc8b1695051600e8b2b16c224d45b640eb81d6054209fc19b164d04d631b903a822b270c5a440eb969e5c0c5aa40d380022bc2052d147168d02069d08b4c80eb000400fc01d15e900565b4935f16dd00060c1808100020e2c2be8115003a00541d281491452134c28f801f0ef2255403a874d2cba03ac79980a50aae390a00ac081004600540008115003a278409f8363026a0abc55f80d32a6a096424e943b29e21a0454d40d3802a04d4157848b0002278409f8115003a15fcad6845f02c634340bd80d31dd2109a09ac0150002278409f801d06c602040118115028a083ca9a82590abe5a5c2c388c320de04d43938cb484b3114c97b420f800227840a28015027e031408a801d0afe56b422f814702c634340bd820f12661fac6dd8ee9084e332a107c01d0e7905ee0bd92f6828b0204135413f81020054000857d022a155c09f82af12c62fac06492f713a21ec433986af010a30d4b67815f08bd04fe1358beb01921b6481440e59d56291a071d4f1148d034eb5d84dd159e53c4a1d4081800200542bf9497224500560c18115000200742bf8015129611e41d24015802a127400e80d306c600041c5811501c603940a292f7027e117ca9a8779232e13444998080827f007408a800101a60d8c07180e525ee051401189e10abe15541c5857d0afe051c09f81092a2658aca8b84d120f20d1cad68085041e058c6be800f0372181449e8b150e4e161a0a2cec10e4a189c1e486750bce4c3427c40e584d6038e00e80d3000204542bf949725ee35441b1838b0afa119422f80e301ca33141e580e705be465435080c921e6545c12c850d09ae0b6c38b919681cf3c7c06440d380020454285826e802b00041c58115003a00541b180d309160b2c0a282b101ce117ca9a877908a614a2073c01d022a00041c5857d028e058c0bd962b1c82039a294c4d1232e0202158c01d022a000400a80d30596525c0a2c48b159a0efcaec80c913ee1b5caa040e78aaa051c0a2813f008e169441f927481a7007400a83630cca00044f0855f022a0b2c07380d30562117ca9a84530e79143692190f288a70e2c666884301910ac639f855f000215f4229811482f739dc76040d3804600042c388cd10fa05ec069875b056105ee540817b158d1346b15965d1be9039e000801513c215f49e380e68797155427b84f909ae0f2c6ec40e78cca157c07344658aaa051409f8109008e475c1a3853d041233146da83cb09f227dcb12952508ca00fcb3044cf828e3452073c58719e6230a00ac001071615f408a857f002a142c073848b159a0efc97b8d512bb21084ad68095232e362c33f8468823b057c091811d1bb1039e08a80010a16005433289e10abe007416584cf0b0e231c46688e910fa134401182b1151e2b14561869d01cd142e33c8bea89a3117c2be80e501c6331426882810e361dac6ec94dd14125962268c55f0cca161c466887d08be03940718cc5292e354400a838b0afa58ac26896272986135c5048dd90d1235f4b1b44d18afe131480183d9157a2a94a278ab0899f00044f082cb0e7e0454332855f0afa114e0958145027e161c46088af008e132428542cba5ee0002158ca0b0ab5034e00e91b7022e44f2023c5550a7e10c493140018306045400080210af605248e282b1008e114c267849d2d2e1cfc2b1801d0b0e327426888c30ec241bc5c88b2f01a64f4c16544d1993a5b2c1b98b70899f0ac438482b1022a000401084530af605248e2873f008e5a5c64e8a3888a704540008021099e26145098123023a27ec13542b18306045400082b10aaa00742bf80210af60524269851f238a114c28684790fb2419c6f08c7f2c1e5c5498d8461089a368a23cc47908a6134c2bd81490a3e5ad403a80eb09a2583c218809f0d425492286c1150002008423c857b0292471439f80470cca09ac268914f06ca524a268c47909a615ec0a4851f0aaa5ad403a80eb077e12e4aa3447989a615ec0a4851f070e4544b5a807501c61652229c4d30af6052428f91c50c0e31fc2178a092c1e5c54b5a8453229e0cec79640478306011c0008021022a292c23c8731099f15ec0a491c509a6) (ReplayFast.packedGroup 6 0x40a200fc001160a000400f83470026000400e964706b6155c31b93a90492310c57a808115dd09266078be71856070e309808081a7066c1878f548103066c7bd40138102004c59a4081802602040e180d30aca150c1b785848387004c04081c3068e5c3c1318a310a862ccca488b288387070c04085650a86004c1248b3b0b0a23143f38b3d0e16583458642498026034a0e1c08100260d1c12480d303862514b0f8479167d070e2b2854303862cec6168b3e8493020400982a114620d1c4a2854316762cdc50392b1165223043d7906504910a8600982d50101070e2a18195951252ac54140d3803a2caa040c01301a501de187966c8027020400983470002007457f8077032a070cb458bbb16c63e7c5de41c3ae1e5a8c5d3949104c62d320cac00100262bfc03b8565054200740098077068e02045b1835b03862ee425981950a825a8c64387b9281e19347e39281116506561a3835b003a0004009808115fe01dc5dd8b1b2c960a940cd830f063e3d72040c013068e00040ca8a3f15fe101cb458bbd05822efc24e82a520f60202160c355065614342578b9905823aa2203c56505410b0636786fd0e7e16020cac013068e00043d28077032a5c3c1318aff2d462e9ca4886fa832b01dc1a3801300022bfc160894503290b060008347002601dc57f81c30aca1e945dc8bb509660b0483288c10b0e42e437f89c30df50b063d2929b1b061bec3d78b768387004c03b800115fe06565df9083177101de51f801380ee004c0ca81c3058231449c442c1802601dc0e1801d0d22172a0e1c001003a070c1aa8af50aca54645b541c3803a2db20cac013058201de03b84c5068e5484009801d065618b44d185e30bb6167c2ce86fd0d9e1cfc3be8543071e00040e183550f522404483890b20ba22b445284072c3e251426380c509ca1654a5381948b2b3d1c9848afc89cb150c1aa95210dfa1ea4480905d06561b3c39f8a2d294e292a203c54309963f6481d8f731e4a13920e1c3470026150c0008a490386587c4a284071611131e4a2862d09721bac13186c08387004c0e184c5802613142b28595098e171c1a885430c76165c5ea8bd90b0e1c2c46287e72c1a2c9231dd0fb2a322f4a2cac4c500260d1c00e832b0c7619744a2961f08f24ac42cb88c120ca44142ca930721a9197600984c5098e15942a192c70b0518ee2b285c7803a1692263c013003a131c5228a490e1a195c2e344c7936e2ab2262c0130633000466f8b08803f277418c40138026131c00f83472e1e03142a1964904c63a748178b4a803f004c00f84c5068d131e00984c700020d1cb8780c51e8e3a7200fc001003a007c51a83470a865924017c26302a1004e31d8013068e000400e802f06a21974582856517a61c2c8b588c310b22c84a04819b061e4e8a32ec01d00020d1c03b80130c7600bc1f78543096619742b285871186231c46288ab100a1f9c340870b022658344a1922b13ea02c405696ac8d0318ec259865d0aca150c2c388c7100a281c00e8001068e004c0178b5506b6592c59180d72456066c75f807f049e41a232ec63b003a00041a38013005e2c1c2a1870b15de2894829402f96d2150c57a8b6b162212cc2b28587118e23a41ad802f26aa2d84326912e8c77291400984c70f0e159400e8a472bce45ac46287e72c1a28ba263c0011459004e03b85cd035e131c009834706b60074b25878b1641004e1a3832b0966004c1a3894506560d6c00e964b0b29004e2a184b306b600742bf964b0c7619747b584c306b6004c6ed912f0cda1894409465da58e04fa31dc4b30b2b3f647b9828b03360a247a98b1c898f00745b481af003a0d1c2e6832b06b6150c50384b302a2592c58884c70f5e1652263c565098e161a0d7c01d00022bd41a3835b000200740d78aee8b9b0d1c00e84c51469166e9c38a4a898b0d6c00e8495945e06beb25878a80ef01dc00081af092a2e849e08afb0aca54645d14495892a01dc00e81af0d2212bc26285650b36434c2e5cbd90e1641122cdc01d16da43945b544c5800200745848b0724422bd224ac1af00ee0b0600082c1145906be1a381af14761254b8780c52e1e2e5c250c0b51d39125600e8b5f14760d1c1ad857f173e12ccb2584c511f22c5a0d7c3470afe1254b87859b035e12bc96641af868e5c3c2bf81af147a128425f8ff08b375c3c8d283cc898f230482e8b6f06f200520fecb492d7641ea08dc14b214a4e6203bc34700ee046c263961f065625142a1838f000200742cd85cb0aca1614461906f27122e8c59281fd0f15172e86487e51611166e5b68a3516be2bd45b784af0a19131e03b811b03874ac4461906f068e150c000801d1b1a070c23c8a492c92115e1318b5683874ac446090651b06150c5b68a3516b659243c6815127422dba08dc543068e5c3c13180010236231c0e1880508ae317c5194457ac922c3c5a589bd1691070e463880515f62bbc57e89bd1459067e22b8b7480ef0d1c2a180010386067c03b894513ba161418c88c320de4e2486c8407a58e2f720fec5cb261a4c5c949930702da1e7c28d89ae80ef067c0e180012c3e07f423c8b0925622304461906521be41bc6c1807721b22e8c8d4869301ae4bc20fed61f0abe150c000847916124ac446088c3118e4194837889517ba0de4a49963f21b22e8c5ea85970a0a)))) (q (q (ReplayFast.packedGroup 6 0x5e203bcb4106f201d40bc819480eb151459940558002007c578402f803e0074595802f167e015459e93d3121622948518a3080ab007c0178b3f057628c41a3832b003e0074595835300022bc496390a302f22d04461837120de2cb40d787a8805f007c1a3801314625c3c59d964700022bc42aa90831682264c59b83bd0e5a1a6c594401f80ea007c2b280770f4a151c0178055010212741d5814481030e9c51e40558aca291c8a08bae805f01dc1aa85470f4a0154009802f068e194c25c949b0cea19a448588a501020344b7b961e8103004c0178055097201dc1aa85472936242c4528901003e15942c3817b0c9d01de03b80c501022ec42508a4881030d1c00980c500aa01d400f801d06b6155c3db93cd0e56199c04080d113424c7404780a101a603ecaf68279163903ee06281ef033e3a72069c4a716c1023e1248b6a810300bc02a83470026155c9e6866706b61edc39587190b76188c00f8081011e098c6cd8148811f15945d98545016a035c07d40819496098c629407780aa00bc1a3970f09723464814405580ee01543d28075003e004c00e8081148a2da45e994f127a6587c4808a2920ca58245be40818d2e015203bc01f00aa01dc14f8a4480ef35c4480905d12c2166a02ac077011e292402a868d018a2ec488c93ce80ab0d1c0098077011e165c00e8b6d00ea00bc00f8a4906a22f641f78055145258a4b078b8102221bf404040559492035c1a8899117b21594b0f80552516162418f9409280a4b0c095812f11860ccc05880ad00fe5ab40b6885903360c3ca3a408fa2b60d1c009802f0aae4f3464395810a7215fc21b83bf2c4e4fb42e6849d07de40a47b98ffb08ba4b2423981671d3a222c7b7808f1c7d028600e81c280ef007c03b8bd517ba420c5244077803a004c26f801f005e0fbc03a80770142034c5228d9b1759034e03b8013003a137c00f802f07de01d406980a18aca292c5ed8b6f17ae2ecca5488c3118e211c40288e9034101de03a801f00ee04c45228bd3093a253c06b86a517864184832874311822df40a780a0826301dc00f80d3a1061994a55407780260d1c1ad8703005e0efc2ab8075003e00745258bdb16de2f5c685835113862d6403b8bc909a658a4b0784730222057c37e80811706370c504866d0f71020618182732be6582203bc01f068e004c06b8999003a2dbc03a8bdb005e0fbc2b2857f03de4a2c5c1812b026204bc9619405063e0a0405880ad0e2e07140dc80d280eb0d1c19580132c8e00bc00f856500ea01dca9086cf0dfa1c9438a873f010233344a2897504ae42e424e85871182230c832906f2dd24412040c0810a8e5ba4480906520ba4a6ca53826316b10206b108bdc80ef007c03a83470656004cb238565003a169403b8583093a02042a390fb0b0e230c0bc906f06e25ba45be81af8dfa1d6c3ce4081ac8e2f54b23832b01ae270c5ab9647071e2c9498e819b2b223afc12d8255235101de00f80750f1a0d1c0099647003e020403ac3470656004cb23802f003e199452480752a421b3c37e873f2dd22404832905d294e292c666894506ae28da03ac3470026591c10f8a48805f007403b802f14762d7c03a8ca9174101d60178347002601dc00f8a3b06aa01d400e832b16be2c5c98e959116e60e741318ccd16921fb45d2402f83fa01dc2a3801f0aca00740d788c3118e41bc402827d095e00bc85e8b23010e035c07f402f80ee151c00f801d068e07f42b28075035e230c837827d095e41ec017427d946a42f452341fd80ee151c00f8565068e0cac73486fd2dd2242c45281af8b0e12bc690407780ea007c1a3807714762e8cb878b970a8a098c0fe4077835e007403b8b6d14922f6459284af0b12066c463884109a101de03a8347003a5c3c2e684af00ee2c445b08087016a371203bc5cd095e004c2ab834706b61edc37e970f003a592c00f82490b12098c46088c520ca1f9c94d8077161d09260628b2301ca09e20e1c495146906be1a38013003e01d42b29647149212bc592808713b6115a040d08317a901d600f8565010201d45cf90fb147501d600e801301021e9403a801f0aca15fca2c8a45164212bc1244081868e004c00e808116be2c5c5cf8ba32c8e0d6c2ab863717424ea40e14081803e15941a38013000200740d782970c6e4c7404082a104fa28bc2668b210b0a12cc1ad85570c22231c47486d50c9a1ee2150c19b0c2e3dea040cbd3164618540404297835e0d1c009801d0afe591c592859704934c740cd91b2835f007c00e8b69146a2c44256808701ae4b0a03acb6916da2c445af84ad0595007e00f8001002606bc58480750492007498e8a2d15de0a5c0cd849d09b90a5e516887115f9092600f83470002092403a8afb052e5c3c9108b08852f000457d857f018a3d3423d907e84930004583800115f600041a380132c8e30dc1958e690dfa092448596e9161109260008c37114a158452c8586803f0004582801f000245c200fc001160a004c2ab83472c8e007c000801d160e2bd41249581190e14e467786fd15fa589c088829715dd09261a3801300022c2c2b18a2d0966007457a9647160e155c00f931d15de066c0e18613061e3dac20b824909a613cc37e872b26ce3af40a78af68493066c5858b010e823dc46ea80d2803f0c641a38013003e000419395811a9a) (q (ReplayFast.packedGroup 6 0x2d7202ac025004606e2012c1b900aa047c000802501923b04ae5949724464bdc3498201015e039c00080b308f21cfc1438113023a39dc17e95c51206353a08ec9051699044e5198a372c7228ba073c73f000201549118b81164a58e45ab40af80aa525cae592f70e7e047c064869314722d1c5b882a1162900960dc802500aa0474ae580af148a2df44c790a2815f01540fe95cb000202cc08e8547050e06841a5855f0afa15fcad182450966251ca35858706ce19340bd8b750226039c7d08db5015d091651b898f20a507f600080b3023a151c1a5855f03fa29145a9849d280107f600080b3023a151c02a834b0abe07f4259894728020d9cae58b4483fb4c64519411d850e015400081a117aa2924ae58b8105fe2492012c1b9023e000405981fd08f20a1c02a81a1040223742af857d0afe2e3c70f8a391712568ca358587170e1934461811320de1ea437e8fa11b6a117c0658025168e02be08e83ca804b157c2c388c711d2201446090df0aaa15f408f869d004a227c05741fd823e0a1c02a8001172606861c595cb06c21d5c97b87510341074651680d915e5065e53180d91815052606b82ca822701d404f959a81c7249c1524055800206e40fe80e30292142c02a8bd300aa038c0dc81fd0292142c2be81130d0a0d84381909f0e3207440cb86fd050e57245aa891f29ba289c26794f5105a117c39f85ab16fe032c59189d5139e077caa241d180aa291a0a4c11f00aa2e440a48021136607420fec11f00aa2e4408f8149004201543b281d1848a5bda089c055023e2e42057c3bf1709015602a81b901c6155c4d2800080ab0b0405780550372038c089949700020d2c61794810a82074424741138abe044c9588315147d044e3418054815f5c2402ac0e300aa047c51c800109660d845c794d1157d015616081b901c6047c2af85891182437c51c800106c20154a68949701921a4c5c38ecd168d0156071811f0b12000446287e70372015484f86fd171e583458a4055823e16244618a39118a1f9c463880511561eec5c48b8f12be2e1c38585290b26044cb068b711bc6032ca4292c3015e01520dcc11f0a310526001800081c7052408f800100060084a78855f0a8e06e40fe80e3175e12a42c38245919a21f44e08b2283fb06e40fe8149023e0004001802108f253c41a9854701c62eec851882b11862334583906f10fa15f497b87ab0f52513c32686fd16fe53740a382811d2a04746ec83c9017e584a071c149023e000400180e3004107f60dc8149023e0004001802129e2038c5aa8369259d06e60a4811f0002000c0108151a9e22e420a4cbd902923464b8441499726047e000825f04b625140fe81510046047c1ab837f0afe052485c80010e2243ac0768173098606e41958eef048a0384529425b823e0d5c0fe802302920e6a0fec183074e05242bf811f06ae2514000832b016607f407682af09860aec12d8a2c874f052408f8357073734b40dc857f055e130c076902b1dde0e6c07080d914590e6e5aa8613161d0b060598000837315fc07682af09863bbc9d6927915a6283c52f4149832a047a012c69d004a052436880ab08561934921853e834315f4501411f830600040dc839b02a20d4c2a380032c3e157c1ab857f29e211e45198b5515e62d4c5a6832b034212cc2c3946b023e230c463864d1692035c8378805077e03f43d480ab0dfa0b021cdc1b90a8e0004001961f0abe0d5c1cd849d0b0e41ec46088c7160a214447480d90d3a4d94369824103ce2bba122c4b30b0e23044288a0717c2036434e9365048a3b721cdc357145a220452241b996ae0d5c1cd849b161206e4674439b86ae2f521b7c0d91b290d5e1328000868f0c8c68e94be864f5824adc8d6a8633226c57542d586460b3e68e87a083f319a4708957b03f10b2e0708a9c85835c84a9242bb85762bcc57b8aef0602036476a42bba17241ec15d41fd864246a49db875b0a6607f49e691bb0f410aeeb238dbf15762d1212dca41146628dc12d8a2e8563167425c89d6854b2a3c0708a5685430a840de886310a6036412042a186024d3a14fd1a90d560284191875b070a4e8486a82f30c4e250214bc34b28c10a167d18f8f08023862047d3e90682023c19d875913ca4a0c957871f0f6d09f629c933284f304cc99a425b86020dd416742578652340212acb2f16ba066c58a42498282495210fc52f090104fe09f8b4081d703ac5a341fd8eb643548d6862523d907be2788e1c83a30da41cd41c58136481a0e1c34b271d06e634e852b026106be1858b2083432d5cad18b4a832b5204000417b91862334837887d289e0ac20b2c62502c905e618d81d08293158443b414586d21522098c56f23b100be29d802e825f5be48a140fb8a9e3a02069c36b08a503462b290188143169c942408f8ea6461a040c15119b501de086828480eb02f42024055805a5ab2017c53712d5007e2a5859880271a649c14001803e0d1c000802f00aa01dc578856500ea004c59f801d165628c41a984a90b0e230c83790bd0f522cf437e832b2a4239a459840558002007c009801d15e2159403b8055167d01de00f802f1665015659595a31675004e0098557068e007c03b8993166e0d1c009807700aa591c017801f22b626841de407780aa0d1c00f802f168201dc04084fb04c629f2040c37900ea) (ReplayFast.packedGroup 6 0x47b215dc38925e90abe22493e2854b347408f42a180022dea046c001011a3392140c001163d096e0008b9c848b00045b3420f8cf24a3469d9533143508060b587a283fb07f46088705182d07f63838d6483970e5c0d7c87320ca56e20d0c5eb0dfa23244769038832b00044b841938002590a0bdc17b19421c1c632417b8e0a1c2c635417990e60ec20b9d4d30b75054e5d48c4882a30d2c0c94069800201a209bcd5920b23572093c75512dd03ae1b380ea822715ac2a5886c81d70d4c3d383928167197c05a884b274902be31682b1134501c61a9854d0cbe37dc19b8070806f000401b408d800236143f78d7480ab0fbc0464023a25a0c62001c001000500762b592f88007266c65e40018002008c00e8261000602bc4918003058201549928919114a162424e80ea80ab000c0578001003a008c101805501662df45c08cb7026e2dd2075c0af0006000400e80230406015405982c10cca29245228a37196e1d2c2988a3c815f03ac2a3800300020074011820300aa02cc160825f16e22e3c0578a3881d7000c000801d0046080c02a80b30582097c5c98b71171e28e465b83730e9612cc62c8b868007044c075834f0a8e000400e80230406015405982c10abe000c5258b830e3a2f5a089c001003a008c101805501660b042af825f00062f745ca8b83034232dc0bc8587119a21f4a4a8b2681670d74a6a405580020074011825f0a31006e61080e6800305cc02a80b30002006c5b487c516b9000600d8b6d0036044c000964716d628d45b484b30b12230482e801b00062dbc16096fd024d000600d8b5d16d2000c5b7800129022d8409bc5452739049e0c18af4822702cc2b1801b16c6150c51a8b690966161c460905d0046000c0938b5d06da0052059c01b00062dba057c3730e9612ccb65401b803602bc011800104be02cc160855f0006044c2a381370b09044e5c985c5170102ce160855f00062e0c5ee85470b0a2304466906510fa360ca2790c8815f01540118001015e006c10080b302260c8c0a9836d02a209840d78fd882a7006c05781130646158c1008b9311ba1614461906f0f521bf47ec87a3051a0a2c78e93c91ee5044e16081132e06248c5ec415189663732089c151172502ce08980af8036000c5ee82c129e22f6c1918003172a3f641858b2680370154059801b015e0b04001849d0b1204de46088cd20ba21f40bd86b4815f0b042b186650b0a230482e81368037008c000825f000252040ca800106c20b0405980af0aae054c1b697030036486c39091350646256c24e864d0cde162468e88c7119a1e7c474887d0c1e0ec436a8b208037008c4d9801b04c22f4a0a9c0010582158c5c38545095226fc46088c320ba437c0a98501171d065605981138ac6199451c834b075902ce057800314960b04b0e88c1119a02cc832905d10fa2e0ca278d8321ce1ad2059c0eb00020d8400185570f4a231c46688e910fa02cc5ed811324361c8489a832312b62b645eb864d0cde1b5468e93f281d7008c000800304be2e52057c195015e5a2c16080eb0002008c0e5825f1711072e00080230fca097c5c94195815e000c5df8bdd08f20b02057c195015d06860018d0a81d70d2c232830b163611e459240afad4602bc2b18585119a21f4075817b86963b3a075c2c101d605ce000815384c2008a075c0af00aa03aa093c25f000103aeb5185630b0a230c46090df20ba28e45c786770a022e1a057c0230002098405740b382fe000c59340af8afe130c0018ad920510156000825f004500968d88aae80470b04057818300aa02cc0d084ff02e6054c0758025015e008c5ab849d0a8e4a82075c025024e03aa0a9c025146502ce0578055016600940118001290205cc0bd802502a62a6433293848167009470a82af01662a3c9c28a98834301540128dbf168e0db4057802306964c5202ac02500a905ee5ab8b530a8e006a0b9c025168d02ce0128e150165006e2b1836d003502ce2b18025015e008c5a3836d00362d4a012c1a10166568401240b3947202bc011834b004a0004059817b039611e451f866506ee1aa414c820f11c6244c0b98a3a839700940bd800103735204524417b9f9a28f208fc147249d00960578183000202cc2af80af004605ec2a3811f004a1274979417b82f60004001948117b905ee0578023000202cc0bd834b06d2157c0bc913a8343060c057417b815e060c08f4179800615145d941738916421a093d6410001047e0018b94823b5c3c0c440af815e00042bf8265031102be057811d023e5684579411f80062c2a08eca2d015f04745a9811f210602ba08fc055023b02bcad0800317ae02bc94d906511821a2a089c00300022f749d88bda815f02bc54c86650006072a057c4fb00062b9c33285b680ab000c5ac40259496000e00180250372525c011400380aa02bc00e838911ee039c001820306ba06e42be951d02260ca409395851e2237640af93d7144e3d3c12e4113a5ee0324a8b852481cf0d7418d90ab02f209ec9438a21187902be0128b690002044c057802501ce2a2c059855f00aa05cc2c388c320de52940dc88cd10fa231c474913f07320d9c08e95cb16b50476012817301921a4c36987851be63492089c02516da039e0128b69015e015401280010eae2dac07384b3004a47ecb6140e7804a28d2057c025023e))) (q (ReplayFast.packedGroup 6 0x115c1328068837b054c5dd870d17b1054e0a9818709b9054e26e81bd030a054a0decd5b1a620d3c8458aaa823b053c3b38283238a0e2a046c2a1037a114a001c4c308ae101408e800304ca115c01b808d032709141a5847a811b04742328457006e0914202845709860474001803705020b9c130845308f60a844da857f10e61cfc83290df08f60984adc8449094e4bdc04640038502000c01b809100e21192001c03706b6098c040964b03060e841ce8003220e075400b80190b52169c21d4003880e03140018e5d037a0a82001c19501aa000c0de8e671c9e07a40f583092d22379c736848f0c5a552a001c003095d047620284570986047433c970f006e0b9c1e58351290253446ed8619251a0cec19f84d10e2611e413386b1113216ec31086eb091612e41408193072221e4420880510e6217c150825b010e03fc08080cb22a2097401081bb0c121d2c0f8904d05a2085413984a086a315641a89497185e0e921a8c0372e1e0f2c17384b304c20d42259c4d105ce064c1c8887320ba0a8423c86630e8611721e5d70f08f5064e0c9847a874b5c3c00080370796142c06492f7251a11eca0786930dde1ddc1d280cb08a652cc04843cb80020f2c1a8c479073221cc82e8350892b035c06c84c48893098491184532c1611e2046c08d08ba26c423c44078b2a197424d419d86aa067432d821887971254224907d07950d4614c84b31362101a19bd6870a921584716421782f6085c657433597b21c2c5de42918b42254210bc7a502f6327c3868c6880e30914038828103360a4485f821709850a46332847b0502066c1a88849108e0cd442d887508be19d419b82908ceb0a040cd84370422031405a867680e3199423d828103360d4403884c3042e2124423885b10ea0a4c19bc33329410cd621b8211018a02d4140819b04224c7473242178cca11ec140819b06a210dc10880c5016a24b410b864d066a0cdc1d8887510b20a449d7867708be155c33a467789c2398494b8e828ceb1bf43d9466588f6199418582808ccb00dc122465d88ae02d423245a58b4a2e5a327c4bd0c5a107c3d091532dc1129625285951d1918ee2e395108c2f17cc90f45eb96e21d0c5ca45cd8b2a2e1a2e5d66b1491171e4ff804f2d6d0dce5ae8b5b16de2db41b991108b6f391c3628e488b2f165c78645a58b2a28ea2cbc5971e2d166e7498e8307e63a222ccc70f035a52f22cbc3f31e15165605a80908b27351417f8d768b134bbc8f445878cfe50a22c2c04523a1160e89583cf008a05b22c0cfbb1f8a0ff47e7457f86960b14a10934e8acb433c5aa4547a31e151c7f186cb1fb9151e8c785470d923f6a2a3c6c7231d15162a2854683c307846fc8ec903be3aea0f0c5651be207846f7456583da3ada2b1c5631f2e077c7b3456383da079c7a4456187ee38ea2afcefd03da3afa2aacf6b2da638d470b454988063ffa03ec07d1ae50c4e1a783128a8f0c6446b85b48a8b49bc2a1c31925d914c6a0f86ba8a573e2c0f083a689f70cecadf42bfa5c60afc2ee84fa887f3ef47e4843f1cf114a68f0807928190c4e18991748a4b0c6ca2144cfa466057c50944cd87ca4cfc30185b4898f0d3ca168f37099e21d2240c55324490ed60259260849714545fb853e835f12dc1ab409181222bc40c28480812312042638b2f01222cf42b78a3101ae35548358b3f06961332048c1af168202442948b3a835f06bc518856f098e2cbc240824b16520e243ee80d71aaa2cfa125c4c7165e14942404091812206be59584c7165e3a3c0d78a308123131c597836b0902092c2b994a3166602448aa9339167e1bf42a69552812312042b984c7165e0dac59a8091097a16442a9801f167d024659a8481146215cca518b3302de2cc41da8ffb079e07cc048424b966e28c42b584c7165e0dac2958b4126b6246c43e824a8a57131c597848105a62ca4292d2f91c5e0d24b4083070a4914a68418a308a4b51e459644cd90522caa263c187090112b61318068893b16b487a8fac891f12b4180849c81030204131824380d2115a040c4cd091e149401b83a101024c1494982428103149426384cd091e060c26280d7006e02040cd80ed1d7d14961328069099907f60fe81528a333e6479485051f6d143680e8bb28a0f0e8475c44cf8a4e4d72046c08d099d01d60768074800311ec0008501806e115a27dc04f07a913de8038dc71b4913ce2b7817489cb106c02283d283af182c0eb409d89a6154c2b991db217614fc32090ed2546417c2da860324890006000809c89bb00046a542e780020b9a268c0012471133e0008ab6899b000454b44c7800232ca262c0011809130e0008bce896b000425a44b380023392257c0011a4512b60008d80895300045e044a780022c0a250c001197112760008d528937000466444958002330a247c00118a912060008b3888f700045c6447980022f42239c00112f911960008baa88bf00045db445d80022f3222bc0011485114e0008b5088930004678440780023442202c00117950f2e0008da6877b00046e743ad824a1cbc27b43ab83d607947a843a79f5e3de40ee8fde873705848c9438b8d22338a10fc5670f8e245448b88b121a2087c283437fa08244dc82343778ed2562a1abc5530b210c66316862b055e0c560c3826c85972c3405a8b18855f0abc15d42c18aa6) (q (ReplayFast.packedGroup 6 0x1b9413cc55304f1083e07d87a50d86060400196f90976083ca514279a4d61ee4389833f289106ce07d810483231e943618181000603ec68987a30f421c7c0c884bb079a06cc90a816104b506ce3d286c30302000c3d087a30e3e03ec689819109760f342c6936d018a1cfc0c38185105206cc010933f0f4a1b0c001936d020a0a742cd82cf033e0dc413c42cf854a2d8c55a93b515810a760ca859a836703ec3d286c30302000c2a98829022226043ae86670f720cfc325853d0a3e48ecb624195853a28b20c8c7a50d86060400187a30e3e4db441481b301f61e94361818100061e8c38f8d1303220f343d08fe5267e454c8639673030e00840c2936d10520b3c0b380c5032a165c2c0910305120b6451784a518c50b6661c81eb03ba3e5c1f88f90832b2dcc0ca911d06020c1469342cf866e18140ca40fb8f4a1b0c0c080030aa64db408884bd0c5a41dc7f281910dd619cc33380fb1a261e8c3d083e71a7e193a07dc0c51fca0614414816b08524ee416783d50e4203ea167c42721d20fbc0f992ba854b16545d342979e2e37fc2008f0a83eb443c00b801913150646088867903221baa0cacb7318fa323c63092c517cd06060c086670ce60b540ca855303021b8c3108ca524b226520cac1950642060433986671a3a1b943d041958312060433d83230cce19cc1c18147054a3b4c65281cf04cd06061918111030259a40fa8c2f0a6e534c2dd8621059d06060fa811103025c3c6ed94d1067a0cec19f92c105b216ea0c0c181052e1c7c0ca82d485b30d1c133429782220654375926b06463aa425f4181822206543758181253e1ecc19f9394830304440c085370c96082c2a984570a6a08342d3859f032a1bac0628d0f17160a5c0d984070646060c07684951ca2393472a81eb05010606088820d0b4e06543758d0f17161ee49e6833f0c9614f40c08297897e0a5c0c48167028e49543444297897e0a5c16c8189028e387216cd501134e43ba14bc4252db6062419181470b09060608887b9279a06543758d0f171612f40c0425b935e04120c0c59f079a0cfc325853b041a0c8c133833f06760cf43d0876115ca00840c0824f23e60bc20c0c0c504ba43fc0c0829704b616945178a39147a28d451f830b1fd10a5e062825b0b4a0a741ec80d71dc5096e7298e8908fe3a5a0cac1f50222189c37486210b76096c133819513e6154c325853b0b21096e313862103ea16ec08893cd2d7a098c1ce83210a6e1e4417983450c9507d638989950a6a1eca0cac2670702082c32585370f661ee43cb8791067a56ca0c8c6210c4e044494694d10e260cfc52e41118dbe07d43d286c30322000c5c586e1134e0c8c3d187a10e3e044499f8d1d020a191c19b819503e20d84617853303120e0c64087792a95065637081910f4a1b0c0018b8b03ea0c8c3d1871f134e1e8499f899d0222041419b845704ce4bf4b8c808103065c3c88184a5032a0ef450c849a83eb1e9436181910006486c37081f5083e096c1e0832307cd096e0c886e103ea20cc3d286c30006486c20f969b084e11b412d970f29020a5a0fac1f52e1e520494682978222099a0fac1910f4a1b0c00181f50e3e0c8c3d141f58c061e9436181910006486c37081f504b61c4c08885bb052e1e84190826706c20b9c94182dd05b2565a173cc1329f90a5e3b08c132bb1096e3d286c30322000c65187992d7a3474356826683eb1e9436181910006199c8e18d1d2419064636d926b02224f649b68266822b0cdc08241118e3e54da082c25b020a2e8c2a98111174220a45af838b15f6061c5c28a3b06d6064408a8ba5235642645b981f505fe0a5c4338b4910e62e6c06a906525a2023a0fac6ff0981045612d8187170a06445cf8105174604445d08829272e2d7a088c25b020a2e8c0c38185170a2bec088835f03222e7c0fa8ba528f245545b98b99187e04545cd41f584b6061c5c281f5123621f40bf8b1683eb06445cf825b030a2bec51d95f5169215c40c38b8502225bf49c88b9b0e7e1d0c0fa8b728323096c0c28afb030e2e1451d810517464db40a8c89d0121044612d8187170a2d7c0c28afb06b63a3a082c105170a061c12d410585ce0e945d2810506ce0dac5b9819115f504160828b49074a2e94173825b06a22e7c1b48ba1200a045457d4105874a2e9412d82e70f4a423416993eb173e2e848888397003e2e5c43a8b9920de04141ad8afa820b0b9c12d857314522dcc269855105a62e7c1c4853f08620ea44ff90f30dfa0444082915f02a2195c5af908916610da61738a3b0f4a423412d83691e46007c43a8b9920de0e2c57d92f90a4e563447a86fd26722d7a1d2c3a507162bea1d2c35b2d610e2e0c2825a80e701cc14c42e79736096c173838a86a30d441c5c18515f50d461d28b73088a2e5c1698b49228e0e2c4118ba3100a0d421d2c2d3169215d48a485b117361a4c2b59147104643441698b49088a28ec7668b9687170dd42b780e102ee4194439882321a228ec2228b97265a1a4c2258b85069e0b1458b4351a6da28ec67e8090822b28ec2b780d71aaa2e8c1a88825123236e45d286c320ca21cc8a490c716e61304a27948116be024427e811486b721cc8328351ab7228ea173c56b069e537c51d4131885a04c2168c71f24d50a0e1e88c6f079d09ce84285e11196139c21783d083e3) (ReplayFast.packedGroup 6 0x1c604080a10a02115c23d846500e202440bc829f04c20cca0bcc281048a124c150944f10f220140bc807f29de0dda0bcc62d072a567421488f319b21552050c08108f61404040845708a211940388001072a11741408245012205e40e181990142550c38382e681433364140824500e2024413080a0848305ac1b440a182f21b0c001838309860ccc229829b072a1b0c3d289630cf6000c65180a11f721bccafd41c39ed6091414082610666114c0e180d910e621e4428880501fe077ca6c824088a3115c2498464872b02041bdc4bd0972119425e847b0a02115c140824506f6114c0e1887320ca437c24d960b126611e21bdc4bd08ae1404038826101210dde1308452853757a414d81c286a7485c02a41739b4a05ca19cc6ab2b050cce22987ef08f10b9e1a787a9120e243442d887d05260ccc1ca42cd89ce59f213bcd1b204d09d677c8eb10a0a3b8a0a4c7a320ea05244ff42658f260cb2131cee71dc60fdc778423d9dbe3b8c1f98ef084333b7c20083f51de21f8c77141fb829a5c7a0face931d060fcc74441c5ad6e5ae43ed41bf814606fa0d4c1a906ed06fe228843480b3040c02c80f1038906c62b98c7e833b04447f34183a3aa0b343a74181830221ca06ac4cd201d034625e8fe4810302040c3845681631e84aec82e719063372040c187010102b607980f71bdd020604080ad03f614c2056c26304ca13b427e8527050e0a0424a8183036202042a1831f06f60d4c2988473094e0dd406a80ad08f2452407680d10a0e564c1878edb0eb61172056c0d506ea0d4c0fa8339210202c4056827704ea207c411884710a6067410c823d0ca206fa24ac2810a86149c14384ed04ca098c0c181b10742395c15041b1a34e4a4c0d884b90ef2021c24a8dfc8a870a04293819b0a630994048452d810e125c4ed45278a020912285d07d08f113f6276970f098513b60c1818704ca13b427e82810b2a031413180ed092a393424a80ed018a140498292930742393c6f281e31ca113f627e8187050113f60c38265006e02440cd824489db061c23244e595aa2a1432f8ae889c323cc704435586aa024226ed1812131087e19b848f043d0dfe2b9857506fd13463778eec843f0de43a08699043d133e33f85e30f6513364f79042898b1bf4b5b8216896b49c41cc44b38b62545a258c535255e4c6c7f3431394720c4c52444afa2222c92256c39f2c422e52252c4ab0caa4d52251c54f1ad91286b3c92550659023e2b9808f26a105e6253849b06d641940bc449bab72129a1f7c3ef0c3912661f784b487770fbc1dd43b987de0ee21edc3ef07b5041630a8104880310040824087810e041224bc4990209123e24b8104891b12340824489896204121ffc3ff02090ff61fe810487f70fec08243f987f204121fbc3f702090fd61fa810487e70fcc08243f187e20412201c403020912163088104864f1a9419343bd877a4022240c35d0b3111b618393228893002426643ad8aae0eb21b8c55706e10c762fe831c80c3018430b410b8a2a042a21dc5d709c90dde240850085d315e41bb42738fba14020cbc8290a01036e2b480da8293175c893408f8a9e15ccaa784d32d6e181c27a9109001a09ca019c149032d002617493eb255615e421d859100120c6436e920519f500263ac87a102c6002401982e90eb21e642bc843b0b224fac955808f0dc22fe2220c2cb145d10ee17492ab0af21d6429a92af0a3a01e491b8319154100ce17493eb255615e43ac80330a9e451426992050a610ba680282e8884f12242968484855b152c22f400980121402155d1c509a62b42004c75905560ab418c92ab0bf200249f58868880f552479142aba7d20cec1a082ab06520ada155d3e906760d0400492ab0eb20aaca9f85430f410aae1558799063217e427643e58f7245b43d943d980424f34b0f404789a6233c8e28143008d0f3e19188a287971d4c6e343bd9e72141481c421d843a29121d4c659279d0e969788104873b3c5450d846b0a4210bc4b2407b8c1601ec92d42dd9b760b74b018e508717134c900853e843b087460f42259812089453043718e3253aa1b4c973085204121adc4a302090d462208fb8868f14f426d8ad700510cfe87c92d7089a31fa19bc3d902090c762089456824f272c18e81112ae6049c4ec402380462902190cc8d18b90bce53d8a7114f229ac4fe8a7685bb03d40798de8822b109c08a42d988f6490423c42d1887e39bc21e8e72859f12b413442978ae6134c50b94af12cd09f633e84bb2e21083eb3881b283eb527c76541b3a08a40ec3bf904683231e743ef87a0830315c41bc906520ba58fc3e196fd02561cfcaa78020825f19649c641118a6a496207dc57313c5009e36187a50302000c2a980fb0222009c3108795238249ac3db86e3194a09f42c8402782220cac10780fb0f4a1b0c0c0800326da20a43be816b02d2031409784cf032206cc14b89af2202009c0fa819f050a0a7437e828f09c249ac9dc8f60853b0244167859516320a745c342cf947228bc14ec19b139d0a1651a859516c107d61528a3e804f37b47498e83004e0a12097c0fb020a1e94361818100060444107816b01f607d409786e71a1d07d62a9819112e626bc2c683e50b52169c0fa4191879a5a14168411183221ba43d286c30302000c0c886210c4e154c08885910a76))))) (q (q (q (ReplayFast.packedGroup 6 0x3e7210ac5d50a46147c3b38f9d0a6a0f9201bc573298e053c258859102d61ce4291971f0ece085401b8e1b0ba60f9201bc215029e15cc0b587390a3e14f4291876f0ece5c7c25894c7006e161c3dc83e5067a0cec2f082f12c76431201bc215029e05ac39c85230ede1d9cb8f8573096216440c284c10b06037c9b6833d0676031417895d7213607d40ca8efb006e024210ac14f0ae605ac39c851f0a7a148c3b3971f030e12c42c88167298e43747ce82cd0d22176c13d821529320a7c25d835d05a6031417381f50596039418885cc85a728f4048865f149108661af80de842b053c18d87390a461d9c0348e8b0ae61644a6384c1042a161c86d4215829e15cc28f853d0a461d9c18d81672e3e09ec86e82cd2ae2176c19d92432c7636f20c0c31b02ce4cdc15e833b18ea36f20b7ca770e8229ea08dc367296d02860c0813c806f05bc05280370a1a035c05082f5072a28e40fd8a370dc205ac37386e9042a073408d421582d60e0404b92990086086412e9101053e110c10a8f6308fe3d7a10cc345048e0e6a0fdc0b308da4afc0988a4882df035c51e403781ae028437080c5072a1b9c374803707ae0cdc0b78a4113a607ec94c403782d63a240379249263648ec2b985a90b3a1e842c78161238a0f9401b84e51d4505be23f8e8507e63a7a098d36d004e0392070c0e11519029605280b785a60002052c2f5072a122c00180b7004215ac06b8337026205bc2168483114e209c052416f82620bd400084bb170d04c617a80b700420e5419b800301ae15ac00085750976122cadc88231042434445883a509061a4c297842d0f9216c439f850f02662dd205bc0012292002400184bb016e56e4832887302622dd48278bae8263000c00080b72b724194439882321a2207c44b882701ae15bc8a4800902de03b42ba84bb091610b499684830d260f5c3e7833b068604c41a78cd11ce20244264851f029a08645a287d516a90866adc8823100a0dac06b856f072a122c6db94ef0156086487c8958826300042ba80d7091610b4a3e87690ec656e441190d10ade4cb434987cf0676037c1ca8b570a5a2c9206fc55301bd02de17a8395168e15bc2968b1480070bd451c80010aea04c434985b1097628f405b936d149228cc000857502621a4c2d88a37069e000425d82f5147a000c8a3906510e61f545234003872a122c00480211b06208c868856b01c210b400140b785ea28e4519891d012228dc8a38ca7016e0c1c5248333804e291a098c48b000212ec09842f5830e0002098ca3d026228ca173cfe11f7e0fcc7e142d9810e12d2168c56906da415c9c842cf8a563d6a156c56d121d0aae27592de854f36e434c90b08543154491842138bf218dc319931f0082084a14fcff520660fcc805429b8912124c5d642939df21e0477b4287842a0242140c2c71e8509ce60e8d872b5e359a138ce3f1ff60fd480941838bea060a122cfef1c660fd48014237a3d64cfa109c5b505764812107d12709d2167406c8017221107c6059905883470e8c155419b97ca2fb45f8939b17d1066633f83c9099e1cac72f85e683270e14139418fa67e466498190a68313466499f87d080c310047fb8edf1d063e3c03087f10111056e19a8b6c828f15cc4798fd71fcd047e182831116fd03ae21f835105a103662cf83c9086902ce1a68090811b40ec201902880e3023429a854f00e20622046d10b00e73fec81483ff1c7d01c6b5a87d880d314d40a78533000214843b085510636153c2c1851f1d16163c0348369063609ec8808dbd067605f2034c001029e12c201bc7e3041e4422001c3370905000603884790002130c0f8847b08ae01cc229800301220984034400180e211e40f88457006e064c001809108f641642b68405004e000416c86a906ed01c6059845700d2023415081f108f6115c01b824505020c2c1cc887321be378c065857d070a45242d887cd09521a4c19c83a506f601c41e086292bb10236046845300060244130824281930024196408d83e211ec22b8037048a513c439885120ca036424d828103e211ec22b8237058600dc0c985cf011a068a001c52701920a6c20281f108f6000c2299497094e227422b400383e211ec22b8003113a129a001c003054203240f8847b2b96378c2be8001019652cc34985b0819307c40c480c908f20a6c2028027098607c423d8003054203ac2548ae30e7e0c8c0c780030542051c1c181f108f6115c14d8405004e130c07584a915c61cfc19182f504e25ac443a906f2712117c08f88ef08ca21cc1b68287069a08448af864d102e194c10983eb2c9a16ca075c1f108f6362422f82ad198d03260f8847b08ae11e41b6829b080a000c150834d08ba0004b818393095221d443c884710b22014059815b0fb215ec065850b0ada51a422993dd08ca1cfc14091c50336117cb35870b09864acc1498679015609c44bb85210a463c547759242816707c40c44003858602cc14d80028167115c0f8847b006e0914a27887320ca126c01b824503e211ec17f8367100e117c059846501d60a6c202829f292e03240cc8452853f091414f82a7095103ae0f8847b01d6117214fc1f108f6171423c40eb8e0e03aa14dc6c3048507c604081f1059e115a11fcd0d142a08fa0e1ce3f20260fec81d41998d260364a594179889a13a2050c395097d) (q (ReplayFast.packedGroup 6 0x29e453b8a6b0e0a131a13fc111022a051c302837b0686150420183d709121934b00827f162a0dac948914d193109fe0a3860504fd0b5e166815306f6100c16983432d0a136c31683e71c721e82166c6e506d10afe0a7876701f509fe5348a77060e29aa0a9c1530dca05ac0b18453042a054c1bd8369064205ac0b18453042a0da42ee8115095a054c2448169030a0bd41bd82db063623cc13f943d0d1e4a5c8e186410c860b3421f966307aa07cc12e826684ff0dec6d2835d09b20b5c13f85211bbe10fc15f42db82d6058c229821506d21774256815309120bd41bd832d023a36942dd83630c860b6c07d44ad82d6058c229821502a6061417a837b2b3a0c8c194862d09ee03ec9dc88f308bf1cfc00482fd050a38242568aee88a7054c0b5845305a60da41bd84032d09114e372815386f6054c193c31506850b5e1bd968c82a7058c0b482fd030a0bd41bd815306ae0024229832306520b5c193845e89bb12bc58c445f96d22e3c17d8bb9100e2f52193c32704b20df2193c39910ea41bc6c6839910e6419419342d7947a29145258a3906da0a968888a48850b1e5451784e10229054e1bd835702a502b67b580ad1cc509ee15280e50e160a1210acd3d2c61054e0b1816b030a0bd413d8369022a1774343864102a60c6c479821506ee47ac22f42158d1a0d742ee9235238e0f5415f81f30429054e0b5827b06d217743438643246a1a340b4818505ea4c4421f83d503e6054c11782d70659136e027911a899f0dec27344cda06a408c1fb900c89931754020879c898b3a6473e409f813e3fbc7f683f71fe5027e04f900307e6407a04fc3f107fa4022000c09f0001061e0c3800081b3036400040a1814200020fdc1fb000104c6098800085430a84000421384260002261d0db0001051e0a3800086ff0dfc00044bfae3e00020cec19d000109f613e800081a3034400044bd89ba000225dcfe70001128e25180008293052400044b9a4ce00020d8c1b1000107160e28000896f13140004127824e000203dc07b0001023e0478000896b37ac00044b190ba0002254d2650001129e3ed800089373724000411182220002141c2830001125631d800081f703ec000427984f20002247d43300011126224800089133f94000409d813a0002241c545000106be0d7800086330c64000435786ae0002157c2af00010b06160800085770aec000447fab1e000223dd5db000111e62da800088e753e4000446da9ce0002232d0990001117eaa7800088bb49ac0004295852a000222bd3e300011116222800088a728740004451a3560002225d37f0001110e8638000887f5adc0004425ae220002202cc890001100ea51800087eb4dd400043aba6da00021d3d18100010e968d18000873722fc0004393889600021c1d0e300010df645c800086f715cc00043778a9e00021adc57500010d462bb8000830b0614000434d897600021a2c4b700010d0e2c880008673163c00043358b1a000218fc55300010c562a8800085c31d0416842d3942e0002167c9bb00010ad61be8d9e804b0094564429b9062480214bc06f24d101c614d80711479096e212825a851b4f2496d87a2807b00f495e427b93ce45ca121d27f102508d666c93c906d1029e3f98054813f029c04f90e28447088c8404171892e05c20c3c4db1fcd037e06f9190809b013440641818f0a3f4a0bec50d01ca065483084772311054e18a824281b30d849b987b92d3e1bbc6e3407186b60a6c5224069859e0eac1d3402f80e20004034802f029e553cb8f89ff0ede442400b80d9089a06c206cc9ff2d6e171c2b980d880e34524034802f09c6531c0a78001030a15cc0c3807102d606040b387390a461cfc3b7817d294618dc8228f1d1fb240ec1468785046a054a0bec4c1052e41140de81fd1a62056c1a787070ab501c60a7817d00e209ec0e18271053f1614b57407182fa0614034802f298e053c18d829f056a08640e18c89283201c491b91091c1249ac0f9876f042e429c0d982251e010ad6418852304e2175c92f429f85c256da13dd10119c244220bec069005e531c0a7800d053e05a4a808e8b02fa08640e18c892202374a0bec27b2d5e09c48808c6702f90a7e034802f298e14946c8800d00e2086214bcca524d508d62c3926a843338fc7fd8401207501c664494192d5e49ac0e191011c12085c8224069829e0bd40008573142e03ec0ce85910ede4c6c2a88069221201c4006950105060da20dfc48f092e291206fc737145d036689583d101b213a201bc39f15dd00be00094c7029e15cc01b802f0a9e285c8e29351030e1d9c3b7950b2202442400b800d037e05b40928c6701be1cd42cf821923d612ec21a4219a29242cc10a919304d90856852826c81bf1ee406f8587098106fe2698573029e47142a7831b20ce05a414b84a2805f00dca63814f005e0c6c18f92dd281e47040df85231196096a0dfc6910aa6503c96e8573220206fc2908f7509b21f2c3dc41bfa212005c2a9857313d20d848f58435294609ba017c0370ae6531c0a7816d030e492c10a825b06d244042c782f70ece1dbc88480172a020acc15a916326820d0c8f5802f1fa243742cf8435037e528c11a826a842b085410c85230ba6067210cc5d522021f8c2fe82f72a0218bc3b382191f3908562b9821522021f8c17b950121b6) (ReplayFast.packedGroup 6 0x75c7fd816102d6059c0c284ff00d2030416d80a320423e6c7898f352afe05542e480632c3216e414e40a385b60254060806903ae3fec0b08167030a0bd427f817b0146038c78c8f3d207a018c2e4843d053b00ec08191fd0771028e7838fa51f4e00ec2e486c7087a0ee444288e1115233fc24c8211014611a42718e6a82f70b6c04a80c100d2075c7fd816102d6059c17a817b1e0e3c9c7c38fa51f4e00ec08185c9087a0ee4442888711c2203c67f8fb10422028c2348e6b053a1c020bdc0c102c205ac0718fd3058e3cf2071c16b02c2075c06080691ff6059c0c2847701c6586423485b9147a127c5d6830300d21baa071c47507d2038c0bd42c9ad4a0b1c1648f4082ab3e6c8118f131e6a55fc77380630be6040c11d8837027503060b08303059a03040348ffb205240fc21e8bad0d9640ea08dc37b09d5038e7738ef30d963bc2060c06903ae3fec0b0816b02ce061417a837b0d861224060800908060d0c29b854106061e8ca2986fd02f6046c187803302b25aa4071411b80d2061497785b9147a035c57e40c1823601a4060842525de16e45d740c182361224361806903ae3fec0b3832102c205ac0c282f50dbe514c0ce842502f601bc91b92ef0d1216e42708e9d02aa4aa416b80c10d2234ac812411b89121b0c03481d71ff6059c190816b030a0bd41bd86df0686109429b945302f60c3c133822515ae08b4114811a861f003c9e58261014505ee7638ed71d4e3b9c7798ef1007610f42f781e51cb1046e77d803302f61a449438c5b0e6e29c4535811b14d105ee8c482bd1fb205ec712830f062210f4694417b82f610fc58841d782c2433401784db082603ec0b090cd0ece0b9426d802f0826059c0aa86891f520e0430582f506f6075c26284eb8a6e0d0a271c195113a1732270ce751f8a030476b44db82c243340b38155005e1a2417a85230976575c30482eb05ca1d9c29e824f0989131e08187f707b513169e591cf018a09bc1a28c5d095112461bd834288a70794a2640c1891603cc0348469189d028e06080c5014612a21f3c00f002e025a1aacffb06aa404a165c53d05950d561f9903a83f707ec51c42ff8b260b5e1868eb485272c5464c8c9718e2046c64841d385ae0a4c0e9816303390a4e14982ff07ce57941aa43e785fe0b5c95482d300d20dec22192030a4614740b18161029a136439982bd0c6e0dec28e842125c6448478a80bd252d0bfe16b82d300d20dec24482ff068604440ce85370a3a058c7ce92a31d5e577217fc2d705260b4c17f83550bf618d21aac37b06a90bfe24492a906f6188c667816302c2053421082ff06ab044428e42ff86f614547ce82bd25c6051c89042d782be0672149c14f033907f63028a2f03970b7458885ab1629056e0598ece82a70a4c76b401f948e28e4524801f147d051e18a90a080d30dec193814700d20dec0a982d303f9054e0e582f5170e0bd40e58a39039601a417a8b8f02b60bd403481470396054ca8d90cf172a2d1c174917282a70bd403481cb054a051c0a9918917210a961528a3d093e2eb2152c493092229120e5c15b028e01a432682a50912072c06b856f2b72207c411906520de4344439932d0d26145c5ea8bd90732546c1838bdd1a062e020e5c36b1d86072a152c069054a28f4522864d2736292a152ca3d00d229140ad836b08860a920adc185145a056c0c28b0b059a01a40c282f508862be45828b09069e2bf4888934906ce1a4c6818af6859b0dec19342cb86f64c6ca37427b823629520fec357238d056e1be8185145a01a40c28b0506da193447d414780d2061417a864d06f60d5c004814702b607f46138c45189a0db447d41fd82b600241bd835717ba0de40ad814706f60d5c034864d11f62f520adc14700d20bd40fe827b2b2a056a13dc1fd028e002417a95af172907f6004818516160df40c2864d06da4a442a582d315fd056e8418b8e828f0dec1ab806905ea29140048a49147258b4525406982a60bd41bd84890dca0d0c2a0806900121e8c37e8147149228e4b548a4a828f051c0a986e500d21e8c244816106f61bf41a1840301f6067430384f70a820bd432681fd176216540ad8803112e4e7a0fec00906aa1eb4484880502b62e1cb548bb282b701fc2ca8493020101a61bd83430a82051c0b080fb0806517c3728167059a0c842448153030a0bd432683e7057a01a40ad8b6b231209ec0fe8af484f7124c6a341fda30a2d720adcaab154e294c5568aa3003f0dac00f4069828e059ca2f815309120b34190816101f60f9c15e806915be114a034c48905ea051c0b3945f02a60b34190816101f60f9c15e819d0c0e0dec1a1853708061b9403f818505ae056c08e914902aa369434480c506c6099c9e590f501960bfc03481fd0e161c1c13d82231bad01a603482cb0989056e15e95d502b60bfe0de80691645056e15e815b0e0e3f54034830d1629056e17f815b1fa90b5e16b81bd0e16462438384931b810c0e1f4819c85ff0bfc6c3830d1ad10bfe18182ff1b5512b60d08b2288a73f5421fc3171f050f9e2ed90dc8643134c25c42db82c20dec335834285af409481b83fd1ff10b360a3837b008a177413fc3a70685051e37282d7059a17742448153030a0bd41bd82d30686044420184db2a064b8c1ea816d03e604ac0a781470c0a09fc16e8a4d14e2))) (q (ReplayFast.packedGroup 6 0x1260c28395001602b40f9842107be0f5c17a80650c5a0b4c31480690256053c0af851b018e014c07580490be103ae08f8a3d01d6051c18883051571051e5628309155d047e16e9601023e45346b08d9680a707cc24480530092037c16e8293229a580206fca3d14ee29a4535830701d5014e0f9848900a6031406f8691237e120206fca2f04c21cdc0a98b22815b0194314839505ea18b4169800b030a10341ea92e303a60034025804f0b0a053c063848903e617c434884b7145e0b74056831712ad01960058395091201a41bd811506d201940b6814f0a26146c06f817d028e0f1c0288fd70c0a1e8402584ad0d2246fc24083b682fb0e5408a851b0a260da4244837b0bc217941e28ea903420af40de8fd71c1e2c8a0a3c37b072a09fa06fc39500160454289837b283a051c5b24065872a002c1b480df02220192074c6051645037e25a927b1d510196005839506d2057c08a83df2c620614034837b05ea019418a83c1028e03a489c8461073a08d406381fc80cb057c1bd852100160e541b482d306b21cfc027963107aa167c06f914900ca05f412886c082fb4524005839506d20b4c971811507be58c40c2848900d23ab4130824f018a0ee4706863d079a3a74143817d1efe06047bb43cd89ca035c58343b9818a0ede2208e9c80cb452403480650f11037e005839506d20b4c9718359030a18e405b8d4101da181406f8b2286b317841ca8cdd11961bbc86e896309121dc207bcd9d01e603dc6fd419f833e26c42e642558eea18043b88381239108063ba86010ee21bdc17841a98352130a09fc2f5008a05ac09f843b210a1e8a09fc16b02ce080411d8359080614ec08880450792523425387152a9633647b9813f0f4218846558282827f059c08884a70806523425a802106a20c54232873f0f22098c12a83b702b2098409f43b7804e2b8c019826100b60b4212ac3511472249c130825486b306fc814430f89aa1bbc2534201808a274c93083d10e4a0802181cda11c0d0bae1b483450431068e1bd81a285b71a6434e8b5885af09bc9c5826c82af055c53041c5a84e0712141c6df00c605cc133420faa460dec1078283001e003488489ad0b3a0f34273849484f3386c13c42cf8bae5c1c3f1800d07a606c422682d2859b178484b83d1001e0034a9189ad099d0b2e1db82370593181c99f820f221200341414237862a113411b420f841e44aa0ebc1d71d190b1e8148e3f07f2404a161c1b123b90a861bb831525c90a7681d8ffb07fa40a2020c0410c6d0a6671584788503139c3d94245863e1ee211dc00b2491075e74483f71d25072624b848d147906ee1f3818520d9063621282f509dd061e18a817b88ce14ec1a1413b880609f429d97190961033e12280cf1c520fc4716406b80d63d6404b410385ea008206ec0dd010217ec3748111059e008419b901081bb02042fd86e902220b3c06e802081c705848ae40dda02640a428283f91e86058471f40cf848a0fe41ff8fec819b0abc31b40c185322d4a04ccfa3206a08ec7784067a75a2912032c3810b5a36f409440638b761ac423e403994d231ec5f18c6d2b2a31e2005c16702c200ec05184bf0a4612ec0c384d900c6019c005806508321a2403480991eca3e5447f8f0d219a575c175803905865b9c1048d57243a403a04cd29725c602f415040658016018c01d8161014600bc8668f948017019c031803b02c2028c25f843b008a05ac0b3818500163c1c060954b25ae421415e8f271f463b1c7a58103031600e4144886503d620bc53380cd17c1002e03381610076028c25d84d90a4612fc21d8187008a05ac0b384ff25d201b486695d705d6025c01482c32dce082404c921d057a033c79c8f171eda0194081800a819f033c7828f1b03d60a2c6af40cf8bda033c7908f3f0072355a067c065098d002e8fa818b0072002a033c1610076028c033806302c205ac01790cd1f0d03060b0803b0146019e20c819c80c700ec051816102d6059c03180671f81028e022806f081e025a033c04506f613fc0338097137201bc21d90851e623c3480491b9201d019e20788ff1e62260c7864063807601140b0816b02ce13fc1eb80670bee12fc21d80631e563ce40f280a308320f6c0348f3511223cec46c85bf0d960fba051cf2b07ae12fc17a802f25ae421478182bd0f46255a031c03b02c20f5c25f843b0bee019c0dd804502ce061427f8063058e028c1ed802f2a964b5c060944d08a607747b640c186b2198475340a3858e06ec4478893236a20ec09d81c902060d62031c16b1fb100ee0b0816b1ff6075c0518063019e0b2401d80c107e63d0c163936f1f9d030601d816b02c2075c03180cf0592028c06e82c701823cc206ec03b02d605840eb8063019e0b2405180c11f8100ee067806301463fec0b0816b02ce13fc20981870d12026401d8f31058e3f0201dc18d00ce17dc1ed888d05023c24795803b02061f5a067c1d71f55030619c80c080c7075c7d5816100c63d0a060c2cb23d5018e0c680a31ff6059c0b0816b030a13fc03180e3005e3c7408180c10276206441c817b21360a7406780dd14a90a7676b91f91de105c62b7817082f71ba40aac637192a13244ef40e380c606340518ffb02c205ac0b384ff082610740c38689013203047848f0d1e2e17dc1ed91cd23f1030601d884e8147) (q (ReplayFast.packedGroup 6 0x124ae686f880b30c4493b4049805e0bd41ca8027088601248aa86f8809f32940314049805e0e541d5818508860ccc0628a3d085a3a74286819506f2036c51f402f80921ba40174049800600bc1a680492492548c10c40498006040c1aa804f03860124001802f069a011487c83d10bc20a440b0816702d606cc2d980d5057a45741458b6a809f06140278049005e1b841ad85b1010202940e1816b2c020b9a027c02f06b6070c024834d000601141e886e1096611e2024c0030092013c3d0933f0385013e024821906460ca41958049000600bc013961f069a1b0c87c952300b21e6402783d10b3a341c0c280b7014a075419b805b15dd013e3cc90f906521df4006804f03b20cdc02d8065201e3d947868f950b82186ca0540659e1e3d9c80a828f1621016e2b1830280b3548c87c82652496178446a83d1030a00ac0f98f5904ea0ef42d9805907f638f202cc18b077a38b47868e891e6207b402c404982d600bc1a687a3009201149b54049800649241aa402f809200bc09f813b039240a2017c003005e5c1c163402f80920614013800305ea0084017811506d20fac887933f08e64664a91930323ba00343cc87a10dd619f49be872903de50ac17e805b00ca28e417d839110e641747048a2a80cb125c11c4049800601240b5806507d65c1c1b491992a461bac33e9297034a125c8144065809205ac163404985ea0122026c11502c20ef413b83f720250126814802f0092061c0e44049809240a40018065009a01a424b8a2e80d3011404b806d004201a419b900880d30fdc7ca81e51f810136024804c80cb012408a804d81ba477a024d02900060fac8f080a3009a181496b8cd9024a0122026c0a3267e4784026849714ed01360d0924b00934c0c0b6402f809a00fc0348065005e01340c2961904c600fc02480972dae022c13082248117013401f80972dae0984026816b00ca00bc001809f054247bc1ec8049007e0614b0c809700da11140b0826302b21d04045408f95c6249a045c6eb208e09541004065809a00fc03280698186025a032c06508c60632032c02f009203748ef842480c30c3c4ae404d805e0b1a024c02f009a0124b8c82c6809b030c92e80cf076a0452024c02f04fa04fc163402f80065554001802f0186443a017c67d00064664b8386ea80070dec2018061009201940348049005e023c17a8003009a02b40cf850c809b023c1698061009243e4026837b07c61b843e7808b247a083c1a0833b05be12fc0b196ea80070b4c0c280c7016e000c51640c785ea01240478091147a06140178a2d015a40740fd8a36815b023c0628e9c80d301a4056808f89a60184024804d005e0dec04784a702be147c16491c4811f0dec269837712420b4c87c924b0bc2128c46a800f12b243b4166838b0496023a056c06905a60614026808b015a029458340ad80c20124269804d005e0dec05684d30092018492584a3001a003c1bd9245135a139a056d24b0946003c6ef85a7086a139a045c2f509a60124026802f06f6129c24a815f0b4216748e28773016e099a034c04900c201964e9910b0386012425a92ad00c30124030800b043101863748049001601ca02fc84d155e29ac1808aa2809b0124026800b05ea0184965837b2c6a189c02f806480c3058c3d083ed03850136005804d00be0182026c04d02da0dec01384b500920ddc9a291c50292492c4fb821880c3013417a818502da0dec1e584b5009200bc2c180610992019631086e909d60a0a030c027096a00241bd87a10f460da412d875d0a22412c96d83390dc2542c8848605018654043b682b30a7e19244ac8441007201940308e9280cb37a4a8a8e00809b013402fc6e700d10136195837b079601343ca86210c4e4ffc141404d809212d4026405382e22be2026c219041e070a024c37b05ea0e5402481850016058c10a82d30806067407d83df009a18b42148761079e4b8c22f404d80920e5417a82d3030a0134068806500a6017c05b80ed124e3bea032c2f5030a014c57c405f97122e4c06b8b91172a418435285eb103e0c6c837938916b9014e1ca8489030a0124169804d00be02dc02982fd15fe2c24585836d2cd62c1a02fc049009a0e5416982fd030a017c57f80ed072a12241cc887520de3bec60494870065017e024804d00a70bf41cf404d809a002417a839505a612240c2914900a5013617a839500920b4c17e81850912017c1918a4b14720db40268db115fd01361bc804c80bf01240b1800b072a017c25a862d085203ec971828480bf0e5424482f5030a014e51f801f00a501261bd84030091014e5318a5704f62982026ca470b9628fa024c39505ea01940c2848900d201240268a2f162a2bbc5939595164901363148395009901261ca80650c5201a417a8049009b124429b80b70dbe099ca698a1e80930e5400580ad08420f7c02680c70092014c1308d1680a70e54032800b015a10841ef804d018e01240c282f5071a188c3148395092214dc36f826702e617c4a568221044e5472026c39505ea0194311862900d2124415f8537050501261ca800b015a10841ef82f500ca18b416986230c520614244806906f6003c0f98049101a01342c481210d22014c08e84910a6e018c75685f1042e3c047c18f451d4a40c4725900100be022a029c62d072a031c2f881cb01bd) (ReplayFast.packedGroup 6 0xe9c1a1855d097a567403f87a10e7e454c027818505ea012400f806300ca03b47b9806912520162034c08f02b1019639f804f005e00743168027030a0bd4024801f072a000c13086b10dd650c43bd89f307020974065809100ca2bf44778af880cb01941b58ae30232124c5d94065972a17341114063803a00bc1ca8ea90bc218b40308833074e0d0c2ae853b097a56740b087a10e7e454c0278111004e061417a8049077e268cb3c868900c6049c35886eb2a064f2c065806900ca2be2034cae30a1244745934065972a2c545c48b71210230e4265854b0272209c238406380ea099a030c01d005e0e543168ea90bc21e848a9804f030a0bd4024801f000643a4207860707da549c877816d097a006493d80ef09e21dec09489d90c0a01665778b0f164e253458a404f80b2013c017801d0c5a009c17a839500062e4c1b58b2500c6419443983b100c22db2031c049003e0bd400e8027172656e4027406184ae0ca40324059809e00bc00e862d004e061417a8049003e0e540018315088a100c29d82b100c2016423586eb28a6018c130822906de034ca718823100a03e403f959d00f607845924063805e007431682f5072a000cb6b92692b3a05ac13391530d61016600e802f0c5a000c158866905aa19f4027802705ea0162030c02f000600741588403009e18b401382f5072a02ac50d86690cfa0b5402ccb93220a2e04059906510e626d4592404f803a009c0c28b08803b06140178395009e110c00e8b09003a00bc1ca804f08862f64024856b003a00bc027835b052a0e5422180b7088a007c5ab8bb1177a564c61f8823170243442d886931d9900760278059003a01242b5802f06b60a5405b844505ea007c5c38b4700c22e2200ec04900b200bc027835b052a0e5405b8445003e0d3c031801d069e2d2c5a684cb0226459421c902880c7012402c856b005e013c1ad8295016e111400f8baf16aa2eec030d5792b250166017804f06b60a5405b818515fe0df45839487121a21f47918af2809f0164027818505ea2be417a8b950092007c3a0962080b3013c17a8b90809f061401782f50092007c1ca800300b20eac05980690162018402782fd02d605a40b1839110f2210403180c52dae45dc33c928d29a2573496c940f241e0cb487782751eea2c8c08a827701ea54aa031c02f0092007c02c83ab0166061403480b100c2013c17e839110e641941ca844b1d1a56e404540618156112c098404f809e00bc02c806102c2018c0c280690092007c1d5831f00060294b0c80c50cf24a34ae682b107ca1bbc8ae827501ae02b2052c02f00b2018403f8049003e01a40c2839508963a3404580d70926088c6e8408b892630c2027c02f00b201840b0816700fe018c0c2806901620bd4024801f07560e541ab853b0166044418f800322aa589c27a84a7018a03941e287191d1a099c02786b101160e040e782f1214a032c07c8801100a419443c94e3015a0e42045c77522ba124c17f406180c600bc17a805907560e541ab853b0006045421086290c4602941df80af02be0184045804f04cd02be0178395084204540b686e524f61172052c059005e018c1ca81150c4606a40c2806901620eac1ab855d014a112c66a9575015d02c61b58c4a815f02bc0ba8b06815f02cc832887307222c8c1858b6a814b01640178063072a04542108623035218a403483ab030a012400f80c507aa07cc2c282dd025602b41b580a4815b2fbc1858c14814b012402c83ab299a41944398fcb0121018e02c80a500d200bc1ca8357000601ec03191e11a6e03a2031c02f072a01641ab853b07560bd400180ad06d24adca0686290a5206a400c800d02da1b94133812906e2018a056c02f072a01641ab807b05ea012400f83ab00d214ec0598111030a000c03f8093012a059c0b08415052e576437582f70cf2099c17d80c501ca02b406593cb214a578a056c0f910022014832887929c658041c840a587560c7c01783952cbe4a5c26181a90bbe4ada034c06900b1022e2d78a0922f20cf482f40698092007c1d5818501660244170889d16150166024806900b24e4c3a0891b15c621f4405405980b202061a78bd880b30164024801f01ae4cea034cbdb00b2012400f8b2706220e7a02cc049030a460c58582e1160d01260018102803f0124524805b003e1ef402c806902de2b8a034c05b069e007c040805980b6007c02c8a3d0a9a00bca5c862d069e0e543d487ab0dfa193475486eb05fa1a4c49f401f80d2016c0458a4b005e15aca708d83014a0d6c14a804905ea007a052c0b708a20382045c185145901a60c2805b069e012401782f5103e4194837887300d22994526835b016e0a545289403058a114452a40698ad64194439882700b60d3c02c8a3d005e292cabb835b016e0a54549806914e205142288adc80d329c454982c5156901960588ea880b30bd451c84451496019402c802f145e022c1948d35147e152c034408b869e02064228a4680d300bc19489971d5101960248a4880b311145258185145a016c0178059077e0e5451a8a2f00ca0c2c28188b5146e10940b581f880cb111417a86f880b70bd451c405985ea28e401784450092000c1ca82f500b218b4057816b2b3a10a48748cd90349016656f82f300b2292c523836d0ad21d049944049805e0e5417a80270886)))) (q (q (ReplayFast.packedGroup 6 0x10c017803502d6017c2739380806b00d40e1405f8006002c63a88610c6e1832021c18505ea000c10986bd0386423c005816b18ea01ac01090b522ba14640f283bc807f0bd4001826d144e115a01ac003042618dc0d189eb053233e2012c02304e20bd40058021003f0cdc8094007800609b2000c003000e00940b5801f0bfe000431b84c90c6500060128007003e25ec0c2806d08de17fc0b382f500060d1404a800104de4f546b982a904910006000906c803f00940038023003e0d140dd8003068a084c03482f504da002c010816b030a0b5c1c0806b0b6645740ee8518803f000c01f80350bf602b40c282f5000609bc136800b0042059c0b58043046208bc258843120da0584852827500ea09dc8ae801f056e03cc02f4043831a11a201ac2f5000609bc01a85bb27aa175c212403f8c3e237c21240358b3e169c21789eb0ce24a7446f84a8804b001c17a800300460c540128185019e175c01f83c3093612441ad806f0c4a388c04b87950ef6010c136826f070216b44f5803501ce473ca29810900f9025e003803f004600940378e230086008c01282f5062a1244022802080df0bd418a84910042033c2eb80030c6257bc2fd80459c7e17c40b185b303be1462021c2f5000609b4137825113d500fe01182c7004b001c0118025068a09c2012c003068a175c31985ff222d001e0118007004a045422d825a804b058417a800b004205ac003803f0046316c0368097068a107c7b983c108c600948ae86092bae27cc2dd90af2581009603682f50006002c010802303d60ef413790af0c12254a003c023004a05ac00380a318ae4472003c00700460d1420f83c1004a0bd4001800b004205ac13780351ee6182402181eb01c5010e17a800b004205841de4007804600940b3816b0006002c17a843700862914082806f00da025c008802b008a07d41738f171eda0a240c5826d04de0614857824f042227ac11e809b01721fec3ff8007105e06ac2e885bd1e5e16ec0e7966680df000c0218a45020a02c2021c023004a0f9c0c2906d008601ba058c023014700940b58aed223901be0b5809f03ae098c7b9804501e6493460d4043804a05ac62d802500da4a641aa4025822a0d140e14023817a009430580b10146008c021800300de382205ec2f5004602c41e0804300060d1401a826e8163008c02183830a76126a037c5fd081a0e0c1d2842f1c4645ca021c00300860bd4137404380460d14021806f0bfa4f54212406f808602f405f8023068a02c4037802900060bd40b3800b030a43a414b842305ae08c41a082a9195902c602180b10045010e05180250046103418a80bf017a115402190e91c11010e1bd83df2295009606481c701924a5c01183c1068a00d41f08024806b0c542dd93d5006900960648023008600946978cd907860d14194816328ce0bd418a8f152462128401440c980460d1402182410049010e1a283150bfa10342ec85bb085e162c11984b0804b008c012806f081e010c00590ef0b3a02ac0da402585ea008c1a2831506d20efc1e083c319b24a5c94a93bf06ba088478a9231143611ac6c9842b0b76180c30383dd07c20084890909521ee0d94001826d2b7a423cb8582532cf204ac0d780c9148a151c06a802514ad032616e80c901aa036c2b58409299a25b415a40db98321d2c61440d5860a03441cb887320ca533457b40d1869e2e02064c0f71d3502ae1158229074900be2dd89eb0369008e01794f7004500be01780ab0016008e011802f043102ae88092491c1100be01197070156000c31b8003005d02ae011945d08490206001863680470b3c01180d1010202ac18a846b02364662055d1a123320dec18a81110a7d02068cc837b067e116c2268003246e01e400691990146440430282370362484c1d083d3297642cc1ae8f750191008e05191011c12035422684050bca014466c81b513d616ec30381b105ea4774001910104da0b5c0c7970b214a0e1c19a8459062a0f64a9c844d09d2139cb4782fd19f206cc5ed80ab0ad202049ee81c104e6008a06ac31501aa036c2f2929501bb286c1a140db8146440470440d581464404a338e0881a317748e140cf8842033a063c8f3134e43a2059c3532ba502c61a28368815f176c26840ad883604fc31b40ab85ea000c6d48ac5184a420c6d640a5862628b204ccaef011f0dac26e408b80062c8203dca2f095e2fa48418c9a80eb05ac17b4069883a17ec020863280cb0814104826880c7121404c40618b42555a02cc2db1ff9014e00183290c6d013e1a2841924f605b2024c003098100de10c970704e100be004800b091600dc017860f0426596c13882fd24260e84770910125720c74a2e820304ba13ec1b283870156012402780531471013e16c82a71495012652282d9171d00be005802f006f08643cb815500674b2c138402f843205acb2d402786da30cc32a8c4c803f3a6c7da8e88803b01a40194003805e007431683950006007c21495d92ca5007e00e802706523364017839502d6567419182fd0c5a061417a8049003e23cc70480371629009e017801d0c5a009c17a839500063aa43d091530bc20184ace8833097a0e9c1a1853b00b2013c92995d7048e59cc8f186eb04c2384493e836280b317841d3928f28ce4a54235927c809f007401783951d52178431680611066) (q (ReplayFast.packedGroup 6 0xd406d40638006016c012838f00a601040318a870c1e18dc0588451009a045c0c2816d019204ac7434063802a0c54221806308b211341404063862a018c04e804680c702ac0318069016201aa034c003002a096c13583890311018e00180090c6e0baa020c041003d011e00a800324920d540b580470c6e35f423284c92539011e001838904d50106012805300b60e3c020930302c2011c15d806a808f005418a810b0146018a020c00b00b60e3c02980250082011a031c0bf0229011e0018053001218dc0e14041800601e488482e904d5009602980a1004a00d606983ed00f248dc23c4025800600d40508053062a01042328009009a014401284c9055e011c2fc92090b7610bc13880150fa614fa012c015062a0d54012806880a30284028404793d60a62020c0a10102036a01ac041014200d402980ad08f1010601a80a1008201343d04041802a016c02980a1006a0104a408047038644048ee823f031246641b283850712018c83288732bbe0e5a031c003148a055c0318a94808f492406d4041802a011a01ac0030142014c05e848b006a03743078637008211440048e2b055e29044f5869300b6045c050948101a604ac06f81850191037e0018a45299a4d4c411403581424cfc1f6803481bb028406dc051038502f600a83268143005424d4053830a000c525805300b60e3c03a80a1148a02f46dc40a1802a126c001805b019a29146dc891b10fa245c4748699037e028453084850d9a19346ee958681430334050800300b6033452280db15561fa4a9c809081b7000c1c78a45043e00844d48a348143016c1c780a1000629146dc891b10fa0ec453b40d3802a126c00f40cd802a0c546878721035e376c1ab866d00d20134227917d0bf60212029ca4b00a6033402d80cf800607c452240cd8006291402d8db9122641bc51f8a35271206e2029c1851496000c02d8a4500a603346dc891b10fa525451740cd8006016c5228a370fd2423c04840c9800629145318a510d3a06fc20340c1809a5c1c99f87a0817f4b4c12d4035806a007a05ec91b10fa5ac452440b9802a57ac15b40b7863e09e2058c0b7019902be1bb8978815b000c10940ab86ee0662051c0030745027e17a8b8681370c7c82840978de20aaa030c00300c10236001826e8083000c02040898702127203ec003090501d603a837906d62b2203aca5706da2992033cb911142434486f906f122e2394033807d172a1a649af8075065e4ef45c94067968e019c34e8075172501f61c4807d012211fc5c984a5162901f6038812e80eb0c7c86f88e5095604bc04890e120a101ce1be845116e21e94004961f00062e3c2b58d8310464344255842d01ae48442438b4700e31a4c22b4067a0e62d1a00ac2f506b6000c1a8801500ce0dec0108b0716162c143a0869906fd019e00a800306a20d6c57c8b0b160a41641a59183032e2bd200ac07106b60054069837b000600841a8807300ce538c4128919018101ce039908300e101ce038801518a501c61a8835b002a034c2ae815902ee000c0388a39043a281454f407186b60d4400a80030d7a03b45ac807117ad00561ad8073002a0dac5ca401586f60d6c0398003004214e45258b9501ae372c44e95af26762084412809117ba0d2c4588919002a0eb40cb908f177e0ecc5ed407386f600841bc8073147246c403a8873075e024451b908f146a0ec4517407580e6000c9fb8a4480e7420c0018b8f00e60de46e5906510e65ac40018bd480e701cc1bd802109960de4001855d1b96227404888272902523c5d6407386f6000c0108bb901ae22746118091025a2f4a038c335231901be6c1813310462084a3d90d1116214bc213850f0d261cfc23c406d8006130418c806d055e1c7c90987a280db0bd4035c00304d501a602687a280bf443429f405398a628b201cc2f5007232141cc8c4115dd00ee001803a80a3058400f404d82c6007a019c033003d00ee1529028803f013400f803b04760d5201dc04d07d20144001801f009a00ec0818069007f411c01f901280a3007c14e801f000640a40388315031a05ea00fc04d003e000c09f800b249240a480983f70269007e026800b249250d419c801f07b1013602882c700e601340468e3e80a33d0c02882191c7e40ec1fd901300a6411c024844d08b2116c880903f1d3a3eac0f391d5106a20e486082f9034e02247b98efb05861012029ce3f07f60b2c809405180a20f5c138800300a6040c01f83a3208d014e00186370a4612fc3ca829e80a3404cb838f43000617f402884ff0006014c64a904680a7411400186370efa1bb48808fab03060c7488b40518baa18ca026c7e32e0e003416996ae808747ac878403f8a0a3d0a01ac37b093500bea0c94f308ba009622691570bc214fc27387d2804718fc057401d89ae12e2000c023000200741a28025083e033c05592fe804b00741a2831500020094a3380dc804b071c000401d8002008c00e8e0504e2336494b818522ce03b407381c325ae33640c281251c0a000c31b805327a207140b6401d8002000c0118025003a033c04f863725fe27b471089c8803b0094000802325ae336494b9539062a061417a800306860b4c1ad948d004218dc0218263099a013439f8775211e007410e40258002008c01285e500a2336496b9297089a04941ae8335007e) (ReplayFast.packedGroup 6 0x40ec00c822f04561b140038457040605ac19c80170a7a02a4344801d021a022405c824d012d005e0178037071e003c005804900220234006825b02ce00840b090412076006411586c5000e115c0b587a322a60254049801700524f2c03390a52326444c0648197012f316c58880e110ce2c4a033c6091fa240ec00cc6c5207d005e08792552ce64292006c02f006e0e3c007800b00920044046833921e2104c1f686b70c0e43a400b8019001a030c160800700ce05a419183290f2613e49dd80e508ae000c3bd8d07067603640db80be80cf005c3d1816d012e019c072d12900b5019e22b90a51442444a012c0670049038ead780248007000c16b40d980064c3a00ac01501b10386001819a81bf04bc01240dd9afe009206bc3a90049021e043802481ab2274012405980060162068c9db0049033e1cf8024819b000c85a40c98006279a063d5b900490306a8d80248027004c01240bf800652ea05ed05b004902d600a8f84816300542734085802a0212057d505004902ae7098024814b046401240a3a0e2009204ec01522ad00160028024810703fc012407d81ae009203cc0b5004901d6255802480e700543e7406f82020092034c0fd00490196001868c80bf03c4012405b802a14fa02ac003171d010e24f8024808300541a1400b800600540178037001e00441c7800b04b60fb44d3800905f601240b28339018e01041378c4701b201ea020c003004a00bc01b800f0016096c063804907be004428889a700120bec0b283390f26484c1fa807b1c1208ac1148043007a010402985b71afe079c5ef4053804a391477e80f11d41004600a8049071e1e843cc816902c60c8c0b5832904b6031c0088009064205941e582fb00a60b04046405380f61cec2f18e088023000c01287a105fa0e64439905d071e0ca40b583230f32484c00382bb05f600443018053073e36e45f84053a076382411585b703ce3eaa008d0ef0582003403d928f1c11003e024802f071e10440078011008b148c01f80208023005400780490c4a18ac20e84110632183c19c848b005e0e3c01b8d390f2a004429f8085008a5b9c04682fb058201ec18280d103ee21e447486d30daa1a4c32694d2808b000c37a879502da041c30783190c4a34e4008838f27761dec0918125000e09bc9b48381058201cc2f882e5039a47c400384c51989004600a800302da1cfc1c7853d0a3e0084003826f058201148478010808b0bec03d830501a20b440298d78802301cc1468f6e801f005400180490c4a10742088319067200bc1c7803702c6057c007814f029a0c84b1a82fb1146388c00887911a72145429f84330c822d9422e807b0be20c2c182826f035a0dcc68f403d802a017a008c003002a012420896351c461074312862b06320ce4017838f006e0a6c28e826f058201ec0c885f1040e06b494a822b068e514c325400f800600bc1c7815f02c60124312862b083a104418c8339006e00847ec800f09be388440884f909721e44824853d000e09bc00881f328a6093c9b494d3008a193403d836b0335004671f8f93000600bc1c7826f042200447fd8f6f007a3dca008c003004a00bc1c7826f000e080ca569295044e08ac0158f591afe0b8c0088ffb0b920eea008c88b0ff201540f18faa801f0054001838f00921894315805b001e00440f98f5900ca4eec68e90ff05da507c16b4065802a000c3ce88fd000e09bc21a908f05824fba02dc003004a01a41c780490c4a107418c860f0916016c0a0802900de001c1378065211e0b0403985f105c6474c8f88349045e08b471f8d7f19ae000c185813703d219547c086991a9101ce03d82a706d62c2a037d2a7295a423c003405b804a000c1c7802102560124312841d06320bec0ae8083286e016c66b4069804a000c1c7802102560124312841d0632030ca13814b19ae0bec02dc26f0582035403d4037805e016c0018037160a0544012403780060094036806f006e01240348b7d01160c141cf406980d2011c03a4069800600941c7800900d200845ea80d71dfd00de036806f068a034c0b08073001211442248f59006e036cb5783c900f901ce001836b01a604ac279906510e652045eb96b117a901be00a802500060d5c037831508ca01ca037c01506ae01bc03ac003004a01ce5eb959517a901be00a8003004a2eb41c7800908ca123c01085410ad62ee4adc842d09964942036c0031609016e0018bd2805f0bd40018b8f05ea2e44012805b15f200bc010800904b100be00a806f06ae0c7c27f806d0092007c06080cd02c200bc138406d802a0d5c0d7806300da2e52037c02504b201a61b0805080b700945c88af900b62e1c18a8063172a0024232845108f600842458b710ace035c19b806e80c7420c012405b804a2e4c039951b1729014e0018bd722222f72023c2c12cd2026c337862505a9009617a8a39071e0614029807500b6292c0018047048a19340128a3d055a291202dc04706c2033c5254053808e0e3c02983610119014e023838f00a311b40034047830a000c5228025147a0e3c05240418006191435c4025802a126c012805300b60e3c0288041089201341aa806b09920aba020c00300b60e3c02980250082014418a8047064218dc0b38218808f000c023863700d1014605e8015089a01041e4805302f202bc520805100c6))) (q (q (ReplayFast.packedGroup 5 0x34476c8823015e001401681ff11d202ec84e87fd014d009e17a8b46804b000c00c807d0ade038c83580cf06620d2c1838ed916862d140c98b568047007400c802180c60bd45ca401d8006006403180cf06222c9a00cc00305ea0154063906510e605fc045401787261a4c1cd807d04be02440628065017a035c5d84015801201f42b78025269900466aa8b24801f0d84048400b801600263be8003830a000a003c69301bd000e01b8003000e002403e906317b6002e06980a102c2020401a81c2800f000c5d78009000600dc005802f00120dac01b911100062f64003809106c211b42b2400b81822f6a004c003160d001e01b8075005e571c32c807910ea21e44238897100a23a410d844700de01a406f86d50062170c20081ed00ae17a405940038006010418a803a800700bc003834501a605840048033068a0e3c0698009009a13240af833908b2113405680030f3a17ec04289eb2582082c0354003889a116422d8345009a132405883d3080a07cc00585ff011a13ec001400b899202dc04e80b50b7624ec9604009809a036c90a87a0800f00bc1c780370092002c205841708320024046800704a2003c3d081630089003e30082c1001e1e8c17e83290572033c577400f8bc21e4c1578c4700f6023c006c36d16150026024800b0832105c017838f006e003c004802100221e8c3d0804f002a0e3c04680070136115c03d808f004e003200ad0ff188d004617e8323065202340038cd92076410404d84570b6e1b1401c81ed1ef9002601780370016003c0248419082e102c19c838f0012269c17d801102c60ca4291808d19b21d7400a807b057254b445180c300a616dc2af81ed00be3992008c419082e102c19c80370f461e8402785e11302050c0a68515041a00f45b291210056012c15180530b6e037436285bf00ba406a007c0490832105c2058339001e00443d187a10486013c320851500b500461c789a700120bec0b183290a4612ec04680070eba01dc00a822f049a0ae403d400f8092102c1c78021001e058c191803f011a001c3c9845707ea032406c877a801f012420c84170f461e848a9804f001e0bbc0ed84572ce5003e1c78007188e1e8c3268457001b0e3c04680e1011e011c0968f592db5002e024848b005e0e3c01b800f0022002c010808d001a096c03f816b012a001c81d801d08ae410400b80190d8a032c127822b0106316c40080e120ca0daca71401d871e001c3d1802304a2026c00e80cd0132423c9478c5a803b1e8c22882af0bc6316c5898b1906ce12ba00bc00f207600dc820801928ca00bc1c780370092003c005808d001a096c0b380212082) (ReplayFast.packedGroup 3 0x2409e815b23062bd457b801b01562bca008c36d00110036000800d000221cc82e87c1161500260008b0a800b1a640368001803200140108003000a0064000848500860024013869d0da6239483292a50256007a004c005003201c4005809f002e0052002c0190002010c03e856f06d641ac0528349010e001400e846d0021001600180190086000424280c7104623a4369802500b100060018023000a0e2400080d501c60244067847f0b45000601180050712006417a8001013e005434980728003000c004834505ea00640218b150c260004030901e800b008c01280270006006434e8375008615bc86789c3228e)) (q (ReplayFast.packedGroup 2 0xc002806d00122bd4186839910f223a400380ed03a23bea003c46d08ae001c007400985ea00141af8050800b0bd40008af90002000c006800906da001403680130f060e62006c00100120db4439905d26be01b2002c00105ea2be40048005001a004400487c1122e214c001800100220e5c1988399060e) (ReplayFast.packedGroup 1 0x18505ea000457c80030002001c0368b092306001419280a2800f001c002c001000a002c57e40078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40516 : (runProg 6 (evenMask 217) (s40516,get4 s40516 0) p40516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h64 h72 h76 h78 h80 h84 h103 h108 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u88 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s40516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R (R Z7767 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1065,Z4512,Z1065,Z1065⟩,⟨Z1834,Z5224,Z1834,Z1834⟩,⟨(R u113 Z2612 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z147,Z3632,Z147,Z147⟩,⟨(R u93 Z1292 93),(R Z4802 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1998 39),(R Z5368 u84 84),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2778,(R (R Z6991 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3873,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1415,(R (R Z5067 u14 14) u78 78),Z1415,Z1415⟩,⟨Z2203,Z5554,Z2203,Z2203⟩,⟨Z2952,(R (R Z7171 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4171 u14 14) u78 78),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1590 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5699,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3056,(R (R Z7563 u64 64) u128 128),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3463,(R (R Z7798 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u88 Z1122 88),Z4676,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1866 u108 108),Z5262,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2659,Z6831,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z226 65),Z3682,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1342,(R Z4826 u72 72),Z1342,Z1342⟩,⟨Z2041,(R Z5401 u84 84),Z2041,Z2041⟩,⟨(R u39 Z2803 39),(R (R Z7026 u64 64) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z3979 u14 14) u72 72) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1446,(R (R (R Z5084 u14 14) u78 78) u84 84),Z1446,Z1446⟩,⟨(R Z2238 u108 108),Z5591,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2984,(R (R Z7313 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨Z901,(R Z4190 u84 84),Z901,Z901⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z5154 u14 14) u78 78),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2508 113),Z5738,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7611 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3512,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z4762 u14 14) u72 72) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z5306,Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z6869,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3758,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1359,(R Z4852 u72 72),Z1359,Z1359⟩,⟨(R (R Z2079 u72 72) u103 103),Z5453,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2839 u103 103),Z7096,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4124 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),(R (R Z5101 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z5619,Z2329,Z2329⟩,⟨Z3005,(R (R Z7381 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z943,(R Z4264 u84 84),Z943,Z943⟩,⟨Z1750,(R (R Z5178 u14 14) u78 78),Z1750,Z1750⟩,⟨(R u49 Z2524 49),Z5800,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7698 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1231 88),(R Z4781 u72 72),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1968,(R Z5342 u84 84),Z1968,Z1968⟩,⟨Z2757,(R (R Z6952 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u39 Z320 39),Z3813,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1395,(R Z4888 u72 72),Z1395,Z1395⟩,⟨Z2156,Z5523,Z2156,Z2156⟩,⟨(R u88 Z2876 88),Z7137,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4146 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5118 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5654,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3035,(R (R Z7524 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z993,Z4352,Z993,Z993⟩,⟨Z1801,(R Z5195 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2556 113),Z5866,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3327,(R (R Z7722 u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3399,(R (R Z7776 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u93 Z1082 93),Z4552,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1844 u44 44),Z5232,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2616 113),(R (R Z6799 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3639,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1321,(R Z4812 u72 72),Z1321,Z1321⟩,⟨(R u39 Z2002 39),(R Z5376 u84 84),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2782,(R (R Z7002 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),Z3877,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,(R (R Z5071 u14 14) u78 78),Z1422,Z1422⟩,⟨(R Z2211 u44 44),Z5572,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2961,(R (R Z7241 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4176 u14 14) u78 78),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5708,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3074 u64 64),Z7582,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),(R u65 Z34 65)⟩,⟨(R u88 Z1133 88),Z4696,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1870 u108 108),Z5267,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2666,(R (R Z6841 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R Z244 u77 77),Z3691,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1347,(R Z4834 u72 72),Z1347,Z1347⟩,⟨Z2045,(R Z5410 u84 84),Z2045,Z2045⟩,⟨(R u39 Z2807 39),Z7055,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z510 u78 78),(R Z3996 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u76 Z1455 76),(R (R Z5088 u14 14) u78 78),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2298 45),Z5599,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2988,(R (R Z7331 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z907,Z4216,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5159 u14 14) u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z5747,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7616 u44 44) u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3530,(R (R Z7839 u64 64) u128 128),(R u65 Z67 65)⟩,⟨(R u88 Z1177 88),(R (R (R Z4766 u14 14) u72 72) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,Z5310,Z1948,Z1948⟩,⟨(R u113 Z2726 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3762,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1369,(R Z4858 u72 72),Z1369,Z1369⟩,⟨Z2083,Z5476,Z2083,Z2083⟩,⟨Z2846,Z7101,Z2846,Z2846⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4130 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,(R (R Z5105 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z5624,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3016,Z7492,Z3016,Z3016⟩⟩,⟨⟨Z960,(R Z4274 u84 84),Z960,Z960⟩,⟨Z1755,(R (R Z5182 u14 14) u78 78),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z5807,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7707,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z4787 u72 72) u84 84),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1973,(R Z5349 u84 84),Z1973,Z1973⟩,⟨Z2763,Z6963,Z2763,Z2763⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3829,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1403,(R Z4901 u72 72),Z1403,Z1403⟩,⟨Z2171,Z5531,Z2171,Z2171⟩,⟨(R u88 Z2885 88),Z7146,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z4154 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1555 29),(R (R Z5123 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),Z5661,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,(R (R Z7538 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z1003,Z4416,Z1003,Z1003⟩,⟨(R Z1814 u103 103),(R Z5199 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),Z6720,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3335,(R (R Z7731 u64 64) u128 128),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R (R Z7780 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1095,Z4576,Z1095,Z1095⟩,⟨Z1850,Z5240,Z1850,Z1850⟩,⟨Z2645,(R (R Z6805 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R Z167 u12 12),Z3649,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1328,(R Z4817 u72 72),Z1328,Z1328⟩,⟨(R u39 Z2033 39),(R Z5383 u84 84),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2786,(R (R Z7015 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1431,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1431,Z1431⟩,⟨Z2229,Z5578,Z2229,Z2229⟩,⟨Z2972,(R (R Z7264 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4181 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5145 u14 14) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5716,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3080,Z7591,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3496,(R (R Z7816 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u88 Z1137 88),(R (R (R Z4753 u14 14) u72 72) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1906 109),Z5282,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2676 u84 84),(R (R Z6855 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z259,Z3719,Z259,Z259⟩,⟨Z1351,(R Z4839 u72 72),Z1351,Z1351⟩,⟨Z2049,Z5425,Z2049,Z2049⟩,⟨Z2820,(R (R Z7061 u44 44) u108 108),Z2820,Z2820⟩⟩,⟨⟨Z530,(R Z4016 u72 72),Z530,Z530⟩,⟨(R u29 Z1470 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5605,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z2992,(R (R Z7363 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R Z930 u84 84),Z4236,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5163 u14 14) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z5757,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3202,(R (R Z7622 u64 64) u128 128),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1181 88),(R Z4770 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1954,(R Z5329 u84 84),Z1954,Z1954⟩,⟨Z2743,Z6890,Z2743,Z2743⟩⟩,⟨⟨Z305,Z3767,Z305,Z305⟩,⟨Z1382,(R Z4867 u72 72),Z1382,Z1382⟩,⟨(R u45 Z2096 45),Z5494,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7106 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4136 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1505 29),(R (R Z5110 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),Z5643,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3026,Z7498,Z3026,Z3026⟩⟩,⟨⟨Z981,(R Z4296 u84 84),Z981,Z981⟩,⟨Z1761,(R (R Z5186 u14 14) u78 78),Z1761,Z1761⟩,⟨(R u49 Z2532 49),Z5815,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3263 u125 125),(R (R Z7713 u44 44) u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R Z4792 u72 72) u84 84),Z1254,Z1254⟩,⟨(R u39 Z1980 39),(R Z5354 u84 84),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2770,Z6983,Z2770,Z2770⟩⟩,⟨⟨Z354,Z3856,Z354,Z354⟩,⟨Z1407,(R (R Z5058 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2182,Z5537,Z2182,Z2182⟩,⟨(R u113 Z2927 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4163 u14 14) u78 78),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2398 45),Z5671,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3046,(R (R Z7550 u44 44) u108 108),Z3046,Z3046⟩⟩,⟨⟨(R Z1010 u24 24),Z4456,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1819,(R Z5207 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2587 49),Z6735,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3351,(R (R Z7747 u64 64) u128 128),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3428,(R (R Z7790 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),Z4588,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1857,Z5247,Z1857,Z1857⟩,⟨Z2649,(R (R Z6811 u44 44) u108 108),Z2649,Z2649⟩⟩,⟨⟨Z194,Z3675,Z194,Z194⟩,⟨Z1335,(R Z4822 u72 72),Z1335,Z1335⟩,⟨(R u39 Z2037 39),(R Z5388 u84 84),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u39 Z2795 39),(R (R Z7019 u44 44) u108 108),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z483 u12 12),Z3885,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1440,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1440,Z1440⟩,⟨Z2233,Z5583,Z2233,Z2233⟩,⟨Z2978,(R (R Z7274 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z883,(R (R Z4185 u14 14) u78 78),Z883,Z883⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5150 u14 14) u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2502 49),Z5734,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7604 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R (R Z7821 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1161,(R (R (R Z4757 u14 14) u72 72) u78 78),Z1161,Z1161⟩,⟨Z1925,Z5302,Z1925,Z1925⟩,⟨(R Z2680 u84 84),(R (R Z6862 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z270,Z3735,Z270,Z270⟩,⟨Z1355,(R Z4846 u72 72),Z1355,Z1355⟩,⟨Z2068,Z5438,Z2068,Z2068⟩,⟨(R Z2834 u103 103),Z7084,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z535 u12 12),(R Z4044 u72 72),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5097 u14 14) u78 78),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2318 109),Z5613,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2996,(R (R Z7377 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨Z934,Z4248,Z934,Z934⟩,⟨Z1735,(R (R Z5174 u14 14) u78 78),Z1735,Z1735⟩,⟨(R u113 Z2520 113),Z5779,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7689,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,(R Z4774 u72 72),Z1190,Z1190⟩,⟨Z1962,(R Z5337 u84 84),Z1962,Z1962⟩,⟨Z2750,Z6924,Z2750,Z2750⟩⟩,⟨⟨(R u39 Z310 39),Z3799,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1389,(R Z4875 u72 72),Z1389,Z1389⟩,⟨(R u109 Z2121 109),Z5501,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2869,Z7122,Z2869,Z2869⟩⟩,⟨⟨Z556,(R (R Z4142 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1528 93),(R (R Z5114 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z5648,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3031,Z7517,Z3031,Z3031⟩⟩,⟨⟨(R Z986 u84 84),(R Z4310 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u39 Z1770 39),(R (R Z5190 u14 14) u78 78),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),Z5853,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3320,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1266 29),(R (R Z4797 u72 72) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1989 39),(R Z5361 u84 84),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2774,Z6987,Z2774,Z2774⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3863,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1411,(R (R Z5062 u14 14) u78 78),Z1411,Z1411⟩,⟨(R Z2186 u108 108),Z5542,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2939 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z750 u13 13),(R (R Z4167 u14 14) u78 78),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1569 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z5679,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3050,Z7554,Z3050,Z3050⟩⟩,⟨⟨Z1042,Z4474,Z1042,Z1042⟩,⟨Z1825,Z5217,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6742,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3359,(R (R Z7751 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3393,(R (R Z7769 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u93 Z1070 93),Z4513,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z5229,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z6793,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z148,Z3633,Z148,Z148⟩,⟨(R u93 Z1293 93),(R Z4809 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1999 39),(R Z5369 u84 84),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2779,(R (R Z6994 u44 44) u108 108),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),Z3874,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1417,(R (R Z5068 u14 14) u78 78),Z1417,Z1417⟩,⟨Z2205,Z5555,Z2205,Z2205⟩,⟨Z2953,(R (R Z7181 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4172 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5700,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3061,(R (R Z7565 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R (R Z7799 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u88 Z1124 88),Z4680,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1867,Z5263,Z1867,Z1867⟩,⟨Z2660,Z6833,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1343,(R Z4827 u72 72),Z1343,Z1343⟩,⟨Z2042,(R Z5403 u84 84),Z2042,Z2042⟩,⟨(R u39 Z2804 39),(R (R Z7030 u64 64) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z3980 u14 14) u72 72) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1449 76),(R (R (R Z5085 u14 14) u78 78) u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R Z2239 u108 108),Z5593,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2985,Z7323,Z2985,Z2985⟩⟩,⟨⟨Z904,Z4200,Z904,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5155 u14 14) u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z5742,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7612 u44 44) u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R (R Z7830 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),(R (R (R Z4763 u14 14) u72 72) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z5307,Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z6871,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3759,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1360,(R Z4855 u72 72),Z1360,Z1360⟩,⟨(R (R Z2080 u72 72) u103 103),Z5459,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2840,Z7098,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z542 76),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z5621,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3006,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z945,(R Z4267 u84 84),Z945,Z945⟩,⟨Z1751,(R (R Z5179 u14 14) u78 78),Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z5802,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7704 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3577,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1236 88),(R Z4782 u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1969,(R Z5343 u84 84),Z1969,Z1969⟩,⟨Z2758,Z6956,Z2758,Z2758⟩⟩,⟨⟨Z340,Z3823,Z340,Z340⟩,⟨Z1400,(R Z4894 u72 72),Z1400,Z1400⟩,⟨(R Z2157 u44 44),Z5526,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2878,(R (R Z7138 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4147 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R Z1552 u78 78),(R (R Z5120 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2385 45),Z5656,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3037,Z7527,Z3037,Z3037⟩⟩,⟨⟨Z997,Z4362,Z997,Z997⟩,⟨Z1811,(R Z5196 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2557 113),Z5868,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,Z7723,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R (R Z7777 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z4556,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,Z5233,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z6800,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z164,Z3641,Z164,Z164⟩,⟨Z1322,(R Z4813 u72 72),Z1322,Z1322⟩,⟨Z2030,(R Z5378 u84 84),Z2030,Z2030⟩,⟨Z2783,(R (R Z7008 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R (R Z5072 u14 14) u78 78),Z1424,Z1424⟩,⟨(R Z2212 u44 44),Z5574,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2962,(R (R Z7250 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4178 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5712,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7585,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R (R Z7807 u64 64) u128 128),Z35⟩,⟨(R u88 Z1134 88),Z4720,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1871,Z5274,Z1871,Z1871⟩,⟨Z2668,(R (R Z6847 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨Z1348,(R Z4835 u72 72),Z1348,Z1348⟩,⟨Z2046,(R Z5411 u84 84),Z2046,Z2046⟩,⟨Z2815,Z7058,Z2815,Z2815⟩⟩,⟨⟨Z512,(R Z3998 u72 72),Z512,Z512⟩,⟨(R u76 Z1458 76),(R (R Z5089 u14 14) u78 78),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2299 45),Z5601,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,(R (R Z7346 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z908,Z4220,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5160 u14 14) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z5750,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R (R Z7847 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u88 Z1178 88),(R (R (R Z4767 u14 14) u72 72) u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1950,Z5311,Z1950,Z1950⟩,⟨(R Z2731 u125 125),(R (R Z6882 u64 64) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨Z1370,(R Z4859 u72 72),Z1370,Z1370⟩,⟨(R u45 Z2084 45),Z5477,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,Z7102,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4131 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),(R (R Z5106 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z5633,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3018,(R (R Z7494 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z962,(R Z4278 u84 84),Z962,Z962⟩,⟨Z1756,(R (R Z5183 u14 14) u78 78),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z5808,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7708,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z4788 u72 72) u84 84),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1974,(R Z5350 u84 84),Z1974,Z1974⟩,⟨Z2764,(R (R Z6964 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3830,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1404,(R Z4902 u72 72),Z1404,Z1404⟩,⟨Z2172,Z5533,Z2172,Z2172⟩,⟨(R Z2887 u128 128),Z7148,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4155 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5124 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),Z5662,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3043,(R (R Z7545 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z1004,Z4422,Z1004,Z1004⟩,⟨Z1815,(R Z5203 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z6723,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3337,(R (R Z7732 u64 64) u128 128),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),(R u65 Z22 65)⟩,⟨Z1102,Z4578,Z1102,Z1102⟩,⟨Z1851,Z5242,Z1851,Z1851⟩,⟨Z2646,Z6807,Z2646,Z2646⟩⟩,⟨⟨(R u76 Z176 76),Z3651,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1329,(R Z4819 u72 72),Z1329,Z1329⟩,⟨(R u39 Z2034 39),(R Z5385 u84 84),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2787,(R (R Z7016 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨Z469,Z3882,Z469,Z469⟩,⟨(R Z1436 u12 12),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2230,Z5579,Z2230,Z2230⟩,⟨Z2973,(R (R Z7265 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4182 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5146 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2491 49),Z5719,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3082,Z7597,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R (R Z7818 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z1140,(R (R (R Z4754 u14 14) u72 72) u78 78),Z1140,Z1140⟩,⟨(R u109 Z1917 109),Z5284,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2677 u84 84),(R (R Z6856 u44 44) u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z260,Z3722,Z260,Z260⟩,⟨Z1352,(R Z4840 u72 72),Z1352,Z1352⟩,⟨Z2050,Z5426,Z2050,Z2050⟩,⟨Z2822,Z7066,Z2822,Z2822⟩⟩,⟨⟨Z531,(R Z4028 u72 72),Z531,Z531⟩,⟨(R u29 Z1473 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5606,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2993,(R (R Z7369 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z931 u84 84),Z4238,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,(R (R Z5164 u14 14) u78 78),Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z5759,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7629 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3540,Z87,Z87⟩,⟨(R u88 Z1182 88),(R Z4771 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1956,(R Z5330 u84 84),Z1956,Z1956⟩,⟨Z2747,(R (R Z6894 u44 44) u108 108),Z2747,Z2747⟩⟩,⟨⟨(R u39 Z307 39),Z3773,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1383,(R Z4872 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2110 109),Z5498,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7118,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4138 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1507 29),(R (R Z5111 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z5644,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3028,(R (R Z7500 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R Z983 u84 84),(R Z4300 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1762,(R (R Z5187 u14 14) u78 78),Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z5844,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,(R (R Z7714 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R (R Z4794 u72 72) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1983 39),(R Z5358 u84 84),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2771,Z6984,Z2771,Z2771⟩⟩,⟨⟨Z357,Z3857,Z357,Z357⟩,⟨Z1408,(R (R Z5059 u14 14) u78 78),Z1408,Z1408⟩,⟨(R Z2183 u108 108),Z5538,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4164 u14 14) u78 78),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z5674,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3047,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z1012 u24 24),Z4458,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z1821,Z5210,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z6737,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3352,(R (R Z7748 u44 44) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3430,(R (R Z7793 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1118 u24 24),Z4602,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,Z5253,Z1860,Z1860⟩,⟨Z2650,Z6812,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z195 1),Z3677,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,(R Z4823 u72 72),Z1336,Z1336⟩,⟨(R u39 Z2038 39),(R Z5389 u84 84),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2796,(R (R Z7020 u44 44) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u76 Z488 76),Z3886,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1442 76),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2235,Z5585,Z2235,Z2235⟩,⟨Z2979,(R (R Z7275 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z894,(R (R Z4186 u14 14) u78 78),Z894,Z894⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5151 u14 14) u78 78),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z5735,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3100 u128 128),(R (R Z7605 u44 44) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R u1 Z44 1)⟩,⟨Z1167,(R (R (R Z4758 u14 14) u72 72) u78 78),Z1167,Z1167⟩,⟨Z1931,Z5303,Z1931,Z1931⟩,⟨(R u49 Z2682 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3739,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1356,(R Z4848 u72 72),Z1356,Z1356⟩,⟨Z2070,Z5441,Z2070,Z2070⟩,⟨(R Z2836 u103 103),Z7089,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4048 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z5614,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,(R (R Z7378 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z936,Z4252,Z936,Z936⟩,⟨Z1736,(R (R Z5175 u14 14) u78 78),Z1736,Z1736⟩,⟨(R u113 Z2521 113),Z5782,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3209 u125 125),(R (R Z7690 u44 44) u108 108),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R Z4775 u72 72),Z1193,Z1193⟩,⟨Z1963,(R Z5339 u84 84),Z1963,Z1963⟩,⟨Z2752,(R (R Z6925 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨Z314,Z3800,Z314,Z314⟩,⟨Z1390,(R Z4885 u72 72),Z1390,Z1390⟩,⟨(R u109 Z2122 109),Z5516,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2870 88),Z7123,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z557,(R (R Z4143 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1530 93),(R (R Z5115 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2381 u78 78),Z5650,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3032,Z7519,Z3032,Z3032⟩⟩,⟨⟨Z988,(R Z4312 u84 84),Z988,Z988⟩,⟨Z1789,(R (R Z5191 u14 14) u78 78),Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z5855,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3323,Z7718,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R (R Z4798 u72 72) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1990 39),(R Z5362 u84 84),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2775,Z6988,Z2775,Z2775⟩⟩,⟨⟨(R Z375 u16 16),Z3864,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1412,(R (R Z5063 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2187,Z5547,Z2187,Z2187⟩,⟨(R Z2942 u125 125),(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4168 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1580 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z5692,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3051,(R (R Z7556 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u29 Z1044 29),Z4492,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5218,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6746,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3372,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3395,Z7774,(R u1 Z10 1)⟩,⟨(R u93 Z1076 93),Z4515,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1839 u44 44),Z5230,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2614 113),Z6795,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z153,Z3635,Z153,Z153⟩,⟨Z1304,(R Z4810 u72 72),Z1304,Z1304⟩,⟨(R u39 Z2000 39),(R Z5372 u84 84),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2780,Z6997,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R (R Z5069 u14 14) u78 78),Z1418,Z1418⟩,⟨Z2209,Z5569,Z2209,Z2209⟩,⟨Z2958,(R (R Z7208 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4174 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5701,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3067,Z7580,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R (R Z7800 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u88 Z1125 88),Z4692,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1868 u108 108),Z5265,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2662,Z6834,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,(R Z4828 u72 72),Z1344,Z1344⟩,⟨Z2043,(R Z5408 u84 84),Z2043,Z2043⟩,⟨Z2805,(R (R Z7035 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u76 Z501 76),(R Z3984 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1451 76),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2240 u108 108),Z5595,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2986,Z7324,Z2986,Z2986⟩⟩,⟨⟨Z905,Z4202,Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5156 u14 14) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z5744,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3158,(R (R Z7613 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z4764 u14 14) u72 72) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1946,Z5308,Z1946,Z1946⟩,⟨(R u113 Z2719 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3760,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1362,(R Z4856 u72 72),Z1362,Z1362⟩,⟨(R (R Z2081 u72 72) u103 103),Z5460,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2841,Z7099,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z543 76),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1493 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z5622,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3009,(R (R Z7396 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z954,(R Z4268 u84 84),Z954,Z954⟩,⟨Z1752,(R (R Z5180 u14 14) u78 78),Z1752,Z1752⟩,⟨(R u49 Z2526 49),Z5803,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7705 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3581,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1242 88),(R Z4783 u72 72),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1971,(R Z5345 u84 84),Z1971,Z1971⟩,⟨Z2760,(R (R Z6958 u64 64) u128 128),Z2760,Z2760⟩⟩,⟨⟨Z343,Z3826,Z343,Z343⟩,⟨Z1401,(R Z4896 u72 72),Z1401,Z1401⟩,⟨(R Z2159 u44 44),Z5527,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u88 Z2879 88),(R (R Z7144 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4148 u14 14) u78 78),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1553,(R (R Z5121 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z5658,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3038,(R (R Z7532 u44 44) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z998,Z4364,Z998,Z998⟩,⟨(R Z1812 u103 103),(R Z5197 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6713,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3331,(R (R Z7726 u64 64) u128 128),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R (R Z7778 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u93 Z1088 93),Z4565,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,Z5234,Z1847,Z1847⟩,⟨Z2626,Z6801,Z2626,Z2626⟩⟩,⟨⟨(R Z165 u12 12),Z3644,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1323,(R Z4814 u72 72),Z1323,Z1323⟩,⟨(R u39 Z2031 39),(R Z5380 u84 84),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2784,(R (R Z7009 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1426,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1426,Z1426⟩,⟨(R Z2214 u44 44),Z5576,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2965,(R (R Z7258 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4179 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,(R (R Z5143 u14 14) u78 78),Z1604,Z1604⟩,⟨(R u80 Z2470 80),Z5713,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7587 u64 64) u128 128),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,(R (R Z7811 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u88 Z1135 88),(R (R (R Z4751 u14 14) u72 72) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5279,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2671,(R (R Z6849 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z250,Z3710,Z250,Z250⟩,⟨Z1349,(R Z4836 u72 72),Z1349,Z1349⟩,⟨Z2047,(R Z5412 u84 84),Z2047,Z2047⟩,⟨Z2817,Z7059,Z2817,Z2817⟩⟩,⟨⟨Z524,(R Z4004 u72 72),Z524,Z524⟩,⟨(R Z1461 u84 84),(R (R Z5090 u14 14) u78 78),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2303 45),Z5603,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2990,(R (R Z7352 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨Z926,Z4232,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5161 u14 14) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z5751,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3183 u61 61),Z7618,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,(R (R Z7848 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u88 Z1179 88),(R (R Z4768 u72 72) u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1951,Z5312,Z1951,Z1951⟩,⟨Z2734,Z6887,Z2734,Z2734⟩⟩,⟨⟨Z302,Z3764,Z302,Z302⟩,⟨Z1380,(R Z4864 u72 72),Z1380,Z1380⟩,⟨(R u45 Z2090 45),Z5489,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2861 u64 64),Z7103,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4132 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),(R (R Z5108 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z5634,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3021,Z7495,Z3021,Z3021⟩⟩,⟨⟨Z979,(R Z4290 u84 84),Z979,Z979⟩,⟨Z1759,(R (R Z5184 u14 14) u78 78),Z1759,Z1759⟩,⟨(R u49 Z2530 49),Z5809,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7711 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z4789 u72 72) u84 84),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1975,(R Z5352 u84 84),Z1975,Z1975⟩,⟨Z2768,Z6965,Z2768,Z2768⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3847,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1405,(R Z4903 u72 72),Z1405,Z1405⟩,⟨Z2179,Z5535,Z2179,Z2179⟩,⟨(R u49 Z2895 49),Z7150,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4156 u14 14) u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1557 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5666,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3044,(R (R Z7546 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z1005,Z4426,Z1005,Z1005⟩,⟨(R Z1817 u103 103),(R Z5204 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3339,(R (R Z7734 u44 44) u108 108),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,Z7784,(R u65 Z23 65)⟩,⟨Z1114,Z4584,Z1114,Z1114⟩,⟨Z1854,Z5244,Z1854,Z1854⟩,⟨Z2647,Z6809,Z2647,Z2647⟩⟩,⟨⟨(R u76 Z182 76),Z3656,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1330,(R Z4820 u72 72),Z1330,Z1330⟩,⟨(R u39 Z2035 39),(R Z5386 u84 84),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2789,(R (R Z7017 u44 44) u108 108),Z2789,Z2789⟩⟩,⟨⟨Z479,Z3883,Z479,Z479⟩,⟨(R Z1437 u12 12),(R (R (R Z5077 u14 14) u78 78) u84 84),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2231,Z5580,Z2231,Z2231⟩,⟨Z2975,(R (R Z7271 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4183 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5147 u14 14) u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),Z5721,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3087,(R (R Z7598 u44 44) u108 108),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R (R Z7819 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1146,(R (R (R Z4755 u14 14) u72 72) u78 78),Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z5295,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2678 u84 84),Z6857,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z263,Z3724,Z263,Z263⟩,⟨Z1353,(R Z4842 u72 72),Z1353,Z1353⟩,⟨Z2056,Z5432,Z2056,Z2056⟩,⟨Z2828,(R (R Z7067 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R Z533 u12 12),(R Z4032 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1474 29),(R (R Z5095 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2994,(R (R Z7370 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R Z932 u84 84),Z4240,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,(R (R Z5172 u14 14) u78 78),Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z5774,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7631 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3542,Z88,Z88⟩,⟨(R u88 Z1184 88),(R Z4772 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1957,(R Z5335 u84 84),Z1957,Z1957⟩,⟨Z2748,Z6895,Z2748,Z2748⟩⟩,⟨⟨Z308,Z3774,Z308,Z308⟩,⟨Z1386,(R Z4873 u72 72),Z1386,Z1386⟩,⟨(R u109 Z2115 109),Z5499,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7120,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z554,(R (R Z4139 u14 14) u78 78),Z554,Z554⟩,⟨(R u29 Z1509 29),(R (R Z5112 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z5645,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3029,(R (R Z7515 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R Z984 u84 84),(R Z4302 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1763,(R (R Z5188 u14 14) u78 78),Z1763,Z1763⟩,⟨(R u113 Z2550 113),Z5845,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,(R (R Z7715 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1260 29),(R (R Z4795 u72 72) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1984 39),(R Z5359 u84 84),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2772,(R (R Z6985 u44 44) u108 108),Z2772,Z2772⟩⟩,⟨⟨Z360,Z3860,Z360,Z360⟩,⟨Z1409,(R (R Z5060 u14 14) u78 78),Z1409,Z1409⟩,⟨(R Z2184 u108 108),Z5539,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4165 u14 14) u78 78),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2411 109),Z5675,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3048,Z7552,Z3048,Z3048⟩⟩,⟨⟨(R Z1014 u24 24),Z4462,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1822,Z5213,Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6738,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3355,(R (R Z7749 u44 44) u108 108),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R (R Z7795 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z1119 u24 24),Z4604,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,Z5255,Z1863,Z1863⟩,⟨Z2651,Z6815,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z200 1),Z3679,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1337,(R Z4824 u72 72),Z1337,Z1337⟩,⟨(R u39 Z2039 39),(R Z5399 u84 84),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u39 Z2797 39),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z3977 u14 14) u72 72) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1443,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1443,Z1443⟩,⟨(R Z2236 u108 108),Z5588,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2982,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z896,(R (R Z4187 u14 14) u78 78),Z896,Z896⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5152 u14 14) u78 78),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2506 113),Z5736,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7606,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3508,(R (R Z7823 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z4759 u14 14) u72 72) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5304,Z1936,Z1936⟩,⟨(R u49 Z2688 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z283,Z3741,Z283,Z283⟩,⟨Z1357,(R Z4849 u72 72),Z1357,Z1357⟩,⟨Z2073,Z5449,Z2073,Z2073⟩,⟨(R Z2837 u103 103),Z7093,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4122 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z5615,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2998,(R (R Z7379 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z941,(R Z4254 u84 84),Z941,Z941⟩,⟨Z1737,(R (R Z5176 u14 14) u78 78),Z1737,Z1737⟩,⟨Z2522,Z5785,Z2522,Z2522⟩,⟨Z3211,Z7692,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,(R Z4777 u72 72),Z1200,Z1200⟩,⟨Z1966,(R Z5340 u84 84),Z1966,Z1966⟩,⟨Z2753,Z6946,Z2753,Z2753⟩⟩,⟨⟨(R u39 Z315 39),Z3810,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1392,(R Z4886 u72 72),Z1392,Z1392⟩,⟨Z2133,Z5518,Z2133,Z2133⟩,⟨Z2872,(R (R Z7127 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z564,(R (R Z4144 u14 14) u78 78),Z564,Z564⟩,⟨(R u93 Z1531 93),(R (R Z5116 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z5652,Z2382,Z2382⟩,⟨Z3033,(R (R Z7521 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z991,Z4336,Z991,Z991⟩,⟨Z1799,(R (R Z5192 u14 14) u78 78),Z1799,Z1799⟩,⟨(R u113 Z2554 113),Z5863,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3325,Z7719,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3619,Z139,Z139⟩,⟨(R u93 Z1286 93),(R Z4799 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1993 39),(R Z5363 u84 84),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2776,Z6989,Z2776,Z2776⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3866,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1413,(R (R Z5064 u14 14) u78 78),Z1413,Z1413⟩,⟨(R Z2188 u108 108),Z5548,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,(R (R Z7162 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4169 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1581 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),Z5693,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3052,(R (R Z7560 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u29 Z1050 29),Z4496,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1830,Z5219,Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3373,(R (R Z7758 u64 64) u128 128),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3397,(R (R Z7775 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),Z4540,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1843 u44 44),Z5231,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2615 113),Z6797,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z160,Z3637,Z160,Z160⟩,⟨Z1307,(R Z4811 u72 72),Z1307,Z1307⟩,⟨(R u39 Z2001 39),(R Z5373 u84 84),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2781,(R (R Z7000 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1420,(R (R Z5070 u14 14) u78 78),Z1420,Z1420⟩,⟨(R Z2210 u44 44),Z5571,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2959,(R (R Z7220 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4175 u14 14) u78 78),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5705,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7581 u44 44) u108 108),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R (R Z7801 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u88 Z1132 88),Z4694,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1869 u108 108),Z5266,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2665,(R (R Z6838 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,(R Z4831 u72 72),Z1346,Z1346⟩,⟨Z2044,(R Z5409 u84 84),Z2044,Z2044⟩,⟨(R u39 Z2806 39),(R (R Z7046 u44 44) u108 108),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z505,(R (R Z3988 u72 72) u84 84),Z505,Z505⟩,⟨Z1452,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1452,Z1452⟩,⟨(R u45 Z2297 45),Z5598,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,(R (R Z7325 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨Z906,Z4206,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5158 u14 14) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z5746,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7614 u44 44) u108 108),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),(R u65 Z66 65)⟩,⟨(R u88 Z1175 88),(R (R (R Z4765 u14 14) u72 72) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1947,Z5309,Z1947,Z1947⟩,⟨(R u113 Z2720 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3761,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1368,(R Z4857 u72 72),Z1368,Z1368⟩,⟨(R Z2082 u72 72),Z5475,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2843,(R (R Z7100 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z544 76),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5104 u14 14) u78 78),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2332 45),Z5623,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3011,Z7490,Z3011,Z3011⟩⟩,⟨⟨Z959,(R Z4270 u84 84),Z959,Z959⟩,⟨Z1753,(R (R Z5181 u14 14) u78 78),Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z5806,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3237 u61 61),Z7706,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3582,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z4786 u72 72) u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1972,(R Z5347 u84 84),Z1972,Z1972⟩,⟨Z2762,Z6960,Z2762,Z2762⟩⟩,⟨⟨(R Z347 u72 72),Z3827,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1402,(R Z4900 u72 72),Z1402,Z1402⟩,⟨Z2170,Z5529,Z2170,Z2170⟩,⟨(R u88 Z2882 88),(R (R Z7145 u44 44) u108 108),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4152 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5660,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3041,Z7533,Z3041,Z3041⟩⟩,⟨⟨Z999,Z4404,Z999,Z999⟩,⟨(R Z1813 u103 103),(R Z5198 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z6718,Z2574,Z2574⟩,⟨Z3333,(R (R Z7729 u64 64) u128 128),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R (R Z7779 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z1091,Z4567,Z1091,Z1091⟩,⟨Z1848,Z5237,Z1848,Z1848⟩,⟨Z2628,Z6803,Z2628,Z2628⟩⟩,⟨⟨(R Z166 u12 12),Z3647,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1327,(R Z4815 u72 72),Z1327,Z1327⟩,⟨(R u39 Z2032 39),(R Z5381 u84 84),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2785,Z7014,Z2785,Z2785⟩⟩,⟨⟨(R Z455 u77 77),Z3880,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1428,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1428,Z1428⟩,⟨Z2215,Z5577,Z2215,Z2215⟩,⟨Z2969,Z7259,Z2969,Z2969⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4180 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R Z5144 u14 14) u78 78),Z1606,Z1606⟩,⟨(R u80 Z2476 80),Z5714,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7590 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R (R Z7814 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u88 Z1136 88),(R (R (R (R Z4752 u14 14) u72 72) u78 78) u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1905 109),Z5280,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2675,Z6850,Z2675,Z2675⟩⟩,⟨⟨Z251,Z3716,Z251,Z251⟩,⟨Z1350,(R Z4838 u72 72),Z1350,Z1350⟩,⟨Z2048,(R Z5415 u84 84),Z2048,Z2048⟩,⟨Z2818,Z7060,Z2818,Z2818⟩⟩,⟨⟨Z525,(R Z4012 u72 72),Z525,Z525⟩,⟨(R u29 Z1468 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z5604,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2991,Z7356,Z2991,Z2991⟩⟩,⟨⟨Z927,Z4234,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5162 u14 14) u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z5752,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3201,Z7620,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,(R (R Z7850 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u88 Z1180 88),(R Z4769 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1953,(R Z5317 u84 84),Z1953,Z1953⟩,⟨Z2736,Z6888,Z2736,Z2736⟩⟩,⟨⟨(R u39 Z304 39),Z3765,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1381,(R Z4865 u72 72),Z1381,Z1381⟩,⟨(R u45 Z2095 45),Z5490,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2863 u24 24),Z7105,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4134 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1504 29),(R (R Z5109 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),Z5638,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3023,Z7496,Z3023,Z3023⟩⟩,⟨⟨Z980,(R Z4294 u84 84),Z980,Z980⟩,⟨Z1760,(R (R Z5185 u14 14) u78 78),Z1760,Z1760⟩,⟨(R u49 Z2531 49),Z5810,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7712 u44 44) u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3595,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z4790 u72 72) u84 84),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1976,(R Z5353 u84 84),Z1976,Z1976⟩,⟨Z2769,Z6982,Z2769,Z2769⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3854,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1406,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1406,Z1406⟩,⟨Z2180,Z5536,Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,(R (R Z4162 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1564 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5669,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3045,(R (R Z7547 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨Z1009,Z4452,Z1009,Z1009⟩,⟨Z1818,(R Z5205 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z6734,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3341,(R (R Z7741 u44 44) u108 108),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R (R Z7786 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1116 u24 24),Z4586,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1856,Z5245,Z1856,Z1856⟩,⟨Z2648,Z6810,Z2648,Z2648⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3672,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1333,(R Z4821 u72 72),Z1333,Z1333⟩,⟨(R u39 Z2036 39),(R Z5387 u84 84),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2792,(R (R Z7018 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3884,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1439 u12 12),(R (R (R Z5078 u14 14) u78 78) u84 84),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2232,Z5581,Z2232,Z2232⟩,⟨Z2976,(R (R Z7272 u44 44) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4184 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5148 u14 14) u78 78),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z5722,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3093,Z7599,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,(R (R Z7820 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1148,(R (R (R Z4756 u14 14) u72 72) u78 78),Z1148,Z1148⟩,⟨Z1924,Z5296,Z1924,Z1924⟩,⟨(R Z2679 u84 84),Z6861,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z266,Z3733,Z266,Z266⟩,⟨Z1354,(R Z4844 u72 72),Z1354,Z1354⟩,⟨Z2067,Z5433,Z2067,Z2067⟩,⟨Z2831,Z7082,Z2831,Z2831⟩⟩,⟨⟨(R Z534 u12 12),(R Z4036 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),(R (R Z5096 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z5611,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2995,(R (R Z7376 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R Z933 u84 84),Z4242,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1727,(R (R Z5173 u14 14) u78 78),Z1727,Z1727⟩,⟨(R u113 Z2519 113),Z5778,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7632 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1186,(R Z4773 u72 72),Z1186,Z1186⟩,⟨Z1961,(R Z5336 u84 84),Z1961,Z1961⟩,⟨Z2749,Z6909,Z2749,Z2749⟩⟩,⟨⟨(R u39 Z309 39),Z3794,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1388,(R Z4874 u72 72),Z1388,Z1388⟩,⟨(R u109 Z2116 109),Z5500,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,(R (R Z7121 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z555,(R (R Z4140 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1527 93),(R (R Z5113 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z5646,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3030,Z7516,Z3030,Z3030⟩⟩,⟨⟨(R Z985 u84 84),(R Z4304 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1765,(R (R Z5189 u14 14) u78 78),Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z5852,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,(R (R Z7716 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1261 29),(R (R Z4796 u72 72) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1987 39),(R Z5360 u84 84),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2773,Z6986,Z2773,Z2773⟩⟩,⟨⟨Z366,Z3861,Z366,Z366⟩,⟨Z1410,(R (R Z5061 u14 14) u78 78),Z1410,Z1410⟩,⟨(R Z2185 u108 108),Z5541,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7155 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4166 u14 14) u78 78),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2412 109),Z5677,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3049,Z7553,Z3049,Z3049⟩⟩,⟨⟨(R Z1015 u24 24),Z4470,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1824,Z5216,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6740,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3357,(R (R Z7750 u44 44) u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R (R Z7797 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R Z1121 u24 24),Z4616,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1865 u108 108),Z5257,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2652,(R (R Z6817 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R Z4825 u72 72),Z1341,Z1341⟩,⟨(R u39 Z2040 39),(R Z5400 u84 84),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u39 Z2801 39),Z7023,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z495,(R (R (R Z3978 u14 14) u72 72) u78 78),Z495,Z495⟩,⟨(R u76 Z1445 76),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2237 u108 108),Z5589,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2983,(R (R Z7291 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z900,(R (R Z4188 u14 14) u78 78),Z900,Z900⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5153 u14 14) u78 78),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2507 113),Z5737,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3102 u108 108),Z7608,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3510,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z4761 u14 14) u72 72) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z5305,Z1937,Z1937⟩,⟨(R u113 Z2708 113),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z3756,Z292,Z292⟩,⟨Z1358,(R Z4850 u72 72),Z1358,Z1358⟩,⟨(R (R Z2078 u72 72) u103 103),Z5451,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),(R (R Z7094 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4123 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1486 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5616,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z2999,(R (R Z7380 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z942,(R Z4262 u84 84),Z942,Z942⟩,⟨Z1749,(R (R Z5177 u14 14) u78 78),Z1749,Z1749⟩,⟨(R u49 Z2523 49),Z5797,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7696 u64 64) u128 128),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3572,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1229 88),(R Z4780 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1967,(R Z5341 u84 84),Z1967,Z1967⟩,⟨Z2754,Z6948,Z2754,Z2754⟩⟩,⟨⟨Z317,Z3811,Z317,Z317⟩,⟨Z1393,(R Z4887 u72 72),Z1393,Z1393⟩,⟨Z2136,Z5521,Z2136,Z2136⟩,⟨(R u88 Z2873 88),(R (R Z7130 u44 44) u108 108),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4145 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5117 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z5653,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3034,Z7522,Z3034,Z3034⟩⟩,⟨⟨Z992,Z4350,Z992,Z992⟩,⟨Z1800,(R Z5194 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z5864,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3326,Z7720,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨(R u93 Z1287 93),(R Z4800 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1996 39),(R Z5364 u84 84),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2777,Z6990,Z2777,Z2777⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3868,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1414,(R (R Z5066 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2189,Z5550,Z2189,Z2189⟩,⟨Z2950,(R (R Z7166 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4170 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1583 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z5698,Z2435,Z2435⟩,⟨Z3054,Z7561,Z3054,Z3054⟩⟩,⟨⟨(R u29 Z1056 29),Z4502,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1831,Z5221,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3378,(R (R Z7762 u64 64) u128 128),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40516 ok40516)
