import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27127 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293529) (lf 90117) (lf 90117)) (node (lf 7046832165) (lf 117659287601196) (lf 7046832165) (lf 7046832165)) (node (lf 126458200129735) (lf 1153022670079524920) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911047) (lf 8707755005684329529380) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 5829873768000938803216) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 139652339056726) (lf 3288719377) (lf 3288719377)) (node (lf 909383) (lf 9076473698983914684424) (lf 909383) (lf 909383)) (node (lf 1080995317913796782) (lf 1062977062656868400) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473615) (lf 117658348077086) (lf 3288473615) (lf 3288473615)) (node (lf 105015777091751) (lf 1130485979371716622) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 9445795890026731372552) (lf 135804116066455) (lf 135804116066455)) (lf 1144050111280234678)) (node (node (lf 1269907) (lf 2080894) (lf 1269907) (lf 1269907)) (node (lf 16980091053) (lf 1130531060825522212) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 828743699055116308) (lf 15101321431) (lf 15101321431)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 7527172400960118521908) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5973286981) (lf 1130531063107223622) (lf 5973286981) (lf 5973286981)) (node (lf 1925227) (lf 882796790993518630) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 7379481334988652527632) (lf 95117487743115) (lf 95117487743115)) (node (lf 11289920813158069854226) (lf 1130493675550572552) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 5839167571) (lf 7969741112153366380552) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153393) (lf 7969885253729721565240) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9731948680) (lf 138550008840236) (lf 9731948680) (lf 9731948680)) (node (lf 35737953558581) (lf 1130533258372415502) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 9076861010750892507148) (lf 123709622493385) (lf 123709622493385)) (lf 141304224719085)) (node (node (lf 999886538786652302) (lf 7896161312436369653788) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 891803996086911014) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668568) (lf 882787994900496406) (lf 140752589668568) (lf 140752589668568)) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3277175) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 9371909865326282195008) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906181) (lf 1071984265065775208) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091627) (lf 9445615762534310641702) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7526974222789667537028) (lf 7896125277042280857616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716973740197) (lf 1130533257969762312) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 7231952413996934955016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 9445624786226239815748) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 1474612) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548443) (lf 1044920335634071572) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 9002749776382260445198) (lf 2056403) (lf 2056403)) (lf 9445881521099733975230)) (node (node (lf 3557138469) (lf 95668115193886) (lf 3557138469) (lf 3557138469)) (node (lf 1153027620231151800) (lf 107762541953072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 9076870023447705403414) (lf 7047258181) (lf 7047258181)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 9298113888429124780108) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315496973) (lf 6124949611188743929864) (lf 7315496973) (lf 7315496973)) (node (lf 9298240007368015970476) (lf 1107986671322202160) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 137998104920076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 8707754990291166740488) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 9445804931310846591046) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145171) (lf 117661435084876) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 1071941933532561430) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 7969885230639977381902) (lf 14832804045) (lf 14832804045)) (lf 141304358904001)) (node (node (lf 126456052433063) (lf 139648580960286) (lf 126456052433063) (lf 126456052433063)) (node (lf 117111478853765) (lf 140747891277872) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 1071946878650023972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162439)))) (node (node (node (node (lf 1161938600137375748) (lf 3440987) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3825606665) (lf 138550008840236) (lf 3825606665) (lf 3825606665)) (node (lf 126458200121478) (lf 1130522266879852612) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 9445624768634053771300) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 139654083887216) (lf 3288702993) (lf 3288702993)) (node (lf 630857) (lf 7231862342004387381256) (lf 630857) (lf 630857)) (node (lf 1974385) (lf 1153049056546455600) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 138549069316126) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 85221681004558) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 9002650696090946486284) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1024123)) (node (node (lf 33537050976269) (lf 86871887822876) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592303) (lf 1130534359360454692) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 9002839851673342902292) (lf 14967038111) (lf 14967038111)) (lf 3260681))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 131953475846196) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166948361) (lf 1130534361642156102) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 1062940778772693030) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 9371729694952907980816) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308953267) (lf 137997836484616) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 9002758780282980319240) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 9002902921859335503928) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 112161863598126) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 1130538755930636302) (lf 105565532897460) (lf 105565532897460)) (node (lf 778267) (lf 7305586271203111387150) (lf 778267) (lf 778267)) (lf 9335178535360133824700)) (node (node (lf 2080612369) (lf 131951865233436) (lf 2080612369) (lf 2080612369)) (node (lf 12819226783) (lf 1044926383417786406) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 1062931982679670806) (lf 942187) (lf 942187)) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763625100) (lf 139650862661696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044953874296258756) (lf 1153059508886437992) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307900154029) (lf 8560262118987189125158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980976582788) (lf 9371864802941729341456) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103916265447589) (lf 1130537656016338952) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 8781478916191355863048) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329415253) (lf 8781695121958818873412) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283269) (lf 1490998) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 1130537656821645332) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 7969741115451901263886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70927023841393)) (node (node (lf 125906229436549) (lf 9297969747952281223198) (lf 125906229436549) (lf 125906229436549)) (node (lf 140750441906360) (lf 118757658394672) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 7969741127546529169444) (lf 7852564517) (lf 7852564517)) (lf 3506491))) (node (node (node (lf 110510650499207) (lf 94567664025616) (lf 110510650499207) (lf 110510650499207)) (node (lf 131404458745999) (lf 131955086458956) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871693) (lf 8707493781512778776584) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523751535) (lf 1071964470836232240) (lf 8523751535) (lf 8523751535))) (node (node (lf 783713206245908618) (lf 117658213859356) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424767508519) (lf 891797947766325260) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 9445624753240890982408) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 9445831962804215513176) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145159) (lf 123159530176596) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107765) (lf 1130494776941264932) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 8560262105793049591822) (lf 14832738461) (lf 14832738461)) (lf 141304224555201)) (node (node (lf 3288653861) (lf 7084360466799689891884) (lf 3288653861) (lf 3288653861)) (node (lf 1026937276964864197) (lf 891813891691561016) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7047274567) (lf 7231952429390097743908) (lf 7047274567) (lf 7047274567)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 10920724719606016802824) (lf 8855301942174068244526) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57729259987013) (lf 1130533261996294212) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 8781695104366632828964) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 24740957921293) (lf 9297870661063897497616) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695672337) (lf 130852286586990) (lf 62125695672337) (lf 62125695672337)) (node (lf 794697) (lf 8707601867903835865096) (lf 794697) (lf 794697)) (node (lf 7584211049) (lf 1153051255569743920) (lf 7584211049) (lf 7584211049))) (node (node (lf 139273) (lf 105564659515436) (lf 139273) (lf 139273)) (node (lf 135801968320663) (lf 882790748645785614) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 7305649320498383061004) (lf 53332287348821) (lf 53332287348821)) (lf 2056435)) (node (node (lf 990895282651873428) (lf 9297933718055750565916) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309023) (lf 1153011674963247140) (lf 4228309023) (lf 4228309023)) (node (lf 794713) (lf 9076861015148939018260) (lf 794713) (lf 794713)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 7896071254737473241142) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 1153059506604736582) (lf 7047028745) (lf 7047028745)) (node (lf 1941613) (lf 1153012772662280230) (lf 1941613) (lf 1941613))) (node (node (lf 95118293082253) (lf 7527136352371890192400) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412501) (lf 1130511267736879112) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 891787497708060680) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 8781695115361749106744) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161207443) (lf 1425454) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 1130494775867523092) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 738668407435853838) (lf 1810635) (lf 1810635)) (lf 115457138711704186634747966)) (node (node (lf 6509813777) (lf 6715389548831227346974) (lf 6509813777) (lf 6509813777)) (node (lf 8657575999) (lf 1071947981182058534) (lf 8657575999) (lf 8657575999)) (node (lf 1990885) (lf 9076626829067826954262) (lf 1990885) (lf 1990885)) (lf 3359023))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 9371864833728054919240) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874296258696) (lf 1108015261108060268) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091565) (lf 9445777892120896274470) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154370575) (lf 123154966773776) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025317) (lf 1153059502443986952) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 8560172030501967134728) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 8560262136579375169606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087049461892) (lf 117660629778496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 747682760361295894) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 891790796242944014) (lf 6241820749) (lf 6241820749)) (lf 70927023743041)) (node (node (lf 125356406513796) (lf 109961766567966) (lf 125356406513796) (lf 125356406513796)) (node (lf 11953868503918762827780) (lf 129752774836272) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15638241477) (lf 9002758795676143108132) (lf 15638241477) (lf 15638241477)) (lf 3522881))) (node (node (node (lf 900799099506311300) (lf 105562780467216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664260750) (lf 139651667968076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629901) (lf 6789041405042750504968) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192090799) (lf 1062958370958917680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140973581) (lf 138548935098396) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 1044920335097200652) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 9445705818034183798792) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798700558169410289718) (lf 9445795942803289505896) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 963870385950048390) (lf 123159664394326) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 1130504672546062372) (lf 12953559221) (lf 12953559221)) (node (lf 794719) (lf 9003056021156922195982) (lf 794719) (lf 794719)) (lf 1157564759124213952)) (node (node (lf 3825606695) (lf 7527172396562072010796) (lf 3825606695) (lf 3825606695)) (node (lf 1026937276964839556) (lf 1044936279022436408) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449927719) (lf 8707691955289546227748) (lf 7449927719) (lf 7449927719)) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 8855355985369596788782) (lf 11611234443) (lf 11611234443)) (node (lf 4899528713) (lf 1130538759554515012) (lf 4899528713) (lf 4899528713)) (node (lf 131957033582820) (lf 9076861023945032040484) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 81000834017446539126980612) (lf 7379472327789397770256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 1130481580922486792) (lf 62126769446929) (lf 62126769446929)) (node (lf 794641) (lf 747672308155727880) (lf 794641) (lf 794641)) (node (lf 7584194665) (lf 7305793459875714990136) (lf 7584194665) (lf 7584194665))) (node (node (lf 79724123619464) (lf 117659287601196) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 1130522263255973902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054346960968) (lf 891789696731316236) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 114852675792889672658419772)) (node (node (lf 86441664369572064459407374) (lf 7527172387765978988572) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 828753601303609382) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564942040) (lf 8560027923010472411158) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3277173) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 131953610063926) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 1130537661385048152) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 7305793449980110340134) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093893) (lf 9371810759746200797200) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 1130522262853320712) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 1071931485487235080) (lf 48933972254741) (lf 48933972254741)) (node (lf 1990771) (lf 8560181070686570725444) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 105565196386356) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 1130504671472320532) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 7969732108252646506510) (lf 1827019) (lf 1827019)) (lf 141304358953199)) (node (node (lf 6510092317) (lf 9297933719155262193694) (lf 6510092317) (lf 6510092317)) (node (lf 96718788228421268288241712) (lf 1153012774474874918) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 133056612319460) (lf 9076770944255903072278) (lf 133056612319460) (lf 133056612319460)) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 139651399532616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 1130538762373087342) (lf 13758980235) (lf 13758980235)) (node (lf 139104127393965) (lf 1044936275599491120) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87420906365063) (lf 139647641436176) (lf 87420906365063) (lf 87420906365063)) (node (lf 9002857885867424759972) (lf 1130493675819008012) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 9076680864566774104072) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 9003056051943247773766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256632915856606773254) (lf 138551351017536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150015983770) (lf 891797948437413910) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 1098956382188994574) (lf 15101305045) (lf 15101305045)) (lf 70926889394241)) (node (node (lf 10847144912193109417990) (lf 116558836432926) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747322053) (lf 134150821412912) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 891802890870849572) (lf 15906676901) (lf 15906676901)) (lf 3227973))) (node (node (node (lf 1138699) (lf 131951059927056) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 131955623329876) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464460) (lf 7231799291609604079624) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203773485231) (lf 1153030364848504880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 26939175854089) (lf 98966650126366) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730988573316399126) (lf 1071941932861472780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 9076842994153359736840) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 9445840980998586548332) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 1835104) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 1130512369127571492) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 9445804900524521013262) (lf 6376054815) (lf 6376054815)) (lf 3219847)) (node (node (lf 7046897703) (lf 112161729380396) (lf 7046897703) (lf 7046897703)) (node (lf 127008023060679) (lf 1071957876786708536) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 8707745998485074772004) (lf 16577798375) (lf 16577798375)) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3342681) (lf 155653) (lf 155653)) (node (lf 3825508361) (lf 123156845821996) (lf 3825508361) (lf 3825508361)) (node (lf 117661167575174) (lf 1153059505665212472) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040911015) (lf 8781541981979301953572) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476770955) (lf 6420169578360718196752) (lf 11476770955) (lf 11476770955)) (node (lf 7583703087) (lf 138553498501216) (lf 7583703087) (lf 7583703087)) (node (lf 581647) (lf 6125057697579801018376) (lf 581647) (lf 581647)) (node (lf 1144046262788374702) (lf 1071984262045827120) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1140957193) (lf 123155906297886) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 738675560569667598) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 9445804897225986129928) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1112522164304265398)) (node (node (lf 1269899) (lf 139654889193596) (lf 1269899) (lf 1269899)) (node (lf 16980091037) (lf 1062939682415673380) (lf 16980091037) (lf 16980091037)) (node (lf 17114603743) (lf 1044916484390125588) (lf 17114603743) (lf 17114603743)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3260777) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 8855355988668131672116) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 1062958374113345606) (lf 7047028805) (lf 7047028805)) (node (lf 7449976939) (lf 891803990382477350) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 8264925050528321617936) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282405043) (lf 747682759421771784) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 8560036922513145774088) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 8560181064089500958776) (lf 7584161841) (lf 7584161841))) (node (node (lf 9731932296) (lf 100067235512366) (lf 9731932296) (lf 9731932296)) (node (lf 4362543159) (lf 1071941932995690510) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687700) (lf 6051198666989325418510) (lf 123159866687700) (lf 123159866687700)) (lf 9445872513900345131228)) (node (node (lf 999903581552459926) (lf 116558702215196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 1130512369261789222) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652184) (lf 891795194289455126) (lf 140752589652184) (lf 140752589652184)) (lf 3178785))) (node (node (node (lf 4764803079) (lf 3309943) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 123158187999296) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 1130534363923857512) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 8560181054193896308774) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046280383705464964) (lf 8855355968876922372112) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 1071941932593037320) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 7305739390291907379208) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 8560262135479863541828) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 138550545711156) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 1130531059751780372) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 9076536752677232869390) (lf 1728667) (lf 1728667)) (lf 9445881521099197104318)) (node (node (lf 10773348927599370608644) (lf 9297942726354516951070) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1153027620231151800) (lf 138001863180336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 747687701318516772) (lf 7852630117) (lf 7852630117)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015105872015) (lf 9371900864724097204300) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 630578717843881992) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 891820483057057840) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6420178585566483398790) (lf 100066027552796) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 828747552983023628) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8781541966586139164680) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513849524) (lf 9076843038133824847960) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 100615985488007) (lf 1671244) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 1130537656955863062) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 8560181040999756775438) (lf 16980353237) (lf 16980353237)) (lf 141304358772929)) (node (node (lf 126455515504774) (lf 7084333445201925619756) (lf 126455515504774) (lf 126455515504774)) (node (lf 125908377247941) (lf 140754333728816) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1098968476816900132) (lf 1892455) (lf 1892455)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 7046897713) (lf 139649520484396) (lf 7046897713) (lf 7046897713)) (node (lf 1646665) (lf 1044942876092203076) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 8560262117887677497380) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 6420178585559972954128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 9372081028500401651824) (lf 7583703085) (lf 7583703085)) (node (lf 794701) (lf 7305649318299359805448) (lf 794701) (lf 794701)) (node (lf 62129856946281) (lf 1071986461069115440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 139277) (lf 95669054717996) (lf 139277) (lf 139277)) (node (lf 100617327796375) (lf 137998239137806) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 738667307924226060) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1040507)) (node (node (lf 85837127663780156267462668) (lf 6641602571436743295004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 1130537657895387172) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 7305793440084505690132) (lf 17114587295) (lf 17114587295)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 138550545711156) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1098987171132375110) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1071947978161651750) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720901) (lf 98965710602256) (lf 86321394720901) (lf 86321394720901)) (node (lf 16308920467) (lf 828747552714588168) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 9445480638052814864392) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 9076689898154307928120) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013707411) (lf 116559910174766) (lf 12013707411) (lf 12013707411)) (node (lf 12416630964) (lf 738675560972320788) (lf 12416630964) (lf 12416630964)) (node (lf 104576584825608356753915930) (lf 7969669057857863204878) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 4362330141) (lf 138548935098396) (lf 4362330141) (lf 4362330141)) (node (lf 17114325167) (lf 1130531060959739942) (lf 17114325167) (lf 17114325167)) (node (lf 1594336947366314084) (lf 1107967979624464406) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3326247))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 7822338331533634011208) (lf 1433647) (lf 1433647)) (node (lf 972888033719779464) (lf 1071986464089030764) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057823949) (lf 8781623047872106397734) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 116557896908816) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1107970729612066824) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 9076626821371245559816) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 9076843027138708570180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 138550679928886) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 1153059503249293332) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 8560036925811680657422) (lf 1810525) (lf 1810525)) (lf 70927023841377)) (node (node (lf 98967590576260) (lf 8855256897381701435422) (lf 98967590576260) (lf 98967590576260)) (node (lf 1613893) (lf 138003205521456) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 8560036937906308562980) (lf 6778560549) (lf 6778560549)) (lf 3522875))) (node (node (node (lf 110510650499205) (lf 95667175669776) (lf 110510650499205) (lf 110510650499205)) (node (lf 855780147877691534) (lf 9298239989218691383372) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 6051171642093026263048) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 1153029265336860720) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 783713206245908614) (lf 123155772080156) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424767508503) (lf 1130512367516958732) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 8560262102494514708488) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 9445840970003470270552) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 819742003734659206) (lf 131955623329876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 90170355744804) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 8781623034677966864398) (lf 16980353181) (lf 16980353181)) (lf 141303419248833)) (node (node (lf 3825524773) (lf 98967589650476) (lf 3825524773) (lf 3825524773)) (node (lf 954875284611965060) (lf 1130512370469748792) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047274535) (lf 7305739405685070168100) (lf 7047274535) (lf 7047274535)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 105564793733166) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 1071964473856475204) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 9076843009546522525732) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42333143965709) (lf 9371657637358869921808) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362477585) (lf 698134917183275016) (lf 4362477585) (lf 4362477585)) (node (lf 925769) (lf 8781388844198808289288) (lf 925769) (lf 925769)) (node (lf 62129856913457) (lf 1099009158747635760) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 1130511268139532302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 8560027917512914272268) (lf 53332287348809) (lf 53332287348809)) (lf 2056427)) (node (node (lf 990895282651873420) (lf 98966515908636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341879) (lf 1153059504323035172) (lf 8523341879) (lf 8523341879)) (node (lf 1056865) (lf 738672805482364950) (lf 1056865) (lf 1056865)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 109963377180726) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 1044953871208480856) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478797) (lf 7231952430489609371686) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479126669) (lf 8265006115321614434320) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638464533) (lf 891797947497889800) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 972852292208689160) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541484) (lf 8781713129760258621496) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7748434236364146507923) (lf 138550143057966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 85222083657748) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 6789140487533087719438) (lf 2056413) (lf 2056413)) (lf 115457138711704186634616894)) (node (node (lf 6510092319) (lf 7084324430306089467934) (lf 6510092319) (lf 6510092319)) (node (lf 4362543153) (lf 1130534359494672422) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 7969885235038023893014) (lf 1925351) (lf 1925351)) (lf 3408175))) (node (node (node (lf 11208302727) (lf 3473789) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 7896161336625625464904) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296242312) (lf 1130538762238869612) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057627309) (lf 9076861025044543668262) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81604190059559036492267526) (lf 9371954874934276915216) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025301) (lf 698136016963354636) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 8707745983091911983112) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 8707836089169320017990) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087519248516) (lf 123158187999296) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1400987) (lf 85222217875478) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 972855590743572494) (lf 8389369941) (lf 8389369941)) (lf 70927023611969)) (node (node (lf 1026919682631049348) (lf 8265060166213724373022) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940561512800755716) (lf 138004547862576) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241445) (lf 9445480653445977653284) (lf 15638241445) (lf 15638241445)) (lf 3547567))) (node (node (node (lf 109960357789828) (lf 116557896908816) (lf 109960357789828) (lf 109960357789828)) (node (lf 1071961176664227982) (lf 9372081008709192351820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097464516) (lf 8559928836122088685576) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735783) (lf 1071965570347876400) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175854093) (lf 139648446742556) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 1130531059214909452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 8707908112678497615880) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421687) (lf 9445804950002544263272) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386419851398) (lf 131955757547606) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559213) (lf 882795697320525860) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 9445777878926756741134) (lf 8523620447) (lf 8523620447)) (lf 3162371)) (node (node (lf 3288653833) (lf 109962706092076) (lf 3288653833) (lf 3288653833)) (node (lf 1630279) (lf 1130531062167699512) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 7305793448880598712356) (lf 7986798663) (lf 7986798663)) (lf 3408215)))) (node (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 8855392014166615818286) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 1153059506470518852) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542600) (lf 9003083054849314373668) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017453136398098442) (lf 7527046280379342618640) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 91882494649641645491191824) (lf 698139315229851656) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 925713) (lf 6789149491433807593480) (lf 925713) (lf 925713)) (node (lf 8657969261) (lf 8560172056890246201400) (lf 8657969261) (lf 8657969261))) (node (node (lf 79724123619464) (lf 123156845821996) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 1044920335231418382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 8707691942095406694412) (lf 123709622509781) (lf 123709622509781)) (lf 114852675792889672658288700)) (node (node (lf 105014031999119) (lf 109961632350236) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575607) (lf 1130504672680280102) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095064) (lf 747680004737122326) (lf 123709958095064) (lf 123709958095064)) (lf 3391773))) (node (node (node (lf 13221798021) (lf 3162487) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 112163071557696) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 1153059507812696152) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792233005) (lf 8560172046994641551398) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 7527172381168909221904) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 1044920334828765192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 1098953083654111240) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 8707755023276515573828) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182981046450943836164) (lf 116560312827956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564861) (lf 882790749048438804) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 8560027918612425900046) (lf 2056415) (lf 2056415)) (lf 141304358887647)) (node (node (lf 6510092305) (lf 7084333437505344225310) (lf 6510092305) (lf 6510092305)) (node (lf 141300197744825) (lf 1153059504457252902) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 8707908120375079010326) (lf 1876069) (lf 1876069)) (lf 3244337))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 8265096220299510841420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 1153059509691744372) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 1062950674377408560) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96216999387271) (lf 86871887822876) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759956) (lf 747682759690207244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 9445615746041636225032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 9076843028238220197958) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10256777044238822162438) (lf 117661166649416) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548349) (lf 1130512368188047382) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 7305739393590442262542) (lf 15101305037) (lf 15101305037)) (lf 141304359002337)) (node (node (lf 100617059360903) (lf 123155906297886) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 138005084799024) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 972867685371478052) (lf 16443547845) (lf 16443547845)) (lf 3260741))) (node (node (node (lf 1006739467) (lf 1179664) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365777) (lf 123159664394326) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854107422429315212) (lf 7969669054559328321544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773452463) (lf 1044953867785797680) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140973577) (lf 105563719991326) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957927) (lf 1130534357749841932) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 9445777875628221857800) (lf 119311441649815) (lf 119311441649815)) (lf 135805189939383)) (node (node (lf 253979) (lf 138553498501216) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 972867689868099620) (lf 12685058205) (lf 12685058205)) (node (lf 1040479) (lf 738671705970737172) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 7046750217) (lf 9371864818334892130348) (lf 7046750217) (lf 7046750217)) (node (lf 118210990497927) (lf 1130534360702631992) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 8781532974780047196196) (lf 15638257863) (lf 15638257863)) (lf 3178841))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 7046897701) (lf 131952938975276) (lf 7046897701) (lf 7046897701)) (node (lf 126457260597382) (lf 891820488761327684) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577781959) (lf 9002902910864219226148) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 7084252365015470014480) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446959) (lf 139653010145376) (lf 62126769446959) (lf 62126769446959)) (node (lf 909327) (lf 738665108900970504) (lf 909327) (lf 909327)) (node (lf 1144046262788341934) (lf 1099005860212703280) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 26939175837705) (lf 131951999451166) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 747682759824424974) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 639588116121894924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1144050110474928310)) (node (node (lf 1286173) (lf 7084261378811794538524) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 1130533259848810532) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321375) (lf 7305739396888977145876) (lf 15101321375) (lf 15101321375)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 116560312827956) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899512329) (lf 1130533262130511942) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 972868784883105830) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049483) (lf 95667175669776) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148170899) (lf 1130494775062216712) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 8707610875103090622472) (lf 16309199059) (lf 16309199059)) (node (lf 8657969201) (lf 8707755016679445807160) (lf 8657969201) (lf 8657969201))) (node (node (lf 1204243) (lf 105564793733166) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 1130534357884059662) (lf 4362543157) (lf 4362543157)) (node (lf 119311374647496) (lf 6051207674188580175886) (lf 119311374647496) (lf 119311374647496)) (lf 9445872513900345000124)) (node (node (lf 999903581552459918) (lf 117658213859356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 972868789379727398) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 972859988790083606) (lf 942181) (lf 942181)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674252) (lf 131954281152576) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 1130537662458789992) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 8781541983078813581350) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7527046286980976582794) (lf 112159850332176) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702591025331) (lf 1130534357481406472) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307530389) (lf 8560117987306438590472) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056519836713138) (lf 9445705851019532632132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670533) (lf 139650057355316) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564851) (lf 1071941933398343700) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 747675606690611214) (lf 2056395) (lf 2056395)) (lf 9408965512754617893054)) (node (node (lf 99517413499013) (lf 9371729702649489375262) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922748) (lf 108862053597232) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 6789149506826970382372) (lf 7315693637) (lf 7315693637)) (lf 3359035))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 117661435084876) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871749) (lf 6789032397843495747592) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 972885277557686320) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 711647915559436422) (lf 105563585773596) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772796967) (lf 882790748511567884) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 9002902895471056437256) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 9445777919608686968920) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532423) (lf 138552156323916) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 1153059503383511062) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 8781541969884674048014) (lf 14832803997) (lf 14832803997)) (lf 141304224686305)) (node (node (lf 126456052375686) (lf 7527055302971760164908) (lf 126456052375686) (lf 126456052375686)) (node (lf 117111747289221) (lf 882806692436803640) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1107975676205858852) (lf 7449944167) (lf 7449944167)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 7046832137) (lf 9372080991117006307372) (lf 7046832137) (lf 7046832137)) (node (lf 4899528773) (lf 1130531062973005892) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 8781623046772594769956) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 7084261372214724771856) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 139654889193596) (lf 35737416605713) (lf 35737416605713)) (node (lf 925773) (lf 7969732104954111623176) (lf 925773) (lf 925773)) (node (lf 7584211053) (lf 1099008059235991600) (lf 7584211053) (lf 7584211053))) (node (node (lf 3288473613) (lf 98967589650476) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 828747553117241358) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 6789140486433576091660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072827)) (node (node (lf 846763051944411276) (lf 7527046286976412385308) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523358271) (lf 1107975678689460260) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 8560172037099036901396) (lf 1843297) (lf 1843297)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 139650057355316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047159881) (lf 1130537660177088582) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 1098969576328527910) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 8264961079325340647440) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089971177462849682) (lf 1130504670667014152) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16309182611) (lf 828737101985349640) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363561) (lf 9076770962947600744504) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 117659421818926) (lf 14161191059) (lf 14161191059)) (node (lf 12886417590) (lf 1130493676355878932) (lf 12886417590) (lf 12886417590)) (node (lf 1827037) (lf 9076473702282449567758) (lf 1827037) (lf 1827037)) (lf 70927023792239)) (node (node (lf 6509813789) (lf 139648446742556) (lf 6509813789) (lf 6509813789)) (node (lf 17114325151) (lf 1062940781927301158) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 7305739397988488773654) (lf 1892581) (lf 1892581)) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 8855355999663247949896) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044945627757707400) (lf 1130534364192292972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823917) (lf 8707908129171172032550) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080514063) (lf 8265105194513416765456) (lf 2080514063) (lf 2080514063)) (node (lf 134702859493557) (lf 1130538755527983112) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307415701) (lf 7305793433487435923464) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936101522781798484) (lf 9445777908613570691140) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 954848892909928580) (lf 139650191573046) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466539) (lf 738675561106538518) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 8781397854696597929998) (lf 8389402717) (lf 8389402717)) (lf 70927023841345)) (node (node (lf 125356406571173) (lf 9297978755151535980574) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 127553751547952) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 8707610890496253411364) (lf 15906709733) (lf 15906709733)) (lf 3350935))) (node (node (node (lf 79174032212100) (lf 98965710602256) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260774) (lf 9372026965513663807564) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 6124958618387998687240) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 972886377069330480) (lf 7584210991) (lf 7584210991))) (node (node (lf 783713206178758790) (lf 131951865233436) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 30239992635415) (lf 972862741059141644) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 8707836055084459556872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386390102) (lf 8781713156148537688168) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 963857191810515078) (lf 1736788) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107757) (lf 137999715532836) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9076770939857856561166) (lf 1826911) (lf 1826911)) (lf 1157564759124345056)) (node (node (lf 2617548809) (lf 9371756731943835041836) (lf 2617548809) (lf 2617548809)) (node (lf 1026932878649892996) (lf 972878684984377400) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986864231) (lf 7969822192339821985828) (lf 7986864231) (lf 7986864231)) (lf 3211601)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 7822320302841473335342) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 1130534361507938372) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388489) (lf 9445777891021384646692) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217805837) (lf 6420241635954756255760) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583834161) (lf 1130480481410842632) (lf 7583834161) (lf 7583834161)) (node (lf 598033) (lf 9002749773083725561864) (lf 598033) (lf 598033)) (node (lf 8657969263) (lf 1108016358136594480) (lf 8657969263) (lf 8657969263))) (node (node (lf 401425) (lf 112161729380396) (lf 401425) (lf 401425)) (node (lf 9076653869361651925158) (lf 891797947900542990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854937160) (lf 8560036924712169029644) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 2072701)) (node (node (lf 8117414155484147122316) (lf 8855301932278463594524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 91269867372582) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490649) (lf 6789140491931134230550) (lf 141302345490649) (lf 141302345490649)) (lf 3195157))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 112162400469046) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502125765) (lf 1130531064315183192) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 7305739406784581795878) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552868493) (lf 8855301925681393827856) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 1130512367248523272) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135158293) (lf 1044909887320358920) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663541480) (lf 9076861034940148318264) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1220629) (lf 139649654702126) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 137998641790996) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 7231862345302922264590) (lf 1810587) (lf 1810587)) (lf 115457138711704186097745982)) (node (node (lf 4362313745) (lf 7527046288075924013086) (lf 4362313745) (lf 4362313745)) (node (lf 70922862534705) (lf 1130537658029604902) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 8560181045397803286550) (lf 1990887) (lf 1990887)) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 117661166649416) (lf 61026049777679) (lf 61026049777679)) (node (lf 630859) (lf 1099009161364930670) (lf 630859) (lf 630859)) (node (lf 139104127590605) (lf 882806686598234160) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87420906365067) (lf 131951059927056) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 1130481581190922252) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 8781532959386884407304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 9445705852119044259910) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 137998776008726) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 1044913185855242254) (lf 8389369933) (lf 8389369933)) (lf 70926889525345)) (node (node (lf 1368103) (lf 112160789856286) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266820) (lf 130852286480432) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443613413) (lf 828752495148138532) (lf 16443613413) (lf 16443613413)) (lf 3178821))) (node (node (node (lf 109960827576454) (lf 117657408552976) (lf 109960827576454) (lf 109960827576454)) (node (lf 8781505959233624260750) (lf 8855401042256591503444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990904631520952460) (lf 8707502788712033533960) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058031) (lf 1098987168514752560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140973581) (lf 94568603549726) (lf 1140973581) (lf 1140973581)) (node (lf 93696104703966975552176150) (lf 1062934733606715404) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 8781695088973470040072) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805995245751) (lf 9076870070726705397868) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 1753174) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559197) (lf 1130511269615927332) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 9076861011850404134926) (lf 778327) (lf 778327)) (lf 3187075)) (node (node (lf 7046832167) (lf 7896125292435443646508) (lf 7046832167) (lf 7046832167)) (node (lf 5839069255) (lf 1062950677531951160) (lf 5839069255) (lf 5839069255)) (node (lf 6912794663) (lf 7969876235535350530084) (lf 6912794663) (lf 6912794663)) (lf 3424599)))) (node (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 131953073193006) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 1130522267014070342) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033582792) (lf 9445804912619148918820) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 81000834017453136398098436) (lf 94567664025616) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 698140414741495816) (lf 1466419) (lf 1466419)) (node (lf 7583899665) (lf 7231871349203642138632) (lf 7583899665) (lf 7583899665)) (node (lf 7584194609) (lf 8781532985775163473976) (lf 7584194609) (lf 7584194609))) (node (node (lf 79724123619464) (lf 131952938975276) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 1130531059349127182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 9076626823570268815372) (lf 119311441764553) (lf 119311441764553)) (lf 114852675792889672121417788)) (node (node (lf 122606218043535) (lf 7822338307344378200092) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 882796796832153638) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942040) (lf 8560036930209727168534) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3211639) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 116561118134336) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 1062977065811017832) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623630630988) (lf 8707745999584586399782) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112711552966797) (lf 109960827043856) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 1130531058946473992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 1107960283043069960) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 9002902928456405270596) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626131) (lf 117659824472116) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 891797948303196180) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 8707601871202370748430) (lf 1826971) (lf 1826971)) (lf 141304358887615)) (node (node (lf 1297089471254331408) (lf 7379481342685233922078) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 141300197728441) (lf 101165472088112) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 9076843001849941131286) (lf 7315726437) (lf 7315726437)) (lf 3326257))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 8855392030659290234956) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315497029) (lf 1153059509825962102) (lf 7315497029) (lf 7315497029)) (node (lf 9298240007368016167084) (lf 1071957873766367280) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938927759) (lf 94568469331996) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 1130494775330652172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 7969885227341442498568) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 9445777909713082318918) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 1638472) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575925) (lf 1044920335768289302) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 8781478919489890746382) (lf 16980386013) (lf 16980386013)) (lf 141304359002305)) (node (node (lf 127005875364007) (lf 131951999451166) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 135250333057072) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 1044925280483147812) (lf 16443547813) (lf 16443547813)) (lf 3293509))) (node (node (node (lf 2885787659) (lf 138548129792016) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688749) (lf 131955757547606) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097415308) (lf 8559964864919107715080) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1144046262788374758) (lf 1071975465952673840) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3288473615) (lf 109961766567966) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957911) (lf 1130537656284774412) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 8781713103371979554824) (lf 135804250415255) (lf 135804250415255)) (lf 1144050111280365782)) (node (node (lf 1286299) (lf 1966192) (lf 1286299) (lf 1286299)) (node (lf 16980091061) (lf 1130522264732368932) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 7305649324896429572116) (lf 778271) (lf 778271)) (lf 3449251)) (node (node (lf 3825606693) (lf 116559775957036) (lf 3825606693) (lf 3825606693)) (node (lf 127007083520135) (lf 1098979474550980664) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257831) (lf 7969885242734605287460) (lf 15638257831) (lf 15638257831)) (lf 3211609))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 7046733833) (lf 9372026947921477763116) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575462789254) (lf 1130512371275055172) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 9076689887159191650340) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 8264843985735028801552) (lf 11476787339) (lf 11476787339)) (node (lf 4362477613) (lf 138554572243056) (lf 4362477613) (lf 4362477613)) (node (lf 7449665551) (lf 6789140484234552836104) (lf 7449665551) (lf 7449665551)) (node (lf 1144045712696983726) (lf 1108013059601662000) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1140957193) (lf 1294366) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 1130494775464869902) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 8707502790911056789516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9372058511608756486326)) (node (node (lf 1946329101) (lf 8855148809891132719132) (lf 1946329101) (lf 1946329101)) (node (lf 4362592311) (lf 1071946881670430756) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 8560117993903508357140) (lf 17114587351) (lf 17114587351)) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 123157382692916) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 1071965573368102982) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 1044926379994775590) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093899) (lf 9297942718657935556624) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308936883) (lf 85221278351368) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 8781397851398063046664) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991999184944) (lf 8781541992974418231352) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1543675923) (lf 109962840309806) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 1130537656418992142) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687688) (lf 6789077437138304417806) (lf 123159866687688) (lf 123159866687688)) (lf 9445872513899808129212)) (node (node (lf 8191210140077751713934) (lf 123155772080156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325175) (lf 1130522264866586662) (lf 17114325175) (lf 17114325175)) (node (lf 942183) (lf 1044917583901753366) (lf 942183) (lf 942183)) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 138551351017536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 1130538761970434152) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 9445624769733565399078) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7527046286980775231620) (lf 9298077826646756917264) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 1098963530357309448) (lf 134702322573461) (lf 134702322573461)) (node (lf 117112149942421) (lf 8707691939896383438856) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 8707908145663846449220) (lf 2007157) (lf 2007157))) (node (node (lf 117110136348821) (lf 117659958689846) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564843) (lf 1098963531162615828) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 7305658328797149446158) (lf 1663131) (lf 1663131)) (lf 2105473)) (node (node (lf 125906229502117) (lf 98966650126366) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922744) (lf 138001997414448) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 7305658340891777351716) (lf 7852564549) (lf 7852564549)) (lf 3391803))) (node (node (node (lf 9740205138888510980100) (lf 86871082516496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384938639) (lf 123158993305676) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 8559919828922833928200) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 1044942872669356080) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 116558702215196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339772698647) (lf 1130511268005314572) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 9076689871766028861448) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041811574325428) (lf 9076861052532334362712) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 747687708499165220) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 9076689875064563744782) (lf 16980353229) (lf 16980353229)) (lf 141304224686273)) (node (node (lf 1035927981531652230) (lf 95669054717996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125907840311429) (lf 1130511270958104632) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986815079) (lf 1153011673150652452) (lf 7986815079) (lf 7986815079)) (lf 3293511)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 7046897673) (lf 7896026214343152943150) (lf 7046897673) (lf 7046897673)) (node (lf 48933166964805) (lf 1062957274601717828) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 8707908128071660404772) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957888523) (lf 8264852992934283558928) (lf 24740957888523) (lf 24740957888523)) (node (lf 62126769446957) (lf 108862054031430) (lf 62126769446957) (lf 62126769446957)) (node (lf 630801) (lf 8560027915313891016712) (lf 630801) (lf 630801)) (node (lf 62129856946225) (lf 1108015258624950320) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3288473609) (lf 100067101294636) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322663) (lf 1130504671069667342) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 7231862344203410636812) (lf 1777753) (lf 1777753)) (lf 2089211)) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309039) (lf 1130538757407031332) (lf 4228309039) (lf 4228309039)) (node (lf 8657838169) (lf 8560181044298291658772) (lf 8657838169) (lf 8657838169)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 9372080995515052818484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286921) (lf 1130538759688732742) (lf 5973286921) (lf 5973286921)) (node (lf 9224444023324234301610) (lf 1107976775717486630) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787525) (lf 100065222246416) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482805) (lf 882790748243132424) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639890) (lf 882780298319101960) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419347177) (lf 8707908139066776682552) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 123156980039726) (lf 12013723795) (lf 12013723795)) (node (lf 12886417588) (lf 747682760227078164) (lf 12886417588) (lf 12886417588)) (node (lf 1810643) (lf 6125057700878335901710) (lf 1810643) (lf 1810643)) (lf 115457138711704186634747998)) (node (node (lf 4362330129) (lf 6420241643651337650206) (lf 4362330129) (lf 4362330129)) (node (lf 1581121) (lf 1130533259983028262) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 7969822184643240591382) (lf 1925349) (lf 1925349)) (lf 3457325))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 112163608428616) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 1130537662727225452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091597) (lf 9076843010646034153510) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154255887) (lf 117657408552976) (lf 3154255887) (lf 3154255887)) (node (lf 101716973625493) (lf 1153006725885853704) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 7969876220142187741192) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724904574675183108148) (lf 9076861041537218084932) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 954862087519248530) (lf 116561118134336) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466523) (lf 1130493676490096662) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 828740400520232974) (lf 6510321693) (lf 6510321693)) (lf 70927023743073)) (node (node (lf 125355869642884) (lf 8855301933377975222302) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953940565911115726917) (lf 138004279394352) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443580645) (lf 8781397866791225835556) (lf 16443580645) (lf 16443580645)) (lf 3375425))) (node (node (node (lf 900799099506311300) (lf 100065222246416) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071952929991475342) (lf 138552156323916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 639585917098639368) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1044943972181000240) (lf 8523735087) (lf 8523735087))) (node (node (lf 1187857) (lf 1277980) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 1130522263121756172) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 9076770936559321677832) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13798732086116386390070) (lf 9076861061328427384936) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 963870386419851410) (lf 138552693194836) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107741) (lf 828752501791981604) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 9445705821332718682126) (lf 6510338135) (lf 6510338135)) (lf 1157564759124345024)) (node (node (lf 7046750245) (lf 105564659515436) (lf 7046750245) (lf 7046750245)) (node (lf 1026937276696404100) (lf 1130522266074546232) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449927751) (lf 8560118002699601379364) (lf 7449927751) (lf 7449927751)) (lf 3244369)))) (node (node (node (node (lf 80273610948740) (lf 3228003) (lf 80273610948740) (lf 80273610948740)) (node (lf 11745468587) (lf 7822338317239982850094) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 1130537660042870852) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 8781713118765142343716) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 81000833945388945089052676) (lf 7084324422609508073488) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703057) (lf 698136016694919176) (lf 7583703057) (lf 7583703057)) (node (lf 925793) (lf 9445471630853560107016) (lf 925793) (lf 925793)) (node (lf 7584210993) (lf 1153052355081388080) (lf 7584210993) (lf 7584210993))) (node (node (lf 79724190736521) (lf 116559775957036) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 1130512367651176462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054346977352) (lf 828739301008605196) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 70926889558125)) (node (node (lf 2080563215) (lf 105563585773596) (lf 2080563215) (lf 2080563215)) (node (lf 8523341871) (lf 137999849750566) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474265) (lf 7305649325995941199894) (lf 141302345474265) (lf 141302345474265)) (lf 3162391))) (node (node (node (lf 11074183301) (lf 3195253) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125901) (lf 117659958689846) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147973) (lf 1130534362850115672) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 8560118003799113007142) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293049477) (lf 105562780467216) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 972862740790706184) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1062924286098276360) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753663525096) (lf 7969885260326791331908) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 46731190509587) (lf 100067638165556) (lf 46731190509587) (lf 46731190509587)) (node (lf 1007659) (lf 828747553519894548) (lf 1007659) (lf 1007659)) (node (lf 1827027) (lf 7305649321597894688782) (lf 1827027) (lf 1827027)) (lf 115457101795695841518534718)) (node (node (lf 6509797393) (lf 94568603549726) (lf 6509797393) (lf 6509797393)) (node (lf 8657575985) (lf 1130538757541249062) (lf 8657575985) (lf 8657575985)) (node (lf 1990891) (lf 8560262110191096102934) (lf 1990891) (lf 1990891)) (lf 3506479))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 138551887888456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15772262603) (lf 1130537662861443182) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 891813885987192880) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387275) (lf 138548129792016) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936804533563976614036) (lf 738675560435449868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 9002893888271801679880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 8707908146763358076998) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47832447049751) (lf 1572928) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 1130511268676403222) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1071934784022118414) (lf 8389369885) (lf 8389369885)) (lf 70926889525313)) (node (node (lf 3691372583) (lf 9298077834343338311710) (lf 3691372583) (lf 3691372583)) (node (lf 11953940565911115702276) (lf 138004682096688) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906676933) (lf 882795691481890852) (lf 15906676933) (lf 15906676933)) (lf 3195205))) (node (node (node (lf 109960827576452) (lf 123154966773776) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719405) (lf 123159530176596) (lf 3288719405) (lf 3288719405)) (node (lf 1062962225558880396) (lf 8707529810309797806088) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735727) (lf 1107994367903711280) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140973577) (lf 95668115193886) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 1130533258238197772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 9003056017858387312648) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310323383) (lf 9076897092324469669996) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 891802896575283236) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 9076870019049658892302) (lf 8523604055) (lf 8523604055)) (lf 3195139)) (node (node (lf 3825524745) (lf 8855355984270085161004) (lf 3825524745) (lf 3825524745)) (node (lf 12027736550504451858438) (lf 1130533261190987832) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040927463) (lf 8560172045895129923620) (lf 16040927463) (lf 16040927463)) (lf 3473751)))) (node (node (node (node (lf 4630585349) (lf 3211625) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 105565196386356) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 1044943975603830854) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033566408) (lf 828753594659766310) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 86321394720907) (lf 7084333429808762830864) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 738675560167014408) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473472743178256) (lf 7305658325498614562824) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 8657969257) (lf 9076680890955053170744) (lf 8657969257) (lf 8657969257))) (node (node (lf 9731948684) (lf 1409068) (lf 9731948684) (lf 9731948684)) (node (lf 1515577) (lf 1062934733740933134) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 8707754992490189996044) (lf 123709622509769) (lf 123709622509769)) (lf 114852565098911132447113276)) (node (node (lf 855771350710796430) (lf 112160655638556) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 1130511269750145062) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 828744798566744086) (lf 140752589668572) (lf 140752589668572)) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 846771849111306380) (lf 117660629778496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 1130533264412213352) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 8781532975879558823974) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6346382602072256233604) (lf 7822338300747308433424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593222676) (lf 1062934733338279944) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135043605) (lf 1152996279987863560) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 9076689904751377694788) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 123157382692916) (lf 117108525670547) (lf 117108525670547)) (node (lf 1548459) (lf 1130522263658627092) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 8781388847497343172622) (lf 1728715) (lf 1728715)) (lf 140204310388959)) (node (node (lf 1351717) (lf 8855220868584682405918) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 138001057775664) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 9076861016248450646038) (lf 7852597349) (lf 7852597349)) (lf 3162419))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 116561923440716) (lf 131403384971431) (lf 131403384971431)) (node (lf 5167947789) (lf 5239505895649074839560) (lf 5167947789) (lf 5167947789)) (node (lf 8855504637150434525356) (lf 1098979471933243440) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96217938911371) (lf 95667980976156) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 85221546786828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 8560181037701221892104) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 9076861042636729712710) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118208171532435) (lf 116561923440716) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 1130531059885998102) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 9002893891570336563214) (lf 15101304989) (lf 15101304989)) (lf 141304358904033)) (node (node (lf 100067236438150) (lf 138549069316126) (lf 100067236438150) (lf 100067236438150)) (node (lf 125908377215173) (lf 138005219033136) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1062939679261065252) (lf 15369543845) (lf 15369543845)) (lf 3342661))) (node (node (node (lf 5033271307) (lf 139647641436176) (lf 5033271307) (lf 5033271307)) (node (lf 4362477615) (lf 138552827412566) (lf 4362477615) (lf 4362477615)) (node (lf 614471) (lf 8707538817509052563464) (lf 614471) (lf 614471)) (node (lf 9372026984762366017710) (lf 1108004263508508720) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 139279) (lf 116558836432926) (lf 139279) (lf 139279)) (node (lf 135802102669491) (lf 698140415144149006) (lf 135802102669491) (lf 135802102669491)) (node (lf 118211661586583) (lf 9076861008551869251592) (lf 118211661586583) (lf 118211661586583)) (lf 1144050111280365750)) (node (node (lf 1302683) (lf 2064508) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 1044925283906158628) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 747678905225494548) (lf 8523603999) (lf 8523603999)) (lf 3482023)) (node (node (lf 3288637449) (lf 8855401020266358947884) (lf 3288637449) (lf 3288637449)) (node (lf 127008023044231) (lf 1130537659237564472) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 8560181053094384680996) (lf 16577847527) (lf 16577847527)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p27127 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd62835c46f07d941a623684670a91419e0219048a0cb137c2044815909220542d550638cda2a2241dc847107541863c28066a0bf17ec21b905d8ba2186a82dcfc100cd41660418016a0af0c1c0f25055803e0f52829c6250d01414635485f70d013f067e087d6a09f007c81c504b8072412a826c5fd1f15412e22083eea09317cc27083f6a08f0eb4822c58b0345410e266814c904b1c0438185ff1f311f9e3f388250c21410629c8472a07f16dc34344f789ee13cc2a44825901e209281ecfad103940ee32e85b70dbd40e62e384b707a9142e21c8fb68a13142429b850aa06f01847b5503589720f52819c5db09963ee2818c4e312b540be2f9902d89d20fda18dc05100e50c6618c8345063540060148117200140ae2e7861aa05313ec2035027801e002c0b55025801605b23ccc8310f310b8602d840485bb0b8419e82dca04715647a5c5810b3520f60308f4a8ddb13e420041738b561bb440a8849107905be0b9801302dd40861928940a03f00cc0e5501d8252052a80dc6cb13451b9e2ac85210b351b8e37385b10dc5199600a80a71025198633285af0cc140662ae87650b3d20d642987af906a1eba80bc18f0252204a80ac59b0b061dbc2d05013842a0962426c5df03a51ece12c884d109e1eca808c081017d403e34386b0834b0d0419d85850349403624d897ca0170e941d481e6a0130e8c1895007825205b2802c5d708de1992788c2590e163c42801c5d71e71400604080c29fff020400b47058e1e1c343b847018e0216d43824f1d82fe3c742a44969827e25a27fec8ed035224127fdc8ef0352241a7fcc1bb12ad3fde2ac855b07e1168e4ab81bb12f116862d1852d0b411f2e43183390fa61f2a179c2f31feb21743e1c8450f853fce2ff87390dfd25ee0db88ee92d315940c8493f92f624fc36589689fe3241c0d88978832705f40c94fef8b0a166a4cbc997035e06d446d499791ca06a447d48eb91d606ec0db89969fdb3e544bc4feb830605f40604fe9894a1b127f3c7e3106f212441b4fe5810203927f1c0ff021604546824fe18586052a7efc219002d3f764338865035a21da7edc39d077d3f6602683f6907320c441c4fd785460d627eac0ff18e53f4e01c814c9fa3180c2dc4fcf826213cc2574fcd888a185a7e5c11f00e93f26301805303c53f1e0398fc580ea013c08f4fc389863ee27e0c8490f091eee41f87ba8fc31f8442387829f7f004c00a80e49f7b10c420b8ab49f77085c13542b397fe0acc5a447f1908a1fc27dcc4431f6f00bc1f74fb58bee18627d9c7a503853ec61c483b89f5f032c12d4fad908e1f827d5c5350a8e11d238cc7090e313ea643381ab10e121d643a886f02ae219a7d3c50d0a493e962fb86168d7f1c4435f4fa38b82108c1e948e7830e239a7d0c21706b11afe35f85489f3f1b6c39240c98b160eb43a140c5818a00340644f9d8ac20f6423a46d78e1e161c37c87408da31b5c36885b89f370db431d871c834705fc0d147278e1e0e842c187630e8217fc1bb855d0e4e054e31281529f33160c38787631f2f0e843a14f95836e06c446d48eb91d606d44a94f938ace1c9a0a9c70d0e4a1c9c35e85d50b71053e0a7800f02a50f2601683c78bba0b440e8407787920cec1e3407580ee002c03a4f9180a201d23bcc03907d51dde00487790eed3d7e02f85011ebd3e3e1d587449f1b17441f44f8b860a07927c4c08704ba038a7c3c6bd06121c0a7c2c2a306293e0e01c81509f0300540b64f7f825205c23a2c70f0e893df601d80169ef7128c2a44f79886e3dca7bbc217047d1e56424879496472c9459185489eeb177c01d83ec8fbb203c3ee4f738bf610123d3c12b06b11dee3bd87a68117060c04547ff90621ffa7b8c08901c93dbe300860904d93db6312867c9ed718242024f698c0e079277fc55f1dfd3d9e0a2813f002d3d962db86e09ec7085c1384f618ac213527afc60508113d7630484089e9305f47a44f5b8c12079a7acc37507893d5e3ec8791907e1e427aac37707893d1e0be8f46905720fc4154f538d7a1b7a7a8c55b08e93d3e38687269e9b21243eb4f4b8c1207923fcc8110ff11df63be87f49e7b05f479e4f498ad23d1e1ba81928f4b1f7440787a49e8b0dcc7934f438fae21243fe4f018ad23c0279ec56b1e793d063eb8849103d3cfe0bf818301c93cf61c181929e7707046ee4f398c4a197279bc7c1108a214279ac5ff0cf9187e10b826c8c3b18742d6861e9e6716d42db867c906716b42d7867c8eff1dfc4194f1986d63c62798c85710953cbe385857b0cd21cba796c373077d3cae18e834d04e93ca605c81929e4f085c1224f2588b21522791c70d0702196439447a98e121ea2790c05701c91e6e427879a9e3f03840d24f1d8262068a123c0bb038a091a78dc637045d3c662ab86370e393c5e1518f15842e0de41ac48138326063c1bd81508f53155c38d46858bb60fba341c8470f5103ae34185b30d0903a6074801101d51f4643183b90f031e043e847b98f021ee23bac775102616aa788cf110e693c4e12c8f1190be1ed641a87b48f6321643d84f0f8252005a786c17f03493c2e427884c9e13013c072479f90b21e7a783c8610f4320443d0485790b2215a782c371077d3c0e10b837904813c060be80bd1dff0dfc0c9419182fa064277ec45708e53bee31783530a91) (q (ReplayFast.packedGroup 6 0x64a89dc5bf0c2144e62de86990c21383624284090c023832897c2d309a541ce83987cca1ff138c4ba50fd820221ea87bc4431be543d61d6858b1e193f2e2ad84729b9f121420486011b9d384624284090c02384247ecfcb11f943be0a081329e37008c877495b8d7a42ca47ecf1b21fe43d488388fd1a6e3e7c692895b0bee13a42718d431a723c7c2d885270a4a1bf485985590e7e167a47ed0ff1e3643d424191071b8e37641268b771b2e065c47e50f5a25e34bc69d81f51a6141de6ed84e51bc93c6e78d90f5220e34dc87e90770bee3e7a87ad0f721ea44de02a909a9e373c6c7e5c0531f9601ca89ac33b06393c6e2418f1aa26700bc898c5d107d93c6e78d912f0a4e14942ac90ff221e18748848d97032e122488590e90bee1aa4704859f205641dc70085391c0a1c8c239871713ad44be884848321f543ce29c859e9e373c6c8798d39220e105469b512d805e44ae02980729e3f17e430d4f1ba2123c6c78f85d1221617dc30d51298752067a893c375032144961cf819e8a2f1f943ff8516a2470a9409951218d5a185a88fc8ad02ae23327cdcf9b1bde37140fa8dd4a23b15a40c7511b897e292a88cc53f08e9445e2ad8475222b14e42cd511389c6139470350f98fde1f6278fcf1f00aa3bec87c8df50846382a888c5910a2d443e2c281a0a21b16446fe510b890a120c70144d189a21a12884c0550805441e02a8efaa20b162c0d3510388b2022a880cb7716f21522795c3a31e5543fe18d8fcb80523f2a87ecd37081a34d2873d0e71bd543ee6ff8dc703ea3762876d0ed1bfe108c6f950f9885a10846fb50f79a76105c69b50f59a76108c69a50f39a7210b469d50f18d461a5c70850ef88be3e8a876c417081a37da875d0b70c3943a6356861ca1cf37641058dfea1cb3e7c69b84851c05438e04f8016a1b33ccc37e50bd9e6642ca85bc76b00ed4266094900702e240c61d290178b0a3c327f0c55f031d3e7e24184811a7d3c6e78d8dfd082e382a7cdcf9b1bba07c46e54f9b83f2082c6e14f298c06078a78fcf1f1bfa10346fa4f1f884210546f94f1b885a10546ff4f1981fe04546984efb8bf6101a42cc05d21b1213e0278404909305f480b481382fa204a423c17f2179211620e903090831c4c77d483f86da3c6a418c68f2131206e0958fe090331c247cd48178e1a3e7a393c7271f3120462b48f288e3f1c2438f418b82f2062a0ccc17b033120361d48f1e8e631c2c39847378e161cda399c70b0e651cbe385872e8fa71c2478c471b8e121c6a38ec7090e391cd638587348f9b109c85b479d8fa61e723dfc8110f7d1ef63e687bc8f171f343c547c1908a1f023d6c8450f591dce42787728673213c19c47c790b21f1a405c83110811fbe41f87ee8f1f21243c742a1908e0a82004c847001116ae40d85aa901320642d54807902e16aa295c80d0a552016404852a8f8f201429547bf901614aa3b9c8070a550ce63e3833885431efc15040098ee6002281dc7210baa40ea870c5b70cb942260be9088a1bf180420050238a36408a833c41d20cd3fa63888fe89f271c347c94f2d873a3cb27cbc70f1f2d3e2602c8f889dff05f477f4133830204ca362c7110d891d0638787408e871c3c3a1418d82fa06320c7c17d031d06560be81948c5f1c4c31747258e1a1c92391c70d0e4506860bf81a0834f05fc0d3419f82fe067a394c70d0e511ea61b787a886230174188504d80ba413236bc3a70dad032638780c89eb701847ad4f238ace3c8a023c047009a34ba86ec34d068e0c52444c1871111436e1958371065943660b780dd03bd435e13380eaa1ab109c4ae50d381aa005a124c2291239090e121833f0491434602a8408a19f1a2c30847c98a560ce43e4880aa16f009485b50cd8c021012835c5d720d53c5e1d18f168f9320443e450c580a63f24301825f04ca4312865c05320ad1eae3e687aaa1931ce438050c788b211e2862c1e521870bec1ac50c1830e025a859c5ff216542fe017844306351fd62ba84550a561fd42764f6980da0034073431186223da285ed00b033d42ee183832ca1730c1c30381e08ccb15a433246ed8c0a1bb285bc5c1206942d61be8358a1671ce437e50b180c23d72857c601081142b627183f69fff00c47ff50ab8c02101a854c05f0805429e183883c8feb1fd44228808a14b0c1441e4085810a1522851c05b0811415e3039056a14313e4204502980be40a2262c4c50a91427e2b084d6a13b17ec02a840490532124414509b805e01ca3c9c8470f25426611485c508c641c284bc01501d942560158072a127132c292504b8ba2412a848c75f211b160c2cf4007800e0562825c4cd20951f1642c87c50671249e1d08761078923f647e908d124d423e35e86fca11b0ea40cf48438b9a1894354865e901f16dc34048018b8e12fc1ea47d78bf610fc20244dd805601b226cc4d90a5e137228ac4b9004a14543fe88011092203c3eb884307aa1694378508b8b9e1ab47da50898aca063a843c619210b16bc34050838bf21862840c34d04d541fe30c85b9043e19c4138507d832e241a83dc02900e541e619f826aa0ef111482e4797908e1e5a835c03520d541d616984cf0dc90b0e16582c306b11bbe35d86eea0e71f5c25c88490ffa1462838c6230c7d41be169814ea0db049c0ad50298bf610ec81442fd85fa) (ReplayFast.packedGroup 6 0x3b3c77380071c3200b4629823918a23494729883d00aa18240f18f17039e177477b84b7059e13644b642399a4a394c74787951dde008469b84391d9e01540038e19005a22640778c5318a2072c1118e070d621b0c6ba820b1d6a431411c847d1a41381e3ca8eef1a4a394c7478e071e8134963ca8d251ddd381e0108055000e386401681d10b5a102469b84391d9e3b9c2ee8ef7096e22640e587931d1e1e5477786a318a63144852883d03c60bec180821706b208e4690845f14ba128c269852d0a0d34de0108055000e386469ac02d00e5244e30086b091cf16b40e747a386f23c9a3cac7d700411e4e05a84768043001c70c802d00420f546ba81bf809e01ca0dec02d00a637d209dc5d3039d008676f8021113201a40038e19005a3a3c6298c51089237d42e98e5303a2073c1bc813b03e23ad209dc0211d9e22640038e1907920b3c77b8d9109b212fc2418d75022e06344738d20804300843c98d748043111477785e91d1e1a8c0038e19005a22642ef81cf03a20de4034840b01de3b9c08b8d21048a3f7c70381250b22207c40e88210f2a3eb43f780d3093e36fc22d812907e236442588187004204ea003ce8f000e06f42228f56837b3b9c44c87a3022e06fc1218e8f1a4208940de47a3800e35d43c984831dbe01542428d368f2710e41eac4831dbd06f669a8912800f40f46df8ecf1d1e07a4729805304023bbc2fe81e505c6078c12581fd1d6a009c2e58899000e35d408b907c800f3b9c2c88421113203bc0cb80070f461f540de903507aa40e40c28d91096241bc77b4007808a1e4c3cb8006a13314dc2cd507d9d9e06fc7478d21048611dc82cc22508be245281ed0071d1d226644c8e8f200e38640168d3ea00f08040f481fd1dde394c8268eb49eaf08047774f4184163ad244cc8991aea43f47474e118472072a706c4831ae9226644c8d21005237f6027806c9b2b138c20a83f6918317dc89048999dce36546ba88c1009e02347478071005e00b47678e19048608942108109113123066ca8d75009e02347478dfd11823b7c21c843f1d9e3bbc23b86a308be230c35881f50d86394a460cee71b7e36546ba8dfd08160fcc02584e30a12230477785e91c0e40f41fb48c1811a1114767847708be2302703c04f1d1e082c0fa82011d6a394c70c86c307923bd477b8693227537f60848e8e9beb17f42e98dcf83ca078c0e88f17039d365e2ef81d09b2b3a3c079887a9afb1f2c3984d438bbe073a69fc05100d934e601681ca9a6f433477a4d35885a1054777909d1dbd1f5e02a87d69a67045c0364d2583ea3a3a23ec02300f6117c78d8f57013111de23b853108f9348e39c90bc92e300948a449038ca61ac20f3c2670c06079a47ec12921a6401a361c2671e51132625686c30265131626484c48a2b17044ad8f1a81a7012c856404781a6240c69b85151a4a011c87f8d38808f23f402380d3120634dc28a8d250096102c22384431a7634d42f485c112e234cc8658d43205e3eb440e8d310d4618424b8c0d311fa111c69d820b1a61145606989031a6e011c02988fd0a2a34e42238d3b1a7e034c4818f9f1a6d14561888d430be6014c205859109c235f469d85fd088a079469a82e312e2145484c8d229afb014c7cf8d3f8c0607946988305041634ca69ec4e31b2918a61ac8237846e18a4041496b87360f02423c1291f05208e35186911bc1202e30886f11016208a3f6c21f0b711b46014806c81a7120c47e86d11bea25ac3f688470d461704080804700a6102c69e90cb1c0e179c308881d0f261e5c88586031f92079412582e3060a365c0228197000f001c0694d3d8c1a439a4a9c62d0107020c1104847808e014c47e843d1c191b460238d3f120637fc42386d11bd5211e2fe8053209a432c69e46d1808e014c69f89031bfe17f43688d97108e41f2368c7ed1a7e23f42c889030766011c6ff85fd00a607940f183a3088a37cc5bc8b7708160c2c885825f0da20d646be802b2132254c1ba8371203934fe023860d1206014c87390cb2216180c0f283051a7b365c4238197222624024b5c96b1bfe111c6fe496b887a10fc70547ed8fda011a4adcf410c21240e02380531eb91fb60298f5d1bb1011e78c89031a5e23f40238d391a62111c4b547eb873e0f12023c8fd0816240c6978d311b9e34dc69f850f008e16447cf81f51a76111469a914d1a7a11742e2849f0fda1fac7a68fad079e412425b8d431a82256c2d089789a7f1a8c34e86971a7634f48a68d3e9c0b17fc86c4dcf9a6210fc4b5c1f51a75240e2418902925f171403d8023045202647ab83d29207240c6e380551b9d240e47e8e11088e10fc6ec824d221a25ac6cb81971206443c4834903920644a4497496b91fa384421f8dd9049a442c02888fd087e11146f984471bfa443420586d11afa00ac84c900702523dfc036892f074a047c82c826a8da317dc25c80250a32452c3fe845b091a11747a68e012072173435486251c0a25ac368865aa1f720cc7da4e11a1f601542428e11081207d43008de0a29b17dc2e686a90c3143de0fa8e0a9f4711747d14df59bea10f487b4df59bfa10e46fa514b8a323d0c1e8514989720f428a3c02501fe01ec22f90c0a28b173430c51438ab616628a0c5bb1f6944fe1d383588a2f412427085168fcf16f434c87e6a1930c24864513d867e))) (q (q (ReplayFast.packedGroup 6 0x476410081f516cd47665bf81e91751475e0c08183002d47561138ad6902f158c1be8816a3a7182403088c8a3a30b440e651cf8c86192c2dc51cd8bae175426951cb8e2618ac2a451c98aca022404085490686064a8e3cf3d006237328e2c1b910c9470e0af8165002d470636986d90b7146e610a80cf237146fe1d2858902ce068a8dec5b50b5a1b928ddc453089617ec20451b984f646de1cb866f1e2146d61d28163033d46ce2ed84d107de46c605c8194930b14fc29c8506910b261444281ad111926160db81b1130946be2068425198546b62d685b30cc61ac28d2c4cd08e9462e1c187249e0f0e647834f378ad6462a6e6c56b234908be1af8279045d0afe6488e0f03f63732139cf37057d09be139834704dd08be10a822ea3531d7c33b91a8a357437413647bf88aa1efa8d4c3ab0e85469e0598f3c8eb715742c1875b0b3d46961c18190a33302cc0c74f138aba466239bc66f1e261cda8d1c6cb057946861bb87690789464e2bf83990dd6464a8cfc05903bd467610a80d104b11fc63f88850a3370e642bf87349e770a2c79d48558bb2073a353c5570c6e1d24353871c82eb1bac0ba471f86d643f4365879d10aa1c7a8ccc7691e9d465e2aa871ca32b0dc4889519382ae1cdc783cf07033142363b1908ca32317640e6518f8f421eda862c55b21211dfe2ac90c48d4f085442588530f621ebc3bf8257045a07bc353518d81663d2238fc63b0aaa1c7a8c5c3831e9d20662aa8818a31316042cf47f18fe213028c3c64d230b19142dc5183871a1cca8b0c57b22c146061b486cb0e3519461c08650a2ff156c2cd40a1815a02828bec57d073245828bdc66b0e6902860508016a2f302d432c9154a2ef14e423c51758bae0fba7facff50e6545ce05a8122a2e31d7c2d046518aba19428b7c60303c145b62af8190a2d70164138515f86fe457a8b4c4a70265459e0f68e26a2cb076c06d826a8ca31d9432851638eca16828b0c6690e69457e2af906ea2bb17640e8515b86de155c318871ca2b30dcc889515781623cf28aad11508f1454e02c8016a2a3013c07646518ca23d3a8a7c11f024608fc0278d34a297194c05a82448f971c2c375829f0f9545261bb9112a1cf0ea4873513b8c0a1002894c769150d370633787349aef1bac53e41758cde03446e081751aed448616f834d04812096046818a901f20942ff880e828f051c0c847bf8f7e21823e5c7cb0e6d444e1ce83c4a21b0e74138510b8abe449a883c6eb0e650ac6158818aa1ff14dc26950c58b02431287ec3650aa2025409c818aa1cf037480b50d98ec60e847ac50c58a36167285ec0dd04e142d62fe81e0a12f17740e64d699ad2065c6db506f8162064a782c39b064e3c127c5c03703953d5e1cc81990e66055437483169e1f174c0e64ef98abe3d1a777c55f03253b3e43580d110cd3ad62e98e8f805a073a729c43f220d33fe02b8f0e8f1b1b9436f82a3216905d602b909702e9079e2c481a281f3079c133816701d9011602d90cc800f03e402286c3000e394a361c0590d85001e003878d19fd38661ba83be9b9f25f44bf8749130135d62da880e9a4b177c83740f99d1e03e4729800703e633fa07cc00719fe011474780f91a4a3bbc0ff8c511c31348601b8f5698a716247864c518ba63ed2156c6c1055923262ef803b1b9d231e02e8f8a916300dc2ee82d503a10f5601a83ea84cb177c01d83f081f3001c67f8d751d1e011430190bd1dde1ab477c90c51d6a0f540f1867701f207fc70c40f998a63144022860303ca0bec0f1826504be0d640038cff1aea3a3c07c85d31bea401c16480331d9e11dc0e68d21023a0dcc1c0845f1192231c3a688b087ab01841ea50c5800e082467f50bd800e083467f50ad8c5a088283ec5b70b5e1b92837c03b07dd419627a84f10a9140f62668778a00f00ec6fa44d1807213427e3d06502b53d5e2e98f41859e074277bc05f1ee53bd62e583d29dcf115c3174edf85460c5a6dfc5fb05c125c62e888998882186a3f0c5fb086e40aa022cef5000e33fc0228d251dde1f844b88d21006622626c8c5d30c3525c66928eef0032002c0038cff1d1e07cc10481ff020a394c75a8e19209a00ec01b8dbf1d9e364401f80670f0a3d3424089711dbd38462fd8e0d8876186a4b8cf730876117c4b88ee68fc31f8470c85d30816001c67f8e8f03e6394c703c5fd0c351f8600387e119fd34960038d2519fd34de30481e29a4b08347474045800e33fc02288999c321f860ff8e8e808b001c67f80451ca61e360f98e8e808b3bd4747800719fe314c628820d1dde37d403080591dbe121c6ba40218fc2019a004c2c91c21001e0038899001200a40398055009e383476f4009800e002401784431f8d00267478d21021a00846df8ecf0046117c6928d371aea01ec022800900aa0f52004c0211b7e3484747909500e6364401681271c320894004878d013134de0278073005a41f470c4d25800e2266747843d088e3b7c77781f51ca6120424180531dea1b0c6ba402180423ad40038e8f00a2226421e84471dbe3bbc0fa8e530902120c1828ef503ce35d244cce8f063600b48038e188f2b0dec0c6447d822e01ba010ce8f004207c472942398fe220120dec5dd03a10086747802103fa3862010ce8f18a2314c0de820b1ddd001e74787951dde3d040108d370872) (ReplayFast.packedGroup 6 0x40b2010c20f083e07ec5de8b9520ae2f74021801902fe040c8f28b53004240ba082d1d7003202445e68adf1176041455348bba3ae2f240488bcd005a10f45b581ef1ed62e52082c1810306081c1078b6b177a3df40828bc108563c6c083905a8827071411f41058086010401f8bc5172a42945a940918302060c00b8105178202440028adf1f56117c20985cd0c322f2429e85350d5e2f842cc858f8b1e299a3dec7bd17890246002809108762f14240914d17a902460488aa7020a2f04002842515be117c0838fab0b9a22ec08e89150c35257e3968a50922b0d4c1a4818302fe17dc2fe826d01d90246002810501222f242238bc10b9a38445e28899881a257235cc5b30cc502465e0802d00562ccc1a08353047e2b7c0be85350a86143c25c84d51f56117c21086b9133a292c048806b117d21062408bc4820b00142e6803b005e00e45b58aa7020a2cca3dec4831611104e1a98349030605fc2fb85fd0bf62f541368bc5090e477a1e5c42f12b9041629e8543040607b45de8b9520ae41342fe81e517ba2d4c171803f11322f2428384e520da1e643f29067178a10dc77d400586a60d0412291d7020a2f4456f8005178200ec0178b6b154e0f2c10381ed179a2e542e884411c0d0f2e0178aa7179200ec5b5822b0a7a150c103820303da2f345de8b9520ae41345ee850716a6139448c4005820a2b7c5e891d706820d4c12285470a6a150c1e585c508c611ec420822b16d600dc59980051792135425c895e800b00dc599802d154e0f2c00c817d0a6a150c48a841307a61f643ef87910f1607342ee8bd909b612fc4ce80910009104e205842b08261ef45e64915805a2a9c0e489150856104c5e68e111789245601b8b33005a2a9c00c83d30fb21f7c3c8878b0206001603380052181210629a8547079611ec0828adf17a2118c1a08353048a27e23decf7317891ae60be898d0056061c5994105a3ae0d041a982450a8e14d40828af50f7a11ec60786b9157e00b48ea8841122a24be035889b821a226a48acc2308be10344f84841820a0d041a9824523ae1ef460786b9157e00b48ea85350a8e11ec57a8841122a2c7c07990cd00d6226e22f889a922b060c0bf804500d60392420c10523ae1ae455f802d17060d4c1a481e904022eb461e85fd03c610fc42782708d7304141a08353048a1ae41068c3c8d7307fc5c185d30a8e0d4c1a481f304122eb45fa85fd03c61ae42dc862f0d8641fa3dec03b005e2e0c347c1ff157d01ee03d80f3013104161a08353048a475c082868f0452151c29a87bd08f21184086892e8f7b1a3c114817d005e00ac3de8b3b030e23723dec5350a8e00bc23d822923dd1a3e2a38535122a2a4a082c1050d1e27941068af10bee2bc41a08353048a0d240f981ff04122b6c56b87bd03c6174c42049e5830605fc076826703e62b6a082c4610a8e14d423c8105045201941a08353048a24be091889a908316dc83f47e188c624ba35cc34f0a86415c8fa468f86820d4c12285470a7a0d2429a834f0a8621044f2826d23e607fc10682090f7a1a3c5c38c410d722fe23dec34f0a862b5c5788ae30d73174c2fe905723ed1a3e29a854723ae14f42a1884106a60d244f2826d23e607fc10682090fc211ec00c8341048a08a408286b913ea2b94114853d0a86226c3478b7317ca30142e990a520ae3d7470885068d1f08a40bf89b502fa26343478831105e1ef48fc49f582fa2dfc605803708c647b45a046b98d72302c2e2883108c6104c413c82d0fba0f4a35cc5ef0452188c2fe89f516de2f942e985c5106216e441386b90ee927d62fe834f0a86413482b89f50ba647de2dc91f5a3a21b124fac53d07e6150c2868b73169a2e3423184e913e91f861a7854300762dfc5b785fd0ba2415c2dc86c50fc22dde2408b76a3e70d4c1a489e504da14d429e85470a8621048eb8341048a0d3c8fa91f723f60f2c8f9820103fa2aec55585fd0ba2415c2dc86c50fc247f62408ab2a3f747dc549822906820d4c12291d70692279413891f50d1e151c0be8535030605fc23d8aaf1062118c417898d136a1ef407291f9849603bc0d5829aa3ef0d041a9824523ae151c29a8915805e00b423d91d515ca24528fac54702fa14d457c8ac3045200bc015847b18262d1423191eca3e747cc01d802f153d47ce557802d16e54796182902693cb47944f2834106a609148ea91eb8a8e14d423c8461122927964f291e515ae07fc54951e9807e41b24f2d1e513ca2b5c10081e915e2479c56d49e58a6a151c8eb802f08f60d041a9824523ca47ac8ea802f23e62dcc23189e5049e47a45b351f3805e08040f4891508c6302c8f38b9ca3d72e1c10081e923d547c60768b22a3df118c48a51e5a3ae0d041a982450a8e06040be853503063df401b847b23ca304c57c8b4508c608a48f6c187131947ae5d88c4123cf17f40f151e58a6a151c0c181811efa11ec8eb802d06820d4c12291e5030605fc11491e708c627948f480ed23c547a64f2853d0692078c30387450cde27ea8f3caaf03e62e740f185fd041a302a8f2c18302fe03b42428ad2a3ab47948ea8af4a3cb08941148b82a3c7478c128824d1761478e2a3853d0a6a150c582824f164547860c1817f01d9477e0768b0895cb118422e8ae4a3bb476422291dba3b607a40ff8aa2a3b72d9c0f98a9ea3b3)) (q (ReplayFast.packedGroup 6 0x11d48ec83b5087e05de0bb8ba0876b47642a3853d0a6a150c7b988c302ef07a48804159811e056401040d382ee034c2418ad281a70d4c0bb85470682023c11f8019004214d406984b308ea0ed422f91d7097a089449789f0897b120c58140d38302060c20680d3076b120c5884177811e00840bb83b523b112ce0c0818301a50ed6002834106a6023c11f80190b9a245442186a91f9a3eaa0bbc35306921fa20accadb03d22b5a069c02f002d023e00d8018808300b400b401b805a475a00cc177003600840698019011e00140ac83b508be2ba4020807c876b3014240848318262c4431286a90bee1a0413381f31739056600d81770042116c0698019011e00142a3835303020d0429e85350a86060c7be823f1086056424081ff170d01f603e8ae882ef006c22d802101a60064047800506a606041a0818315262acc22f8aaf1efa08fc42181768037001401080d30032023c00d829ba29a2acc0bbc481158502662e680988037008400c8547030214f429a85430306006c20c8425180a3df40acc1ff220102663548fa48037008400280d30032023c2e6801b15d207cc56d82a10d5201f62408af88083120c4f28ad2803700840ff802101a6006404780050a8e0d4c1a0853d0a6a150c00d823f220217342408158803701040108113000a034c00c808f0b9a02640c181811efa3014547801b02ee07cc1048ba117d217f40f181e5209a3484150824b05c62d6459e868900f9026602080210226034c00c808f000a082414d80990902120c8a6854706a614f41a485350a86060c0bf826d23e102660c181811efa006c2e681770bfa078c0f2904d0542092c17186890d520e2c240809916c22a4403e438b8902304a150c5fd0c310a6e021801b03e62e64830878f00f62c34361848117f1010600d8021000a034c00c808f0b9a151c0c085350306088c11280410f0a1e0c7a68fad05360a847be84751086060c0c08f7d23ae00dc1c5848117d2301459e91d1100230aa1c5cc1301322fe440091d118a90a862a3853d0a6a150c8808b6f0086476c8269057169a40bc5c6429b841200820accb870d52210c7d585f70302060c00b83dd0c2d010601080d30032023c0ac8043008200fc5d08b59209a06261048be882b3008400d81378226019a04ccb8717f234845a2408f8a8e06040be853503062bc455d8c1f0036044c20c8043013205641128b7f1efa11d42268c0b1332023c00b8037168241847a68777026e0f420accaf11576307c08980990086106400d8547030205f429a818303fe2dfc7be8475089a302c4cc89f1002e00dc0e28b41144204e40338fc107a102660c0818308be0264605401981a600840c08183076a2aec00c80999efa01fe0ff8b7e8033008406983b51576044c0c181811176005c00c8609181610940ff8b7f006e2d0403f8b5d01320b8c41e4099807e049c03387830f2e3f1a03fd0a5116101f601f812700ce1e143c187871e9a1e3c3cb87bb07a60f4404c809d02b6056414d85a5097a12cc09c807f00fa06242bc838b05421f221dac005229a00142e688bb0a7a150c7bc83b5214a384482b850723763bea1dacf79004200147b9843b076a2634357899d0a8e14d423a82090a6a14f42cc8be518022fb422f858e933b0824571498d917618248a2800492c308245fc43b58a8e14d47bc8475000a00845498ac3155e1a5c22f83b514d122fe11f8660876b2aac1a083490d5e2b3c1e083b5147522ee45f8aa3152622ec00285cd0042151c1a98181069214d42a1818303e2476c5558f7d1a42384423a8aaf1536135455b845f097245341368ac3049e285a45fc005117617340108547030214d42a18183022607cc10491db15b62e647be8d211c2211d45ce84d5165e2e9422f84b9024622fa461cb9d16ce117c11289f09177034c0108abb03e62ea2458c20917e121165d88ba1090e2c123f4c26d23c11f361a08349077d1a867b2865c8b6f07fc1048b6e81a7034c0c081830b6e3df42188423155d16de069802108621a4a069c021041a034a20fc5b70cc5034e0698ac3090a2a5c0918f3e81a7107c010800501a61aac0fa8aa30d862a4c54b80f3155e151c29a8475023a1a8c22f88c281a72a4c20f8aaf01a62adc0108acf0d42170478d8f4d103e18442f185e70bd22b2c8508ab2883f00840c081830f99034e01081810306034c20f8aaf0f9b3df4349c201153d107e106802081a70084106820b0b822a4c5558023040207d454f8aa301a61f3481c8a9b11622b1a069d0571596179c287853d0a861f547a68fad103e18443498ac30c06231c54e850701a6102455940918c4a3f42010c091179a00845de841f041e2a9a20fc091179a008420f8bbc889f10b44ae441f8302060c00b802d040a2daa208c1ef16d500860488bcd030205fc010816b060a2e5420891d6812706040be85350a860534897814a8043475c0108091179a2b7c0498b95082307bc0fd8b6b005a2a9a049c093178a1824287853d0a86415c2838408820b081c5b5409380322d4c2878bcd02fa14f42a183f30bd2106c27180d3009614143f187e91e9a1e2c0828aa7108a23a4033844f07ba024c4b04105805e00ac5e087cd166500860488bcd15be05fc8eb8105178a17a40108aa7005e00b45e08b6b082208140f78bbd172a432c78d91e517ba1f545a98fad0096) (ReplayFast.packedGroup 6 0x24e019809282e7173400d853d069222142fe8173154e2a7c0fe8aab209a0ed4567914d158617243a1858f1c2247f22c7cacb153a14f42a185070b1e2ada0b9c01b110a05cc5b585b70bfa0ed45c8904d169a173429e83490a8645342e48b870e862e343108e110a0e163c5bd462196ee2e1a1dac5cd076905ce2fe85cd040607fc5de914d0b920ed40b945c986a60d2485c916b20ad05ce1a4853d229a1d0c5f08bd5209a2d4c2fe85cd069e150c5ee888b108217b43968bc517b21b1427486bb0b9205cc31085b890832f748268b530bfa173429e85430c3240ac3548bd5108210ec5e485070b1f13942c7484190822f52442d1db172a2dac0f68aa68b1f1cb45404177807205da208c58f08222aea422c0310235163e2c78ba903da2dfa2c7c1fb040e2d9a208caa303de2a7a00dc349108a013c1a9805304d60154005801b00ea047c049841101a6163a049c5d9047a073a00dc34901260d041df853d108a013c0bf817d132e0d4c029826b0a6a01a400d859b088e3b3c25e4883822e0062049c093108a013c029805500a22d445a98aff16b207d45ae914d090e2d82422c0190052475a049c093001600a400c4777932e3ea4432468f82fe05f4259cfed1fb9024e441815506820d241a784b323ae013c0298055082217343bb8093088e3c7c30e831d0d5e0f14196409382aa14f42a1850501261a3c0f480468eef453402a804f0eed12ce44184b30bae055429e8543009e014c02a88850822453478f850d008e1ddc0f488448eef1ddc5844411a3b21042442c44523ba10465e684111729220e2ec8883039d12f625e8b08910708f400c804f06920d4c029826b00422214446914d1106478c034886a911b221400c804f06920d4c029826b004205fc25e888d00d23b3a446cfc50031221600c804f00aa1ef2441c3530682453c03a468f8a8614d426a853d02aa14145d28ba1173a2cbc27184b912cd00163478b1f111a22140028af5006a220c02a91d691071a3c441800515ea0d4c1a0824102420312447c1810306018400b4887886e2302442c68f163e223444185350a8e11cc347800515ea22140908353068205f40c180290482031a442c5350a8e11cc4418b83000a2bd47f58029157e07b41038203175a30f44458bf48d1f2f444418b83000a2bd41a983410482031408b868e818b151c0be85350306031405f803508e5220e0028af50302060c0198017110a308c4438bd1009e2afc44181f31759221e2418b1e910b015455f88871107220c02c8061111a2c7a441c00515ea220601991d6800b02340028b1f110622044428abe91072eb402c80189103001458f808d110100160c08183111e2afc0028bad090a120c6258c230c020154202843f187a005c0168882800b223c55f808d00a60012447c08d110e0064030888d8906308a445d04d0bfa14f42a1806120ae1014204843b0a0d221e5d6888583e62f42441c1ef1705220602780049087002c0764801a1f20f4a3c3c05901d90e2e46c8753116d0a6e1c5829b0f0d1fa62ab836f0e3903f642081f301f91f265f081f317711eee5ea81f317611e1e1a9834900320164136804f02fe1e0e09180e88b1f163c3bbc4850906309a30bc0611a6d169682b85068b1f151c29e85350a862c8c2408b1487170a6c29e835302fa0d240bf8019004209c41c58053217204743a285a50b1e227c44181ab1115163e2a3853d0a6a150c0bf827f111a22e4068866f16450e2e14d838b0082163c2d2cb09090a2f522c7c1f3160a12145d84175911e228c45688cd11a6447c0ba438b803201541a9829b069209c4010811f0f7a478c435429b8536047c1c544bd963607d4582438b8d56008429e85350b3e006e0bf817d00360e2c44081b3110d0e2e0dc81ab111d006e0bf817d00350a6e354801900b2013c0ac804082ef06040be904282b305645ca820d175105660f981fb179903f62408ba080fb08245cc4041954e0d041a98041048a2a4c55f822923d5010603e801900822a5c02d829a811f036c340407d8032010454b805915462a9c0fa8aba808300642418ab300be2a745538061154609341a480cb06a609ac065802102fe04640cb888a804300640108adf020603c4553804f16110086087810901fa2a4c0278ad2803722144594019804201f4002808f003212cc00d914d0d8601040c08183002e00b401581591e361f643c882011606451c5954159805a056203ec0050a8e14d400c84b308ea006c8a6802100820d4c0c083410306302c22f8017005a08fc5bf822513f1010600d8005008245345784041804200640c081830082080456b401b803206040c180410042006404781770036151c29a84b308ea0d4c1a0823f23ae01f4304858f02b2226c035840480fb151c29a847500f90566605820116e501f603e815908be226c03589f1081a108c60f41598716301200dc01b0a7a150c25e81590c12163c1128b7f04162dbc85290570812101421e85068b1f2b5c1008af0897b0fcc03e822509022e1a0bbc3530692023c2fe801903c609c40c0818302fe03940bb806b002d0ed6357861882ef023c2fe80050b9a186a0acc5470a7a14d42a18ae9044a4402069c62520a1023e01080d3011e00642598159081647642a3853d0a6a150c7b9817682b300840ac835301a60d04047823f0032151c29e85350a86)))) (q (q (q (ReplayFast.packedGroup 6 0x102c45d4c0186e23f6a5fcc3f908a12fd62e985cf05b92fc628e84a317db0f647b04be99cb637541158d1697cb013c7f24be184ba40225eec5b30cb9058e0b1815d002d2f665ec805d04d52a6e3888a9a97b309c4135860303c92e562b08f7a96c3002c0734b53972a222a043c0872159290e5218a8295e32d4c07d8b60950b15a41bd8af094872a143a68a4297ab12ac2a44ac393ca0dec0be8569101a1994561896097a31df427649f5854627d239bc57b0e6d2f26015814c8f63159c327872885df0e5c3d882ee978b00d48084bc188ba22ea5dcc3970cd609625d8c39f1e192eb62b08472975316240b381a6974b181c37f4ba1840a389a5cecc6f1a9e080c6984b999936320c1028ca285cb17dc1724b9585a637325c1cb831bba459c65a4b83970607ec1038dc29723184c3584821905620825c6c04f00a609aa11ec23d03292e1e65f8e3103da379a5bdc37905822dea5c1cc8503de326259dc379038a2cea555c209041a07cc71b4aa799f6080464b406380c62aec553820b15552dfe6558cbf03ea33ea5bdc23506b12dde0d180571e192dce1bc8143016e06325b3c06d0da200ac0c64b6198de041c6824b5d96b22ab41058abc96b32aa45df820f179d2d4e63780f518c505ae028816a96a33ed430c82e58bf21d12129c2e504a52c5658a8caa969b17e437f40e3801a038a5a2c4af0a912d062fc87030b621862129c38f05d2094c6be4b3d809e3da23e1c05102e10bd63e182f4967700a411f4b33801e05c2597c27104d6180c595c05303c92c8e38885b8963f15dc469492f87523c52326c64d125d2c6e2aa84610e392c5664b81ef19f505960b281a08df31be43a24b1188161842383c5ff0e0d2c3632982428cf70eac33d826d0c0e2942584c64f1f252c163298240960715ec6e04aff8a5a45da177c2ef04ad2be602780708def02f437b4af583020a9478a4acf81c22b3a578c14323612bb67868081152d2ba618b81e380ba078a572c13d0286005a540c56115012b8e1ec847695bf470c0d14adb88b22a5a56bc5ad21092b4e0eb83231c3d2b3e06f80169597068c78e8170958f0a9400b46f78ad20652379c6f70de5051e2b4837b028e20340c882c70cca2b0e09e8016957f09b454e82709567115c22c8220955f00d42294aa38fda0d6254fc03302752a7602c81e495370a9c1ac4a9783463c3402b80e687e300d41f84a93802a05c2548c45321a21122547c05303bd2a061ec847294cf0b041ac4a518b160eb43a24a3b8cf616e2379c6f30b71220e2b288829443086c7734a1786fe02f412249f5874a0d624f2c37b028d267629f8472933318d48cb498d9136073c01684528bc30f6c2f046c98d9220524b0c37b032124be1bc81c7042e0902338c6710cea16e248ac17d239103e602e80f891f715748bc4427884e41ca332c00d0cc91cc62ed873091a70e5c8bd45b78bca16da443c5d1110d23362bd91b88fc306ec8e240f381e61f82461c04b1b29009601290348e6715fc39947c587261f1245dc0271de922e62ee91d09167154c8c048b18852413a456c37f20dd051e2b28146801300cc00448a3809640ba408c39f202d20360be8810858f05fc406412b858e04aa44dc03b1a8522361bb8f12911715ac8c54885888a44ca426c03b1099220e0c8819301023d9a399c3990e651f162bb91068e630fa42b491b28a532bbc576854885df215c39a87310a520bbc3e2486d868e0cec12048418ece3d523e4c5850f7b1dac2cf47bb8b160eb43a0478388aa1544295474384da09c404091528e5b0d1c19d86938ca60912322c4e11a5518862b481928b9319647c9446b875a4412198c46508d6152217bc5d501210bd617b833105e90ab680581a2825704ac15645b78b7a433a2c7c445213914d60288f7e87830f0429a820d03f6351229acd5503e6352a1e0cc6d18de07d4639438b98da07a4635429b9a6235140f68c6e83c3180433e4189801610120bac05701d905ce027888282b3105c4ae41058832257207ec1b90366236a03fc8fb035a239203ec86d02722192020c005004201040ac807d012600640308021008201f4049801902b2016403f820d1636120c60f407f804201040ac807d0126006402c87bc80fb01f40828bcc80fb083403f40418042006c0208aa71576024c349406380c6083c1068bbc80c722c45e64021a29a05cc049801b00820084031896117a9018e00d817301260104010801900fa018407e8059090e018a07ec1891789018e58682091611008601085f90b9a05cc04980190016074400d80410a7a0d248a690831e3e0ed42e487bb05361d0c193870107f603f2010c021003605cc04980410032017402f8057229a1eec0318487178a07cc5d04063961207cc582402182e6024c00c801b06a60d240bf80210bf617f42fb806304da1e0a010c17301260064005813b0b9a07441a7854303c2163c010407d82ea01f45ca417583e607dc5de402186920d3c18b853d0a86141c0b980930032002c09d85cd03a2006c020802106a60d0429a817f0c32453430d86af0c8a194c3a18599078216e436286d504ca112c030805b024209b43e4838b02e907860b980930032002c09d85cd03a2006c0208349069e16dc18b81e1229a186c3dd843b01f907861a9834900b207848a682708b6f17341a785430b1f0b4436291850c31) (ReplayFast.packedGroup 6 0x44ce20591331f4647e2899d1331afa10c460691fd9afa177c36491fb975607cc5e7468b8d922e5a31fc6230d1618fa8fcd1331562177c3d5c6c9154a35f43d58abca267108c89951e1954a1eae0fa8aa88b571aec17885ab0f560762899cd7d084a2af42058fa380aa34d26bec5d31af9205600f8fa28d931c4c38891328c7b20a4364863c8c6718cc40a455189022b12260c6a323c108e62a884a1098211542ba8238a0ab1c44387860509f21bf2215c5c1085641527eec7110e1a0b447ee51f788323082783c57f1e0d47d627e86fc9afb1c4c3888d7c96471c4c5914b4d8e221c3c5a651f3899e1b7a07ec0fd12f147c627d90a8a3df105c2118c06a3db10f44ae51eb974647962408bb28e0b166c38251e389022f5a8f0c69117ad477e2408c42a3bb16b437e51db8e261c442ef85b88b87170c25b845d079d200622e85c51002127a8d1c377234547660298070a09f014c82742ad860a0ab28eac375031944662b0911909b521160158844a3a316141cf81a29f67172c7d941bd85a206f28e4c05121293f6605984769063115c23c48278bea3f62231c4630046209c41851c7804e070a8e2c2090406377a8dcc56109a53ece7d983d6a36702d4121459d8a6e16728d8c39f15bd468e3b48724a32f0a3c1dc518b86ee1d9c584518586420ee28c0c5fb08013b9e3238ee68fe322cc36587f0a2f701648f34b038732066211ec17d16f614cc11e466582fa19922bcc3910af112b61cb8b0285570aac25650b986a60104318834104893d5e2bf8f568f970e4c3e548fd80ae23f277ac37b15ca2b1c16f4e7d83023bd2646cc8d217135ae27d91469aa7333c2118cea9a930b6426882d6849b09346a48d6b049e354a126c24d1cfa38928bcc36d0e3545ae105820903fa323a8b3c0110016031a882c5d12209454e2668baca29f04045784c5f8226043462f514780be101a89fc011001602fa899c6090b710fc623783f09feb0c44281423d86f20b3c11e4ca19fea33ac0fa8ca0a25f14fc29884d68e530df43945121868a0cec16c40c3802a003c061511f8ad61ca2883cb8314ce2f3c5548b5d83f62e5a5accb5d16b121962c68864a143129c85046d5854e1b524fac17f13e92d765ae8209041a2fca555cae50321225e5558896a20b00d41f750ef8bb2198a2edcd2508ed0fa67ba83e90ef2176c16e50d18b9e174c16c4ff583e608347244fed8ba20fba17cc39305f128fe3758a3e85f33fd417c48659fda21942c68fed10cd21960d68864a19f0df48e0872898c70444085811518c5430654d86dea173376c71281ed19652aae55590b903ea082c64d50b99556328c0f88cc4883f16c420f4c8da17232840f48c8ca17307fc0f98dc8a0ff0b3c83f50ad815e005a83fcf7520fd428615290eea10b176474746b98b5a1ae283fc2d109b51b5636a8fe885ab226c26a82d509a541ce1d38744a0df0de489040fd81fa01fa830c5d707d10fc62eb83f093670d1419d82de935f00ac16f4991935e26ca1b0c36106be0d8c4c8505b86760b5a828c055209f00b40384a678592299a821c70f054644fa5ccd04320a2413c0f7820717314146821820f03f22e62827cc8703f63712821d043209e07ac1018b98a09f38dc0f68cc4a08737bc6e581f7191d382e705904303de081c6505043991a07ec6e44e0b9c1633ac0f68e488fc316343f088eb10e140fe2ed86dea07325d4288896ca06b0d3419f82de8a0314040d14897912e387c713820f1931225e44b8cb503f232b244bc1fb03ee396244ac895112d392e563835893c701540904897912e278c144889e849b09441268e4a912b0a4c44a4e7d84aa39f24ddc5b50b5a1b7a310c0b30c4126ce4dd8277136540be2c68ff110ce06cc43849af84fe0a1c4d7451392ea144c4ae489584fe0a1c44a4a9380222a4a44bc28104ee225a2bcc57902ae0662353c2770d4d40b6122803722b91a9e10a825686d719ac1b586a6a017226c8c8901f08ed4026798871c9ef70a7c7bd4feba03e3e2c0c64fdd8bba1b82071c565032501be02780e300dd074e42681d30bb211ca632c10b022231925b0c00d16c13f36006800b01c93f1e61387c29f8b00b403647d18fa21f1256fc58915bd1bde1bf86f69f832e340364fab83f638c2605cf8b18150af61ae82bc9f5300dc11f4fa5895215227bec6f50a192b6e29c8ada9c2316b47084f7b842a0d9419c4f798b6a40fa7b5c00d002a05427b4cdcd238e0542703c3830fd5172679c86251c0d0e061c085c89ecb176c3724f618bb2196a7aec0150026039a7aac3a11b2d1b0636086e098470e0432c8c231e453c4e1d1861e895b12b43624ef58e220aac1ac499986d22662708c5af0d0d381e2d6867e9b830e7c6cbc3730789365632787228df30e9c37c4d7d8bf616e25d4c3a5175121061cf8840810f098404342f387261bac17987c48d4317543504d438bb231ba69bc2171e4e0904695c0331a43174c0e84d05840e3962637c02d03a131565f6853f1f39312e09c91a2953b17f454e4c418b5a1b8261ec03b1b2d30ae2e786e0984f003c009806c9847091412081bd806606f2607c37d16a60f0a51dc39d108119e633c8a3a9667303c59980c2983f1a7c65a4c138d1a3972607c0110016030a2b1c37d0db6158c3944c0587523012605c56108f614fc26d4c0596ce0384028819e9177)) (q (ReplayFast.packedGroup 6 0x10ac36485dd08ba03cc5ed8c570d861b242ee8b271872348429d834b0a66166c786859113a6082c0cb8bff214a2d8a079c42b0d9217742a0853309a6117434c86311a4203cc3588a0f186d03ce01686930a8a14ec29985410d86297c25f84b7167e2f2c58c80f30a5216941678f41203d16965e5820b17dd13e629d8541214a1692215c45d005a348434987130e2214cc2a083cf0c0216e42ee842b176a13e45308ba689f32ed402a85330a8210f484a8b3109b6446a215c0550bd607d45ed842b1796118e21e8072885720a42e143cf976607d45eb427584a21a4c3898711157a2b1455885bd0d32180422e85b90bba2b2413a9139103e20747a6883b0b860f3c55c863d0b524784300883d00c20b8c20484df09f21bc45664275957a17ac2f38aa5159a018482b8b5884a309d455482751562117455e85e50b7a1a3433386311a421a4c1aa834b0e1a0d442a088c708c61ac450c8a9514d60944136803316b2016c85290570e863f740998acd15920b3c21586cb144509d634686670c623484349802d00aa26342de863f0d62208422e8463149a10f41288d330b6e2bbc2ee827515f909463338355069609c430b8a1904a2198a410c0550d1a199c1aa834b104234cc138861703ea2e7a410c63106aa0d0c1228ae708c208a44fb463f9a421a4c31f85dd104109d613a85c290533d3454c48218d1a199c31885330a822f0c3588bdb08ba293421e8a5d179518fe016868d0cce18c4690834b0e1e1b240e78bc30d62187c22e8a6d0cde28622dbc02d039e088c2de869310522b9c23085b7104218fa414c02d039e088c2f285bd0d26117431f88291533207c89c498d8d1a18c4606845d131a2f3a530c4d3096e297a4c6cc0d0cce348434985330a821ac4526843d186a26342ee8c4514bb134c507c4b714b926363498d21149a199c1a586c9131a2eac30f824f14311dd62f185f70bf230a461786230d761dd24dec20d178d22861068b5c84eb3d345074071805a199c34983550a760d2c8278af900e22e8c58b827500a2095445081a7019a26f2463c24b049e185c55248378e261c3487745158bfa16e209bc7130e2204dc28a85d3176d1f9e08b86d08cb71c4c38686a90cb51456589851508ba117c3f38c3f01262bca3f3c1371626145422f87130e221f9c04985d91fa21fba3f3c1371626145422f87e68a2b04dc5898d2107e61a4c28a8f61106e30fc4518bcf0d3a2934226804f1f8a045c5308af2906f348428a8f61026e0fcc349835506861c3c4518add011a091441b802d1066073a41bc837089a1a6452648a38e260d541a5870f0cfa03ac301826a8a2b04dc28a88a301262bcc2418add15a9228e28a813711462f3c5798483163a1b0c5d581f322662af2451c1370a2a1f9e56e84830bd21a4c59086631616180c106820b15322c3c86588c716522c043f388a295bb1b0c3f78add172e08348998aa495bb07ec0fa913315511fbe57081f515b9145658987ef0a29298e30186868a2b1a243498515179d1fbe3f78b130d1234843498a61811a0d541a182450a2a30fc11489f88fdf2c4c3448483004604dc34985d90d5614545e78c49021a1fbc58e86c317551fbe5898d210d2614cc386870f0a8207cc0f88abd17e60f2443b8fbd188a136c5a183d3097e1f645318a610fde1d2c24f4663963a2c2c0fa8b06826f2c4c69086930e261c34240907f0d1204dc62680930bb2198c57d845f164a310c28ac5e90a292c9638891870c26293a09bc48116261a4c2e2845d164a2b14021801f07a61f7c3c5813717ad2c96318907f09021ac41aa83431d6a120c59282452267013c899507f89022c4c6908f61189a11745eb869d14d13d86389870d1ec12c4e83f8b13181a174c8fbc7130e222eda899c1171f89216669f830510b12c4e2408483182a2c4c36186fea0ff120460a4fbd8b82171c6224f41829e05440588c26976f17dc2dc4837958208345e941f983f22e6c1058b9683f307e40fa8bbe8dff2e7c0fa8bc28d9b13845db46338e221c3c30383070dfd10ae2e086bb0c22207c7a6883708560f3c36686331581283e40f85b690ef00dc7a046938816283c3498f7510ee3e9e20c840d156121de507840b0d263dd48998ab5084a301a349c877141e44cc2058355068614ec1a58d211136476c2fe85f70c3a1a4c8a5826d15da03a47de8fa717453ef620c848315313e9e55a81f3178d34862a2853308ea024c23946938a8a14cc349889b08e91a4e1aa83430d2521de43b8a0f226647dc55e4877941e44cc7de47e191d61f8443b4a0fa26600b45078d21187a3e9c8f78c209f4f283c61e802d1a4244cc8f791fe941f480c02791330e261c4490491ef141e2c5c61085d30b7217dc9034a0fa406482c899920923de47e40288053009e102c38987110a7614cc2a091ff1d6a174c2dc92051f4e41fc5074fa78b5a3c7c7d34a0f8b5a47bc1a5835504d614ec20583510a820c4c2068c0d16ae2f0c78f85f70a1a283a905c40b00e9482690191330816226c7ba8075240b0d2c1aa804f00a609ac1a1870f229603ac9028b17240f1214614520586960d54135870f01d62fee24184811649283e5078b0703e22c3a507cbfb17362edc5d984e905d609445074bfb890e07c45fd5203805a102c0395201984247fe2068c0ca3f347e4210840d183947e660384151811) (ReplayFast.packedGroup 6 0x13c05a811e80e308f403d91db06ae01c430381f880e30914038807b047a0d5c8ed86930a7614cc2a081f90c12140c52a83d914ca122c2cd8a7a848b0d5c11e807b23b609141328357047a01ec2ef827517ae1b241e742458c02180c1e7824486af01c4079807b0bbe14cc2a083c90b21099626f826501e601ec21c910884cb199c11e860d00f6476c30580f300760d5a038c53b00f6177c079850b1f7215048ed80710c0e140c11e82650e261c447e884c111361834481803b14fa0d5e29d85410a0609141058275090212145f58c1d185e2c5c272885916b509d66148c5909c230da122cbc717be13845e5407180f6177c079850b00e214a403d823d00e2177c079850b03ea47aa038c07b0bbe03cc7dc823d00e22f2c0fa8ba680e301ec2ef823d00e209d41ab887703f101c629d807b0bbe03cc2858fb90a82476c2ff850304ca08f403885e3187a0abc44d86930e221c3436f824484eb01ec2ef823d0e221c3425d86df04e90f3e0fa820b17350d5e59a81f5166109d65ed81f51769091613a8c4f17b6194c12242758b7e09d435182450c22194c40e8c25175e001c7d6804d209109d65e38b9717be013435d90491fce1b3a122c6a314ea07d43668ba2847b03cc038807b23b630f42ef889b0a760d2c2998541048a09d42228443187e308461a809315e60f3c1e48877047a311426b8b4304ca12ec3298357090e17fc623850309c2061c4d0448797562f3c1aa834b04da310c34b824f14350d5e61087130e220d5a1e7c0f300f609d42228bcf048a30842ef87130e222fcc0f88bab06af3f448ef427580f63dd40798245113600ec1aa834300e601d4027914b114618746108b1d090e310a122c07b08723e8a079c07b048a09d407991fd00f6476c61085fd0b4903ce13a8245137a01ec2ef86c90c1a03ca13ac07b048a177c3d58ab484a3478455e424580f6177c389871104a23f448ed85fd23be478c106871300f61c442ef824504a301ec8ed825104ea2f3c2fb91e284eb01ec8ed825106ae0f3c2fb8274879f07cc8f24357957a17dc2a842518c1a01ec079cc3d06ae4782038c07b0bbe03cc2db8071079e094455a43cf95522af436483ce84a303cc2db8071157a2aa41e780f300e201ec2ef87130e2209167e8855080e316dc03d889b0c620d541a1824523b613e403886030b7a30841288bc68b7b01c403d889b0c620d541a182452266476c30185b70906198a038c07b113618c41aa8343048a01c48998bfa80e301ec44d863106aa0d0c12284f900e230a227cc07b113610e482880b51ee901c6318807b11360d541a1824500f601c421c803b090a13e2038c07b11363dd405a905100e116de03d80f323b61a4c6be85f70b6e11144ae45b78aa22ad22d4c53b0a661c122d2cbc703e62e8a0dec45112b903ce07980650c6201ec8ed85a523fa16a422881bc8b5317dc2fe85a90b6e07cc2408bc68b6f12045d145a997ae07cc5d945a581e60194318860d0b4a06f603d85df0a8a14cc2a08f751a4a11e45ac81bd10ee427a2d2c60d01e6019403d8c3d0bbe114436483568b2321dc26b435780ca0d541ab834b16b2083488340f380f6476c2c8860301e61104168459180f603cc21a84410b2208348ef8c208b2301ec07984350a53478c5e341378ed6149a079c07b0a8a18c47ba889b0a6611e405a8693022222f203dc07b0a521b242dd80610c1204dc6be80f300ca1a4c2c88c0d179e007c22e83d302261f7c3c590370812114c27d8b5f007e019a2c8c07b0a521b242dd883d026e35f407980650d261a642c888151e9a207c1068b59060e2f7c2f386108b2303cc1068bc28a5303cc03d8d7d05a322848fd427583e62eaa09bc13700f635f40798bcf17a607ec2ec868a826f01ec6be80f31a421c4410681f3187e2eac7b088370c12461a03dc13700f603cc09b8c07003e1a4c2e98275184a171422e83d30fb220ac1688223085647dc614442b8d1a41c2168c137180e09d4612845d01e6007c34985c507a61f542e987130e223c3c2dc85fd0eea2e8c61681f705a22faa079c13706aa0d0c07985d31afa2ad475a8275048a47dc6149133085509d609b8d7d180e174c69086930e261c4438780931ec2196c57586af1852117c61885b90bf2184c4af8c2e81e703cc13a44f9962e013c699442b890a2c5a13ac13700f7308409b8c0700f6309422e8d2112c501ee09b8c070b82348434980931ec220dc5758bc70d12088c011845f1e361f647a68791103e01ec58b82510d8630a42f2861084a307d45d140f381e6094413a8ac10bb21b248f043cf83ea2a9213ac055085609d41e78c4d0c022f4c0fa8baf04162fdc27c8a9121550f3e38987110bb21b242dc8601079d118e30085b8885710ac60885d90d921bfa215c6930bca1a442e08611103e3d3478d8055005a10ac04985d90d921fba215caf71a66121459042758d2647b2128c0f31a421c4c1aa8711069630fc60680930bb22bcc36485b9179e117c5d58601188609b4127892881e7348434987130e2214cc2a0825104ea03cc6068c4308ba18042dc85dd188a47b461a84d3096e30d429d85330b36164452d40f38d2603cc60a91ed0dfe1c4438986010b7217746048c170d3216f402a8693107a0b8c21590a520ae2d5c60c85e70d761394405442b9786082c5f340f3805a03cc02a846281e7))) (q (q (ReplayFast.packedGroup 6 0x1ca037c04900e201bc5c08137841a2a82037c201049d012e0248071026e2e04025806f049f07fc55e406f86aa0d0c038823f1702093c0f48baa8097012409b8c0d00e22e0402580250a8a14ec1a585330e1a1c3c4ae840d084a10846108abd186a015429485510b5611f46b581a300de045c579847520b111f62a285330e1a1ae423e84748b57310c2428b1c8aa31aac2e4452986aa0d2c2a882710d5614a22a8c355069601141368609109d14a6294807106aa15141a185330e1a11d445f45298a52228c23ec02908f914a602788a2826f04dc230c42312b9093e01483510a820f3c02991d9063604cc050404b8092012c606813780e208045ba404b8092012c299854508e604dc038835506860904024895f170104de299854508e601c41aa83430482108c038820108ba27c41148ad9041a07d45508b6900a641ea025c071170a080461f4049804a01c438983550e220d0c02485fd0c6616e430e83b5205616ec2e886ad0482012c09b895d0a661514239852918221544800824f08c22b9a2a8cfa7206e301a294c5330a8a11cc20684250a522b044278c248a53117412790371569093e038900113f2089c1148ad8826f01c45b68bd717a62f0c5ed8bdf004e188c22e85ed0d7620243ee8bc10aa2109459a83cf1551012e01280490c3a1ab481b8529009217f4012861d06aa1ab41a5827123ce014c81b8a7d00e20d0c1da82410e221c4c2dc85d10096048409b8894809747e44ae4049804a1c4c1aa834b0e1e012c02485fb008a1ab4135867e809317ec2a285330a82012482f83b52056134c239824f17962f4c5e18bdb08ba108425b8a4a849f417c84e8355069609b43cc840f049e10842128ab8849f17cc2a0853309a601c45b48829049e2852024d055205217ec03883550686417c1da902b0c3609042dd882713422e245b48b85171e2d3c5c5824f0be2188c02485aa934314cc2a2847303d22ebc5cf895f844e11744fc48278a661514239835106960c745cb8bd317be2f0c5aa845d05e228d23cccb9f03e62ac2025c02500961874356879923c607a48f2479980e212045c4441b80e2106c2f98b6903e62a822f9c1e903fe2a9220dc071172e2db40f68aa8881f01c44af8b8880972e8c0388b7903d22f1a012c071172629ac6188a7b189229945a5804b1836172c20d8c3b081e00943ea8fad0be62eec02688272092137c54a8c5c8be729d45358c3114f6312420d8c3b14ca2d2c0388b930096306c2e5840f004a1f547d685f315a212e42a0853309aa413453e90cb16ca268452945f380e22e4c0f69067177618cc62e441b94f6312453a804b14ca29ac0388b930a6615045f181e9177617f453e902b09b61492025ca7b189201c45c9804b12e217f454c404b94d630c453d8c4914ea174478f8c5d0be629945a5807117261c4c3888c3b09c2106c02587e50b721e642fe8bbb03da0134568802f06362d94178906c883730ec5358c3100e22e4c20d8a99977607a45f14a958e221c3c2fc86fc94fb14ec2a08a7c8097209c1fb8bbb009641345b24a7da09a18cc2864a7b92ba29ac20b8c3094d701c45c98a6b189207bc53d4a6b94ca2d2c0388b93068614cc1a885410bf640ac62d82df057229ac60d84db097e2892535c7130e2229aa53dd037177529d66018071172607f45f143138e220d2c3878351062a0c4c2fc91f48f3b01c438883430e1a0d442e7879d1855106e38987110836103c6248c1b0bfa29ae2e885b894cb2f8c0388b9303fe07a456883cf177529860968f1d0676064239fc73f0df90b5e1a6833f05ad297633085d708e9296e386870f0edd293605190ac944702ac8714a1b9986105c6624a198bb20242507c881003127de007902493a723d40d688dc937b03741d48f62934313a462e498d875242f22e0c5890b4913e62e084f892d714cc29d859e92bf2f5c0ff8ac492b70e7430f4929816208fa463c75d1f2d22f63a58818914322846ef8df104123242450c8a1198e07fc72d48a1a38a07f465b488f962a07b41038e508f573e6c3d581fd040207a471b47ab8f5607ac5d0485985162e0a41bc76d078920a60388b7d16ea12dc5c54821882e10c4666481d888e01ca40bc0b508e920560ff81e90402328a405c071047d1fbe6e28dd503e6321a3d5ce1f03de39623ced1f305ad1e0e1b887ea8d170dc434547759c2a07d46e947438ae61cba2d2c0dd0b491c96804919a899f222c2678dcc8e0b01c41aa834304811bfe06e90f48de3193c79b46cd874e162c0d187bb061201da364c32707851a4e3b38816832b0e0c0ca468b864e25aa16dc37105b5198e2b491988cb7378c6e881f319290b6e151832705b518fe3ce8782821312042418d4c81ef32dc0848c6881e303c407b8c68820731d40818d068c7b08040f48e488a07140c73646118b0214122f3c39f18a508ae7388dd9045634622eec39d1f75170e1b989268b7b009c7d945b78ace1c922d2c3a91e1916461d6876106e20f122a8c4bf07ad142e0148aae8a0739fc2748da489f33c6c211895a890f0c0486143cf80a642521e4c37522250d5e1b686370a9a1c7213acf75016a226a132c60f13b909161228265085a36d40cb8d6284cb36cc0cb8d60848b105420b8d68847b15642cd40f38aba468a03dc03b00e2223c8e9407180f6226c01d80f300e2110c7ba807300ea) (ReplayFast.packedGroup 6 0x1c161d4817f0ca60de410b864d0f462a6c38280bb0ce22bd445f4b6588921814548477987aa1de47f04b319e9220344b480a702c62cc25b1cf0b22b52d7e1ec8527225d294e7988a5296bb467c0ef805d22492d2e3378b4a96b7157c777819100622d5e1d28b030102405a0b8c55b0f9104be097817096ab05545984b4f865e0c620b8c05d02e100de0e59097006d0f263b583c8969b04fc5f64b3f8c0a2cfa5a1c6150d6d2cfe2048f5f00b611aa1cac66d072a4672398c39f0b122cfc2f344d187f6112a0cac38309a21cc45a181948f3b029c05c801689470eb43ce40858b12128c2b2817d03423c342f891c3069602125a5c21515cd134601c84d122ea2b325a1c3f115992cfe2f981a296730e843b08f58966b12ac0af813d224517262e48b3381b2434a598c3a9159e067a583cb2d074a15940cf8f0d02ba14e45118b0716512cb606c91b4965714d40904b299ece422258cc0d916312c9e3b483808f7b16043de4b258ec61682590c58122fd2c7633180b323492c6606a8f670cc52c4e01a868494871dac6cb4a198b0a157c2cf4211850e070410849bf86e23f5a3acc0cf019a26fa3a9ca4314321d643a98a8c9433290c5898a468c7b18f450c4b1784661b1258acacf034d2c4e3a58a48961f191c2dc4b0d92820c844ab4b0b80b63bea583ca23227a022a581c58502c6068a530c35f232d054e0be8a610a91052e1d083770ace054a071c4e509c236b2052c0170296054405280e296030dfc0c94afd81ba09ba367cdad1b6213846d746278baa189c2dc45bf8b7e1b3a11dc23b039d2bee01d83c695f3061c68b4af78ace3652579c1ff19552bc60f98c9687170e2c0f981ff1a5d2bbe0f881fd19052bae2af909095cf0e5c7884ae18b0a406215fc2bf15c239340f68cf295c3081c0f78ca495bb0dec3104ad9842a2ee2447c88f162a374c0fd8e1495ab0de482144d99f9e152201bc89b006e1362563c83d1fe9189635a86250d6d0c3628f8f4a838b0714563430b861a0c2c1ac46c18c06099c82942c5858a1b02568c5df10ed14ae2aa84550a552b361c1911e8e47173c2e687228b9306840cf852d0b912b2e007800b02e1049e09382eb02b52b2618282fb02652b161218ab9987a11da1b5c39706d508ee038823a8a83162c2a049cb8eca272a497c17f125d2ad60389006955f01c46fa49a1805634fa283c5890a0d0eae1d589a0879f111c1e74aad8b96471a555c57f160528862e98c6e8eab1924510435780e22e0212ac75506ad094e12a8252954b2ddc56542ef8e160bba1b5c27d06d52a865498b328f9715dc3e54a6786f62aaa464c36f1895231e0388b7a8e6f0e5c39b475da3b62322362c07114cd0aa615486c482a71d740a988c68f3b41143ce90f4953302d4586492986fe24a254ac1e9040239423f7c7ef03d207fc64d42bd86420a7c15e4a7d87460c7253dc75f0f7529d610a866d0f661f4a535c585034529962ad8fee8e6b160c39a4a638b0646a239ac75f228508f611e855921fd0ba62b98734832b15ac0ca42e794c60b9c1748d9e85cf0bc41738e1e94c739841738daa91a71d244694a538a9a1d2c8bc4a4b8cde28d6068919293a7130c834465b8cb6274c71681ed1975286687b8dc8942b37c472d82251a3527c63f78cad03da387a4e9c1ff03d232a24e6c3430321040e2ad915481e303c408149cb8aba450c3279176934319dc3a2495f95e2453c62f4499892e126443c491b84e2024413548bf959e09c2060c01100160302427c39f2341211e2ac83d91ea2148429f84d4905316142674827843e3b9a404c3a901ba067a3f8c3a90cfd1d0613c8fb082a7054c3a0479d81aa33fa397c3750abe3bbc3ce81908a0f12ac0af850688ff1c2c23f84810ee6216c397479da3a217cc4084799842e09ac7938a19047d1c4e2c1876307421d02388c585058d19fe2c2901719fe068a11dc23504760d62319c58301d50b9e17582e71c5d0ba66d582e91b3517ce040803119fd17c678685c98676064a0a9c5ff02a63d3a2d4c05b0805118e31284628aa70e643a491608a831c3c1d68f1c899f156c2cf424f8eca133c8b141f9899a211a024c4cd1f0500960248025049e07e2294c7130e1e298a127c24f004a18340248b58849f00944ae90370c1a44b4127435189420c4e2a987f085b300bc1f542b790ae12b2159cf310e6500960248025056601c45df8b6d04062aa2159c07105662ab40fe8aa0856701c40ff820916e100962948049004a01c41a1834b06a20efc15982d90f3a16a2159c529004a01244a0834b06860efc03883550e2214ec386870f0a820abc61582b3056e172482583cf14b61dc418986af169a09042f885f300aa013c28689a1008d17ce84a82b28be300ac028812902e2408c0a845c986960d0c1df85a8856f01c45df8b6d056a2f6a159c07105662dc45c582b716590ace15982b505722ce22a8c5cd0aa116ae2fe8b2a8aa31abc32e4529809201c45c08bf303fa2f3a28bc9cb0c6e273223ec043083a145a09bc9d3123501be0388201026d012e0388b6c809301240258bcf00de012c0388b6d03de2e5a037c049009601bc4ae424fa3de4802037d037179e105c5e3404b92ba0124025806f0a52093c02a805303d211f2294c04b213601ba23ecbab082e2e8a127c02f00e2151429d85330a822e040ac910100aa)) (q (ReplayFast.packedGroup 6 0x12b211cc5550e12457c4ba896d11de2604250817914f645c482384550aea2014374850f02aa2f42117ca7b16fa45c204acc1512f208e487389310472093c5708585012a1d1c1db85a10b3e156411782538ff225fa117c50f0e8e0e2453d90f5208e032437484fd0196055433387b7123e25d44b688ef202615d425081790f720e2a04ac24f15c21ecc129891f0c762064425885310ae1ebc256822f012a23ca129c38906c2260c47889210af619bc2568179042a09e4573885f10c6032c3da8781202e095c1af83a504a6252a3d9c38915c21d7c53d909122e243d482380c90dd2156428780cb02aa13f433387b7123e085413c87b310311ede1c4892112ee1edc4b7424fa1ce24c45708aeb14321d1c4c084ad10b63c2c615897e8473305c2af8bff04721d34615884b049e0c34273c48912b9093e42b879f0e9a1554385890712ea05ec2bf8733233611543e384e7090a2aaa11ccbff12fe1c2c3b29019049e458c6e6888b0b02143c09a86c7120e25d44b6817b047130ae40c891e9853085413c8c098afe3022610c48f10f5307647b81ab11bd306e8af8c17982e241a60cc957120e06bc43d4c17835623ba60ac963091a25f2608c75b13011596608856512a93046142827d1221302633780d115cd0bb61768aaa8c7f05e487e84a10c7d301e47186eb11d1300e3b58dc0903b047c353812122ce003440e4bff95d626025fdc3231291288e328897e915b22b4200413d86f6258409e8a2303251fe63a689808f6f09e42ba84a1202613b43fc87b697ef1bcc3a24be38ed24522586c32111c50a66147829910d12c1e2bb897493c7255c47781b510f5253e20282e113c524d61978be3065922b62d486c88ecf19a449a470d91ca253c09c89388d93180481b826e846f40844ab409fa1b22602041c56b1e7a455c0558b2d115a027c38682370106299c58646778ece381a235c3710d9102ae5968b0701aa220c5948f67067a02ac511816322d10eae2c580dd0cee0eac235831104dd24be1bc89f485230a444f742fd85fa128a405c379042e202c4974bf39e0a22ba456c0dd074a3c340cf852d11592f663758db8965703742d288090a5a22b45959126976303745ec8808915b2cb4583815d1446204c08c802b031d02c61cf80b1115a47542968bb10346035467f82fd8056048a0f2c8090b4a14ec06e83a902fe17747b182fd00ba19d40f24a1390ae284c2568a4897df070414586371bbd2fb62458962845b070411641bb837621ea5f5c28b0382377a5f3c1b312ad2f8e1d18fd697bf07741954b038cea2c0a5edc0d701b6005a494c21712512f5e0588a0c97ab279419546a7823e048401480c6871f0e3c0eb86a6937f21cc00b470d9b9a1c341ba817d073626fc3d38f68979706b44834bc791c206b447c41b7836e21ea14fc949053e25025e1c907178306b44774a8b8c762a2a5dfc39b1eb11ae635c86b692530dd40588929205a47525ddc3970e163dea5dcc95305851ae635c86249743180c0f14b35a2ce04624dcc6350c7226e2581c6130d6927161cb88f6912719a433689348a572714449438b8e1214aa11dc5d904750a6e1c5829a95b309f456c49bf873626fa53ac3a516051cfe2ff873e8fcf013c3f34a0d9e5a085c1ce90b906e62e82503c27d14e911fe2bd847e84a71c2c129414782fa051a3a0c0cb15cd159613c891c86bf0d7c3a0453392ae06e447740858aca162404280ab0be1050e2c48b35028602ac04f8b33238606820a1c589166a050c2e491c3166614ca0a1c37b02860632454ca070c6a2832299cf0d068e14cc2f84893915203444494bb7840e379a5dac20d03e639425d9c20d03fe3852037c06f15512ebe4bf874b13012eae1ee844c943b28743378a889383033c06689c0974f3f7c11f4ba39a6235540f78d4497431b1411f4b9f8a5a410237cc5870df11146228844b0ba23ed25cdc39f237e2e5e19583be972700bc01584d48deb12a437a82a88c7b18f46ed8e2503de39ea4e2c0cd019e27125c7ce311d1207bc6f347a783021e9a312c6b50c4a1a1a037c06f15792e2e63381f518c12e26224802f08a1091e1bc8246933b14bc4ce4b858c0a17e42284b8182822fb21f1c6dd07c507160e2823e8acf159c86740b7816e277a5bec4fd208d2b1605d8ac490e706045ea407d80fa21ca586d07d159928f65868948943f05a40b080169197287c52386cb147922ae46588d70d9622aa5b4c2a30639192632b86490b712c561d48b1487c70f8c8dc45338a62022a1bfc58907523c340d1815f159d029643d80a50b1a3fc205bc9d90d96271a052c58912f60dfc05283a9042e3c340d180df238602dc7d4818c814b25ec5be8589073e068c0af85e7014a14cc5b44b738d9625b2052c39f16ee0dfc0738aed001a02948ea45338b120e7c0d1815f16ee05fc5b98fdf15da3d1c8ea853305852df67fc887a95e72bcc6e9497b92f621ea0a8c013001605425bdc6710d6529f60ee8a7c969b0f64290844a95473cac0ee8aa2825f04bc135465fa39a197a520c4a7169928fe702826c9463290451f8a3093ff0a5c14489fe85eb0bd442e4b798b624382177c2ef10952dd67988552907f0f7423b4807900e41c241ac835107d2dc63358ae696db3cc44594b69873e386245fc0b916ad20ae03a8b98900f20ac40342fd873a0dcc10b82fd1e59) (ReplayFast.packedGroup 6 0x1d2e5bf8bb51f563a22387c4df0e0209e436cc58d0a4640e4775427984f22602369cb03239e2d0c5bd468f80a601b21d5c0dd0d1e0eac3b8454fa162153c13741d79efe075a097c34d025d1a3e1be864f0f621b643698671104e09bc35885fd2381161e06e83a921622bf42a7c26b1e6620cc30087ec8a9b03741d4817f042e0de44de80b515361e62209c21706f2104a126cd6f09063b520a5c05f049901fe03f89310106052a259cae50319052e0a5825b0a9a241c0d688f31e0a12ca2a6c14b04b6137c2c689e50a4640e448389811e0a05bc380894902ae2f62259ca4b11c5052e12d8371124e096c7828907035a137c0b788ef09be27944be894902ae0a0c0a5425b97ce241a12ac9c11d9d05ee2a6854f11e1052e2c690390a463692052c901035a23a203fc975078601fc05281ad17da463447740a597da01fc1b8893101061634052814b231606c42598f490d1e21a443e856906da064412d887f0e9605ec5f9414b814a052c0d8887910d221fc13e82150e9e30220a5c0a517da16342c3814b036212cc43c886910fa3d2404682548787020c483425b86e21c3c1d087610b0e3e5c5dc83c284ab085413e883504a905ee0bd84ad10b6217c43087b50f42096a0dfc123037e047a3a9c11f22a2048a03fc0830ea601fc0dc81b30f06262203fc07f0f072b745f64753810640ba316c62d1fa103f656e80fc851f0a3c485459186fa2c222b5c235046611da058c85d0dd61df40584083810624c2275c5b51881075e2c583ad0e1e15840eb8aa4891702ac58c813f033e046e3e1811a8107020c4a0447f86da27aa1c7d1790f52262a172c7ab1a72225a126cb3f215e2942041c0830fea09320a1c58b075a2d040a18a50849b255c2c8881c845f125c47641d78a7e15845af84da82870b9484340b18a9e05e4250851108fe13aa041c7f503ae08bc4ab80830f061d4a041c8ef12ae26040a189e50b1a02c4041856b1082148c81c8b5d027a03ac06c824c8163122c8c680b1071d08be0eb822f0e8e20dc5d788ef073e303a41bc7f512ad201e10a827b100d08be4c088ef104a08ba247c48f12c52096780887b119a247a398c73117d91fae37588ae8e6315a489387310325075e3fa81d70ea6255c3c1c37d0e8e1faa3a9c7470b1a1e0c3a941d78fea075c4ab8841103b125c4be41d7836e1fd40eb8956876f158454083d915c614fc1db84da83af075c5f6438f895a216c785891f117a258a0ebc9810cde12b442f87b5103a3c141cb83711292075c1c7891f229602d41098faf023d20761cf83710b1a20da403c6eb0e6d0bf605982fd0cc51fd63fa89408bb702d432985db1531201605081228ff303645998a4d107d1fde52681228433086488147f583762fb40dc8add11dd122e478837b0c42122c4b247f384fe0c8c24446238c46201a3e8c0b50ca62ae454c457f908a407217cc57f02ae1bac17c47cb8166047a366c7610d991f1e5c581f3041a34523dfcaf91b0109ce45986cb027209ca3dcc1fb1a5d021658c80848f6f1dcc6a947b3867a44d23b9c421085a10bc668474580ae3e040ba472780be05b238fc00d10851c2e0358069002d12d60948fd285db07bc715425b87321c2c10a866f01a20ce4176825a86cb0d9410a84b48e071b2420246b99d561064665469390e62932320ca4d0aa9170e1d28b2d0b86067a08cd01f1a72046231fd0fb209a2bf22e1c15d149a047a2bccbbb10b5159e10f8f348aab11dc23c83e508b2005a2a5c0d10cda15e48c7901280cf102c03344fd86b2097c18e44ed8caa159a273d08106390a9e1a2834d054e246a25ac66f0f9512261c687d088ab0e9c7c28edf17421d1204ac095045d0d8e5b1885a86c30e644e242798dd6252212bcffb10f5093e7fe8878812b02544bc8c15049e1dac2d0851f12ba12244b1424f86c2025460a89790ed6095c397839f18062b843e483c50ab20dc44b18b070e16093c4bb892111e225bc31f894284af258c1b08979012a30543b582571486456413c4257982a25e404a876b0b420d8422a84e70ed6168425a85250e560d8c1b891130d72111c40e8257024512d63b583c91eb209e61cd89310cde09e222ad1a10736223432080f30ed601dc2d084550d260caa22aca3b00ee149419591c10c261ad4333827886c3025460a845506c2258a22ac5c313010d864bc8095182a12d422a897f0ed61684273898106c2249a273c52109cd12d64bc809f012911563938980876f04d441243b18aba1da42cf438b86de0db446e43898e261d8c27e85a086c7093c4bf436186e2093a19bc48d12c509e64ba8931129228d448342598e9225fa12bd167010203b2127c91f11de25b438f89408473439c7cc87130ec617fc6ba86cd0e0502564ab8095045f30844b14095812a258a0c5c21504f246da04ac979182a025460d90e70b0a457c328818b0e8e0ec41db82530b42167c53d90f5208e0324117850f0a96156437480cb02aa199c11c870912ea25b447784a102f21fd211cc8f1126625bc4bb8179094211542ba84ed0fe61fdc3b987b5066e09620c5c979012a306c2c2818b0dce139a0c5c979182a025460d90e722be288c38483630aaa08e4117893112da23bc4c084550af612b40bc885b0f363c2c3b9871b096a2c6c0c542398aaa1c24873915f047224c44ba896d11de15dc25081790f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x6da041c0b50ca61cb408f8ac501aa2b7a03fc07f01fa2fb40db808312ae1f442aa8179237e179c0f280d502be470c5268123005e2a3c23b832b00ee1abc172417982f225d2041c1b702f20e3c07e81b112ae020c8df836c836f2f2c0d8417981fa164c08740fd836e06c2058c5c1021e25d2041c08312fa164c0878185016205e433480fd07260ba44988579123d03f62b985931246243c4a3821504fa1d042f3408380fe2fb4041858d1b8203f43b641b191de06c41bc89570b260bd4780822f12820bd42b49127026a164c780822f06ea20347ed831f0742104c4ba824d071e0bcc1c8896c85e7164c4b68949053e25a45aa82f2874316347f888bc86f3255c4988593115e0bd4412838e85eb123c45e41b186f20e840d889ab06f20e840d8858d11d621047ca41b192fe06c417a8ff8874340341bcc8ef06f20e844ac837981ba21ea09fc593027e01fa0e2c21706f20714405448b8b8224f21dbc0b51e890e8645788d687230dd459840fd8cb205ec61e91b2810b021407e42fd81660bf21c7c0831301033e44880cf1385096e066825a86db125c4b94299853221e4146891c85fb3e7422c8bf10a3a0f64520870b09a23d9a041c36d010606e40d98bed120e0bf447742bd8b26043c5f68561125a198c8df8135057a248a1b6c1bb0107255c24b897d16721d841d080830d9a029603b90db0789020e3b083a10b26219404180a500ee0f1436b90da8673473c23c42f58cee241a158c7eb11b1096e06888a683cf01440b6418fa03e3e2c0c741e5873e079a0ebd1bd205506b61c881ac833f100c854805b033d06b613e854a82f719643c9413f97da1534117410f8106207207ec6210676198c059848a81bb469c5f640ab81ba1f2a041cbed015603f48c6808301622f1c08780b5141902c603f81ad0785020e5f680ab01fa46348c5817b0ade137c04186ff03ca0374404822f121a04842e18acb128a23844a1836d126e1f14058885b12761e6c785838f0e3a1b1c31883b7063503f65f6858d027e03f447c81b3127104fe5f6808301ba1f2c08f8563016a08ba064c0b30f96013c09140ab89be2fb42c680ab231a462c09f876112fe148c5e1876100ee155482386cd01921eec0eb86731f0d04fe5f680ab231a04fc12d8bc317da0abc3e884df0b4a0374404852d0a7204842e181551596074c0238981123e0a7c4a482f30f8a0ad4529425b827e2fb4055918d17862fb415787d1231646340bd825b1302247c4a488ef05ea24c212dc3690e1215bc5f685c30196260448f88ef126219bc0bc8397095a0854573885b06721e6c785871d0e3608a4158413f81562fb48c5897e81572fb429980ab05fa096a08dc95903662422055c5330b0e16343b88bed0cc602cc26f897f0a46051409f8be7120e02ac58c811b0b91162e47a81b31221148e157858d0dc640e42918b731dd1161e5f691a70a6515c648881b911b9158e47081b91271158646f81b91249155606c912500a2048229ac5ad0b5e403a10cc6531532086405a87a2870f15842aa43678ac21902139c36704e50b561d191aa806f0b5401b435d86ba0e1a293c64b1685104e1ba873084331f44805414997ae24a2056c6dd02910276056841280ff0abc03f409b81520862000c09d0002026a289c60f1e75144680f8d39024513be42688b92322407c60544998c722faa0d6c1ad1325122641e8b8288d71b2c5374387870e46121d5c63714e50d9613289d086a318148514321806a048a17ac17906c90b1e1ae8321091109362888350816302c43e2422f821e16342d1887b17da0abc03f810f0b1a03f456e86ff0b82202406e822f0b861c041d582c70daa1b4c293851321520932117c10f15ba255c0dc822e858f1c0436c82c70e1e28c2163c1b9180e23ca0c6c7ed0c5d04be0d187a10f61043e157807f11e2043c2e08b2b055e01fc08788f10b823c1440480dd15962a4c09087c306361a9c097850f10fa40e2097c2af00fe23c40878f050dfe17042d28539025e202456583711fb60374549812106361a9c0aa898112ea09e418f9113031a2a04355826f03aa252417a87c4831b09e438085710b1a148c6b6818d0efa21742428742831b120c277412f855e01fc0878f05073a23c45d8821f0b82202437f85a50a5a14dc06e837122263f6c0bf858d0b0e18fc3b6812f058e1c044ba8279031a25f2163d0390a26158c41a865e825f04bc5658a930a46149c36d856304760b7c0a085351efe21cc59a418d9cfe1a8c771410f855e01fc4788371021e162c87a9047058e037c4bd8731028e2b940c68f051541043e47882af00fe0dc42c6897b13ca1cc46028975093228ec81c852308d61c042c682af00fe11ac13c8cef1cfe043c43d492781ae21ca478c90717ce2f040d888bd90f622be8c68bec88d70e7419388af08d522a645489fa915f30043b8488d84f225d2445c3a303b62da243fc1dd16d121f62538b8081af087406b84590146022a439c70b0242048c06d8a4c90c32e340394845965e0482421ca4d08ed13b62d685af09d919f677e867c907f0a5c1448a048eeb395c658820f1cdd07265c7883f0ee905260a481c9206920fe54a8b8e906f0a541458910906b0f6422448279ede428a3fac4191da11ec60cf81a320222bfa3d0caff006a2e7a3c1c78317662a9a3c1ce89176e32fa3a7c02d135d) (q (ReplayFast.packedGroup 6 0x212c429879f0f5e08b40cc413f80ee0ccc09f876313c10cce4db80770e8e18dc3e9884b10a6215c3d79161045b0ccc116407f8e8e01fc2bf89de80ff01fc3b18a8c8aa704647ed833f221a032c1d1833d062e05544c6837700ee1d1c78285630ed61d8c5148553139228bc2bfcf0722f9154e78281191fb60cfc4c689c71e0a01dc2b1876b14521d8c08c8fdb067e443406583a3067a0c5c0aa8f2d0afe27b478385528aff3c1403b85630ed628a43b181191fb60cfc88680cb07460cf43a387d310961e7c42b8f571459158e782811a8233046403b4137850a2fa208cc7090e1e0e8c70c8f051fb60cf41bb8373062a0c5c0ee8267012a035c2bf81190b86048408f8029143e011c2b181368aff04643b5855b0ec6048408f8029143e15fc03980471e663db441990fb0a3a158437084430e2e1bec38d869d0d3239ec74284bb1b051c6e51481c114091c5e38b871b1bbe082c707471b840a07f474047179cb63abc1008df08e1f0e8c8b2470984be4372273c3a309cd1bfe22f8f1b21f20de237dc9fd03822892379c5fb23591bc646a88b70ea2236220bc6f1082e103476546f19d7e108c76d46eb8dc6053c03e88ab1b111b765798e308db7195458746d9816a0252116c28b04591b360a7832f1b0d19f633e8eb30d323ac233ec68d0d223aba33bc9570eae25fa103c20718e6352c0f68d3a840f081c63681ef18d5081e10387b88ce719cc72181ed1bfd19ce10381fb1b8d19ae31584788cbf10b420b8cea885b10bc216841519bd10be218842f0fe9190621e91088c7f14bc84c4639a2ea040a1d3c3a70de62da45a7463585be0a8c1964629899a12d22f8d023061a0fba2f3c32d15aa0cba071c0e31d551726220861c8b8340cc79145a5982e255a2c9c3a717ed163627084e31b7915e62bc84231041162e38b82be8b0f04c40b645798af210942068cde8af3334420c8eb88aef2ccc88745758a6243ca246c53122290e5e56e809487130e8c551436b9d221a6474442ef8cd6418a11cc69d1d29084e40880d501b2213c28b91d10ae208e40af8213061a147c385855b164a201406585788427204406a823923a2057c06c80cb109e145c2b882ef071220a452687470426124c52b8a5913360dac4f94213a3620dcc0918b9b1676084c2498a590af6161a1c4c493091a293a177c38923a108e634482391022035406c80cb23a2213c28b839f0ae205fc2ba80950ab620a45328747130219ac1cb80b506e60efc091870b00d6110c0ae847508ee0cac2a286311c96084c2bb8a7f134a28dc1b787e905060bba2bbc5770b0f0a0c5b84397872e162c2c389a48b172c7c42f87b515b2247a2c3ca7f140e28022bac8110196213c28b85710aea20a46e085798af212345384579872e1234537899f13f21d2450345758aea124c52a45758e8e204406c80cb109e145c2b885750926295c52c899b11a60e5c503885b091a27cc7858a4f016a1fa409186311a6a46ca2b9cf99101e1c4a2b8d0e71261052e1d290170b0a068c8df8a65029614922b7c5810ed6133a2b1c1c10235158654085390dcd15367e7854b96461522299c5ad17b9148e4ee89df0c6a275228ecf6d0cf90eae454851d0c720eaa28eca8b14d914664dc89b50c6e275a120c76b2225031600c8a0f06a60d0402086310482031228bc72f01f913468c68094895b0dcc582449fa39e210a24bc5d10bae1ada248c9bb2055123e34e86970d463bb2245cdcb03e6323a23ecd910d61109e05a865308ed104e2228fb6872310941c843c3959a0e0c3148f3c87430e8c37d887e80cb019449f439380ca11f21c8c06510010e3e032842686f3019424f436d80ca14621afc05f00a211321aecded1a7a37aa192c3250402081c5544325957a07fc5e7409580ca025217ec75f0dad0bd628f8b20829703540a583ad02ba058c38587f9175617345a842f38fda09c2174c585202e245433f42e5850609fc45a42bd8ba6186215bc065134d0a1650a822704523432126c55f12c108be02d90ae8423156c40b41e58a2e26c20ddd16110c61e0453041b98f6e1dcc21884251d8506de080811318e106ce07f8d4e83632db4399418b831606c43ab874d151106c652287491491062e5438a8d0ea2291a0bcc065140504fe03289da82370194513410f9426212a07ec06512f103760ab86eb1a5902c60328a768157019446840838eca1bc203fca8300cb164c03f81b9036602c407e838f00ca236c47485c111be020c15b87ce810701fc0dc80650366236c05880fd11d2170446f813f11c246fc58688e30b262fb41d7835f06ba15c4142808311d9019607e80b117da01fc0d98add00ca0f0c24588f880cb02c45f6810f015601fc0d980b101fa2fb4480806511fe0bf4248895c80cb164c0588bed1e0201fc1d7858b021e0374310833f067602cc1c7838d1166212c42888570f5a0ba4333826d0246075403283250421043e06e80b117da046c0bc80850b2602c45f685691e0202cc1c7857301fa01fc4958967122e16240874179871e02c403f83af0b2622cc365884b10a2215c3e084ad0579046e058859317da3c041c7857300fe06cc1d7858b11ee062c06587ca81bb164c0588bed0ad23c0405980dd071e15cc07e807f075e046c4bb89210b821624499810f8be2032c0c540fd8b26043c058c1bb00ff164c07e807f0162) (ReplayFast.packedGroup 6 0x5060a0841682ab00dc290902300ca439c0b78031043e0d3403b81210246098445681550af2133401a916917b505563b1876b073a46840aa4037873a00c419f821d043e01dc3b1876b2342019401b81210246036c4418261047207944ae4239a04646ec1f083d9018d0796811840b115a074c0aac5512046055201bc63f0ab2408c03290e700ee1d8c1ce8031067e0efc10e821f0ed646845c9816f065600dc4f290a117b6005c38586a70a9e014c30e83e30cba2574380824504ca18f420a8e431db63b5c6da82f103c9074e216842f0cbe3372018c031012901fe5448d77147100c603280770ec6408c38080310ed60e748d090e703a61b540b790a100fe02bc5268bdb171a048203fc9270ab2048c5c6807f06ce11d488c85330c4d074e03b80310ed60e748d08239108e048c5c681d3001e01ca11cc03100ee1dac1ce91a1015e08e44938bdb03a6048211cd02300ca439c0b78031073a45a419e8b9683a72e3403f8a4d06ce1a8488c4141a0462232018c55900ee1d8c3b58747073a46848738065012a035c811803100562e3400b8181028204b40e985330d4208e426985950a42009420384c508ae1544380895d111a105a11cd023200609b40ea8981120e252414f82f912e9074e1ce8b8d005615840394031812a048c03b803102421d1c290802501b629341ce87a7077a1334811882721d608b20aac701111a25f4003868d047100c604a812101b6048c526812d028200c41ce855900ee1dac8d0848d03a6055480286a109a505562b0861d12ba250448f851312f902967b7840480ff00bc430407780ca0e740524065873a3c1403280fd234201fc3a38f5922b201dc1e2830706120bfc19f826d04d61c3c2ff8155055214dc29685810e7e09cc0a488271c0a1684159814f099a148484a861b04590ace3a3813317b60acc292892701290ace29084db0c360f9420f86b685531d1c154429da03626aa116c57912b9055607e807f0e8e055203fc0fd00fe1d8c0aac583055101fe07e839d234225fc032815500fe05262d891dc80ff055403f86891e0a0e7403280fd029208b41df8307147e085c0e691a1043e19748418e050462123c06d833706ce15840078073170508b63448f0500ca0e7407e91a104e60a7419f8373147e077418386fd0b622de430c81cd1c0a123c33e81b1056a3a1434c8e8c829301fc3448f0500ca0e7407e91a102aa09cc14e81491e5a0efc19f8a3f03ba1bf42d88b790c32073470290b1091e19f40d882b51cea120474941b1904637720a4c07f0d12055407e8065073a0c1c51f833f066a0f1203fc29d1e0a019407e81550292439c374807f03620c2419a897d029e16842928b030dfa0254264892680ff25f407e807f216d05560a4829d01fa0e748d080650dd2055411689ab135a1ccc42d8f0b1166408c4d1422d81fa0e748d0897f02aa0acc03286e9045a216c3998980845b03f478587d30fd218c4811829d116608b41db89fc82ab0acc0a480fd21ce0194374898913c205541ce80fd2342439c4ef86890fa61fa44db8631076e148a159c0fd0b0225f43b582a9899e02520d8c077216e44a454489dd036229e2139c4eb211d08c6135856704dd055642588571e5d052607e8ef9011a442c09a839d1c320c7c0a4918d07924684782815504622a1a0aac149073a03f48d083c9231a19841ba8f051fd60a7487380650dd209cc15d831705660cca03fc065060e03f4782839d14861dac03f8511204605542d085ff03921bf422385b11e3d0a76782894080cb03f4032839d234225fa139ca2b0d1246341ba81491fd629bc3308499141104fe740868d1d0501fe1ce827280cb3c1403f82a900ca15642ab836f0e260e7404a902312ea25044c0829d027e1d1c3a4859f078a45642d0897d067a13bc48f85210382257445683f51c0619d41b486b712e22e7a1b4c6a9239e43b48498fe8827f0a748738907027e1c9214ec39d0cce19a44be827384821dac359833f0b421ad42e6826d0a422f7c30d413f9282025481189750c6215841db895d115a13bc48f83f5038218dc09f8e0882f3157407e41558e963c3c08dc6dd170e07a4578406580ca3c1438a807f0dc60aa40c2814f0746025407e871322b2156c26783c50b4214442ba91890a6e0cfc2928155124e2b2413690fb10663ce423984430f06162c32d40659e0a1c5403f86e3055206140a7831f07461d1c1de836900ca1ea442887c1023602c41398139119207045a38b49053a3e840bc43698e260cd63b587471e0a25f44b690e7120e26044a08b7511650cce4cc8bef13f10c5e3308a2d07562fac50542bb938e26dc28c8bea84630c5c5148a69140a18ec40c871b10a2214c3e087af05760cd4118431786d211fa154c4d111dd08b64cc88b314bd06664fb807282ab1b4c29086e305510466275902a80ff0e8c70c811900ee3f6c19e833f062e26348868155019601fc15b87470ed61d8c4d489ad0afe262203fc07f00ee03f409fc76b12f901fe2a981191fb60cfc88680cb07460cf418b8155131a0ddc1ad80770e8e3cb403f813f0afe04647968fdb06b60ddc1d1833d062e0cfc4c6910d0aa601dc0aa80cb00fe04fc3a3857d045a1d8c0cc8a0a845b3cb40bc81191e5a3f6c1ad837707460cf418b833f131a44342a9807702aa032c03f813f0afa1d1c0ccc6370fa6))) (q (q (ReplayFast.packedGroup 6 0x3d42216c11101fe31aa214c617216a2a3c11644198ba223020d4c1a906cb106446a41a986ca10640d489a8816f232c05b81af1155043e0878718884b18e488b428186ee0a0444f414982923c7a211ce6f1c8607a46ff44219c76399c0f48df6883f376c2278333079a37746ec858f1bad102e205911086f3102c1bc43d188160f421e9c40b07a50db6205836c87ef102c1fb441d8852257220cc60f12b9105e249895c882b12744ae4395884a25721c6c41d12b90cce20a895c85d310cc4ae42418862257206ec24101b90b16162833283bf3dbc0ef41b1a1e206c2061c013018505160a282e883770e340dd439188461bfa172c01f07210a0614082e484fb09f41ca43b1876203f215ec5fd0579104e80c80fc881b458c07e42bb857603f2203c5d10825084e10980fc880715c407e43f597c603f21f1c1790e510f861d184fc87bf0a1c13f890a84b7157c7f0802b1025033e12d80ce879b10844ae43c982223f521bac9950352273a13cc50309c613846d542418b1a36dc2748ee2842b368c28184e51ced03766da8ed109ca3b6a066c1810ab615242c28fbe813f3be404a80b304f6033404f82151df2025405985170abe219c46a83c90f7a21ac5258974819b3be404a80b30a2e0dd406e82550482033448240dd813e085404a8f010a2e157c06e890511ea0f243de88f7100e25d206ec0dd02af12544ae40dd813e08541718ef9012a02cc28b855f21b20c344ba816f0e0209e40ab811101ba2f946404215842a3be404a80b304f7126c43d421592fa02547808ef90166145c2af90d907921ef412a8975079a2534487892310de085413d82790e6d0f363b58bbe851f159414743b78d62235409fc48f076e04fa1dfcff70be10ef67f780fc876f1a4434c8e8a875718240308581081106de14c8954836706dc0d9437785260a5c1408a10833301440cc416d80a21f0c818816c86d32f6c137417b82f602521aac00f002601ca199ceb10d2e3962050c0a1174d05ee19980fd11f617040bd42ef943a0bbc3b3433d8c1217f411642f185e2257219ac015002603b2199c6d9024506e60dc845312b90b1635182c485f332e40f68e2a858b1a4472e42b18bae3ee20efd0b1214609aa0cfc3f512b9037e06f840282831dac03b412f8562233a05fc19f1cc1029610f82ab014a16140a040a5814a02fc23484710ca6087c1d48f0d03462a9416285f31399029605f846908e202944ae817f0b1204bc30983f9066904be32582f9239d02fe07e812f017e02944ae871101bd04be052895d017e0fec10f86d1025e077c07e83f90b1205fc2ad851f0a0e142c2298b1507b6119c27f854a83bf04bc052895d017e0fec21d85070f3a077c155c17101f9077e2c4821f22fe1f82097c0bf0b120ea428040dfa15e2e4420440bf866602944ae821f07520cf41aa812f12ea0bfc07e8a630b0a156c80b856120321c040d180df159e1f9c2f982ab017e1c14375827903bd0aae1d481a3026202944ae817f028e0644371834305562a948348457045a184c30a85b8825f087c1d485171e5a04ba1aac333043e0ea4196832b0a2e1c14097c2c5025d0cf6199821f075202e405d8acb025d0cce052895d06660dfc1ee844b066f147c07e4335814a25741998bab06fd0cce014837e85f32c8c7d242c595262b2c05f422b8a4203f2052c0a501fa156c3e4832c845308ac1148d11044e347a114c2250452380214fcc6310f5038653280fc814b029418b80df01c2087c07e855b0f9228f453389e2814b0294205821f00e9067e0868d1c814b03f453185850ab6167c07e840b062e03840528f7305e21abc3568747004a037c1d4817f0b0a156c7f781a320960a7c19f826d156a0b140cf8fe120d204c43ce42c58ab616141d48705158a090c56f846715490a7e18b80a5081603847b982f10ab63fbc82585850d5e1d1c0128191033e1c1469b419f85e20b14205821f033e25d43808bc518c60ac435c419f8752068c10f817f06fe13cc01a8c6305f10296070840b07520a7c022819f014a1ac42c4833f0c9e068c1df91f122fe1dc214fc29f14350c5e1d4901701f90bfe5fd895685f30f946928331050a2272178d1af1982106474c42bb86fa0aea173c89b1a910b1665684191cad0aee3b28b08856b125c1f742b384ea2a7c116c44d04590aa61e6895c853f10c420c8ea284e7194c35b42658b061d8c26742618a5e1672122c2e71cae39542068a32847b349c2418dac84731a8c77841d38b0203f2061c01506f62b0c06184b2837b074c0de421fa1ce03f20f2c06d00ea015422441df8222045465e4165835202da0aaca29150e1b2c53c41418b4602aa095c24b04fe077c56940ad8b1203640b2409d869a2f8201bc0651e5a0cac36c8a0c806301dc3a38065073a00c410b8f2d006e102c012832b15ea02745ed8844806f00c4796915f042e0dcc1ce91a100ca25742ac85210dce18fc29d853d06b200dc26a812b047900de1ef83e110360b1426b4031806e148401880ad12b900c61ce8031067e0efc0328bd4815b00dc290902302aa442403b876b073a00c419f83bf006e14840aa861d0b2a408c03287630e0208741aa8353015a047c3538029225609bc41981411f8641a2056c5210c3a098412e90230e02087c1a690e70c1607945ed832b0daa02b42dc41e5a04605bc3809169099a) (ReplayFast.packedGroup 6 0x6d68ac81b483c33d540da41d581ae06de33180c91ecd06d604a8f010eed06ce19d9078836312042418d5c8227044c34e82e4830b094c4ab415b836e0a641488870824f0e8c10b8b8c824b0a4c14489ee8217040407dc0fb021613942748d608217191469440fb9ace35b42718d2c80f311bc03c40b1865a0bfc0d940ab842e308c32c87a280f31abc0dc404b86ea06bc025406199b22264673405f91323392025c1b5130d00fe1e583cd195d00f619983cb1961007639c81e08007008c64280031baa00741078ddc803b000c6ea8023190a00f46c9803f0002376c00e8de520ee0e4c1758dd900be102c21b87fb1006375c3cb878b003e07dc093815b00ce370c6bd8125020e03ec0308d0b1ffe34c200ec023190a00046ed801d004632140018dd503ee370c2fc80011bb6012c5b58079086e20f430b8dd7061e007c24d8de30b9e1af43f6878d096202c203cc0011bb6008c642803d1b2603f401f8dd909c6102c130897480bf008c64280010796376a001c023190a00046ed80030795007620e8dd700be417c6ec4003807a364c0018d7b0046321400e805f1bb200fc0008ddb015610dc6eb84b900f102ae011805f1bb200f46c980010156131483b40ab804632140018d7b00be376401e8d930002376c20587fb0f2e042c8f44003804602ac02f8dd9098a008c64280011bb602ac6ee82e900be376401e8d9320ee102c3fd88030f2e1e2c001410b85c61222001c023190a00046ed8ddd05d200fc08880671706000c030883d20ae0b8c83b815a815700046ed8023190a0f2c02f8dd90046321401e8d93007e00046ed84371bae007c24d8de30b9e02ac258807980f20db2055c2d30046321401e8d93007e00046ed86e50d7a41dc205807990061e2c24e405f8046321401e8d930002376c1c684e3012a03f417a8974807b008c642803d0002376c03c8dd70896107201ec0010046321403c8dd7007a342c083845f024602ac2468f51118900f60008ddb0046321403c8dd7083a007c02f803d01630db43fe8f4d09320f4201ec023190a007c0008ddb083a12e46bd85f31a6210b401e806680bf00046ed8023190a01e46eb841d00be1e243ff840b09be46ea03cc09500f237740118c850002376c058838d1dee3762058c0791bba17440118c850002376c21b83d91bb202c46e181f71baa042c6f2830921060cb419582bb1ea6378c07e896d013e12ec25a8d7a8217008c64280010726376a058c0791bba10dc6ec8023190a00046ed831108e501e60118c850002376c3068b83041e0c446ea8de5214a0e4c6ec4023883e008c21c8dd9088a37742f480b10002376c20587fb1f5a120c1fb8d31090201342494023883e008c6858079022e011c04bc095011b0bd407e40798046342c05880791e3200a4027897501023f941bf80e680f302c420f80ab119e0bd404a40239bae02c420f810b08be008c05588cf05ea2312011c0011bb6107c6eb802308be0adc6bd810b011a02c408f81b11bb2112424a80791b2612dc4614079883e1254015845f004602c40948cff17b601e48bd8dc3009a0fdc3f18f4d0f1e0f4404b84b1030a2f220d8c41f0002376c6eb80b1087e377478d84b30fb502c620f80011bb6137c02380b100d6045c68581d51bae008c22f82b71af623f46c984e31bb210fc858822f1bba370c0d885eb09f10ade25c836d1e860f420eac4df008e02c408b8d0b083e01ac0008ddb088a10e46ee8dd909c2138c6f28d9311fa0c446bd8dc3030e025433181d5056d02c626f8047083e00046ed80b11bb210fc21c822f1bba375c6f081b1071e179427c8d7b1a1617cc6c98b6520ed06762d080fc816300046ed84e31b2626846bd84df008e013c20f84c91bba11146eb84b90da2309c0f38095033a31548bf80b0899300041f984df008e107c3068b891bf9107e000841e88ff16045ca41d58c1a342c26f80470002376c0ea85eb0f56168423f8de509c2376421c822f1bae06c427c447f89be011c23f83511bb111fe26f80011bb6138c6c990c908fd13168538b82893b044403342618c221fec1308fad093912de3f284b38ffe102a24ec3f70bde17d42418de11b8634c4356873921ad126e25b88b10fb61ffc1b6447387263792000c001093603f428f849d1a62120c6ec90b108e62e0a24ec49d0966376224ec473000212745c144b3800211cc5c1849b01fa147c858422381d2039c02b91d0800311cc6ee849b087a37642f480fd0a3e011c2218dd70a421f9c685845f1e361f543ec8fad0f2211fc3618dc3009a0fdc25983910d121a7c34c8de71bbe348c6f284e91b2621ec03588fd1af63f840c389a3000212fc111903b1bc512ce3f3810b1a151276361847e8937126c2398ddd0482321224dc4731bba11840ac8dd7226e3762239c48f190a111c2398dd9093622646eb449b891e3214017844708e637644b880730bee013c7cf449988b60252247c4731bb2041424784411bae044400f81050086019c04a878508b63d3424083d322823782247c4731bb204142208dd70222123a24ac5ef0bea124e6f086c31b85123e34482e51bbe1aa423fc4811bc111ce21d87d7190a0e5482f8dd688e344242d4812088a74514548444d99ee041476c44338af62d2a071c6cf01c63a842748eac81c7138c07144318b0645fa0f2c1e5037110be44d8fcb0126)) (q (ReplayFast.packedGroup 6 0x3f40918447088a445a163c30d082d0a76091807711263a543448095016a0782146c29d1281009607e80250e8e25aa145c12504f321a41438870848b03f42c086070c12143211fd16d01f9042e08586a311a9085677f80fc83d72d3407e41df8e761ce422a41a583be000c0d289f083bf1fbc1048aee834b07ac1018c988337048c05a8a9e83231eac6a1889682bf06e444d8b82807b00f465981051cd9056e24084831cba1b0c6a741538fee02520a3ce2103da32ba0a2c481066904d685a813482773fb409cc02f064104d67ad8a8f037904be3f3823e8253016c7b84089811202047a840e7816619943a9404b8096235206ac83f113a0a2c46a40c387960f3464481e9193902c61e58333079a3332053c0a70796113c55d40a785a62ada041c51f00ee02548628981014e020c0c28975016223bc4bf895706de06ac483821f017224c43f989488107147c041897481730e9459685c314d603540ae870b0fed029e04a90c50a3e14842878975014e020e04a80830eca164405c40a780ee25d44c08095030a25b44bf895710f6278c0d78f010b0a247c14688cd1262051c0538941026a0b1c88e88bf129102e604a90c50a42143c05c87650c9e15d47e584410d6d02e626f8077030a25b4477897f128204e405340b18a42143c56e91a70166198c091813508863d442ba874712da25fc053c4a106262502015c02b01f9029668b80f51a9d021613c8214805702540158f010b0a15a428b817d071a02144068eef16b60644053867f07a21fc41a280a5158627940618fef065a02c4173906908ce226c28f84af0d7e4482058c895085202c4887805b045a04ec17f89f081630eb40cd91c305fe1c04058812e814b0254042880d1dde029c1e88569032216140be8fef014a41a40968048814b02542b48fef010a2d6c28b83291e0200ac0c8880d1dde029c3f888950cfe0eb421480a5221e039c0a8805b0a36148417f87010489029619491c305fe1c044468e60810b0254015838d1e0216142b4851706760cfc1a181a506f62ddc0d1818f010a02e43ce8b571eba057c0a984670652077c1168a9d014a0bfc0ad89f0810b0dec04a911d067616140d18129028a0e0c0d2833f00560e3478085690a2e28641c991bf071d00ae0598621010a198c091833b0cca00ac33f43d18abe0d2c1a1867f03210f1619782b6828b3e0c2638144872711dc23a84570aa22b6c413822c871f0ca451e8c6510f50e361c6805113421b447f0438d8b0a443c0d1804f06762d9a097c12f1cc10a06140829511a90dfe2ad90c686eb11b4349437388ee02520d7c1af120d0db62ad82230112020423d436389ea10021b0c15711a90cd673488991ce50c3e1878899020a334a187cebb072a3382184c4211132108a175c6b5045e08b2172c635065d0b4e1208c32856f0adc1ca846119890ade66082411d350a662af813c85270f642909116852333b40828ed2851f340c779810523023b8213ec27b182219da13dc75112ad09de6cc8c7d03da3672132c2651132041466d426599d20e547604261872a33ca12cc581107a2b1c308425797ea0b744dd861a80bf017c75e810519ad017e1ca805e829f1c340a788cb1b11094e129858522fe0e9459681a30a4a05741b342538b0a0e9480b81a302ba1fe2127c2411dc9084e1098ec5072a33c2109c3cd0796336a0d6c3a101d905c62fd894e81432fd430d403f807e39941ca8cb2813f11643a94077812a03f403b90c5013e03f404a807702e2241a04fc975130203f403b876b013e1a2c8ca80a0813f06b404f8940835b03f404a807702e2093a04fc077012a1f4404f40a19262292c4a4409f81fa025403b876b0aea10bc0a0891f0382000c13b893080ef028403b80fd12fa027c04a8265130219a40d6919b10b6217c78587b504fa084c4bf87d311dd084e1fa8930835b03f410991d1120d028603b80fd042647444be809f012a156c12982651302028446d88f5164e00dc05a890906c21d4c8b08363218d02864be80fd012a094c13289810cd201dc10991d1013e156c8cd885b1e1602844748919164e00dc05a89770ea61fa431890c6814303f404a825304ca26044be8669042647442ad891f06e600dc05a811f0ea6032c38f83350022431c8c980a122ba3c144a4407781fa084c8e8809f035a095c3a3897d012a099426780770c66224c04a826513021a9434d8e8b04b2196448f41ad81fa084c8e8874712fa0254129826500ee260412c89751262241c8d081ad07362522129c0fd04264744127421392fa0254147825304f6084c05a8745023d094e147809512fa094c07e82610ed20a441cd82930e8a1d8c07582990a72165413d8121023e0adc7e58445027d0ade299846f08a50a66147809512fa094c07e82610ed20a441cd82930e8a1d8c07589810cd2156c2cd827b0242047c0f38447030204c409f84690a92130462142938ab605fc10985851fde1b9c56d8aed08f229745bc85330a990a460b78a93073e084c2c28a96851f25f4147821304f50a3e4be816f00ca09ea144c27b12f9098607e809512fa09840b7839b0512019413291a1078a03ac4498dcf06e63a5c145891e851302541278261905203f2129c41712f9093e04f825684731a7411c41e18aca0a3c49241b583c202547808381036a260407580e904aa093c44982591af1) (ReplayFast.packedGroup 6 0x2604017912b04de038416c8e531262241c33780d1033e3592277c117033a1abc08144eb84ce0672271c6ad03390b6626880fd03a60dac16c44df89be0f2c1998ce889bf33c40828ed4870b0e1473e44db8302129c83444d7923e241c614893089ab07a464544d181fa048c26984d1033a001c1338139037a44c405983bd0b49134e173817b07a903f600380fd091a067435784a3012903f607e84cf09a308bc0e98470899f05ec04a44c989920eb403b44c9833a0eb4115819d099212641738095163a1692264c27b033a08e41738524878b08dc1e244c7894e1492262ce6702b2398a260c6910d4639a225cce670d2e3b220d0c1a10eed0de67bb833b0c3d03f61bc80fc88eb05ec23b84750d5e14e40f040b1816212e4667889919b912ee7298b0b024112e608283951d6d0b6623682d8896f1d6446a41a98eee0e0c0d44417822a35520c6c5b90ce2063200ec1d30a7e14c44c2862b0a0a00740f04379889e0ccc1e68eb881870de487c88ba807f00fc0618c8c86c3105c1b0418382f6060c79244b59c8207cc66d415f912a057a0d5c99103560a1c4c740fd81fa3adc0ac8ec281fb22642308ed08113022407e437f86fe03f21b6c36d01f9094e12980fc84b3096407e4293852603f214cc29901f902e605c80fc85fb0bf407e4083810603f2217c42f01f911fe23f80fc8447088c07e4431886203f21d5c3ab01f905060a080fc896715bc07e425b84b603f20b6c16d01f9033606680fc89473f2c07e4425884a03f2018c03101f912868c480fc893b15dc07e449ba22e03f21dfc3bf01f912662ba80fc892b18fc07e448d891a03f2249c57301f9093612680fc8423084407e44898ef203f223dcb5701f911ce53a80fc88db45fc07e430d861a03f2081c10301f9117e39a80fc88ab1c4c07e44538c6603f2219c9cb01f910b626780fc8853442c07e4423a3a203f2079c0f301f9107e40880fc883b450c07e440f8f9203f2205d08d01f9100e84880fc87ef194407e43f59dde03f21e9cef901f90f4686280fc875b1dfc07e4393a02a03f21c7d15f01f90e3688780fc870742dc07e436f9fc203f21b5d02301f90d167cc80fc86873d4407e42f58b2a03f2176c51b01f90b9e2ac80fc858f1d9407e429d8ebe03f213ec58301f909ee2c280fc84cf1dac07e423b8ec603f211cc59f01f908be2cd80fc83c3166407e41bb8b2e03f20c7c55f01f905ee2ad80fc800f001c4be414b8ea206ea095c631008207243a5802d22ba0a8c11d40d38c8208bc0904091846e0cbc162408f81fa180c2ad80910cd616e2021ce97090239e200fc0fd0b02048c05781210d1208b41df846f08ce16b42d7813f011e0dd2003c01f000e03f404a80b30246047c56e91a7231a457c2ad8689202a105c221818f065e08dc7ec82c50d821eaa003c0fd012a156c16380fd012a007c0698123016a02bc0908689000e08b402d822f027e1024299875b00ce087c5ab829c800f03f404a801f01a6048c237813f08ce02bc090855b0d12001c10f8b330a8203aa003c0fd012a01dc069812308de04ac2678121003e04fc11786890086348c0a580070d322f3c7378bcd1d0e41a4274817b1b4d001e23780411ce22f4c003906909d236a40bdc0570b0d052e04a846f016a02bc34486a30d3a078461f80411dae001c5ed906909d204c46dd412b81fa025400f80d30256160c2ca898104f6050e11c836a825703f40918121037a45fc0dc805b0b0211bc857813e81a703f420b809505ea01dc069844314ca1692069c0fd082e025417a807700d2007c069848d08621124108842f130242bc8588837000619a40958e8281a703f404a841705ea01dc13e80fd082e148421e809505ea01dc034806b01a61692095c69105d9034e07e8077012a1a24414821f08060a0c0a1814b01a60cb4471812b11c9050e33680770d1226043b780eb02f639cc2418433123d034e07e90f50946052c08b832d05fe1efa00fc095003e0b4c20b401f81fa0254059801f14ca45fc2c0806780ee1692021c07711d225440d58900803f03f404a82e70242116c077841705ea110421d807701a6092c00f82670286066c00181a5028e22ec013832d0faa1f7c17186830f160ca40f680670086388a194ccb119320c8602685f503b1050e07e8417012a0bd405a8077106d007e07e80d3012a0b9c20b843b0882148405a845b0d1203bc0a186970d4a1a74194819b003e329c0f48c92803f007c6fd81ed1c7d007e00f83210fbe1e2c03381f300863912194c0fd012a0b9c06981430d3a1a5c09080af17b6060406d841705ea01dc22086890bfa2abc12e8263157e451420788a1133a121c19782cb15910c8600f88bb07a6387470b85c72076386a0a1c0fd082e10ec04a86890286120434a868d0cd239e473889810b2a17348418f8e828710ec220845b01de39cc65c8e690086007c03387851e9a22ec19440d381fa0254173841705ea01dc2208121014602d4059868903c2050c3c383210cda034c7158cb903da0ca60cd848e81a703f42ad85f701a63bf4340414381fa025420b82f50d1202bc5ab8143053b1a24075888d0e020a72173c095016a045c07e80950d12105c3eb82f5088e111403b848d08623f2c4c0866906260b9c0f08d57090639ca190cc1d12490b9e173826e862703f42ad85f70a390b9e2e682a085a7)))) (q (q (q (ReplayFast.packedGroup 6 0x47c1aa816b23920c6c01491f1021e00b427a81b70cc605240c4830502e70664184846102b237ca0a4c3b303fa23940c38226823f47c4002811f055614948df81c2823f001c087cf9101b102860508abd08c22ac2050c241072a3032002c2ed00ee0bb4002810f0142255c01581ae821f001443d40d9a3e208b2050c07713c5019e03b877680c30754030810519f501860ac81d480bf330c0ac8cc4806300c46a84005812a08ac002811f024200a41aa82ed02da127405980668063121419a400584c20254176822b000a0d042a3804102e618c40918bad22a602d415984cb006201dc172400585da01dc0038005012a08ac13084c90e8e134417384030142104c02f8117009e06fc1c39095027218c4357865322321b1c2d2821f036e0f7c523838b021d017e002822b004a025426881230fee036406d89d304c208ac04a8123016a0284078800f8356255a002c261099208ac012809509a20bb417384b1001e0d5425381bf0a9202d415984db08d208b430e826708060524030895700be0e5411482af0009098611582ed08e1094e090811f00aa41ea114c0c11132117416c85bd1915089e68984611a1d070e19682ff031106de262889908c239ba0ccc201061100c62688031000e0f9426684c3099608ac01281bf04ea41a405a82dd008208dc59b8bbd17fa2dbc0cc82b9044e27a2018c3e509a2130c11587cd0062009483481830ea6048c2aa807283332a641d7832f05da08ac0508005033204e42388189831222642308ea2833308ac0cc807300a61eaa0ccc4c905ea08ac01283af056e048c09084c320d2136c5ed817f03562ef20a9c00d0022005403987f681430b9c58e8459036d0016012861d075e0cbc81080a1027604e461e91310ba2417c26184c91532186c17a86af21d217f40e180050233120472e4005987a40841d7832f02320a148348005044e2dba08cc3af065e069413f835506d2279a050d021075e0cbc30e8689014228840a982e705da132420184bb0d5e43a416381490452226408c81988453017c74f41999d323aac72b8ea71bd63aa475285ed0b961aec22e82270c45054e1d7832f2042028451085250fae054c30d85fd033222640e1ce571c6a07a46f541999bd239540f48e3282a717341aa861d02a6002c029804f015a06647ec80948333074c81083af065e02543c9842d21d206c41b481ab1cad054e2d685b106aa127c04a40a185e212ec2fd82ed0c361734013405f8c3a1ba41d785250976132435790e904520284197805f0dd2054c19a84811cc5054e129835513ca066413f8c1d11160a4202fc3af065e132487484bb024203c402f81c300b20c14850815280bf07cc02f8ccc84a7094c04a40a18a4a132487484bb075e098411b80a1076603c2050c0a106323e141d2819881430f3c2fe80a085230d9c04a42619d3a12ec2408e9884530ebc19682ff05e20d543e182291d32120474e4229864628dc1d98e6309d236820e1cc9d020a38e20cfc13907dd062674d81591d31041e0bc82c70e4503de10481fd1911009e0138095173e10b2013c0d1024236fc068813b21d2009c44c810500bf120466a4027827603c40918027199a07fc6958df2804f04ec078812321d203042e2839508ba338c30e82c70dc6017c07b847d05b2322c2158027105a20bc3ee877b07ae070c365846b0f26282207bc5fd193e34ac26a40f181e222641ca8cb081e332bc0828e6281a3020c00340c181e2030418780d11f1a05ec7f6803515fe03dc083823881ef03dc06083cb0521041e07880c1061e03447c6817b1fda00d423c85451a4a03dc0028189020a347c083819681a3034407b811110f5065e121822911390346060830f01e20014068819f184a065a0cfc10501ed065e0c484c881ef03c4060830f000a33845608333052203dc0c484c90275062617a813b024604e42619069226103de060830f01e2338407b8d010832120467e40f781823384199829101e20c3c07b80351fda0bb40cf40f78e8e03dc0bd8aff047103de060830f01e233841998291209644c47c6803518d2002c0068c77165203dc44440f1818203c4670815919e503c612081051dad032e1b78776818303040c4846104c103060c485fb206e3bdc17080c1019643a41c6826f02420952065c39518e9030606580ef2302074c2fd82e11ee603c411c818f02f60302065d181075a074c0c4823902f60e540c483cd19da40a463f80cb18ea0114359861c8197032c0cb838d13b20aa409088c4831313f40c4903706d639340f98e8086d70fb48c08f7300160dac7f643eda06e13f40c48ec71c7a0fb42e981ed1bf10fb62fd861a831313f46698cf30ba217ec27c818907d913e60bd85fb0ba246047b982e103a6002c63a83ef05da078444384f889fb090466984fd089e33b227ec4fd05da34943069037057d13f62d48c7521be13e62428cfc89eb13d40ac84611b1513d66c788991b19135e19782370d9a05646c244d185ea1322218c44f079633e2030c061072a041475f44258c3a132407e822d09a6128429242d9996233841138c8a83ab3b741208ce881fb025407082d900ee16940ce84d10862260416c80770e8e038407e802f071e02cc21281d509ae255a0cfc19f12e913be1d1823089c70cbc5b4832c81a30344271861c81a30b644ba84d101fa221400384ef08be) (ReplayFast.packedGroup 6 0x42c4080856b0bba24d2080c5d908ee002408040d9807605ec053803f014216e42ec8477173e08bc19b90a3081210f4004861701b2040680582cf024208fc89f40d98bb211dc05080b5038e0cbc094841f07821a0409f84b6814305ec05040a782f617ec21b85d30b72028622b8efd01260d0a01fc03b007e10f419b90b1112d00fe236848d0756225c2178055087208447e2403ba06e00fc0508fa30076225a022c5b90eaa073a01dc0d901423e8c01f803b008a00cc091800b014e3f3421191f1020d029e81b841f0e06029a022c0d901423e8c01f803b206e04040868045083e1774053412984ce09ca022d03705c2016c79f80450b5a256c0e880e906da0e7c463410d81420364080803b0396073c42a82cf0b5a10a4202913f08ed04067d1917311ce253a06cc0a11f4601c401f803b206e036407e810f02d6074c2788183112e0f1419691bf02190366050803f206e414444b80a120a200fc01d80d902d606e206cc1d3014201c4196832f01b213fc0b381830eee2a1450f40d98142414401f803b03720cb482890370dda138c06c83a501d2029e12a83c0814300fc01d9037014e05a437691f1014204a403a882b065a138c06c83a5020104a627891f10dda074c81b87ab065a0cbc27191bf0696060c086c25305c2016c0d640a1807600fc05381d3014210b41338006814305a48f884230dda115401d803f014e40dc0bd8075082202848328129040e09541ce810d0d92473c0c34169807600fc083410da06e1b24137826b10661fb2083c0fd00ea06e2080c0e902d103661d184e2814f40dc884913b215205ac4ba80d91c16085427290d505d2336201fc5fb0c36174c01d81711ee617ec1708ef70fae460481b803f000a383481586ed0c3a196c0838157115612cc14d81a5065a2ea444582548077417c106903702f600ec07e841b0456119c091403b841a40dc20d80a70c62119483585d704ea0104080803b039e3494324800508fe181411390a9035225d2080d037041a2e0c06287c7021a23540cc89030515029e05386b1027e25f2065cb8302020eda053d037041a225c20d8601008a0f0405385af0bbe10445c180c50202235424b8267053a0cb419786871e2e09e2053d0cd0016004c86f81d3206e083420d83ef01962e5417680a684eb175c2314261824a031446a424786ee0a02115c20d000a1494692841120c9089e65082271cf5083602a822a818b2e0c40a86a3091500660c08019149a0312037c32500de00041068356845710e484d4205845645ac0018203040a32d2115c22b190e000c1068dee845708ac6628201195908ae0ff8d048163112c05842298d4a307a113c44f048232ca112c17b164610242dc801308ae2d1210ace0b04ee139467c8e4f03da384a0fcc4af030505960b288aa81f7095407d40cf8a56033c3a484b682cb059414641d782f612820e0c4a9094a14920d5c4ab098d05461268776829f111c23640e58a4a03f205bc69f0b7e169c588406b816e08dc091806b03ae07e419781af012a260404181d509362bfc32787d10526402c2b68439030a1b8c0728c17029d039604a87d102f608dc4ba86211092241c1ad835d01c60e640d586e92306218c3c083b9050e247a05bc1d70d121ddc1fa821506de3cf419d833f012a020c0ea8aff033a123435786ab1f3a1b8c05b81511ed603947f18271038107e60e981d483af09ec0eac095010611b20e0c89d04aa35c46848d59072208946af884d1a8106ee2428d5a835f0f4404a41ab92720704488418da39e063206cce0b01b20ba413b41a9879610c422784e518f9066613386b482b311340ac824119c906260eb82bb0921061e13386b682d3095410340df824604841f8805b01bd05865c1881502c2322c0ac8c8e82c30414339413799b60904766411f895e41a207cc39f02dd036663d8c7921aa31f2065c45708b216e41ff801680bf03440ce405991761e94556403980b2039201ac05f020a0904751402b800a0364015816b03a605a40b080390196063c0128489006a0dba065c0d9217e05ac002802b021e059c43d841512fa265c13386b722ea41ac7e6895e807340f431481f900722b943ce80ca806b00d423383ef23ae16c426c40cba2ea0dfa03ec0350072032a015c16b0056017626784a0805705ac27984fb03a6009402e810f01b242fc0028d25037600ac1f5868522ea0fbc0c191c301f2212431482dd00fa0e0c08f8f2103520f2208fc10f01b242fc0028d2507620f4c0c3862905b903e60dd832d04ce102c419811e805706ec0b584fb004a017408780d9217e0014692800d204e05fc27b818900560cb420f840f18c6090c1db88d5113a03e442c402b805600e40e9813700fa0ec41c18c63030d06262329060830f1b8c4558365089901f617f84d718ca01f209bc17f007234941f482dd05ae0f9c2328247030e0bfc63281371139061e1d8839f06e243020b5c0050a49047e63183b680bb043c06c800509a600d41ea8b1308ce0fbc2d88fcf004a017408f906904f605ba08fc17f02dd01760028d2509ee0d3c1a0817723ae0b7c02e832b1055043e06c90bf000a048c01a83ef0b623f3c1ea810f0242009402b91d720d20bd408f4149949a0f5208fc035056a1092087c4fb228e16b40cf40d981b2025418d8029001a0d54087811f02d6052403287528293)) (q (ReplayFast.packedGroup 6 0x246c17b864b0cae195406a8e5f014a22aa048c02d00120074224803700a602fc19783370da20d0c2a2853916ce1ddc0d380911f8e0c44384830a817f0cec1d48b670eed01fe02984dd1f8a01fc16e82d70baa246c153905a80ff1a3c542832d07460c140d38776807300dc02986d1068614e4347800d09ba3f1400d802d001200742248337000a00e4361825d04c6024403f832d03ba0ab203fc54505ba1754313878d0dbe181c33d82ff05760b1446a807f017d0246048806b12f902ee1908e2680cb02ec2104037805a002400e80d1089100b6004801d00ea0d5407e810f02d600b40298a4d068614fc122849f000d00b603a80fd02d6074c10f8009003a043c0db835502f605cc016807317b60da40d98621006e10bc29f850d04723fcc03285a4806f01d401b81270385007600e80c5888a101c03a809b800a03f200ec09b003a030c062826f0b5617f41d182f2818b05ec3f38477068614e40a780a384721abc30e401d82f617345cf84770fce028c029826f003a43a411c401d80a217342518b9f088e185420e8069003a348c4ba80d50109028e014814f00e5026e04d8217014617347818ac5236621b47e040a38136030c3aa85150145030e33886790625028e10b861f04de0cec097409b805a174c05085b90bee17f413787e71bfa013c169807280f709f45a84055822a235414a88b6807f0224784403b9962138465e401584de0e8c136834d043a3c8453e40098076030c1ed8435041a00fc02a807b0012005407c809b08da048c1d58168813711b40e98076802b00ec1fc80770186083401d803f00aa01ec0048609173218042d983db002a09f406540158076030c01f805500f608340048609002a026c32c812302d1026e15f82431706031412487c6802b00ec0618435007e015400a8aff01a5005601f805502f614cc58080550a6600ec01f807b01860834304809b07fa0f748eb83f90c0210d41ec800901be005425780a281bf037c3bb811d06f203b206fc27b01a71dbc20e40cb8b260cb2061c03b007e015403d80090186126c21e80a68187023485840af884202bc46a8125004602ee0f78e20815f130425c407b8bf610dc8a2847680ab00fc01d8055086e10ec23a4055807e00ec02a83db01160fe4304807a811705ec2dc8457067101ee01d8055041a002420883d907b600fc03d8aff1226089203dc03b020e0154106800917320cb419782a3013610441ec83db007e10d421986df07ba11948e7860507fa01ec00a84af066209ec39384e314fa1ecc1a389b301163f4c31080e880f72e64197809b0822005c77a807b01470cc413d81230eed01ee1968131025a1ecc1724055807600fc02a8083037101561a1843d091900fe004803b08b602ec0658689007e015421c843d0da21f9c077846d011a011c1d5805b818610840f782011c4100fe01f803b020202ec03d800900b60cdc858828b1705016e01f80cb020202ec03d803b03720f6c23786b10ce2185c0af403f819602ec01d817b014602bc02d81b907b20f6c233803f01bd016e01d80cb020202ec0048205065a0cbc1518005086a0cdc03790b1082202bc051817b0242034c239805b21460d4417580ed0d6229f417a846909b1032e05d8009007604cc0868007007602ec004807b020204cc065816984c22e0a099c439087a00a400381e4821b0cdc85880a6820f06bc0cc82670c021b4c31241018076023403b40cd82f6033205dc03b086e17ec0bd80bb019b16e477e86430c31032e1d5846c817710ec21b80a98b9a02ea03dc03b00f602a42fd8649087602ea054c0b50152015436840bb973e11b2054c07b001200ec0bd81b9000a0cdc85880a91dfa029c0d783f7017618042dc86870bc2193437140bb973202f405a80bb03321ddc23d832c8153194c053c0c512f901ee05480bb007605ec106843507b610dc233803f216201ec04dc2d104a101ee1068009007610dc0bd80bb015210d41ed8467007e42c420883d900f6016c1fe85b9044a086c3aa827d0136177425680ea813709ec05e80b50eed01ee106800908de00ec21b817b017602a421a83db08ce00fc85880b5002e42bc03d8537019a032c103407b807610d4236403f83a62fe41fd8b23137d002601d817b00e200241ee889b0136119c054803f03a60fec4df403f8012226c04d8233016a11bc01d80a7007e2bec7918c3d15a20f741ed8435041a01ec0388101008a428c1e0810702f60cb41c9892f0ce20952083c12905b6177424980ea820302d430083fd076e05ec1de8fe504de27041e0409b8012226c01d83db01f20fe41fe809a81f305ec2dc86491061026e004803b014e00fc1ee8435041a01ec85791d7013503663b781008137040c44d8afb15a21bdc61e82c107ba0f640388465118e194c06c8015013612bc0c1827b024603e2080c18b0e9503e6074895b0eed0366791817b002e03641cd839281b305ec06c813102de09ec2a440d9892a04ca004c03b014e00fc00485ad07f20ff443b80d90c62024c02083430a7e116407c81b9005a01b4747870b1a8603841528133118e0c0c0b740f98b5a0fe41fe80d9012610f4091829e81b321dc23b84a3133a00cc440845903a2073c00b82c1162e04cc18180f90659002601d80a1014e00fc038817b0b72176423b8b9f094600242a3822f087a0cdc20490a301b2) (ReplayFast.packedGroup 6 0x24116831f0b9a01ec00b812318c6235444e88710296260200bc00f001207ac0588013065a0cbc15183a3045a1734841831d1f9e45348a2841b02f611a42a4827b000e0052009c01d002e003c00480130036008c0ee81db003200bc15082bd228a0f6c4508039004e25f200dc00f0012006c30181db003200bc00d86c308a2453415e8441114200dc01cc1ff0412044c6f4403780062e7410184831cad00be116875d0409009e15e91451142000c1018c1280470e8c44b81a505aa09b42e985f90fd9004e0098023003a0024013803903ee0292013c007048d004e0118017001e00240f5802f054217348f38013001600dc11b80390ba2091c01380b08073046472b403785462fd4868837b029900be011801d002e003c004822d16b208140178123048e1dd44be82c5041e1204741402f913630f42378233016a02f409f892f0095008e007800903d6114400d8ad708a60cdc79485291f6a023c009822d00c6047a00ec017001e002400e823712fa008c00d8603005e2b5c07590531f6a077c1148142805f003c0048017003a08dc011801b0d86228c15183a303b6097c00c835906f6048418b8776804725f401184810d2e32c2011ccb903fa082c0f88c9319ea0af4653401d801e0024661801d0902332200eccc300361b0c2418c708037225c62881a4802f001c17f801700aa002472b81190012395c00784510036110406185d302b6069200dc15b112d005e17f800f0012091c72b84811cba2b5c8b78fb5112d003e0bd800f003601d46138017167a0c340b6838c8037001c0bd800f077a09ec00b80090556006c1aa816b237e02b40398a4d005e11dc05181c280370aac0bd8403077a02e42238443151e0cb421387ab01423a3c84285ad201d003e0078023007201a400d8017003a1f9c076804d0526199422184eb0b4900760078023003600e400e8017006e1f2c2d24039802e003c011801b003a2cf401b8975184e079c0048039008e110c1ec80fb21661ac4237825b0eed011e00d800f004600740048083089100e601b868908b6067435a852704e6110c7e48e8f112a011c5d180ff00b500de344845b0332099c7e4819d0252149c2218e8f008e016c07f81151745007606280308037003c00b8009006e006c4be8007184e008c22483d902f608bc229806704b611bc09f401b800e005c0bd801b047209f40078037167a008c2218b9f09320d0c04980290d1e01dc123877700fe07245d187ab16a6033a00dc039001e001c0028c27095e00dc00e8077027e006c17a8c27000a05ec3bb825b08d2296c2a4401d801e001c61381e7006e005c0bd8ad71f9203ac205873d003a1eac3bb8f011d1d00e6007800705ea001461384af03ce005c59e8037001205ec46a84b71fc600a434784bd00a22b5c8e580eb08160e9c01c4051882e01440fa81091a8d01466ab84811aa1013604f8342804705ac01140378c3a0314223849b006e111c00b800f00121f9c8418007184e25d40f380fa806f111c06280a8801f05ec0e9800f045d00c630986150199003e00780c503a6005c004817b000a111c03a861d0bb63ad411c815321d21d4c01487e7225600b40a28030805b43940f481091a8e1214722400f805a0cdc01b8017000a01d40738009009a0f442ed804f001e06da027c2b10a6a3ee2026c00700e900de016833700ea12cc003402d83a611b2011c0fd00e9007685984e2802f005c01b821f005a0cbc56e85a4802f008c01b804d0432226c06b821f005a00bc004801d0f56014c039801708860f6c33886b1239e181c0ee82ff009e05bc0718974809f12ac12c404d800e00de011802f0012007403a868f00da37f422183db04de01443388679011a25d401b804d010900de1378975006e01362778706806f042c06e402d804600bc004801d073a00b401f80750d1e01b46fe844307b600dc2ee826f00a2073c33c82310a12011c10080dd13fe233a016c02d007f0504003402d873a008c017800900ea1a3c0368dfd08860f6c01b826f00a219e41188509010a25d2011c009003a00b4224833700ee008a01bc2670da5008e01b802d00120074224833702f6008c5cf847700521f9c36883170d1e09bc1af803909ce42cc11c4039865a0bfc01c8e570906353a01cc11510ea08f2011c037005a002400e8449066e092c01c807f055e02443f3804f011200fc7e284dd075207143d5832d05c6013419f837d059a09b401186ab0da5008e22d8f3901aa16ec419802300ca1cac45d87d50fb63d34341883b1072207c04381ef1c4638b46bf85e9097e02dc0e48d230dde38ba043c0bb1cdd0136004801d005a112401c80370122013c7e287ab065a0b8c3f383430a8a022403f803f038a137400d80050496116c17289350baa189c36f80870bc60aec06a80af004622ec3ea8683014a07bc0ec804d1cdd029671184811c550246004801d005a112401c807f006e00140d9826f01220cb41d182a304d6085c84280a500da1b443a785d50dbe19c433c872101aa04ac5d186f101ea120c68c40a5805a002400e8449066e00e4048832d04de01fc0bd835f111642cc39f8238812300e413781b3006e002400e87ab210a024c2ec80ab0ca61e6433c876f075206d203fc32f032100e600d802d001200742248037000a014c36883430a7200e403f832f046e02fc048833f04e2))) (q (q (ReplayFast.packedGroup 6 0x362168094801701d4006800b0482118466d860d00c2003c6929037111d003e1d684008017003400782410c1a018430485b508c2336c0058f75111d00360068cfb001e02540bd80170032004c6744019801a33ec00b83f320ba099200bc5f70bf6340c2408ce8802b00042d8861a801b003400a8265072a40dc25a8e6a802b003c08280151cf207cc72385fd20b9005604a817b0bf6004e1b18238801b0e5409b8061001a16a486f8d73090a0a3a006c061075a349470a90370019003e26f8213001e004c22783cb19f5004e26f8213001e093c678400fa302074c1d681e102f63e32006c1ed1ca100262da80008007132407240018012003c000800d0032005c0f580b1037a17441ee801d003e03bc22886190542004c5c2841b065a0084013889b00060be4016801505dd00b6196827b074a138c0b1815d02ce07e2013c32d02f63c4c1de80ef01d2257c05e8996803f007c00c8006803f007400b800f0002002405883dd037a174400c800d11aa007c334845105421bc4009832d004238ac65c8e9703da1dbc001889b078e3c8a010c2471e26035200fc8d9003b003c0008009002e06f405885d10032003413e84510c32004c2d980ca802f005c00cc00102f608bc000800d003203f413d877700020064004800f001a00f407e8f0105150066000817b077a003c0008009037a184c05885d10116119c0c685b9239e0f740f5845f001a05ec186819d0dfa1ab4163862f008a40fc1a68347067e0064172801d09c632342f9802d21ca25d405281ed007500760de904d22f6048407d8974803306945748134801b01dc046800d000201dc0e9861d04ce107200bc61d001b003c000800903790006004800f000208b4005833700ee005c005801f00260cbc00c800d02a1005e005801f00260cb419782a3001e000400e8019001a0f6c0bb907510ee0b2c0538487060a42ec1808f890c5a003c000801d002e0e2401087830b6e062a010c76f07861dda00fc08300150076038806e803309ec00780010012002c5d5800502f608e400c801314b60cb41d2847303463f3c0c1401984f605fc00583db001e00040048bab000a0064329889b040a01bc1968331074a3f3c0d140198002003c0bd86b10ce2006444b832d08f6431c23940198d86180c0f1838c801b0344005c001000a003c004816b1a4a00ac0e9800b040a01bc0b0800d0032007411d8ba50a1a06ac1b081210246052406d919e803b075c0b54019800200ac004800f00160014692820500de0584006842302d6074c19383071eca14340ac80f3035605540248429003e0592006c02b02d6001400c832f217600348df801d0ede1be436181210eee01f456183ef03b62b5a00ec19509da067c3bb400d83a614342a182fb00c21b5c0c584ed06fa0e047c983ef090e1b6c323800d14fa088200cc2ff065a00d2005c00100560014692816b001e00240bd820500de002c0b086c30c06473c35b826702420e34196832f21761ddc18082fb02fa3c04126837b03260b0c1f089528017074c0cc86b1065a0cbc8e7846f22ea0e84542812316c20682000c01b004205ac259801b004205ac00281890002003c004800b21d202642fb8af7018241740788265003a0cb417e81848017006c010802720ba17e42fe80051fda002c006904b220a05ac0e981890002003c004801908360694196832f05ca055c81a89b30f6609b47e7816702ea0cc408e829b0906065a013c01b004205ac0e98001001e00240788023067a473c060899d003a0cb4183904d0a19008e0788023020a0e540f98e388047008c64581e9193d008e240889919a90076178803901ee07f444c8c8a8037001c144401784fa41ca000c017003a174c011861d1f6a0af42e48017001e024c013812306861164020800f003600bc0008246805f256c111895f11aa0a0c45240278126008c15e8017004e035400d4027801e048a011c017001e05ec01080c102d61abc25040178c62174c00480230b92187415e8fb512fa11dc19b869d153e005c119807708ee02d400780130002179c449887b022232e2011c5d3000a00840b58d251e3e186c0e98477094626742fb8033153e116428686b32386176c1198a1704ce1dda010c4410061007600780c1088200c423b82bd153e02d400d897d052e21ea00dc97d00820024344801b004200747388e810ba63ed42408e8a8043003c44b861d066e01dc009401d81261764007841b001221dc00e81cd113622e41648795045a18748a28337068614cc0798001065a2acc4fa819b00cd00760048659003a453430e833700ee08d4010818b0ede010a010c3450bcd00763248235001e00241168e6f187a231c24084831d060f042ff826901d611542f3401b8d12006c020800f001218340fd8897045a38a457d889b187a1a4434f8f23118e0084715401b800a01040078009196232dc00d8d25113630f42208653046a196444b86c5003a25f411480218e961cf41dd80d8803700240078cb1045a006c01880f08037006c00ec4811971006e8a68fb5196e38a42e981ed091d005e2a3802109450006003800f00260cbc19683a308360a8c78a8009045a005c23b8a9f049602c415782e308b603540008147117601643ea8683065225f40f68e290d361a3431b811b1c56422c1f1897e802f004c197832d0746003c20d82a31e2a) (ReplayFast.packedGroup 4 0x254068844908de001403540138532004600185a4801b048c00081bd0372142c85885d7077d002e00080970242048c02b8001237611bc04a4003812a000c070400981a213aa002c2990b49000e068800181fa002430e8005001a000475a85db0129000607e80090c3a004c006800b022e0054001802900e6004413386af06aa001400b8413092205ac00c801d1792031c12b832d0dea000200ec0090c3a004c006800b022e0e5c00a4019871e2f2483740158006099c356832f046e003a005c0090c3a000c357800b06e5003600480170c3a0054356800c802b004c09180950012002c05a8a9f004617f400a401382e2002607e802b02d6002c00b8013000e02541338009129e070c00081c11ef9002600480948017025407e800b03820002005c0fd004a006400b81390016026c292800707a2013c0df846720d20dd41a483531719006600b8139004a002c091812120d6001c1e886b1003241a40c08bdb1ef2000200cc00b024641ac00386b107a2048409c80fd098606ac0cf8bdb1c21005e07e81d309a20392005c0fd000a04ea001c0030015003e0d881bb1d4d002e0078007001602541e881848027003c003800b0d6e02540bd864f08060612007c00700be0674264852509660252001c17900be1284001400b833a0344005805d0005)) (q (ReplayFast.packedGroup 3 0x5400783a3000a04841a6825d013a0c547af8095002206f2005c00b091a003c1d1803f000a048406d8123000209b40ee8007012a1ac430a840d031a1fdc10c80b30709002e0ce8015001e0e8c002812100160274136800d0bfa0ed200ac03f065e00fc002812101b6004a007c00f007e00140908a9d065a0254008c19b0349003e00281230002001c35886b5012a034403c4005800e0004008843f00be01a40018267000a003a008c00100d2017c00a80170812001c16382670022063c1c7813d0de602cc0354017812e000200ac001012e01dc0008069002a001a007c00100d608dc1978117001d005635880010006) (ReplayFast.packedGroup 2 0x36000443d800303aa055a001c1d300ee000413d8c18800300040018005000e02540688009033a1aac08180b30b4900160028009800200240034005800a048409180810006002c076809501921692005c00101a200fc002812101b60034009800a801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27127 : (runProg 6 (evenMask 217) (s27127,get4 s27127 0) p27127).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h40 h60 h76 h80 h88 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s27127 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3730,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1002 20),(R (R Z5496 u60 60) u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6530,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z7534,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4751,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1207 20),(R (R Z5861 u60 60) u124 124),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u40 (R u39 Z1983 39) 40),Z6777,(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨(R Z2836 u103 103),(R Z7673 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u40 Z363 40),(R (R Z4931 u12 12) u76 76),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1391,Z6108,Z1391,Z1391⟩,⟨Z2235,Z6877,Z2235,Z2235⟩,(R Z3048 u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1535 93),Z6380,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R Z7227 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1091 u81 81),Z5608,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u40 Z1829 40),Z6580,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2681,(R Z7568 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z276,Z4816,Z276,Z276⟩,⟨(R Z1278 u17 17),Z5976,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u45 Z2084 45),Z6811,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2858,Z7698,Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4964 u12 12) u76 76),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1414,Z6152,Z1414,Z1414⟩,⟨Z2279,Z7029,Z2279,Z2279⟩,Z3195⟩,⟨⟨(R Z772 u80 80),Z5172,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),Z6414,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7333 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3855,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),Z5742,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1858,Z6658,Z1858,Z1858⟩,⟨Z2762,Z7596,Z2762,Z2762⟩⟩,⟨⟨Z295,Z4870,Z295,Z295⟩,⟨Z1335,Z6012,Z1335,Z1335⟩,⟨Z2159,Z6829,Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z7740,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),Z495,Z495⟩,⟨(R u93 Z1487 93),Z6210,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z7092,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3260⟩,⟨⟨(R u20 Z894 20),(R (R Z5232 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1654 u88 88),(R Z6454 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),Z7393,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,Z5800,Z1190,Z1190⟩,⟨(R u40 Z1940 40),Z6718,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2784,(R Z7641 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z343,(R (R Z4908 u12 12) u76 76),Z343,Z343⟩,⟨Z1359,(R Z6056 u88 88),Z1359,Z1359⟩,⟨Z2197,Z6851,Z2197,Z2197⟩,⟨(R Z2994 u124 124),Z7793,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z554,(R (R Z5023 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1503 29),Z6278,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z7138,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3299⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5311 u60 60) u124 124),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1753,(R Z6490 u88 88),Z1753,Z1753⟩,⟨Z2574,(R Z7508 u88 88),Z2574,Z2574⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3737,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z1006 20),(R (R Z5506 u60 60) u124 124),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6544,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z7538,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4765 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1213 20),(R (R Z5870 u60 60) u124 124),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6796,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨Z2840,(R Z7677 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4935 u12 12) u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1396,(R Z6122 u88 88),Z1396,Z1396⟩,⟨Z2239,Z6898,Z2239,Z2239⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z688,(R (R Z5070 u60 60) u124 124),Z688,Z688⟩,⟨(R u29 Z1555 29),Z6388,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z7245,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R (R Z5647 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1833,Z6588,Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R Z7573 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z4825,Z283,Z283⟩,⟨(R u93 Z1293 93),(R Z5984 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6815,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z7702,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4970 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6164,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2305 45),Z7059,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3209⟩,⟨⟨(R u16 Z779 16),(R (R Z5187 u60 60) u124 124),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1593 93),Z6426,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),(R Z7338 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),(R (R Z5751 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1865 u104 104),Z6672,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2770,Z7612,Z2770,Z2770⟩⟩,⟨⟨Z299,Z4875,Z299,Z299⟩,⟨Z1344,Z6020,Z1344,Z1344⟩,⟨Z2175,Z6835,Z2175,Z2175⟩,⟨Z2952,Z7755,Z2952,Z2952⟩⟩,⟨⟨Z505,(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),Z505,Z505⟩,⟨(R u93 Z1491 93),Z6224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z7100,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3266⟩,⟨⟨Z929,Z5245,Z929,Z929⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6466 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z7494,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3595⟩⟩,⟨⟨⟨Z174,(R (R Z4736 u12 12) u76 76),Z174,Z174⟩,⟨Z1194,(R (R Z5811 u60 60) u124 124),Z1194,Z1194⟩,⟨Z1960,Z6726,Z1960,Z1960⟩,⟨(R u39 Z2795 39),(R Z7648 u88 88),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4915 u12 12) u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1369,Z6066,Z1369,Z1369⟩,⟨Z2209,Z6855,Z2209,Z2209⟩,⟨Z2999,Z7831,Z2999,Z2999⟩⟩,⟨⟨Z558,(R (R Z5037 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1507 29),Z6352,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z7152,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3306⟩,⟨⟨(R u20 Z990 20),Z5432,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1759 u97 97),Z6498,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2578 49),Z7512,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1010 20),Z5538,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1821,Z6552,Z1821,Z1821⟩,⟨(R Z2649 u60 60),Z7553,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z261,Z4782,Z261,Z261⟩,⟨Z1217,Z5939,Z1217,Z1217⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6801,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨(R u40 Z2846 40),(R Z7681 u88 88),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u40 (R u16 Z371 16) 40),(R (R Z4955 u12 12) u76 76),(R u40 (R u16 Z371 16) 40),(R u40 (R u16 Z371 16) 40)⟩,⟨Z1406,Z6130,Z1406,Z1406⟩,⟨Z2243,Z6950,Z2243,Z2243⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z720 u80 80),Z5100,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1565 29),Z6398,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z7285,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1120,Z5657,Z1120,Z1120⟩,⟨(R u40 Z1837 40),Z6600,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2734,(R Z7577 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z287,Z4850,Z287,Z287⟩,⟨Z1317,Z5992,Z1317,Z1317⟩,⟨Z2136,(R Z6820 u88 88),Z2136,Z2136⟩,⟨(R (R Z2889 u88 88) u104 104),Z7719,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z6184,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z7083 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3233⟩,⟨⟨(R u16 Z786 16),Z5210,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u16 Z1616 16),Z6434,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2508 113),Z7351,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,Z5760,Z1158,Z1158⟩,⟨(R Z1869 u104 104),Z6682,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2775,Z7622,Z2775,Z2775⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4895 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1348,Z6028,Z1348,Z1348⟩,⟨Z2182,Z6842,Z2182,Z2182⟩,⟨Z2978,Z7776,Z2978,Z2978⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5006 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),Z6242,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R Z7109 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3273⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5274 u60 60) u124 124),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1734 u33 33),(R Z6474 u88 88),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2551 113),Z7498,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3619⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4740 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1198 u88 88),(R (R Z5815 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1970,Z6737,Z1970,Z1970⟩,⟨Z2817,(R Z7655 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4919 u12 12) u76 76),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1380,Z6078,Z1380,Z1380⟩,⟨Z2217,Z6868,Z2217,Z2217⟩,⟨(R Z3023 u60 60),Z7836,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5042 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),Z6360,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7160,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u20 Z994 20),Z5464,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1763 u97 97),Z6510,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2588 49),Z7517,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u93 Z1076 93),Z5555,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1825 40),Z6564,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7559,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z270,Z4803,Z270,Z270⟩,⟨Z1221,Z5960,Z1221,Z1221⟩,⟨(R u40 (R u39 Z2039 39) 40),(R Z6806 u88 88),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨(R u40 Z2852 40),Z7688,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4960 u12 12) u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1410,Z6144,Z1410,Z1410⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6973 u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3180⟩,⟨⟨Z750,Z5148,Z750,Z750⟩,⟨(R u29 Z1569 29),Z6406,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2482 u104 104),Z7314,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1138,(R (R Z5702 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1848,Z6644,Z1848,Z1848⟩,⟨Z2750,Z7588,Z2750,Z2750⟩⟩,⟨⟨Z291,Z4858,Z291,Z291⟩,⟨Z1327,Z6004,Z1327,Z1327⟩,⟨Z2151,(R Z6825 u88 88),Z2151,Z2151⟩,⟨Z2893,Z7735,Z2893,Z2893⟩⟩,⟨⟨Z478,(R (R Z4980 u12 12) u76 76),Z478,Z478⟩,⟨(R u29 Z1483 29),Z6192,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z7088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩,⟨⟨(R u16 Z793 16),Z5220,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1628,Z6446,Z1628,Z1628⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7381,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,(R (R Z5787 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u109 Z1906 109),Z6696,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2780,(R Z7637 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z331,(R (R Z4902 u60 60) u124 124),Z331,Z331⟩,⟨Z1355,Z6048,Z1355,Z1355⟩,⟨Z2186,Z6846,Z2186,Z2186⟩,⟨Z2990,Z7784,Z2990,Z2990⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z5010 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1499 93),Z6258,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),(R Z7115 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3280⟩,⟨⟨(R Z962 u17 17),(R (R Z5295 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1749,(R Z6482 u88 88),Z1749,Z1749⟩,⟨(R u113 Z2555 113),(R Z7503 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩,⟨⟨⟨Z194,(R (R Z4747 u12 12) u76 76),Z194,Z194⟩,⟨Z1203,(R (R Z5847 u60 60) u124 124),Z1203,Z1203⟩,⟨(R Z1974 u104 104),Z6769,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2828,(R Z7659 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z359,(R (R Z4924 u12 12) u76 76),Z359,Z359⟩,⟨Z1386,Z6086,Z1386,Z1386⟩,⟨Z2223,Z6872,Z2223,Z2223⟩,⟨Z3044,Z7848,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),Z6368,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),Z7169,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3320⟩,⟨⟨(R u20 Z998 20),(R (R Z5478 u60 60) u124 124),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1799,Z6518,Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z7526,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3732,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1003 20),(R (R Z5500 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6532,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z7535,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4754,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1208 20),(R (R Z5866 u60 60) u124 124),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6793,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨(R Z2837 u103 103),(R Z7674 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4932 u12 12) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1392,Z6114,Z1392,Z1392⟩,⟨Z2236,Z6880,Z2236,Z2236⟩,(R Z3049 u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5056 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1536 93),Z6382,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2411 109),(R Z7232 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5621,Z1095,Z1095⟩,⟨(R u40 Z1830 40),Z6582,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2682 49),(R Z7569 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,Z4821,Z277,Z277⟩,⟨(R u93 Z1281 93),Z5978,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6812,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u40 Z2859 40),Z7699,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4967 u12 12) u76 76),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1418 20),Z6154,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2291 u76 76) u124 124),Z7039,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3205⟩,⟨⟨(R Z773 u80 80),(R (R Z5175 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z6416,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z7334 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3856,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),(R (R Z5744 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1859,Z6660,Z1859,Z1859⟩,⟨Z2763,Z7599,Z2763,Z2763⟩⟩,⟨⟨Z296,Z4872,Z296,Z296⟩,⟨Z1336,Z6014,Z1336,Z1336⟩,⟨Z2164,Z6830,Z2164,Z2164⟩,⟨(R u113 Z2934 113),Z7748,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z502,(R (R Z4989 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1488 93),Z6212,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z7093,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3261⟩,⟨⟨(R Z908 u17 17),Z5233,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1655 u80 80),(R Z6456 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2527 49),(R Z7489 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨Z1191,Z5801,Z1191,Z1191⟩,⟨Z1943,(R Z6719 u88 88),Z1943,Z1943⟩,⟨Z2785,(R Z7643 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z347,(R (R Z4909 u12 12) u76 76),Z347,Z347⟩,⟨Z1360,Z6058,Z1360,Z1360⟩,⟨Z2198,Z6852,Z2198,Z2198⟩,⟨(R Z2995 u124 124),Z7821,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z555,(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),Z555,Z555⟩,⟨(R u29 Z1504 29),Z6284,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z7139,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3300⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5420,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1755,(R Z6492 u88 88),Z1755,Z1755⟩,⟨Z2575,(R Z7509 u88 88),Z2575,Z2575⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1007 20),(R (R Z5507 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1818,Z6546,Z1818,Z1818⟩,⟨Z2626,Z7546,Z2626,Z2626⟩⟩,⟨⟨Z244,Z4770,Z244,Z244⟩,⟨(R u20 Z1214 20),Z5871,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6797,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨Z2841,(R Z7678 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u40 (R u16 Z368 16) 40),(R (R Z4952 u12 12) u76 76),(R u40 (R u16 Z368 16) 40),(R u40 (R u16 Z368 16) 40)⟩,⟨Z1400,(R Z6124 u88 88),Z1400,Z1400⟩,⟨Z2240,(R Z6947 u88 88),Z2240,Z2240⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z696,Z5089,Z696,Z696⟩,⟨(R u29 Z1556 29),Z6392,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z7248,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z5650 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1834,Z6590,Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R Z7574 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z284,(R (R Z4835 u60 60) u124 124),Z284,Z284⟩,⟨(R u93 Z1299 93),Z5986,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z6817,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,Z7703,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4972 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6178,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2312 45),Z7061,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨(R u16 Z780 16),(R (R Z5190 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1594 93),Z6428,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7341 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z5754,Z1148,Z1148⟩,⟨(R Z1866 u104 104),Z6674,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2772,Z7614,Z2772,Z2772⟩⟩,⟨⟨Z300,(R (R Z4886 u60 60) u124 124),Z300,Z300⟩,⟨Z1345,Z6022,Z1345,Z1345⟩,⟨Z2176,Z6837,Z2176,Z2176⟩,⟨Z2965,Z7757,Z2965,Z2965⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5000 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1492 93),Z6232,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z7101,Z2329,Z2329⟩,Z3267⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5254,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1712,(R Z6468 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z7495,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3596⟩⟩,⟨⟨⟨Z180,(R (R Z4737 u12 12) u76 76),Z180,Z180⟩,⟨(R Z1195 u88 88),Z5812,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,Z6734,Z1967,Z1967⟩,⟨Z2796,(R Z7651 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4916 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1370,Z6068,Z1370,Z1370⟩,⟨Z2210,Z6863,Z2210,Z2210⟩,⟨Z3018,Z7832,Z3018,Z3018⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5038 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1508 29),(R Z6354 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z7154,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3310⟩,⟨⟨(R u20 Z991 20),(R (R Z5440 u60 60) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1760 u97 97),Z6500,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2579 49),Z7513,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z5539 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1822,Z6554,Z1822,Z1822⟩,⟨Z2660,Z7555,Z2660,Z2660⟩⟩,⟨⟨Z262,Z4783,Z262,Z262⟩,⟨(R u20 Z1218 20),Z5954,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u40 (R u39 Z2036 39) 40),Z6802,(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨Z2847,(R Z7682 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u40 Z372 40),(R (R Z4956 u12 12) u76 76),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1407,Z6132,Z1407,Z1407⟩,⟨Z2247,Z6953,Z2247,Z2247⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z721 u80 80),(R (R Z5124 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1566 29),Z6400,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u40 (R u16 Z2455 16) 40),(R Z7308 u88 88),(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R (R Z5669 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1838,Z6630,Z1838,Z1838⟩,⟨Z2742,Z7578,Z2742,Z2742⟩⟩,⟨⟨Z288,Z4854,Z288,Z288⟩,⟨Z1321,Z5994,Z1321,Z1321⟩,⟨Z2145,(R Z6822 u88 88),Z2145,Z2145⟩,⟨(R (R Z2890 u88 88) u104 104),Z7723,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z455,(R (R Z4977 u12 12) u76 76),Z455,Z455⟩,⟨(R u29 Z1474 29),(R Z6186 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z7084,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3234⟩,⟨⟨(R u16 Z787 16),Z5211,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1623 16),Z6436,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),Z7363,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,Z5768,Z1160,Z1160⟩,⟨(R Z1870 u104 104),Z6684,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2776,Z7625,Z2776,Z2776⟩⟩,⟨⟨Z321,Z4897,Z321,Z321⟩,⟨Z1349,Z6030,Z1349,Z1349⟩,⟨Z2183,Z6843,Z2183,Z2183⟩,⟨Z2979,Z7777,Z2979,Z2979⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z5007 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1496 93),(R Z6246 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R Z7111 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3274⟩,⟨⟨(R Z934 u81 81),Z5280,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1735 u33 33),(R Z6476 u88 88),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2552 113),Z7500,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4744 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1199 u88 88),Z5816,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1971 u104 104),Z6742,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2818,(R Z7656 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z356,(R (R Z4920 u12 12) u76 76),Z356,Z356⟩,⟨Z1383,Z6080,Z1383,Z1383⟩,⟨Z2219,Z6869,Z2219,Z2219⟩,⟨Z3038,Z7839,Z3038,Z3038⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5043 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1528 93),Z6362,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z7162,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3317⟩,⟨⟨(R u20 Z995 20),(R (R Z5470 u60 60) u124 124),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z7522,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1077 93),Z5568,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z6568,Z1826,Z1826⟩,⟨(R (R Z2678 u84 84) u124 124),Z7561,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z271,Z4804,Z271,Z271⟩,⟨Z1225,Z5962,Z1225,Z1225⟩,⟨(R u40 (R u39 Z2040 39) 40),Z6807,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,⟨(R u40 Z2854 40),Z7691,(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4961 u12 12) u76 76),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1411,Z6146,Z1411,Z1411⟩,⟨Z2269,Z6987,Z2269,Z2269⟩,Z3181⟩,⟨⟨Z767,(R (R Z5154 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1580 93),Z6408,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7320 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3850,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,(R (R Z5722 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1852,Z6652,Z1852,Z1852⟩,⟨Z2754,Z7591,Z2754,Z2754⟩⟩,⟨⟨Z292,Z4859,Z292,Z292⟩,⟨Z1328,Z6006,Z1328,Z1328⟩,⟨Z2152,(R Z6826 u88 88),Z2152,Z2152⟩,⟨(R u49 Z2895 49),Z7736,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4984 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1484 93),Z6194,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z7089,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3245⟩,⟨⟨(R u16 Z797 16),Z5224,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1639,Z6448,Z1639,Z1639⟩,⟨Z2522,Z7383,Z2522,Z2522⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1174,Z5797,Z1174,Z1174⟩,⟨Z1924,Z6708,Z1924,Z1924⟩,⟨Z2781,(R Z7638 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z332,(R (R Z4904 u12 12) u76 76),Z332,Z332⟩,⟨Z1356,Z6050,Z1356,Z1356⟩,⟨Z2187,Z6847,Z2187,Z2187⟩,⟨Z2991,Z7785,Z2991,Z2991⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5015 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1500,Z6260,Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z7119,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3293⟩,⟨⟨Z979,(R (R Z5304 u60 60) u124 124),Z979,Z979⟩,⟨Z1750,(R Z6484 u88 88),Z1750,Z1750⟩,⟨(R u113 Z2556 113),(R Z7505 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1204,(R (R Z5854 u60 60) u124 124),Z1204,Z1204⟩,⟨Z1975,Z6772,Z1975,Z1975⟩,⟨Z2831,(R Z7667 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4926 u12 12) u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1388,Z6088,Z1388,Z1388⟩,⟨Z2224,Z6873,Z2224,Z2224⟩,Z3045⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5049 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),Z6374,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7203 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3328⟩,⟨⟨(R u20 Z999 20),Z5480,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1800,Z6520,Z1800,Z1800⟩,⟨(R u113 Z2604 113),Z7527,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z1004 20),(R (R Z5503 u60 60) u124 124),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6534,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z7536,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4757,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1210,(R (R Z5867 u60 60) u124 124),Z1210,Z1210⟩,⟨(R u40 (R u39 Z1987 39) 40),(R Z6794 u88 88),(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨(R Z2838 u103 103),(R Z7675 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z365,(R (R Z4933 u12 12) u76 76),Z365,Z365⟩,⟨Z1394,Z6118,Z1394,Z1394⟩,⟨Z2237,(R Z6889 u88 88),Z2237,Z2237⟩,(R Z3050 u124 124)⟩,⟨⟨Z671,Z5062,Z671,Z671⟩,⟨Z1552,Z6384,Z1552,Z1552⟩,⟨(R u109 Z2412 109),Z7239,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R (R Z5635 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u40 Z1831 40),Z6584,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2708 113),(R Z7571 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z281,(R (R Z4823 u60 60) u124 124),Z281,Z281⟩,⟨(R u93 Z1286 93),Z5980,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6813,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2860 40),Z7700,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z406,(R (R Z4968 u12 12) u76 76),Z406,Z406⟩,⟨(R u20 Z1424 20),Z6156,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2292 u76 76) u124 124),Z7054,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3207⟩,⟨⟨(R Z774 u80 80),(R (R Z5180 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),Z6422,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),(R Z7336 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u88 88),(R (R Z5747 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,Z6664,Z1860,Z1860⟩,⟨Z2764,Z7601,Z2764,Z2764⟩⟩,⟨⟨Z297,(R (R Z4873 u60 60) u124 124),Z297,Z297⟩,⟨Z1337,Z6016,Z1337,Z1337⟩,⟨Z2166,Z6833,Z2166,Z2166⟩,⟨Z2942,Z7753,Z2942,Z2942⟩⟩,⟨⟨Z503,(R (R Z4990 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1489 93),Z6218,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z7095 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3263⟩,⟨⟨Z926,Z5234,Z926,Z926⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6458 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z7490,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩⟩,⟨⟨⟨Z141,(R (R Z4733 u12 12) u76 76),Z141,Z141⟩,⟨Z1192,(R (R Z5804 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1956,Z6720,Z1956,Z1956⟩,⟨Z2786,(R Z7645 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4910 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1362,Z6062,Z1362,Z1362⟩,⟨Z2199,Z6853,Z2199,Z2199⟩,⟨(R Z2996 u124 124),Z7822,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z556,(R (R Z5027 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1505 29),Z6292,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z7141,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3304⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z5422,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1756,Z6494,Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R Z7510 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1008 20),Z5508,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u40 Z1819 40),Z6548,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2628,Z7548,Z2628,Z2628⟩⟩,⟨⟨Z247,Z4773,Z247,Z247⟩,⟨Z1215,(R (R Z5872 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u40 (R u39 Z2033 39) 40),Z6799,(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨(R u40 Z2843 40),(R Z7679 u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z4953 u12 12) u76 76),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1403,Z6126,Z1403,Z1403⟩,⟨Z2241,Z6948,Z2241,Z2241⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z718 u80 80),Z5093,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1557 29),Z6394,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z7251,Z2435,Z2435⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1117,(R (R Z5651 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u40 Z1835 40),Z6592,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2720 113),(R Z7575 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z285,Z4844,Z285,Z285⟩,⟨(R Z1304 u81 81),Z5988,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2128 109),(R Z6818 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2871,Z7716,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4973 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6180,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z7066,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3216⟩,⟨⟨(R u16 Z781 16),(R (R Z5191 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1595 93),Z6430,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z7344,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,Z5757,Z1154,Z1154⟩,⟨(R Z1867 u104 104),Z6676,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2773,Z7618,Z2773,Z2773⟩⟩,⟨⟨(R u39 Z309 39),Z4889,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1346,Z6024,Z1346,Z1346⟩,⟨Z2177,Z6839,Z2177,Z2177⟩,⟨(R Z2967 u60 60),Z7758,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5001 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1493 93),Z6238,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z7103,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3268⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5256,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1723,(R Z6470 u88 88),Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z7496,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4738 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1196 u88 88),Z5813,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,Z6735,Z1968,Z1968⟩,⟨(R u39 Z2797 39),(R Z7653 u88 88),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4917 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1374,Z6074,Z1374,Z1374⟩,⟨Z2212,Z6864,Z2212,Z2212⟩,⟨(R Z3020 u60 60),Z7833,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z560 u76 76),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1509 29),(R Z6356 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z7156,Z2382,Z2382⟩,(R Z3311 u124 124)⟩,⟨⟨(R u20 Z992 20),Z5442,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1761 u97 97),Z6506,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2586 49),Z7515,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z5544,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1823 40),Z6556,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2666,Z7556,Z2666,Z2666⟩⟩,⟨⟨Z267,Z4799,Z267,Z267⟩,⟨(R u20 Z1219 20),Z5956,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u40 (R u39 Z2037 39) 40),Z6803,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨(R u40 Z2848 40),(R Z7683 u88 88),(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨(R u40 (R u16 Z373 16) 40),(R (R Z4957 u12 12) u76 76),(R u40 (R u16 Z373 16) 40),(R u40 (R u16 Z373 16) 40)⟩,⟨Z1408,Z6134,Z1408,Z1408⟩,⟨(R (R Z2266 u12 12) u60 60),Z6965,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3158⟩,⟨⟨Z722,Z5144,Z722,Z722⟩,⟨(R u29 Z1567 29),(R Z6402 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2467,Z7309,Z2467,Z2467⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,(R (R Z5677 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1846,Z6632,Z1846,Z1846⟩,⟨Z2748,Z7579,Z2748,Z2748⟩⟩,⟨⟨Z289,Z4855,Z289,Z289⟩,⟨Z1322,Z5996,Z1322,Z1322⟩,⟨Z2146,(R Z6823 u88 88),Z2146,Z2146⟩,⟨(R (R Z2891 u88 88) u104 104),Z7725,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z459,(R (R Z4978 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1477 29),(R Z6188 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z7085,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3235⟩,⟨⟨(R u16 Z791 16),Z5213,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1624,Z6440,Z1624,Z1624⟩,⟨(R u113 Z2512 113),Z7364,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R (R Z5776 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6690,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2777,(R Z7633 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z328,(R (R Z4898 u60 60) u124 124),Z328,Z328⟩,⟨Z1353,Z6032,Z1353,Z1353⟩,⟨Z2184,Z6844,Z2184,Z2184⟩,⟨Z2982,Z7781,Z2982,Z2982⟩⟩,⟨⟨Z512,(R (R Z5008 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1497 93),(R Z6248 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),(R Z7112 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3278⟩,⟨⟨Z936,(R (R Z5282 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1736 u33 33),(R Z6478 u88 88),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2553 113),(R Z7501 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4745 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1200,Z5839,Z1200,Z1200⟩,⟨(R Z1972 u104 104),Z6743,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2820,(R Z7657 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4922 u12 12) u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1384,Z6082,Z1384,Z1384⟩,⟨Z2220,Z6870,Z2220,Z2220⟩,⟨Z3041,Z7844,Z3041,Z3041⟩⟩,⟨⟨Z564,(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),Z564,Z564⟩,⟨(R u93 Z1529 93),Z6364,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7165,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3318⟩,⟨⟨(R u20 Z996 20),Z5475,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u39 Z1770 39),Z6514,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2591 49),Z7524,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z6576,Z1827,Z1827⟩,⟨(R (R Z2679 u84 84) u124 124),Z7563,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z273,(R (R Z4810 u60 60) u124 124),Z273,Z273⟩,⟨Z1254,Z5966,Z1254,Z1254⟩,⟨(R u40 Z2049 40),Z6808,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2856 40),Z7693,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4962 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1412,Z6148,Z1412,Z1412⟩,⟨Z2270,Z6990,Z2270,Z2270⟩,Z3182⟩,⟨⟨Z768,Z5158,Z768,Z768⟩,⟨(R u93 Z1581 93),Z6410,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2484 u80 80),Z7326,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3852,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R (R Z5735 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1853,Z6654,Z1853,Z1853⟩,⟨Z2755,Z7592,Z2755,Z2755⟩⟩,⟨⟨Z293,(R (R Z4865 u60 60) u124 124),Z293,Z293⟩,⟨Z1330,Z6008,Z1330,Z1330⟩,⟨Z2154,(R Z6827 u88 88),Z2154,Z2154⟩,⟨(R u113 Z2921 113),Z7738,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z491,(R (R Z4985 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1485 93),Z6198,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z7090,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3246⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z5225,(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨Z1645,(R Z6450 u88 88),Z1645,Z1645⟩,⟨(R u49 Z2523 49),Z7386,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z5798,Z1186,Z1186⟩,⟨(R u40 Z1936 40),Z6712,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2782,(R Z7639 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z334,(R (R Z4906 u12 12) u76 76),Z334,Z334⟩,⟨Z1357,Z6052,Z1357,Z1357⟩,⟨Z2188,Z6849,Z2188,Z2188⟩,⟨Z2992,Z7786,Z2992,Z2992⟩⟩,⟨⟨Z550,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),Z550,Z550⟩,⟨(R u29 Z1501 29),Z6270,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z7124,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3294⟩,⟨⟨Z980,(R (R Z5307 u60 60) u124 124),Z980,Z980⟩,⟨Z1751,(R Z6486 u88 88),Z1751,Z1751⟩,⟨(R u113 Z2557 113),(R Z7506 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4749 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1205,(R (R Z5857 u60 60) u124 124),Z1205,Z1205⟩,⟨(R Z1976 u104 104),Z6773,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2834 u103 103),(R Z7669 u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4927 u12 12) u76 76),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1389,Z6092,Z1389,Z1389⟩,⟨Z2225,Z6874,Z2225,Z2225⟩,(R Z3046 u124 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1533 93),Z6376,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7206,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3333⟩,⟨⟨(R u20 Z1000 20),(R (R Z5491 u60 60) u124 124),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1801,Z6522,Z1801,Z1801⟩,⟨(R u113 Z2605 113),Z7532,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1005 20),Z5505,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1815 u97 97),Z6536,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),Z7537,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1212 20),(R (R Z5869 u60 60) u124 124),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1996 39),Z6795,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2839 u103 103),(R Z7676 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1395,Z6120,Z1395,Z1395⟩,⟨Z2238,Z6896,Z2238,Z2238⟩,Z3051⟩,⟨⟨(R u16 Z682 16),Z5069,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1554 29),Z6386,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z7242,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5644 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1832,Z6586,Z1832,Z1832⟩,⟨(R u113 Z2713 113),(R Z7572 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z282,Z4824,Z282,Z282⟩,⟨(R u93 Z1287 93),(R Z5982 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6814,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2862,Z7701,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4969 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,Z6160,Z1440,Z1440⟩,⟨(R (R Z2293 u76 76) u124 124),Z7057,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3208⟩,⟨⟨Z776,(R (R Z5184 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1592 93),Z6424,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2496 49),(R Z7337 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1146,(R (R Z5750 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1864,Z6668,Z1864,Z1864⟩,⟨Z2768,Z7604,Z2768,Z2768⟩⟩,⟨⟨Z298,Z4874,Z298,Z298⟩,⟨Z1343,Z6018,Z1343,Z1343⟩,⟨Z2171,Z6834,Z2171,Z2171⟩,⟨Z2946,Z7754,Z2946,Z2946⟩⟩,⟨⟨Z504,(R (R Z4996 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1490 93),Z6222,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z7098,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3264⟩,⟨⟨Z927,(R (R Z5244 u60 60) u124 124),Z927,Z927⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6460 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z7492,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3591⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4734 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1193,(R (R Z5808 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1957,Z6725,Z1957,Z1957⟩,⟨Z2787,(R Z7646 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4914 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1368,Z6064,Z1368,Z1368⟩,⟨Z2205,Z6854,Z2205,Z2205⟩,⟨(R Z2998 u124 124),Z7825,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z557,(R (R Z5036 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1506 29),Z6350,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z7143,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3305⟩,⟨⟨(R Z988 u81 81),(R (R Z5428 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1757,Z6496,Z1757,Z1757⟩,⟨(R u49 Z2577 49),(R Z7511 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1009 20),Z5526,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1820,Z6550,Z1820,Z1820⟩,⟨(R u20 Z2647 20),Z7552,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z255,Z4779,Z255,Z255⟩,⟨Z1216,Z5919,Z1216,Z1216⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6800,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨Z2844,(R Z7680 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4954 u12 12) u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1404,Z6128,Z1404,Z1404⟩,⟨Z2242,Z6949,Z2242,Z2242⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z719 u80 80),(R (R Z5099 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1564 29),Z6396,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u40 Z2452 40),Z7259,(R u40 Z2452 40),(R u40 Z2452 40)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,Z5652,Z1119,Z1119⟩,⟨(R u40 Z1836 40),Z6596,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2731,(R Z7576 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z286,(R (R Z4846 u60 60) u124 124),Z286,Z286⟩,⟨Z1307,Z5990,Z1307,Z1307⟩,⟨(R Z2133 u97 97),(R Z6819 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2877,Z7718,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4974 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6182,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z7082,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3232⟩,⟨⟨(R u16 Z785 16),Z5208,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1606,Z6432,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z7346,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,(R (R Z5758 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1868,Z6680,Z1868,Z1868⟩,⟨Z2774,Z7621,Z2774,Z2774⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4891 u60 60) u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1347,Z6026,Z1347,Z1347⟩,⟨Z2178,Z6841,Z2178,Z2178⟩,⟨(R Z2970 u60 60),Z7761,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z5005 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1494 93),Z6240,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R Z7107 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3272⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5264,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1733 u33 33),(R Z6472 u88 88),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2550 113),Z7497,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3614⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4739 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1197 u88 88),(R (R Z5814 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(R Z6736 u88 88),Z1969,Z1969⟩,⟨(R u39 Z2807 39),(R Z7654 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z353,(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),Z353,Z353⟩,⟨Z1375,Z6076,Z1375,Z1375⟩,⟨Z2214,Z6867,Z2214,Z2214⟩,⟨(R Z3021 u60 60),Z7835,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5040 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1510 29),Z6358,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),Z7157,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u20 Z993 20),(R (R Z5461 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1762 u97 97),Z6508,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2587 49),Z7516,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3769,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u93 Z1070 93),Z5552,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1824 40),Z6560,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2675 u124 124),Z7557,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z269,Z4802,Z269,Z269⟩,⟨(R u20 Z1220 20),Z5958,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u40 (R u39 Z2038 39) 40),Z6805,(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨(R u40 Z2850 40),(R Z7684 u88 88),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z380,(R (R Z4959 u12 12) u76 76),Z380,Z380⟩,⟨Z1409,Z6136,Z1409,Z1409⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6971 u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3169⟩,⟨⟨(R u16 Z729 16),(R (R Z5145 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1568 29),(R Z6404 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2473,Z7311,Z2473,Z2473⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3843,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1131,(R (R Z5695 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1847,Z6640,Z1847,Z1847⟩,⟨Z2749,Z7582,Z2749,Z2749⟩⟩,⟨⟨Z290,(R (R Z4856 u60 60) u124 124),Z290,Z290⟩,⟨Z1323,Z6002,Z1323,Z1323⟩,⟨Z2150,(R Z6824 u88 88),Z2150,Z2150⟩,⟨(R (R Z2892 u88 88) u104 104),Z7734,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z466,(R (R Z4979 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1481 29),Z6190,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2318 109),Z7086,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3237⟩,⟨⟨(R u16 Z792 16),(R (R Z5219 u60 60) u124 124),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u16 Z1626 16),Z6444,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2515 113),Z7377,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1170,(R (R Z5786 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u109 Z1905 109),Z6692,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R Z7634 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z329,(R (R Z4901 u60 60) u124 124),Z329,Z329⟩,⟨Z1354,Z6046,Z1354,Z1354⟩,⟨Z2185,Z6845,Z2185,Z2185⟩,⟨Z2989,Z7782,Z2989,Z2989⟩⟩,⟨⟨Z531,(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),Z531,Z531⟩,⟨(R u93 Z1498 93),Z6256,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),(R Z7114 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3279⟩,⟨⟨(R u20 Z941 20),Z5283,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1737 u33 33),(R Z6480 u88 88),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2554 113),(R Z7502 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4746 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u20 Z1202 20),(R (R Z5844 u60 60) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1973 u104 104),Z6759,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2822,(R Z7658 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4923 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1385,Z6084,Z1385,Z1385⟩,⟨Z2222,Z6871,Z2222,Z2222⟩,⟨Z3043,Z7846,Z3043,Z3043⟩⟩,⟨⟨Z618,(R (R Z5045 u12 12) u76 76),Z618,Z618⟩,⟨(R u93 Z1530 93),Z6366,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),Z7168,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3319⟩,⟨⟨(R u20 Z997 20),Z5477,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1789 u33 33),Z6516,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2602 113),Z7525,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3794,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z6578,Z1828,Z1828⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7567 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z275,Z4815,Z275,Z275⟩,⟨(R u29 Z1255 29),Z5974,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 Z2056 40),Z6809,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u40 Z2857 40),Z7695,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1413,Z6150,Z1413,Z1413⟩,⟨Z2273,Z7004,Z2273,Z2273⟩,Z3183⟩,⟨⟨(R Z771 u80 80),(R (R Z5162 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z6412,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7332 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1142 u88 88),(R (R Z5740 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,Z6656,Z1854,Z1854⟩,⟨Z2757,Z7593,Z2757,Z2757⟩⟩,⟨⟨Z294,Z4869,Z294,Z294⟩,⟨Z1333,Z6010,Z1333,Z1333⟩,⟨Z2156,(R Z6828 u88 88),Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z7739,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z492,(R (R Z4986 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1486 93),Z6208,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z7091,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3254⟩,⟨⟨Z883,Z5231,Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6452 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z7390,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,(R (R Z5799 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u40 Z1937 40),Z6713,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2783,(R Z7640 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z340,(R (R Z4907 u12 12) u76 76),Z340,Z340⟩,⟨Z1358,(R Z6054 u88 88),Z1358,Z1358⟩,⟨Z2189,Z6850,Z2189,Z2189⟩,⟨(R Z2993 u124 124),Z7789,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z551,(R (R Z5022 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1502 29),Z6272,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z7134,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3298⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5310 u60 60) u124 124),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1752,(R Z6488 u88 88),Z1752,Z1752⟩,⟨(R u113 Z2558 113),(R Z7507 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4750 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1206 20),(R (R Z5860 u60 60) u124 124),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u40 (R u39 Z1978 39) 40),Z6774,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨Z2835,(R Z7671 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u40 (R u16 Z362 16) 40),(R (R Z4930 u12 12) u76 76),(R u40 (R u16 Z362 16) 40),(R u40 (R u16 Z362 16) 40)⟩,⟨Z1390,Z6106,Z1390,Z1390⟩,⟨Z2230,Z6876,Z2230,Z2230⟩,(R Z3047 u124 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z6378,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),(R Z7215 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3335⟩,⟨⟨(R u20 Z1001 20),Z5495,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1811,Z6524,Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z7533,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27127 ok27127)
