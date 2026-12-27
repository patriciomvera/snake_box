import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s40813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023611969) (lf 137999715794980) (lf 57349)) (node (lf 319523) (lf 10603749406) (lf 1098969576328790054) (lf 319523)) (node (lf 8523358271) (lf 6715425576528734748700) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 9371864822732938641460) (lf 16980353237) (lf 16980353237))) (node (node (lf 145140366778372) (lf 3227941) (lf 1130531063107223622) (lf 145140366778372)) (node (lf 11745452171) (lf 918839882200670272) (lf 9076897081329353392216) (lf 11745452171)) (node (lf 57729796874311) (lf 7527082316872943042590) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852630117) (lf 9298122889031309770816) (lf 7852630117) (lf 7852630117))) (node (node (lf 96217938927759) (lf 3440975) (lf 8707502788712033533960) (lf 96217938927759)) (node (lf 12148170899) (lf 85771571281948) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 109962437705800) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726093) (lf 698139315229851656) (lf 15906726093) (lf 15906726093))) (node (node (lf 14429642887) (lf 3506557) (lf 7969885230639977381902) (lf 14429642887)) (node (lf 1405158271937331252) (lf 954868683783176256) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9076798002144061571270) (lf 117659287601196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298262528114529304756) (lf 137998239137806) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 729663413244969092) (lf 3187075) (lf 137999850012710) (lf 729663413244969092)) (node (lf 125905424130181) (lf 864785690951942188) (lf 1062968266563715120) (lf 125905424130181)) (node (lf 17114325151) (lf 9371765730346996776988) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 7379562420672666271798) (lf 8523603999) (lf 8523603999))) (node (node (lf 1138699) (lf 3408175) (lf 138004682096720) (lf 1138699)) (node (lf 90671650296583557193433100) (lf 13423108168) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143177) (lf 109961766567966) (lf 15638143177) (lf 15638143177)) (node (lf 7047274567) (lf 138551887888456) (lf 7047274567) (lf 7047274567))) (node (node (lf 1204243) (lf 3178841) (lf 891787498379329544) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 10604380190) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 16912810108) (lf 64327403610133) (lf 64327403610133)) (node (lf 61030076637231) (lf 972862740790706184) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14563844233) (lf 95667175841838) (lf 9445705824631253565460) (lf 14563844233)) (node (lf 516147) (lf 1179726) (lf 516147) (lf 516147)) (node (lf 14564384981) (lf 9297978763947629002798) (lf 14564384981) (lf 14564384981)) (node (lf 135805189939383) (lf 747682760227078164) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074183301) (lf 3260681) (lf 16844980272) (lf 11074183301)) (node (lf 100616656707719) (lf 918829986596020270) (lf 9445831945212029468728) (lf 100616656707719)) (node (lf 614467) (lf 9371864809538799108124) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537232) (lf 116560447045686) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 86321394720907) (lf 3424567) (lf 1153059507812696152) (lf 86321394720907)) (node (lf 26941189349415) (lf 639043) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052440094493458444) (lf 9372080983420424912926) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781927) (lf 1144030862041055310) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537312403) (lf 3309923) (lf 9003074032256896827400) (lf 10537312403)) (node (lf 9002857884217955877012) (lf 900814493138354220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 7084369473998944649260) (lf 14832803989) (lf 14832803989)) (node (lf 140753462198504) (lf 698140415009931276) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1269907) (lf 139647641436227) (lf 9076843001849941131286) (lf 1269907)) (node (lf 1466523) (lf 86871887822876) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 954858784151945262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558125) (lf 1130537656821645332) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134560903) (lf 3293463) (lf 101165472284728) (lf 10134560903)) (node (lf 128105521160357) (lf 12080930868) (lf 9445840960107865620550) (lf 128105521160357)) (node (lf 56630687948871) (lf 138548935098396) (lf 56630687948871) (lf 56630687948871)) (node (lf 106994141370981130044981282) (lf 9371846814931498893376) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7526974222789667537028) (lf 3506497) (lf 1108015258960576620) (lf 7526974222789667537028)) (node (lf 131404458746023) (lf 1135030259721961539) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806791) (lf 819754099502661684) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 123159664394326) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650327059) (lf 3424627) (lf 972854491232206860) (lf 30238650327059)) (node (lf 93696104730988573316399126) (lf 864790094165835828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103366625961301253300994070) (lf 7822320301741961707564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415253) (lf 1130531059214909452) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 86441664369572064459407374) (lf 1144000075715076124) (lf 1071946878650286116) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 774704903049543708) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 8264961099116549947444) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 1062934734277804054) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 155659) (lf 17249067261) (lf 1062939682415673380) (lf 155659)) (node (lf 1466531) (lf 1144001175226966046) (lf 9445831935316424818726) (lf 1466531)) (node (lf 4228243487) (lf 810733700068573212) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 116560312827956) (lf 16980353181) (lf 16980353181))) (node (node (lf 11342520455) (lf 3211559) (lf 1130534361642156102) (lf 11342520455)) (node (lf 26941055131685) (lf 1008911876090257472) (lf 9076897090125446414440) (lf 26941055131685)) (node (lf 57729259986953) (lf 9297969747952281223198) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 138551351017536) (lf 16443580645) (lf 16443580645))) (node (node (lf 711647915559436422) (lf 3244369) (lf 8559964864919107715080) (lf 711647915559436422)) (node (lf 16308920467) (lf 1144000076923781148) (lf 16308920467) (lf 16308920467)) (node (lf 1513262256791060552) (lf 1144024267790205000) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 130307900154029) (lf 1130493675550572552) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 3408255) (lf 1098956382189256718) (lf 118209782145171)) (node (lf 106115288719541) (lf 1135012668878323776) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 9371954890327439704108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 65428660084791) (lf 85221681266702) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 1062940781927301158) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 918828887084392492) (lf 1108013059601662000) (lf 8412490009117514285188)) (node (lf 4362543153) (lf 7822284264148849655836) (lf 4362543153) (lf 4362543153)) (node (lf 17114587351) (lf 7896071254737473241142) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476770955) (lf 3178801) (lf 138005084799056) (lf 11476770955)) (node (lf 95119232770189) (lf 112161125417036) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296258696) (lf 112160789856286) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449927719) (lf 116561923440716) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3391835) (lf 9076689871766028861448) (lf 12013723795)) (node (lf 134702322573477) (lf 95668787085358) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 7084333445201925619756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13503516619794991923246) (lf 1062934733338279944) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118757323341960) (lf 109960827043907) (lf 738672807629848598) (lf 118757323341960)) (node (lf 1007667) (lf 1135023663994601556) (lf 1007667) (lf 1007667)) (node (lf 123709622493385) (lf 864786791201767470) (lf 123709622493385) (lf 123709622493385)) (node (lf 1112522164304265398) (lf 1130504671472320532) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3457291) (lf 138004279394352) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 1008901980485607470) (lf 1062958370958999622) (lf 6715398561535624495238)) (node (lf 14295834757) (lf 10469621788) (lf 14295834757) (lf 14295834757)) (node (lf 123709958095064) (lf 9298122883533751631926) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112710479093899) (lf 3211577) (lf 1130534363923857512) (lf 112710479093899)) (node (lf 61026184060967) (lf 1008922871206674499) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285802504204) (lf 918828893258481708) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1621353597059760200) (lf 1144031961552699470) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108525670547) (lf 3228009) (lf 9445840926023005159432) (lf 117108525670547)) (node (lf 31339772796951) (lf 11543904300) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 8264961094718503436332) (lf 48934106587207) (lf 48934106587207)) (node (lf 17181819112) (lf 1130494775330652172) (lf 17181819112) (lf 17181819112))) (node (node (lf 4093878293) (lf 810737553593761820) (lf 891802890870849572) (lf 4093878293)) (node (lf 2056347) (lf 819747501627588636) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 1144009971320078382) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 738675561106538518) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 1130531062167699512) (lf 11208351879)) (node (lf 1044936279962468516) (lf 864791194952532022) (lf 1098997064119550032) (lf 1044936279962468516)) (node (lf 98531217785703672605851654) (lf 783718704742776862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 112163071557696) (lf 1876131) (lf 1876131))) (node (node (lf 7527046286980976582788) (lf 3227975) (lf 1153059509289091182) (lf 7527046286980976582788)) (node (lf 1071961176664260774) (lf 17046986878) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 43435743043599) (lf 12080971828) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 9372081014206750490710) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832446984199) (lf 3162487) (lf 1152998479011381260) (lf 47832446984199)) (node (lf 135802102669463) (lf 12080775220) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 112161729380396) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 1130534357749841932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999886538786652302) (lf 810734798842003486) (lf 8707836070477622345764) (lf 999886538786652302)) (node (lf 16980123837) (lf 9297933718055750565916) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 864790089736650804) (lf 6510321693) (lf 6510321693)) (node (lf 141304358953199) (lf 1153059503383511062) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1204357) (lf 17249067201) (lf 1130537657895387172) (lf 1204357)) (node (lf 10773132750418740527108) (lf 11275624526) (lf 1062958370958917680) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 9371756723147742019612) (lf 12953575599) (lf 12953575599)) (node (lf 6510338127) (lf 117659824472116) (lf 6510338127) (lf 6510338127))) (node (node (lf 110510650499205) (lf 3326247) (lf 118757658394704) (lf 110510650499205)) (node (lf 59926403964941) (lf 1135012667535679552) (lf 9445840980998586548332) (lf 59926403964941)) (node (lf 57730333745161) (lf 100066161770526) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941733) (lf 963880277192065096) (lf 1941733) (lf 1941733))) (node (node (lf 783713206178758790) (lf 3424597) (lf 8707601867903835865096) (lf 783713206178758790)) (node (lf 31339638579221) (lf 810734804009386014) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309199059) (lf 1376334) (lf 16309199059) (lf 16309199059)) (node (lf 16980484301) (lf 74775045472264) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026205551422750854) (lf 3539327) (lf 9076861011850404134926) (lf 7896026205551422750854)) (node (lf 12416639145) (lf 13422952520) (lf 12416639145) (lf 12416639145)) (node (lf 48934106603593) (lf 8264952088618760306734) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390070) (lf 1130531059349127182) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 9592469058911473827845) (lf 3457285) (lf 1130537658029604902) (lf 9592469058911473827845)) (node (lf 30239724199943) (lf 963864884029186092) (lf 1153055653616320560) (lf 30239724199943)) (node (lf 96718788228421268288241712) (lf 9371810766343270563868) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1843297) (lf 7896107283534492270646) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 140754333728848) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 1008918473160097859) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214667) (lf 1144001175227056158) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 9371909871923351961676) (lf 16040927463) (lf 16040927463))) (node (node (lf 46731190509587) (lf 3539291) (lf 1098953083654373384) (lf 46731190509587)) (node (lf 134702591025317) (lf 11275468878) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368595) (lf 7895990184446622285868) (lf 14564368595) (lf 14564368595)) (node (lf 16040911023) (lf 1130537656016338952) (lf 16040911023) (lf 16040911023))) (node (node (lf 118759605043336) (lf 116557896908867) (lf 1107967979624464406) (lf 118759605043336)) (node (lf 1548459) (lf 16912613500) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638600) (lf 9298023799943902789678) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1024123) (lf 81372115501076) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 138004682096688) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 1144009973803499566) (lf 8707836089169320017990) (lf 8486322024707295297670)) (node (lf 15369609349) (lf 8265096193911231774748) (lf 15369609349) (lf 15369609349)) (node (lf 140752589652184) (lf 138550679928886) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 112709673787525) (lf 3391803) (lf 1130538761970434152) (lf 112709673787525)) (node (lf 61026049777679) (lf 1144030862041055299) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906611405) (lf 11544100908) (lf 15906611405) (lf 15906611405)) (node (lf 197919140266056) (lf 17046683726) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 14295474325) (lf 3457387) (lf 891789696731316236) (lf 14295474325)) (node (lf 65424767508503) (lf 864786795630952494) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 864785691690139692) (lf 65426915254295) (lf 65426915254295)) (node (lf 111830139851395719213236274) (lf 1130504670935449612) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 121506572181645) (lf 89620667285532) (lf 828752496758816804) (lf 121506572181645)) (node (lf 4362575917) (lf 1008898685977493532) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 9371909855430677545006) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 137998776008726) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 1098979471933243419) (lf 13356032135)) (node (lf 1044936279962452104) (lf 954863182198366262) (lf 1099008059235991632) (lf 1044936279962452104)) (node (lf 118210990497927) (lf 92369580572702) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 12885540928) (lf 1990891) (lf 1990891))) (node (node (lf 43433863667727) (lf 3375433) (lf 1153055653616377972) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 92369446895644) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 1008906383364194358) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 137997836312584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256777044239291965446) (lf 3449251) (lf 9003074034455920082956) (lf 10256777044239291965446)) (node (lf 9076653869361651925158) (lf 918834389206007862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 963864884029276204) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1130538755796418572) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 4362330141) (lf 900806791725080606) (lf 9076861023945032040484) (lf 4362330141)) (node (lf 12684992669) (lf 7379481341585722294300) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 9298023803242437673012) (lf 8389369933) (lf 8389369933)) (node (lf 9445881521099734106334) (lf 137999715532836) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335431) (lf 141304224555201) (lf 137999849750566) (lf 1335431)) (node (lf 99517413531813) (lf 810742501865848876) (lf 129749620490288) (lf 99517413531813)) (node (lf 12819292319) (lf 7822239228152575868956) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 9371954894725486215220) (lf 8523604055) (lf 8523604055))) (node (node (lf 13490069641) (lf 3457325) (lf 138004279394384) (lf 13490069641)) (node (lf 33538393350157) (lf 109962102161480) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512009) (lf 7822284265248361283614) (lf 13490512009) (lf 13490512009)) (node (lf 1876133) (lf 117661166649416) (lf 1876133) (lf 1876133))) (node (node (lf 79724123619464) (lf 3408215) (lf 891787497708060680) (lf 79724123619464)) (node (lf 64325255864341) (lf 918821195066474526) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089988771796639890) (lf 14362673238) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 130307497500845) (lf 891797947497889800) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12416376969) (lf 11275624592) (lf 1153002877057630228) (lf 12416376969)) (node (lf 12953526441) (lf 1135019265948090444) (lf 12953526441) (lf 12953526441)) (node (lf 1549287205854937160) (lf 819750794927980590) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 135805995245751) (lf 1130538755930636302) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1122437) (lf 3424519) (lf 138001057775664) (lf 1122437)) (node (lf 10847144912192639614982) (lf 810743594935025710) (lf 972878680488017976) (lf 10847144912192639614982)) (node (lf 140750441922748) (lf 7896125283639350624284) (lf 140750441922748) (lf 140750441922748)) (node (lf 70925010280529) (lf 112162400469046) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9887652997285959254020) (lf 3506485) (lf 1130533263338471512) (lf 9887652997285959254020)) (node (lf 1062952877763674252) (lf 1144026463994478659) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 123155906297886) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 139651667968076) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182836931262867980292) (lf 3490145) (lf 8781623031379431981064) (lf 10182836931262867980292)) (node (lf 6936804533563976614036) (lf 138549740568700) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443449557) (lf 8264952087519248678956) (lf 16443449557) (lf 16443449557)) (node (lf 16040960233) (lf 1153059502443986952) (lf 16040960233) (lf 16040960233))) (node (node (lf 221203) (lf 1335440) (lf 972859988790345750) (lf 221203)) (node (lf 1564843) (lf 6641539521041959993372) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 9371846805035894243374) (lf 761883) (lf 761883)) (node (lf 2089211) (lf 1130531059751780372) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764917767) (lf 3277077) (lf 138005219033136) (lf 4764917767)) (node (lf 101716168335497) (lf 98966985883700) (lf 8707908146763358076998) (lf 101716168335497)) (node (lf 125358554284164) (lf 117658213859356) (lf 125358554284164) (lf 125358554284164)) (node (lf 827427) (lf 7822320312737077985344) (lf 827427) (lf 827427))) (node (node (lf 95118293049477) (lf 3522875) (lf 1099008061853302892) (lf 95118293049477)) (node (lf 91277957943849737030778894) (lf 1144031961552699459) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139655) (lf 95668786544686) (lf 44535523139655) (lf 44535523139655)) (node (lf 15638241481) (lf 123159530176596) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516339626117) (lf 3285391) (lf 7969885229540465754124) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 954858788178526254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907527) (lf 9298023798844391161900) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577880275) (lf 137998105182220) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873420) (lf 10469269532) (lf 9076689887159191650340) (lf 990895282651873420)) (node (lf 4094074909) (lf 6715389547731715719196) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 139649654702126) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 137998776270870) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1188989884648439812) (lf 3178785) (lf 108862053679174) (lf 1188989884648439812)) (node (lf 7181017131) (lf 1135007169977540662) (lf 8707908156658962727000) (lf 7181017131)) (node (lf 1035945575462789254) (lf 94568603549726) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1876069) (lf 116561118134336) (lf 1876069) (lf 1876069))) (node (node (lf 87420906365067) (lf 3457357) (lf 7305541231908302716936) (lf 87420906365067)) (node (lf 167130062790700) (lf 819740903752515612) (lf 167130062790700) (lf 167130062790700)) (node (lf 100949364644899552838074382) (lf 954868685393788992) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944845590604) (lf 698134917183275016) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10671546503) (lf 3391869) (lf 8781388847497343172622) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 1135007171320184886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 8265096202707324796972) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 1130493675953225742) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 158333969612828) (lf 963857187447791646) (lf 1153012772662280230) (lf 158333969612828)) (node (lf 1564735) (lf 7895990175650529263644) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 109963242962996) (lf 15101305037) (lf 15101305037)) (node (lf 9408965512754617893054) (lf 1130512369127571492) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155653) (lf 70926889394241) (lf 1130522264732368932) (lf 155653)) (node (lf 1351843) (lf 1134996726899245086) (lf 8781623047872106397734) (lf 1351843)) (node (lf 4228309039) (lf 7084360458003596869660) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1008905279020580916) (lf 14832803997) (lf 14832803997))) (node (node (lf 9731907719) (lf 3260709) (lf 1062958374113345606) (lf 9731907719)) (node (lf 15772016811) (lf 954868679756505152) (lf 9445831962804215513176) (lf 15772016811)) (node (lf 44535120453641) (lf 810734799580200990) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 9371909865326282195008) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 3457359) (lf 8707529810309797806088) (lf 96217938911371)) (node (lf 16308936883) (lf 1008892088102420508) (lf 16308936883) (lf 16308936883)) (node (lf 1513254010252525640) (lf 963880282695057480) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906726061) (lf 1130484879457419272) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429905047) (lf 3539325) (lf 8560181040999756775438) (lf 14429905047)) (node (lf 171527639580724) (lf 963875883037933632) (lf 171527639580724) (lf 171527639580724)) (node (lf 8191327264458147414166) (lf 9371909854331165917228) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041811574325428) (lf 1130504671069667342) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1089541) (lf 3195139) (lf 1130522264866586662) (lf 1089541)) (node (lf 99517413499013) (lf 900814494413422636) (lf 1071975465952673840) (lf 99517413499013)) (node (lf 1581121) (lf 7379562406379015110684) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 7527136373262611120182) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 3457327) (lf 134148203872283) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 13422362691) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270217) (lf 918821190637289502) (lf 14564270217) (lf 14564270217)) (node (lf 7047274535) (lf 139651399532616) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 3277145) (lf 7969885227341442498568) (lf 1543675923)) (node (lf 93091568025196665124454420) (lf 1134993977180651550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327672045589) (lf 17047027838) (lf 64327672045589) (lf 64327672045589)) (node (lf 69826438291503) (lf 1130522262853320712) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14564139157) (lf 98965710602275) (lf 9076843000750429503508) (lf 14564139157)) (node (lf 516123) (lf 138548129792078) (lf 516123) (lf 516123)) (node (lf 123709622509769) (lf 9371765740242601426990) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280365782) (lf 1130494775867523092) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1220741) (lf 3293449) (lf 118757658394672) (lf 1220741)) (node (lf 127005875314855) (lf 95668451000366) (lf 9445840952411284226104) (lf 127005875314855)) (node (lf 680003) (lf 954848888547295260) (lf 680003) (lf 680003)) (node (lf 141302345490649) (lf 9371900852629469298742) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95117487743115) (lf 3473719) (lf 1062977065811017832) (lf 95117487743115)) (node (lf 61026184060971) (lf 138546787237955) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249124497688531386380) (lf 783720904437121068) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15503777959) (lf 1008923970718318670) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147925139) (lf 3342691) (lf 9076861008551869251592) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 918828891647868972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 7527091331768779194412) (lf 16443416725) (lf 16443416725)) (node (lf 140753462198504) (lf 738675560435449868) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1269899) (lf 711654507528044572) (lf 9076861016248450646038) (lf 1269899)) (node (lf 2056371) (lf 9297870667660967264284) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 963865983540903982) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658419772) (lf 1130538756333289492) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11208302727) (lf 3326231) (lf 138001057972280) (lf 11208302727)) (node (lf 128104447385737) (lf 12080144436) (lf 1044953867785797712) (lf 128104447385737)) (node (lf 47834057990151) (lf 139648446742556) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892581) (lf 918839882334961728) (lf 1892581) (lf 1892581))) (node (node (lf 7527046280383705464964) (lf 3522881) (lf 1130538762238869612) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 1144037459110920259) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 864790095776448564) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315742795) (lf 9371954913417183887446) (lf 7315742795) (lf 7315742795))) (node (node (lf 47832446984211) (lf 3195253) (lf 1044912086343876620) (lf 47832446984211)) (node (lf 105015777091751) (lf 900818891184865332) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 109962706092076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 1062934733606715404) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 105014031999119) (lf 1144000075715338268) (lf 1098968476817162276) (lf 105014031999119)) (node (lf 12953559221) (lf 7822194192156302082076) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 100067638165556) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186634616894) (lf 1130534358420930582) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002337) (lf 1130533259848810532) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 94569275613228) (lf 1098979471933243440) (lf 1351717)) (node (lf 8523341871) (lf 7822230220953321111580) (lf 8523341871) (lf 8523341871)) (node (lf 9298167940976408625308) (lf 9298113875234985246772) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 13490004103) (lf 3227943) (lf 1130537660177088582) (lf 13490004103)) (node (lf 26941055131661) (lf 12886237248) (lf 9076870070726705397868) (lf 26941055131661)) (node (lf 57730333810761) (lf 7527091324072197799966) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908965) (lf 139650862661696) (lf 1908965) (lf 1908965))) (node (node (lf 783705509597364358) (lf 3293521) (lf 8707538817509052563464) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 92369581113374) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 1008918477992099916) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 1130494775062216712) (lf 16980484325) (lf 16980484325))) (node (node (lf 100615985488007) (lf 3441023) (lf 1107963581578215438) (lf 100615985488007)) (node (lf 12416639157) (lf 1144019868133081152) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 138550008840236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162423) (lf 137998239399950) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1130533259983028262) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 94568939372588) (lf 1153049056546455600) (lf 8412526037914533249156)) (node (lf 70922862534705) (lf 7896071240443822080028) (lf 70922862534705) (lf 70922862534705)) (node (lf 14967038111) (lf 105565330604086) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624254603) (lf 3211569) (lf 135247849717787) (lf 13624254603)) (node (lf 130303739125901) (lf 112155421147203) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 9371864810638310735902) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 9298113888429124780108) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3440987) (lf 972852292208951304) (lf 14161207443)) (node (lf 134702322573461) (lf 100066833596470) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308436063486623764) (lf 7379481350381815316524) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114718443) (lf 1130533257969762312) (lf 17114718443) (lf 17114718443))) (node (node (lf 118759605059732) (lf 112159850332227) (lf 891795194289455126) (lf 118759605059732)) (node (lf 94905178124558540946620442) (lf 1144030863249358932) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272277) (lf 7822284274044454305838) (lf 15101272277) (lf 15101272277)) (node (lf 1144050110474928310) (lf 891797948303196180) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1543577607) (lf 3490059) (lf 129752774836272) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 11678277678) (lf 1098987168514834502) (lf 8486322024707362447522)) (node (lf 15369576581) (lf 1134992876326469660) (lf 15369576581) (lf 15369576581)) (node (lf 1153045214564942040) (lf 9371909859828724056118) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112711552835723) (lf 3277113) (lf 1099005862830047336) (lf 112711552835723)) (node (lf 61026184060943) (lf 14228414548) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906480331) (lf 94569274916908) (lf 15906480331) (lf 15906480331)) (node (lf 197919140266084) (lf 15033172046) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 117110136283283) (lf 3260777) (lf 7305649320498383061004) (lf 117110136283283)) (node (lf 65424767508531) (lf 1135001673762045996) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106587159) (lf 100067101294636) (lf 48934106587159) (lf 48934106587159)) (node (lf 17181802728) (lf 85221546786828) (lf 17181802728) (lf 17181802728))) (node (node (lf 6241361933) (lf 864776894657355804) (lf 90165322580004) (lf 6241361933)) (node (lf 9224227824150015983770) (lf 864783497901375516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 116559910174766) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 1130493676490096662) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 1062950677531951160) (lf 13355835527)) (node (lf 1044928033423917192) (lf 900819985864613942) (lf 1108004263508508752) (lf 1044928033423917192)) (node (lf 98531217821732469624815622) (lf 819747501761806366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 9298077853035035983936) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3260743) (lf 1108019656671526939) (lf 1171471)) (node (lf 1071952929991475342) (lf 17046683715) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197556239) (lf 864791195288076342) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726059) (lf 138553498501216) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256632915856606773254) (lf 3252619) (lf 8560262104693537964044) (lf 10256632915856606773254)) (node (lf 135801968418967) (lf 1135006071808557108) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748167) (lf 9298077842039919706156) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798452) (lf 1098963530625744908) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 999903581552459926) (lf 819741998096760862) (lf 9445705833427346587684) (lf 999903581552459926)) (node (lf 12685058221) (lf 9371720694350722990108) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 7822284277342989189172) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953151) (lf 747687708499165220) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1335429) (lf 141304358772929) (lf 1130538757407031332) (lf 1335429)) (node (lf 10773348927599370608674) (lf 1376419) (lf 1107994367903711280) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 7084369465202851627036) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 9298122882434240004148) (lf 8523620447) (lf 8523620447))) (node (node (lf 11342520453) (lf 3375405) (lf 118755510911056) (lf 11342520453)) (node (lf 33538393350181) (lf 1144019869408149568) (lf 9445831974898843418734) (lf 33538393350181)) (node (lf 12101460473106039095304) (lf 9297978755151535980574) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906676901) (lf 1008916274136858696) (lf 15906676901) (lf 15906676901))) (node (node (lf 79724190736521) (lf 3473749) (lf 7969741112153366380552) (lf 79724190736521)) (node (lf 29140480991253) (lf 819742003264143390) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 1008922876038611028) (lf 14295916691) (lf 14295916691)) (node (lf 16980484269) (lf 137997836484616) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659209) (lf 3342721) (lf 738671708118220820) (lf 10134659209)) (node (lf 106115288703145) (lf 112159850348620) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348809) (lf 98967723868206) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 1062934733740933134) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 1130538757541249062) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 1008900880973979692) (lf 1153056753127964720) (lf 10846928735012479320070)) (node (lf 106115624304824) (lf 7896107269240841109532) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510338137) (lf 109963377180726) (lf 6510338137) (lf 6510338137))) (node (node (lf 1155085) (lf 3391797) (lf 1044953871208480856) (lf 1155085)) (node (lf 846771849111306380) (lf 13691543628) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 116558836432926) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 123158993305676) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190509573) (lf 3318163) (lf 1107960283043332104) (lf 46731190509573)) (node (lf 103915996881045) (lf 117659019640918) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416787) (lf 95669054717996) (lf 16443416787) (lf 16443416787)) (node (lf 17114718383) (lf 1107960283042897928) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 117657408552995) (lf 891795194960723990) (lf 1269787)) (node (lf 1548443) (lf 17046831230) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 900815588220796974) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 137998642053140) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617368583) (lf 3244303) (lf 134150821412912) (lf 2617368583)) (node (lf 101716168335525) (lf 864790095440904244) (lf 8781623065464292442182) (lf 101716168335525)) (node (lf 125358554317000) (lf 116558702215196) (lf 125358554317000) (lf 125358554317000)) (node (lf 843877) (lf 139650191573046) (lf 843877) (lf 843877))) (node (node (lf 95118293082253) (lf 3440955) (lf 1153059508886437992) (lf 95118293082253)) (node (lf 91276186993368266130636814) (lf 14362632278) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832738445) (lf 819750800967778350) (lf 14832738445) (lf 14832738445)) (node (lf 197919140249672) (lf 1144052852273938510) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 12147925125) (lf 3195245) (lf 76971183046668) (lf 12147925125)) (node (lf 30239992635415) (lf 900815592649981998) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 7822284272944942678060) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 891797947766325260) (lf 16577896691) (lf 16577896691))) (node (node (lf 846763051944411276) (lf 85767142006812) (lf 891802891542118436) (lf 846763051944411276)) (node (lf 4362575901) (lf 11275567132) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 123156980039726) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 1130504671606538262) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 1130537659237564472) (lf 7305658333200028598407)) (node (lf 1400875) (lf 1008906378532118582) (lf 1108015258624950352) (lf 1400875)) (node (lf 126458200129735) (lf 1008898686111711262) (lf 126458200129735) (lf 126458200129735)) (node (lf 1925283) (lf 1135012667535769664) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879698046982) (lf 3375437) (lf 1153059509691744372) (lf 9961448981879698046982)) (node (lf 35737416622125) (lf 774704907478728732) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364581849158054887438) (lf 12215189558) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941613) (lf 137999849668635) (lf 1941613) (lf 1941613))) (node (node (lf 10671546515) (lf 3187075) (lf 9076861010750892507148) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 100065222443062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 1008900880974069804) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 698139315632504846) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6509813789) (lf 918821190502998046) (lf 9445831934216913190948) (lf 6509813789)) (node (lf 16980091053) (lf 7527055294175667142684) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 9371810779537410097204) (lf 6241755165) (lf 6241755165)) (node (lf 9445881521099734106302) (lf 828752501791981604) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204363) (lf 17248821441) (lf 1130504672680280102) (lf 1204363)) (node (lf 95119098552453) (lf 810742495423397932) (lf 134148203872304) (lf 95119098552453)) (node (lf 17114325175) (lf 7896026204447548293148) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 138550545711156) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261177481) (lf 3506477) (lf 129752774836304) (lf 110512261177481)) (node (lf 59926672416781) (lf 954873077803057219) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906183) (lf 7896071241543333707806) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 9298122893429356281928) (lf 1892455) (lf 1892455))) (node (node (lf 9731948684) (lf 3424599) (lf 74772159791112) (lf 9731948684)) (node (lf 64324987297813) (lf 86871082909726) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 15033761888) (lf 1744981) (lf 1744981)) (node (lf 139104127393965) (lf 1130512367248523272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14563860617) (lf 94568939913260) (lf 9076689878363098628116) (lf 14563860617)) (node (lf 864792845495992488) (lf 1144026465202847820) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1549291054346977352) (lf 7896026214343152943150) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140204310323415) (lf 1153059502846640142) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 108862053597232) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 819750800632234030) (lf 1107986671322398776) (lf 88859811120685952352403462)) (node (lf 140750441922744) (lf 8265060165114212745244) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510288977) (lf 1008906378532208694) (lf 6510288977) (lf 6510288977))) (node (node (lf 9887797112474035109892) (lf 3522869) (lf 1130534362850115672) (lf 9887797112474035109892)) (node (lf 8707709974640019669132) (lf 116553870327875) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 9371954882630858309662) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911047) (lf 9372081008709192351820) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981046450943836164) (lf 3514795) (lf 8707908112678497615880) (lf 10182981046450943836164)) (node (lf 9002857885867424759972) (lf 783720902826508332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368533) (lf 98967589650476) (lf 14564368533) (lf 14564368533)) (node (lf 17248936173) (lf 698136016963354636) (lf 17248936173) (lf 17248936173))) (node (node (lf 221195) (lf 1179715) (lf 1044917583902015510) (lf 221195)) (node (lf 1564827) (lf 7084261378811794538524) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 112161863598126) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 1062934734143586324) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 140747891277872) (lf 4765048839)) (node (lf 128105521160359) (lf 98961281540148) (lf 9076843028238220197958) (lf 128105521160359)) (node (lf 125358554316932) (lf 9298122869240100470812) (lf 125358554316932) (lf 125358554316932)) (node (lf 876647) (lf 7896107289032050409536) (lf 876647) (lf 876647))) (node (node (lf 112710479093893) (lf 3350935) (lf 1130537662727225452) (lf 112710479093893)) (node (lf 96218744414351) (lf 15033720928) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806795) (lf 963865989043896366) (lf 61028331806795) (lf 61028331806795)) (node (lf 15638241449) (lf 138552693194836) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108525670533) (lf 3309935) (lf 8560181039900245147660) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 1008901983707070510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232641372183) (lf 9371810775139363586092) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577880243) (lf 972862741059141644) (lf 16577880243) (lf 16577880243))) (node (node (lf 8117414155484147122316) (lf 10940022812) (lf 972867685371740196) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 7084324429206577840156) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 7084369478396991160372) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 1130522263792844822) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1188989884648439812) (lf 3244321) (lf 138001997496390) (lf 1188989884648439812)) (node (lf 11745468587) (lf 1144014369366499382) (lf 9076843038133824847960) (lf 11745468587)) (node (lf 126458200121478) (lf 783713201815928862) (lf 126458200121478) (lf 126458200121478)) (node (lf 7315726437) (lf 9298113881832055013440) (lf 7315726437) (lf 7315726437))) (node (node (lf 96216999387275) (lf 3490125) (lf 630578719991365640) (lf 96216999387275)) (node (lf 1466419) (lf 864776900026302492) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 1008911880922333248) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429788191944845590572) (lf 1130480481410842632) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12282224791) (lf 3416479) (lf 7969741115451901263886) (lf 12282224791)) (node (lf 1515577) (lf 900825488254632000) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 116559775957036) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513980596) (lf 747682759824424974) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 158336117375006) (lf 1008893184392585246) (lf 7969885243834116915238) (lf 158336117375006)) (node (lf 4362592311) (lf 8264925057125391384604) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 9371846808334429126708) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 90165322481691) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90119) (lf 1729453183866994752) (lf 1044925283906158628) (lf 90119)) (node (lf 1368227) (lf 1134993975838007326) (lf 9076861025044543668262) (lf 1368227)) (node (lf 4228309023) (lf 7379508363183486566428) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 12080234548) (lf 16980353229) (lf 16980353229))) (node (node (lf 92918464454791) (lf 3309861) (lf 1130533262130511942) (lf 92918464454791)) (node (lf 8633859947400709554314) (lf 963875879145463872) (lf 9445840970003470270552) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 8264952079822667284510) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 123158187999296) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 3539279) (lf 7305586267904576503816) (lf 96217938911367)) (node (lf 12282388627) (lf 10470162460) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791076940) (lf 1008916278968844360) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 139104127639757) (lf 1130485978969063432) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985488019) (lf 3359103) (lf 972855590743834638) (lf 100615985488019)) (node (lf 171528109367350) (lf 1008911879311720512) (lf 171528109367350) (lf 171528109367350)) (node (lf 9076798002144061571222) (lf 123156845821996) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 891797947900542990) (lf 2023543) (lf 2023543)))) (node (node (node (lf 872488965) (lf 3219847) (lf 1044926383417786406) (lf 872488965)) (node (lf 125905692565637) (lf 900814488306475052) (lf 1108004263508508720) (lf 125905692565637)) (node (lf 8657575999) (lf 7527136358968959959068) (lf 8657575999) (lf 8657575999)) (node (lf 17114603743) (lf 864791189248278582) (lf 17114603743) (lf 17114603743))) (node (node (lf 80396297311661228071944203) (lf 3506479) (lf 134150821412944) (lf 80396297311661228071944203)) (node (lf 90673421238059478307651596) (lf 1135017065582231619) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012041) (lf 7822338308443889827870) (lf 15638012041) (lf 15638012041)) (node (lf 7986864231) (lf 9372081006510169096264) (lf 7986864231) (lf 7986864231))) (node (node (lf 10134659219) (lf 3342681) (lf 8560181037701221892104) (lf 10134659219)) (node (lf 101716973740197) (lf 1144001176435408926) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262711230546) (lf 1144052855092527228) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826438094895) (lf 1044920334828765192) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14564139145) (lf 98965710725172) (lf 9003074038853966594068) (lf 14564139145)) (node (lf 417835) (lf 139647641436238) (lf 417835) (lf 417835)) (node (lf 15101272279) (lf 7379562416274619760686) (lf 15101272279) (lf 15101272279)) (node (lf 1144050111280365750) (lf 85222083657748) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1351813) (lf 3326217) (lf 138003205521456) (lf 1351813)) (node (lf 100617059360903) (lf 954858784151855150) (lf 972886377069412422) (lf 100617059360903)) (node (lf 14295867593) (lf 963856087936253980) (lf 14295867593) (lf 14295867593)) (node (lf 141302345474265) (lf 8265105215404137693238) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 112709673787531) (lf 3506487) (lf 1130533264412213352) (lf 112709673787531)) (node (lf 34637904994343) (lf 139646433083459) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 810742502201393196) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 14362001486) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14295408787) (lf 3178857) (lf 9445795890026731372552) (lf 14295408787)) (node (lf 1499191) (lf 94567664304172) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 819749695416352812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15973843176) (lf 1130493675819008012) (lf 15973843176) (lf 15973843176))) (node (node (lf 1286173) (lf 92369916755996) (lf 9076897045045469675542) (lf 1286173)) (node (lf 1400987) (lf 774711505353801756) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 11677581358) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 1153002877058244628) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 1130522266074546232) (lf 13355786375)) (node (lf 128105521160329) (lf 1135006070465912884) (lf 1062968266563715152) (lf 128105521160329)) (node (lf 98531217821735768226848834) (lf 9372080982320913285148) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925349) (lf 7822338327135587500096) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980976582794) (lf 3547567) (lf 1153059509154873452) (lf 7527046286980976582794)) (node (lf 131404458745999) (lf 16912769148) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 900818892795478068) (lf 61028331806735) (lf 61028331806735)) (node (lf 109412288176133265261412394) (lf 138552827412566) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 30238650327047) (lf 3277173) (lf 1062926485121794060) (lf 30238650327047)) (node (lf 101717107859607) (lf 918833289694380084) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 9371846803936382615596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329300565) (lf 1130533258238197772) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 122606218043535) (lf 92369916772382) (lf 1107975676206120996) (lf 122606218043535)) (node (lf 12953559213) (lf 7895981168451274506268) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 9297978767246163886132) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186097745982) (lf 1130537656955863062) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1106053) (lf 141304359002305) (lf 1071946881670430756) (lf 1106053)) (node (lf 29140078338053) (lf 95668787241006) (lf 108857020432432) (lf 29140078338053)) (node (lf 8523341855) (lf 7896017197248293535772) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 9371900851529957670964) (lf 1826911) (lf 1826911))) (node (node (lf 9731907717) (lf 3260711) (lf 1130538759688732742) (lf 9731907717)) (node (lf 59926672416811) (lf 12885450816) (lf 9076897092324469669996) (lf 59926672416811)) (node (lf 48933703852041) (lf 819741998834958366) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 9372081002112122585152) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908618) (lf 3375445) (lf 7305649318299359805448) (lf 783713206245908618)) (node (lf 1482805) (lf 774706006990356510) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1144026466813460556) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 74770012135432) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171532423) (lf 3473791) (lf 8560262105793049591822) (lf 118208171532423)) (node (lf 106115288719529) (lf 963880281084444744) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 139649520484396) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 1130522263255973902) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 1071947981182058534) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 94563235029036) (lf 1099008059235991600) (lf 8412526040113556504708)) (node (lf 8657575993) (lf 105563585773596) (lf 8657575993) (lf 8657575993)) (node (lf 17114587295) (lf 9371810780636921724982) (lf 17114587295) (lf 17114587295))) (node (node (lf 11476787339) (lf 3244337) (lf 135250333057104) (lf 11476787339)) (node (lf 103915460010125) (lf 954875276826345539) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 10603839518) (lf 5302231115) (lf 5302231115)) (node (lf 7986798631) (lf 9371900864724097204300) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 1044909887320621064) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 105564391735360) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879316) (lf 783720898397323308) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16040943791) (lf 1071941932593037320) (lf 16040943791) (lf 16040943791))) (node (node (lf 972878684649324680) (lf 9664315459) (lf 82468741185558) (lf 972878684649324680)) (node (lf 1564861) (lf 14362476630) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 7896071250339426730030) (lf 14564368585) (lf 14564368585)) (node (lf 9372058511608756486326) (lf 1130512368053829652) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 138004547862576) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 11677491246) (lf 1107994367903793222) (lf 8486285992611741450374)) (node (lf 15369674957) (lf 1144000075715428380) (lf 15369674957) (lf 15369674957)) (node (lf 140752589668572) (lf 123157516910646) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 86321394720901) (lf 3309881) (lf 1130537662458789992) (lf 86321394720901)) (node (lf 25841409253391) (lf 14227767363) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980237) (lf 963864889532268588) (lf 13758980237) (lf 13758980237)) (node (lf 1621353597059760200) (lf 1144037459110920270) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10537312389) (lf 3309929) (lf 738667310071709708) (lf 10537312389)) (node (lf 31339772698647) (lf 1144008873016803372) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 9371765739143089799212) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 137998104920076) (lf 1990771) (lf 1990771))) (node (node (lf 85837127663780156267462668) (lf 900805692213452828) (lf 972867685371478052) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 92369446354972) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 9298113871936450363438) (lf 1827027) (lf 1827027)) (node (lf 141304224653501) (lf 1130494776001740822) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 1130533261190987832) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 918834384642531382) (lf 1062977062656868432) (lf 8560118005452542083208)) (node (lf 98531217821735768159698950) (lf 864783498035593246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 954868679756595264) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 3293511) (lf 1130538762775740532) (lf 25840603750411)) (node (lf 1071961176664260750) (lf 1144052852273938499) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197523471) (lf 900819992307105846) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 139653010145376) (lf 16040943819) (lf 16040943819))) (node (node (lf 10256777031044682629126) (lf 3277175) (lf 8707836057283482812428) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 864791193677463606) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 9371864818334892130348) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724904574675183108148) (lf 1130537656284774412) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999903581552459918) (lf 864780749256523806) (lf 9076843009546522525732) (lf 999903581552459918)) (node (lf 12685058205) (lf 6715398554930970476572) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 7896071253637961613364) (lf 8389369941) (lf 8389369941)) (node (lf 140204310388959) (lf 1130494776941264932) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1138823) (lf 17249050849) (lf 1153059504323035172) (lf 1138823)) (node (lf 10773348923200854310916) (lf 783720904101576748) (lf 1153030364848504880) (lf 10773348923200854310916)) (node (lf 17114341567) (lf 7527091322972686172188) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 9371909858729212428340) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490004101) (lf 3391789) (lf 138003205521488) (lf 13490004101)) (node (lf 26941055082509) (lf 1144019866924638272) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 7379562407478526738462) (lf 14564270279) (lf 14564270279)) (node (lf 2007269) (lf 13422411848) (lf 2007269) (lf 2007269))) (node (node (lf 79724123619464) (lf 3539285) (lf 8560036922513145774088) (lf 79724123619464)) (node (lf 31339638464533) (lf 864777999537930270) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 14228455508) (lf 16309215443) (lf 16309215443)) (node (lf 15906480301) (lf 828747552714588168) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416376981) (lf 89620802043934) (lf 891794094777827348) (lf 12416376981)) (node (lf 12953526453) (lf 954875280852942924) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332425) (lf 7084369475098456277038) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421719) (lf 1071941932995690510) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1153059504457252902) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 11544059948) (lf 7969885253729721565240) (lf 10847144912193109418018)) (node (lf 1153027620231151800) (lf 109961632350236) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657838175) (lf 9371846809433940754486) (lf 8657838175) (lf 8657838175))) (node (node (lf 42333143932939) (lf 3424565) (lf 1130531064315183192) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 13690830915) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 117658348077086) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 9371954907919625748556) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801187861) (lf 3375457) (lf 8560262102494514708488) (lf 46732801187861)) (node (lf 134702859460773) (lf 123156577779808) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916693) (lf 7084360466799689891884) (lf 14295916693) (lf 14295916693)) (node (lf 140203773452463) (lf 1130538755527983112) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 237595) (lf 117657408553027) (lf 7969885235038023893014) (lf 237595)) (node (lf 2056381) (lf 1144052853481914492) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 7896107279136445759534) (lf 761939) (lf 761939)) (node (lf 1007723) (lf 1130522263658627092) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4764852231) (lf 3293455) (lf 138005084799024) (lf 4764852231)) (node (lf 92919941079177) (lf 864790088998453300) (lf 9002983994349209714758) (lf 92919941079177)) (node (lf 116561924391044) (lf 9298113862040845713436) (lf 116561924391044) (lf 116561924391044)) (node (lf 942181) (lf 7527172407557188288576) (lf 942181) (lf 942181))) (node (node (lf 112710479126669) (lf 3473723) (lf 1071986464089030764) (lf 112710479126669)) (node (lf 91277957943850287122169894) (lf 14362001475) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480269) (lf 864786797241565230) (lf 15906480269) (lf 15906480269)) (node (lf 15638257865) (lf 117661971955796) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295408773) (lf 3244397) (lf 972854491231944716) (lf 14295408773)) (node (lf 34638307581975) (lf 918829991159496750) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 7896071249239915102252) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662547) (lf 1130512367516958732) (lf 16443662547) (lf 16443662547))) (node (node (lf 990878240020267148) (lf 954848888547205148) (lf 7969885242734605287460) (lf 990878240020267148)) (node (lf 8389140541) (lf 1144006674798854172) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 9371954891426951331886) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 1130512368188047382) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1122313) (lf 3490079) (lf 1130538758749208632) (lf 1122313)) (node (lf 3154485291) (lf 12215148598) (lf 1099009158747635792) (lf 3154485291)) (node (lf 117661167575174) (lf 11275583518) (lf 117661167575174) (lf 117661167575174)) (node (lf 1990819) (lf 1144019866924728384) (lf 1990819) (lf 1990819))) (node (node (lf 9961593105863866925062) (lf 3391821) (lf 1153056753127964699) (lf 9961593105863866925062)) (node (lf 167129056133164) (lf 783712106733486108) (lf 167129056133164) (lf 167129056133164)) (node (lf 100949364644900102929465358) (lf 900825489865244736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68726792478797) (lf 10402881584) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12282159251) (lf 3219847) (lf 9445831921022773657612) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 954863186225037366) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 11543363628) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 1130485979371716622) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6510092319) (lf 86866653634590) (lf 91264834207782) (lf 6510092319)) (node (lf 16980091037) (lf 783712102304301084) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 7896107282434980642868) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099733975230) (lf 1130504672546062372) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335435) (lf 1157564759124213952) (lf 1130512369261789222) (lf 1335435)) (node (lf 125905692598437) (lf 819749694678155308) (lf 135247849717808) (lf 125905692598437)) (node (lf 12819226783) (lf 100066027552796) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 139650057355316) (lf 8523604047) (lf 8523604047))) (node (node (lf 13490266249) (lf 3522861) (lf 138004547862608) (lf 13490266249)) (node (lf 33538124849165) (lf 963880282359513160) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502125705) (lf 105563719991326) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449944167) (lf 9371909869724328706120) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731948680) (lf 3473751) (lf 972852292208689160) (lf 9731948680)) (node (lf 93089501971846011145191444) (lf 954849992085504030) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610195) (lf 1135030262674980960) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298226494919463764140) (lf 85221278613512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14564139159) (lf 94567664214060) (lf 1062930883168305172) (lf 14564139159)) (node (lf 499739) (lf 116557896908878) (lf 499739) (lf 499739)) (node (lf 1549291054346960968) (lf 8264961095818015064110) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310323383) (lf 1130485979774369812) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 138001997414448) (lf 11074117765)) (node (lf 100617059377319) (lf 864786796906020910) (lf 9076861034940148318264) (lf 100617059377319)) (node (lf 140750441906360) (lf 112160655638556) (lf 140750441906360) (lf 140750441906360)) (node (lf 8657838169) (lf 12214452278) (lf 8657838169) (lf 8657838169))) (node (node (lf 9887797121270128132100) (lf 3359031) (lf 1130537661385048152) (lf 9887797121270128132100)) (node (lf 1062952877763625100) (lf 117653516173379) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 138549069316126) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 14227767374) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981059645083369476) (lf 3162467) (lf 9076842994153359736840) (lf 10182981059645083369476)) (node (lf 9002857885867424759956) (lf 810742500590780460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771093) (lf 9297969755648862617644) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248936169) (lf 698139315498287116) (lf 17248936169) (lf 17248936169))) (node (node (lf 1286299) (lf 138548129792067) (lf 1107967979624726550) (lf 1286299)) (node (lf 2056383) (lf 711654508266242076) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 9298077843139431333934) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 1130533258775068692) (lf 2056427) (lf 2056427)))) (node (node (node (lf 79187223900077411688054791) (lf 3162391) (lf 140754333728816) (lf 79187223900077411688054791)) (node (lf 128104447402121) (lf 963869282075697204) (lf 9076861042636729712710) (lf 128104447402121)) (node (lf 1630279) (lf 9371909845535072895004) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 109964048269376) (lf 843843) (lf 843843))) (node (node (lf 112711552966797) (lf 3375425) (lf 1108015258624950299) (lf 112711552966797)) (node (lf 131403384971407) (lf 15033172035) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523139599) (lf 1008901985317683246) (lf 44535523139599) (lf 44535523139599)) (node (lf 15638012073) (lf 139652204838996) (lf 15638012073) (lf 15638012073))) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 8707754992490189996044) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 11678122030) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 7527172396562072010796) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 1130522263121756172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 10469531676) (lf 1044925280483409956) (lf 1302559)) (node (lf 4094009373) (lf 7379472334386467536924) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 7379517383576880857140) (lf 1663131) (lf 1663131)) (node (lf 70927023792239) (lf 1044920335768289302) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1188989884648439812) (lf 3178789) (lf 1130522267014070342) (lf 1188989884648439812)) (node (lf 11611234443) (lf 900825483422752832) (lf 9003074076237361938520) (lf 11611234443)) (node (lf 1646665) (lf 95668115193886) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 9371900858127027437632) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365063) (lf 3359055) (lf 7969624018563054534664) (lf 87420906365063)) (node (lf 3691421747) (lf 900805697045331996) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 12886278208) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429720636300764741676) (lf 698136016694919176) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14429708439) (lf 3441021) (lf 972855590743572494) (lf 14429708439)) (node (lf 35737953558581) (lf 918839886764146752) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609976533143) (lf 9371900847131911159852) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513849524) (lf 1130494775464869902) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 158336117375004) (lf 10603487262) (lf 8560181054193896308774) (lf 158336117375004)) (node (lf 4362592303) (lf 95667980976156) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 112162266251316) (lf 15101304989) (lf 15101304989)) (node (lf 70927023841377) (lf 90170356006948) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 155655) (lf 1729453183866765376) (lf 1130531060825522212) (lf 155655)) (node (lf 1400995) (lf 1144003926154002462) (lf 9076897053841562697766) (lf 1400995)) (node (lf 8523341879) (lf 7527082315773431414812) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1135006070466002996) (lf 14832738461) (lf 14832738461))) (node (node (lf 110510650499207) (lf 3162407) (lf 1071965573368102982) (lf 110510650499207)) (node (lf 1417261) (lf 1008911880586788928) (lf 9076861061328427384936) (lf 1417261)) (node (lf 48933166964745) (lf 98966650126366) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 9371954901322555981888) (lf 15906709733) (lf 15906709733))) (node (node (lf 6420178585566483398790) (lf 3178833) (lf 675614716265152520) (lf 6420178585566483398790)) (node (lf 16308953267) (lf 1134992877669023772) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791076936) (lf 13423149128) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104127639725) (lf 738675560167014408) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532435) (lf 3383707) (lf 1044913185855504398) (lf 118208171532435)) (node (lf 171528109367348) (lf 12886081600) (lf 171528109367348) (lf 171528109367348)) (node (lf 9076770979996205891734) (lf 9298167914032467279916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260727) (lf 1130512367651176462) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 1130531060959739942) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 918828892922937388) (lf 1153040260453302320) (lf 8412526040113757855906)) (node (lf 35738222010417) (lf 864776895597117468) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101321375) (lf 7822284278442500816950) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 3522863) (lf 134148673929296) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 1144024267454660680) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107668906121) (lf 7896125284738862252062) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449927751) (lf 13690847308) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013707411) (lf 3359067) (lf 8707754990291166740488) (lf 12013707411)) (node (lf 99517816152213) (lf 94569275457580) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200349672429731860) (lf 6641611587432091074604) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 13503584176538450182190) (lf 1130531058946473992) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 101165137297544) (lf 105564056191040) (lf 9076861015148939018260) (lf 101165137297544)) (node (lf 417819) (lf 14228258900) (lf 417819) (lf 417819)) (node (lf 14564384969) (lf 7527136368864564609070) (lf 14564384969) (lf 14564384969)) (node (lf 1144050111280234678) (lf 137998641790996) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1105927) (lf 3391755) (lf 127553751547952) (lf 1105927)) (node (lf 127005875364007) (lf 963865983540813870) (lf 1044943972181082182) (lf 127005875364007)) (node (lf 13758963845) (lf 1008892084881047580) (lf 13758963845) (lf 13758963845)) (node (lf 1153045214564942040) (lf 117659958689846) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95118293049483) (lf 3178809) (lf 1071984265065775208) (lf 95118293049483)) (node (lf 26941189316623) (lf 963886874261880899) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 900814494748966956) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1908841) (lf 1135024762163740750) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 3211625) (lf 9445831918823750402056) (lf 99516339626131)) (node (lf 31339772796967) (lf 954857688666898476) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 7896026213243641315372) (lf 1761367) (lf 1761367)) (node (lf 17181819116) (lf 747682759690207244) (lf 17181819116) (lf 17181819116))) (node (node (lf 1946329101) (lf 774704902311346204) (lf 747687703466000420) (lf 1946329101)) (node (lf 2056363) (lf 783718704608559132) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 1135002771931119662) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672121417788) (lf 1153059503249293332) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 1044936279022436408) (lf 10134610055)) (node (lf 828755251310133384) (lf 1144013269854871604) (lf 1071975465952673872) (lf 828755251310133384)) (node (lf 98530627489893313900199942) (lf 774711505488019486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990885) (lf 7896125303430559924288) (lf 1990885) (lf 1990885))) (node (node (lf 7527046286980775231620) (lf 3162439) (lf 1130538762373087342) (lf 7527046286980775231620)) (node (lf 855780147877691534) (lf 16912449603) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028197556295) (lf 1008905283852566580) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960235) (lf 139652339056726) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447049751) (lf 3342709) (lf 1098955282677628940) (lf 47832447049751)) (node (lf 135802102669479) (lf 98965710815284) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215052822) (lf 7822338316140471222316) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329300533) (lf 1071941932861472780) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 855771350710796430) (lf 774706001822973982) (lf 1153011673150914596) (lf 855771350710796430)) (node (lf 12953559197) (lf 94568469331996) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 7527136372163099492404) (lf 8389402717) (lf 8389402717)) (node (lf 115457101795695841518534718) (lf 1130538756467507222) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 17249067233) (lf 1130534359360454692) (lf 1138821)) (node (lf 55528894341157) (lf 109962438402120) (lf 972886377069330480) (lf 55528894341157)) (node (lf 12953575607) (lf 98966515908636) (lf 12953575607) (lf 12953575607)) (node (lf 6510338135) (lf 8265105214304626065460) (lf 6510338135) (lf 6510338135))) (node (node (lf 92918464454789) (lf 3309863) (lf 1153059506604736582) (lf 92918464454789)) (node (lf 24741897609229) (lf 1135012670153392192) (lf 9445831973799331790956) (lf 24741897609229)) (node (lf 57729796874249) (lf 8264961087021922041886) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 112163608428616) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206245908614) (lf 3391829) (lf 738665111048454152) (lf 783713206245908614)) (node (lf 31339638579237) (lf 783713206245113886) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 123156577386574) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 85221278351368) (lf 15906676909) (lf 15906676909))) (node (node (lf 118209782210711) (lf 3506559) (lf 8781623034677966864398) (lf 118209782210711)) (node (lf 12953526455) (lf 1008916277358231624) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 9372080991117006307372) (lf 53332287348821) (lf 53332287348821)) (node (lf 65427854778423) (lf 1044920335231418382) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 1130534359494672422) (lf 2483200005)) (node (lf 1368103) (lf 954857684640227372) (lf 1108015258624950320) (lf 1368103)) (node (lf 8657575985) (lf 9298023790048298139676) (lf 8657575985) (lf 8657575985)) (node (lf 1144037465621446814) (lf 900819986267308086) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 13624270987) (lf 3309873) (lf 138005219033168) (lf 13624270987)) (node (lf 130304812884133) (lf 963882476215304259) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181295691) (lf 1134993975838097438) (lf 7181295691) (lf 7181295691)) (node (lf 6912794663) (lf 117661435084876) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3490139) (lf 1062924286098538504) (lf 1220629)) (node (lf 101716973625493) (lf 109962438246472) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262711230484) (lf 7822203208151649861676) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 17114718439) (lf 1130534357481406472) (lf 17114718439) (lf 17114718439))) (node (node (lf 118759605059720) (lf 116557896908835) (lf 972859988790083606) (lf 118759605059720)) (node (lf 1548467) (lf 15033565280) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 105564793733166) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 85222083919892) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 130852286480432) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 1135002771931029550) (lf 8560262136579375169606) (lf 8486322021408760414342)) (node (lf 14295867525) (lf 7896161312436369653788) (lf 14295867525) (lf 14295867525)) (node (lf 140752589668568) (lf 9371954895824997842998) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 95117487743109) (lf 3359035) (lf 1108013062084804712) (lf 95117487743109)) (node (lf 34637770711055) (lf 1135023662652096579) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871693) (lf 1008900885806055468) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621353597059760200) (lf 16912449614) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12147990677) (lf 3342697) (lf 7969732107153134878732) (lf 12147990677)) (node (lf 65424767508519) (lf 819750799357165614) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 7527136367765052981292) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 828747552983023628) (lf 7986913395) (lf 7986913395))) (node (node (lf 103914386137229) (lf 918820090991370268) (lf 1153011673150652452) (lf 103914386137229)) (node (lf 4362575925) (lf 963862689703706652) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 117659421818926) (lf 1827019) (lf 1827019)) (node (lf 139104664395965) (lf 85222217875478) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 1130534360702631992) (lf 13355901063)) (node (lf 1044936279962468488) (lf 100060793167926) (lf 1108013059601662032) (lf 1044936279962468488)) (node (lf 127008023060679) (lf 918826693564137502) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 963875879145553984) (lf 1892515) (lf 1892515))) (node (node (lf 43432789794827) (lf 3342663) (lf 1153055653616320539) (lf 43432789794827)) (node (lf 1071961176664227982) (lf 711654512695427100) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465414) (lf 963870387090407478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 139654889193596) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256777044238822162438) (lf 3342711) (lf 9445705820233207054348) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 900819990696493110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653084887) (lf 954857684640317484) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664576213) (lf 1107970729880502284) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140077751713934) (lf 864777994370547742) (lf 9003074047650059616292) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 7084333436405832597532) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 105565196386356) (lf 6241820701) (lf 6241820701)) (node (lf 140204310388927) (lf 90170355744804) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204359) (lf 17249050817) (lf 91269867372582) (lf 1204359)) (node (lf 10773348927598900822020) (lf 783720897659125804) (lf 118753162035248) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 819740899323330588) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 123157382692916) (lf 6376054863) (lf 6376054863))) (node (node (lf 11342585993) (lf 3440941) (lf 127553751547984) (lf 11342585993)) (node (lf 59926672416805) (lf 918844280247222339) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012103) (lf 864777995108745246) (lf 15638012103) (lf 15638012103)) (node (lf 16443547813) (lf 116561655005256) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724123619464) (lf 3359063) (lf 8707610875103090622472) (lf 79724123619464)) (node (lf 64325255864357) (lf 900806796556959774) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 1008923975550238806) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 1130504670667014152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14563860629) (lf 86871082819614) (lf 81369229557780) (lf 14563860629)) (node (lf 12416622761) (lf 13691387980) (lf 12416622761) (lf 12416622761)) (node (lf 12691792317210438565960) (lf 7379517380278345973806) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310421687) (lf 1130534357884059662) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 101165472088112) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1144008871808360492) (lf 9076689898154307928120) (lf 10847144907794593103878)) (node (lf 1153027620231151800) (lf 7822338307344378200092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657838173) (lf 7896125297933001785398) (lf 8657838173) (lf 8657838173))) (node (node (lf 42334217805837) (lf 3473717) (lf 1062968269717995608) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 1135019264605519939) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128656552321162) (lf 9298122870339612098590) (lf 128656552321162) (lf 128656552321162)) (node (lf 15638257831) (lf 138552156323916) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801122309) (lf 3408225) (lf 8707836055084459556872) (lf 46732801122309)) (node (lf 134702322458773) (lf 1376400) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832836821) (lf 7527082324569524437036) (lf 14832836821) (lf 14832836821)) (node (lf 1144045712696983726) (lf 1153006725885853704) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 253979) (lf 123156242235488) (lf 8560181045397803286550) (lf 253979)) (node (lf 1564851) (lf 756691609286066204) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 109962840309806) (lf 761931) (lf 761931)) (node (lf 2072827) (lf 1044920335634071572) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2617434119) (lf 3195157) (lf 135250333057072) (lf 2617434119)) (node (lf 128104447402149) (lf 918833285130903604) (lf 9076770970644182138950) (lf 128104447402149)) (node (lf 125358017413252) (lf 9371900838335818137628) (lf 125358017413252) (lf 125358017413252)) (node (lf 827459) (lf 900825483825446976) (lf 827459) (lf 827459))) (node (node (lf 112711552868493) (lf 3506491) (lf 1130534364192292972) (lf 112711552868493)) (node (lf 91277957943850287122169870) (lf 1135024762163740739) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 900815594260594734) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15638257833) (lf 9371909876321398472788) (lf 15638257833) (lf 15638257833))) (node (node (lf 14295670933) (lf 3162479) (lf 891789697402585100) (lf 14295670933)) (node (lf 65424633159703) (lf 95667175931950) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 105564659515436) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662515) (lf 85221547048972) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282651873428) (lf 963856087936163868) (lf 8707755005684329529380) (lf 990895282651873428)) (node (lf 4094074925) (lf 6420241642551826022428) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 138550143057966) (lf 2056403) (lf 2056403)) (node (lf 9445872513899808129212) (lf 85222218137622) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 145136138895364) (lf 3522847) (lf 1153059505665212472) (lf 145136138895364)) (node (lf 3020251147) (lf 12214362166) (lf 1153056753127964752) (lf 3020251147)) (node (lf 126457260597382) (lf 774706002561171486) (lf 126457260597382) (lf 126457260597382)) (node (lf 1089999768121016482) (lf 7896161332227578953792) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 9961593105864873598982) (lf 3440973) (lf 1153059509825962102) (lf 9961593105864873598982)) (node (lf 167130062790702) (lf 810733704497758236) (lf 167130062790702) (lf 167130062790702)) (node (lf 100949364644900102929432590) (lf 918839888374759488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 129752774959212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14429642899) (lf 3375485) (lf 738668409583337486) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 12214992950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1144008871808450604) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664330421) (lf 738675560569667598) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6510092317) (lf 954849988058832926) (lf 972868784883105830) (lf 6510092317)) (node (lf 9298023808193998979228) (lf 7822203199355556839452) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101305045) (lf 8265042163909842763828) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099197104318) (lf 891802896575283236) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 91269867634726) (lf 1335443)) (node (lf 99517145063557) (lf 864785697394393132) (lf 140746078945328) (lf 99517145063557)) (node (lf 17114325167) (lf 9297978754052024352796) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 9372080995515052818484) (lf 6375989279) (lf 6375989279))) (node (node (lf 7379454313395251101828) (lf 3359023) (lf 130852286480464) (lf 7379454313395251101828)) (node (lf 59926403915789) (lf 963880277192015939) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 900806792127774750) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 123158724870216) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731932296) (lf 3490135) (lf 1152996279987863560) (lf 9731932296)) (node (lf 93091568025198314593337380) (lf 1008893187614048286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135158293) (lf 1144037461929738336) (lf 64327135158293) (lf 64327135158293)) (node (lf 1957999) (lf 137997836746760) (lf 1957999) (lf 1957999))) (node (node (lf 12416360585) (lf 95668451541038) (lf 1107966880113098772) (lf 12416360585)) (node (lf 1007677) (lf 117657408553038) (lf 1007677) (lf 1007677)) (node (lf 123709622509781) (lf 100067235512366) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310192311) (lf 1130493676355878932) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1155205) (lf 3227913) (lf 10402529328) (lf 1155205)) (node (lf 127005338443943) (lf 900815593925050414) (lf 9076897063737167347768) (lf 127005338443943)) (node (lf 581699) (lf 9298077833243826683932) (lf 581699) (lf 581699)) (node (lf 8657838161) (lf 8265096208204882935862) (lf 8657838161) (lf 8657838161))) (node (node (lf 9887797121271134789636) (lf 3408183) (lf 1130538760896692312) (lf 9887797121271134789636)) (node (lf 1433647) (lf 123151745400899) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504266) (lf 139648580960286) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577781959) (lf 1135023662652096590) (lf 16577781959) (lf 16577781959))) (node (node (lf 10182981059645553156100) (lf 3195235) (lf 8781713103371979554824) (lf 10182981059645553156100)) (node (lf 9002839869819446395028) (lf 864785696119324716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482325) (lf 9371756731943835041836) (lf 16443482325) (lf 16443482325)) (node (lf 17248919785) (lf 1130484879725854732) (lf 17248919785) (lf 17248919785))) (node (node (lf 1302683) (lf 139648916652158) (lf 8560262110191096102934) (lf 1302683)) (node (lf 1466539) (lf 7822131141761518780444) (lf 1466539) (lf 1466539)) (node (lf 614427) (lf 9371864819434403758126) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 1071941933398343700) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3277079) (lf 1130512370469748792) (lf 9597689991)) (node (lf 101716168319113) (lf 1008905279020490804) (lf 9076897071433748742214) (lf 101716168319113)) (node (lf 47834058006599) (lf 123155772080156) (lf 47834058006599) (lf 47834058006599)) (node (lf 843811) (lf 9298059838636526469184) (lf 843811) (lf 843811))) (node (node (lf 6346382602072256233604) (lf 3408193) (lf 1108015261108060268) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 1135030262339436640) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784583) (lf 11678318638) (lf 52232238784583) (lf 52232238784583)) (node (lf 1049465172316979368) (lf 9372081013107238862932) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1237015) (lf 3482023) (lf 9076689873965052117004) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1135002773273673774) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 900814488709169196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 1044920335097200652) (lf 2007157) (lf 2007157))) (node (node (lf 2080563215) (lf 1134992876326379548) (lf 1062939679261327396) (lf 2080563215)) (node (lf 8389107757) (lf 7527046286976412385308) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 7896026217641687826484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634747998) (lf 1130531059885998102) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 145140366778374) (lf 3195173) (lf 1044943975603830854) (lf 145140366778374)) (node (lf 15772000427) (lf 918839888039215168) (lf 9076861052532334362712) (lf 15772000427)) (node (lf 48933703852103) (lf 7084360459103108497438) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 117660629778496) (lf 7047258149) (lf 7047258149))) (node (node (lf 96216999387271) (lf 3408207) (lf 8707493781512778776584) (lf 96216999387271)) (node (lf 12282405043) (lf 918820095554846748) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 1135012670488936512) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980484331) (lf 1130481580922486792) (lf 16980484331) (lf 16980484331))) (node (node (lf 12282159239) (lf 3473789) (lf 891790796914212878) (lf 12282159239)) (node (lf 1405158271937331252) (lf 105562780581952) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116066455) (lf 8265105209906579554348) (lf 135804116066455) (lf 135804116066455)) (node (lf 1103514964915290292) (lf 85221681004558) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 303139) (lf 10940039198) (lf 972868784883367974) (lf 303139)) (node (lf 4362592287) (lf 9371729701549977747484) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 9298077846437966217268) (lf 14832804045) (lf 14832804045)) (node (lf 70927023841345) (lf 90168208523300) (lf 70927023841345) (lf 70927023841345)))))))
set_option maxRecDepth 524288 in
private def p40813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210a1bbc6bf00ca11e21bac375076e0ddaa0bc05103be05b2a0ac6890dbd504e02880a300154d8e0ff9362a8230804a01540f882a4a9aa06c201069e08e49c686d0a817222ca04c96b10a5501e2b98478a80b080411b939b00f9500e3518057047150061008123069a08e49ffc16f27fb22349fdc95910bd0d0e0358476867f0d0c1d7833ea7f317dc9fbc6230c914c060389300a7eb05f43158584a7e7054430185449be315c42394d35a7e637c41ef8d34a7e70f541e783d11a794fc63b48c528f0717dc2d486488efb1e0c333877ca7df17ec40a864ca7db25fc44cc95f11312276472889ca7d71a8436753e984ea0b5a9f3c69904594f9629a85dea7c7029c06f53e18ea61dea9efc75327bb1a543bd53db814e038c2fc93b927654f6620c841d04a14f5e20b836ea56b0b5c3d992b4a7ab236c4a7421583fe00b414f8214a7a7029c08553d1814e041a9e7c0a701c54f3609280a700414f2e3dc87b710394f263a9877e8f4f1e9c33687aaa6e30eac9b88976a78f08149e2c6c104a119462fb85f908b5193e32885c30c9d4f0e4c888d98756239446c53c186b64efe4c588c192e223029dec7a50f460db42c153bb86d2160a0ecc1bd03b14ee63138648a76f14443ae53b592ea258a9d9c0a702114ec6103827d00414ebe23493ada70601fa9d5c04f270d4ea61a78238a74f0b1c5a853a5882210ca9d1c0190ced4e863578469887e11a29cbc029272d4e7e21f805b08d52596441895912c947f610286bd0ced44568fe912500b644528fec04d009e47f29cec20106ae01dc11c939ba57620ea2b6c12b0ada14629ccc2c716ad4e5e0ff8483009a08549cac07b10ff21fc4ba883ca7272524456c96b11594e46366938f846e4e3695d8944921724cc485538b92e622a29c4d36b120d4e1e21f8469270b01ec9c1c8e712e620ea9c0c48f09023c6a9bfd073062a3f029bec52526f725f4488c97112214de62519377807211629bac6770f761d642ef537395e22cb40f88b0aa6e3261c467536f87fa10c29b6c43f08c94dae4b988e6a6d30d3c676536783fe08523e1c7b10f854d960ef8b0a8eab1eec3aa85dea6c70c5433f802f042d4d861c1888712e6231a9afc7770fa94d7625685e509814d6e0be862b03dd03a631684210fed0396072800f01d14afe20c92bea6b31ee4314879f0fe94d5e3b9876f0ced4d561ef86f70f8d4d4e49c893b11c107ae0df81ea8faf1ee420a862510261fd435c83e90bf61f5c9a7c6e726911326312934e8987130c2db84c8a6a3178c2ca8640a69f1ee4409934d882a1fda9a5c6050fad4d263db87d50fae1d4c3478676887b080c01b86970662097c115443b887a0eb421d534780861152412c00b104a208a989c06f26254d164c28934a62715fc9895343883e1fe29a0c68b08a54cfe102836504b6093a4b4c67f0429232e20d92f68a7f15c423c45338a6614fc2ef482b8d3a1b42410c8c711962084415896912961e4c32a86ce8a6f14c429b85dea67b0c1c1e5533b8bfe135a998c2ff06e1232699488c8800f001c000933107051fe63dc87f8a673256446553378406011401053358a1e177a999c329066a0f2a998c13d1f2e2322997c49726494cb634884d108b53e5e4ba885692af25cc4ab4f959f2e3e542ef532b8d32011422b532992ea21fa993c7530f514c9635a84768163070c058492392b2248a991c6bb0d860ba2990c3b105d94c7e00d8190a56f4adc481531d8f72094435e86c10ff14c6e3618476a6331b041275317840a0942950c5fd254123f61f881d682b723f44c389348293056c0a48020a62b05140aa802083af180c0eb53138d7e11ea988c39925c54c3e361847aa5fb06f497e530d840a1b0c128530b87ce10e2984c7130571213e4b5884ea60f0fa421c52fb837a4bea982c98711f921664ac885892ab25ac4aa48bb8ea61de241bc83711754c0e3db87d6a6031b0c1274917930e245a977d2ef122d20ce4198902912b25ec44a491f922e261c4bb491b9276247a417c82f12354bfe48f893b11894bce0de92f2a5fb181c97dc3e703b1037630380dca5f305f40d752f38c124bca97bc7b90fe54bd60df81c302114bce1fa81d8a5e322d44b8897ca5df261c45852ed84f60ba2975c6630f494ba641a8980a5cf1ae43d252e5930a25da971c3e508654b861cc8432a54f0e5495342f186f20efc17852df840e08241e552dd84f60ae296dc18303514b663db83f30e361f62961c7b125854b1e1fd92c690cf25ec43352d7a59a10c2459c97b11654b562868562a5a701bc23b52d185fe4b3e13d83eb07954b364bc88dea5970fb40a79298a5930b5c1d2835aa58f0bf41ad52c5872206ba961c5f50f894b060ab81b0a57f06fc0bd81eaa57b1a5422c52bb92e6221a086c10d002a043a95cc9910862238e41b88e2914f20dc453493d904224f433052b5a56a1f9295bc95f13194ad64c688a392be228a959ce3306fa37e244fc987113d4ac60928020a55f06fc0f6497992f625e2438c98710e14ab64c78875927621d24c2c98713094aae05982b8a5530e4c953c3e308654a961f582b4a54726144c388dc81bb06f406e92a187e2076294fc6110c2a32b241ac83510d94a765a480b7172d4a6e338866507ea182494c81d70fb2053c3bf41d7837a05440eb5299837a075a94bc09d03614a5637883c50bbd) (ReplayFast.packedGroup 6 0x223c46688af10ba11ac2a380a10e42471a050c2050fe60814050947d0499028610287ab239602848f187390e7e51d4a3d91e123ce0afc3928251100a0d143b38380814319e432c86570ea61ea41a2823d06da46a40508123232614f43e5877f23ce0c34215837e8d034cbc8ef868123c619e47fe91d328aa19b4359945f094214e47ff845926821de43bf9193007e18141f7914d03b6071c61a5455809e477c34091e30cf2195c329948123b6020442288db11de514c8f287530cae194c422884311b624cc477888f08d651542a3854f28da471aa40c04f00ea3ff43d584a10a723ffc03d84592682464c422803f11b64534477846b0a8e16c42fc81d5038e047c57e54298d5650a2a3cc8db12dd24fe4ba893f0cc1093e102824ea8e71ad424b94718d161b7a4adc8ed0e5224cc4ad5429809e10fc2a7846b11ce23ac4b989591076217ca14546b8036039a0f6d1dd265e07b29d6c07f108624cc44787218e4208da3eed1e52002081412d824f06c61ce439f87dca7531ab49d4408180fe000404047f3a3a2096c2adc367049d07b62ad91dd0fe607b48e347218e7251a48f041eda3a61abc027843f03da474439080270f56464c8ed93ad0a9e51aa390c6af0402013c21f807b275620f4422884312ea236c499893f11de223c2358ffb046e51c48f287890e4151c63578201046e10fca3841eda3a61abc027843f28ba46a4a398023004e508c3d5919323b6517c09286b300fe211442188db126623bc447846b28aa3fec2a38675068a1e9c0c880210842029c0f654738d5e0804027843f00f64eac41e8845108625d446d8933127e23bc4478ffb046e0d3ca3947f3a3ba1adc102855b200251e48e8825b049e0d9c1b187390e7e47943eec7f323c2479c3ee8d22a8f3477435b820523a6013c2ad947923b651fe03f88451086236c49988ef115e51fca2991e5087e0db48d4854f08d61a9ca375479a3ba1adc102855b23a6013c3d5807b108624cc4579479068a51fe128947d857e472ca3dc73f05ee10ac8f35479a3a6013c3d5807b108624cc4668902a8ef10a41c254758e7e479c21591caa8e74794a38c6b328aa1d34390c6610e4251be39c91e08f971d4c3e58778a8db1ea41b691a88ab74774997855aa8d706548d454698592472aa33c57f235151860e7815c900f080435683570471156e8ef91dd23a6156c4034fff80861b8a7fdc2010d5e08e2423c6b7267d1c9e42380a48ab7013c3d5807b108a236c477843f0ab6471c39391e5283e46a47fd86b7267e474402787ab00f6210c49988cd068a240e48183849ff7156c8e386b7009e1eac03d884511b623bc21f872723ca507c8d4933f23a2081412882bf2396013c3d5807b12c7210c49988af28ad1c9e02787ab00f6210c49988cd108a236c4ae88af0ab6471c477872706ce47441a2838506ce4744481c429239502860b5800b03ba0284077811122ed1c9e35b8205049e094412d82bf2396474448191e70e4e1a9ca304727887e11ac2a387a70fb61fa48f086e10e4d240e21582f68ab7013c3d5807b108624cc447884511b623bc21f82010d5e156c8f2941f047246a41a7819d23a11eae01180270f55156e3578201009e519c8d4807f1086156c4998345111e08e23d5d1930a761a2c371c4a108b1156e35986af040210fc7ff8ffb107a2114421897511b624cc8e5893f12c623bc4c9888f274211aca2a8239046e151c2ad874d0ea60d4c1aa82c705820b243d5866123c647843ed86e30e7a13d48f389030f82257c3b5880511aa0f3c1d5545d84020d34a2e5467833a519aa2ec23928ba221aa33c22f00ea099c2508d06a8b70b1c11b5455887e0804357823908d60d142a387a8900f476c8e9804f087e51548e386af100e516c8d494638a9e4eb69d6846aa8b7474ca2a91c728b6518c50986af0402013c03a811f023a00fc053807f0042210c0b98933111e08dca32c2bf0221518e8e586dd0d5e0804027807f10860e644998e5d111e10bc11b91e70592518639e91e0a8bf474c8ed804f23ca4eb4a29545d92e620ec03f545b97221b7459b4807a3a651548e386af0402476c027843f23a201fc422884311b624cc4778993111e514c2358239046e47942a38345057e472c16491e128861fa43ed91e7085618f44035459857e476c02780eb09da03c48f094430fd21fbc8f3864f03da18f458f5455a3b6474c10286b728aa096c99f824f23520d9c2a785871a31515635b820523b6474c027807523a201fc422884311b624cc47788af28a64794a2a91a906da094415f91cb28af10a417b545582be06baa29c43f0d56153423554518842513e31681eaa89b2534367544b869a0c649b09410a8570034a1554499266223aa23c1a5033e476c8c9854f02465082a22c67b0d9d07b610086af090e10fc8bb8ffd03da18b403f88451086236c49988ef111e11a4235823709da153415f91e123ca510e35c87ad288319c439b543f8d9e50f69b58944a87711f403f5439859208daa1bc6dd09511f363e683caa86b0c6409e458989324dda2c3c5870b9a1622a19c071263550c62d0850f0b0950be3a986950ced50b634a853926f150ae29c92bca85305bc001807ca84f1b0c24a8478a84b0d5ca085423805200948a65421887e11ac0b693fb11d5507e355855d08d550769f5804f2837253403e94199266)) (q (ReplayFast.packedGroup 6 0x223c45782370592478439e873923ce477c21782f90536453401f845708b217fc26685310b42177c3f687a684a3474c47491d104a2471c8ee91cb00b6208c004847d23ba476c34586df04a2471c243910f0d5e016c04b91d1239610a48ed89af0592478439e91e70c9e10ec31e8b84935f0804a3e48cf80b6233a474c8e923a52576394889111b625723f7c68b0fdd23a61288857221e066c474496791221db446d89669347203c492c6250c9923a612891c723a2472c02d91a9119f0d34a48885b910e25cc463947690af471c8e891cb00b6002423e91dd00ea099c34586df10471ac435991e123ca0b249d4888712e622a4a2b42518176476c128804f00b2443c0cd91a8817700248ee848728ce443a03fd1772396477435b820523a210fc004847d00ea1eac03b868b107a25d4411884d10ae01fc22c93411ffe00fc25c9193229a046409180a3282602f405d89af053604d48ef89a30e0250bc19f4251a396477434582508fdf14ec7ff4251a3ba002423e86b70dbe097488787ab040a474403b884312662334457842904a20bda355c987119e0eaa050c3510aba1aac8ee87ab0d1602847ff919302461be60b780770cb7217c4ac884081430d4429c807f23c6216c3a788db12de1e4a03fc51b0a7614e48c991e3024650d2004d1dd01420024035917700ca443c03891c7008e00348e5807f23b60b1c3458081107a2114421897511b624cc4a98925111e22bc077865b0ca61aa48f0849708ae116425c873d0e72146c17b91e723be1be4401859c80ff472c24d86b500fe210c499888f01de1ab46f891e48adf08041638081273608ca004c0a123ba474c2b7800900c6471c02f8061008e45dc8d486af290d1fa620a8811087100268ee8009014103be100945a80f31d4c3d14009a3a600248e386af221e15bc21f804701de019c0ce818102fe06548bb91db2326009c03c884511b623bc492945302da11ac8f291e111d21e9c8f187e90a42479c31e859c81df474c00491c7221e15bc02391a901de443c8e986af087e518c8ed465f91ce25cc41d808081df1eac03e91a90d5e10fc422884311b624cc477888f283e11ac8f285470d6603bc7fd83450f52199c170c4a10dbd03be8d4843f108a236c477941f23ca1abc2358547108624cc447820107220e647fd823723961e9c0b382c923c21fa43f787ed0dba479c0f5842f192900262b78047003201b403491d32352443c8bb80ef23b6096c35b811d0cbe0d1412582bf00121a9c8f082e128fd197e8d4917703be3ff4a1491e506ce092c589841d03cd03be12d86b70f56068c8c9812300f2211407788db0a8e157447791e502da0d9c8f087a70e66092a2b7c56f00c601840458089238e47448d4834d19d9119e2a78b1682db1a9c276846881df20ec4b9885d108a236c477883d12ea208c21f846b02da119c32f80ef001515be8e980470ade01b4033818102fe471c8e8910f22ee51c48ed943b23ca1abc1008081108a210c46d893311de223c9d08237023a5162a38c6af0f56501416391ca962f10fc58b456fa3a615bc8e886dd2352011c8879485238e01a4585d1a922ee077c7fe91cb023a10a45858b2d0826079a2b7d10f23a2474c2b78047235252148e386b728e15216357945c8adf15bc0d74b178d5e5214a48456f808e47448d4910f0f5601f44218933111e52448e3806922ee10fc42288db11de507c8f28ffd291e04742b781df03d22c5aa48c34d1ff5523e8d48ffd00d209048bb811d0f4e077c58b862d03d15236473897312421662402c80502d5522e35a849f08ed52261029300a8f71e4ca3c8890a877016ca1d40a1814251ec88748e98a8e15348f288538d664c9a004c055087e153c0ef846b284223a4004896b10a603caa43c1df288d5216390846aa907180c0ea548195fa2dec1f381d299db47448e5842919da51d467a547f82be3ff48bb81e703be2c82a3dd47b28dd51f611b82f727174e2c443547b813a025c5c85475881e0dbc1d78432a8df341ca36c099166d519e35b825d28bf1294a38545592e62172a24c34d04711a0601f8680a877514c39093a984024ea2a03c34f069a519c8f246fd8dc21bf29d6c75b07954cfe2a387a69327048c0b7480583ba4eca3f9c6b50936501a3eec66f00411f2e15f810a8f2310fc1ab941f1ff61c86a2488ec8d03135422b465989a613342ef453f8aee177a0f6c6b3093614fa050d1dd014207b232bc183035d0e0602794528143196432986810e42195c34080a10d6a08143ee91d1239602044218933119a22bc1c047678eae0f2a32bc6530d02196432b8721a38e01349d6465781421ad410291cb0fe61a040508081108624cc45788cd040a1ad41c0d47528f6094615f8251068a0e12050c6590ca6474c02780a10d6e1ac435991c723c2517c3d5807b108624cc4479469046d02868e980a128be013c34087ab00f60e048e3872123950e068f2804f0cae1eac03d884511b623bca0f91a9267e47441028843126622bc4b7865327561a0432a91cb0e7251ec8f082bf0e4a09441a287908143474c34080a10702471c027867923961c8403d802328461354a1d84568e43196432988431266223c11b82c928dd0e0610287f3040a476c8e9804f28fd028602786810cb2195c32987ab275601ec41e8845108620ec4ba88db126625cc41188ef1326) (q (ReplayFast.packedGroup 6 0x2242410c85f0006474c350843f001223ac8ed8485033e064c8e891a90a9e11ac4768933111e208488791c69043002442f88eb23b6474c0c991a90a9e000c24286a1087e11ac4768933129a067c8e88205239610a441091e50006121435091df0d724002475c0090342217a473c4b509ad217e00191d328fa1214a3f91c728f2464c350843f001206648d4854f288e11ac01c88e711d625cc4ac892110be16642cd89930a3614840fa835723c6479434a875308b21dfc04c8395170d4e3e100882b05924e3aa3ec00928fa476a431c74f0aba0d5c431539184020b249c8547fa8f2464c00191d30012018c12c855b23ca51fc8ed84850a9a514c47389731242166428d852123c61a5401c8459033202642c38baca8ff0024a3ec1a528f3474ca3c947d0006476c2428d0728da0022a3ec009012e4a5c8ed8003090a2e42a3cd1d123260024a1691e3067e0c64674800928e3025c5b4486382de1e4ca3c8862a8d34ea49c6d38d0d9d4c66102836d2631208635083510aba20841c25463a85a478a8a6c23d27a53ff68c98ffd229a071ca40545f840a0d9c360824a8ab708142ad4df18d7e37c2a2cc937121f25ec48753018a9a3a62800c82b23c114ce21f9300800f40047fe851b000e0c6429991e2a8931d542ef812b0a314f962a093e4a3bf010c00186cf288a19e433e91df23c61d4c2a1942f08b61c143bc40098012472a9e2c67d0d9d08e61008238a21f0804351944880ff01b4102836d27890026887807f00112336021802080ff000c24880810006124442288db129e01fc32986d2908702041a2884312662334a3b5439809650a432d8992a6c308149b0530f80e24c3aa14c02700f94f5635d847aa603153c2354b0b84e2341a42ec201287108ee35d8478801308ec8ed8009221e2c2ca1485470ae215cc8f291a927aa068c8c980270246000c34f939d00ee471c41d8205260225cc1a2885d02dd50a688791db285211f458581a32326009c004823b27aa51648d4945b80de11d2a2cc077108624cc447945908f21a6c35f86c323ca4e748e35459800601c403591c725a645da585d42908fa08ec8ed800923a22c2c2b8857323ca46a41a88cf328660dd2585d1d1221e50a423e823b23b60024585919328b201bc23c869b0d861aec21491c723c2013416489aea8b347448d4945908f21afc36191e506ea0d446795459800601c4a1591c72896478a585d42908fa08ec8ed80090a76010c22c81970cc611e40358b0aa853476c004942904754f5602693d5040a471aa1ac6c30df150a68ed84951a0d4f56026804b238e46a49b0c36526014b4e35180ee8df301ac23d423b8476474a2bdc67d27d5156e360855a8477443c00184890d4208ec42288db129e01fa11dc0030912020203fc6d10005002600186c704e200240ce91a88013002424a800908fa443c02580030d8e09c413591d3087e1a8411d941f08d647942a386c106ce15ea004d10f00061b1c138826b00fe0d1437c8008a3bb4f5442246f98096000c21f86a1091208eca0f846b23ca151c360857ba64e478c33e81a32326009ca0e423b8006122432f407f8096068c8c98027024601fc8e980710d8611e42a386f880ff000c24483911c650026a1991d28007477403f86b5001211f40018823221d000e8ee807f0d6a002423e92d300064d8402691dd00fe1ad4004847d20023ff41ab91e50d16472c11d800d00d6116422b91770bfe0b1ca1484730a7f15ec29f5429899a132c8a6942323be01dc14d940190860bd449988ae8fe711f423b47ab80de1fca001d1cb23ba01fc35a800908fa50048f287ab23b6000c969d2d32351000e9b08201009a1ab411c888d12b2217c4438973107615440b7800300ed1eae9b08201009a50048f286ad047247743d5888712e620ec9b0804d00ed5006004847d23ba01fc35a9361009a0804a0991a9047601ac8bb82c70466221c446897312b220ec42f9400a82701bc2bf8478a80300249b0804d23ba01fc35a847d00ee000c0b7854708e54d868ee807f0d6a002423e80bb238d254e02b9400919f17fc2a248578d6a208e0328476847701fc004847d264a477205dc07108ed028649988cc80ff02ec02391d3087e477403f910f00c2018c02f91a9238e45dc10086af01421ac435991e123ca0b44276855d06ae08ea050c07f221e02848ee826528bd028603f910f23a2472c05d8063238e01848d488cf23a501fe05d804723a600248ee848723b61eac03f869b0d6e1ac48e391e10402504c8e5407f8176011c00491d3090e476c8ee847d0d161b7c03f91cb04b6471c35780a08fdb25d44a940a1833a1fb203fd1d10012474c24391db0176011c42b806d00d246a4050807f23c908ee11d872108d909461a79361275102ee8e9800923ba094441191db090e02ec88791c704ca517c100805b0d5e1ac43598199033e47848f291a923261534091835702de217c4ac888d28d208ea428c97310a1208e0d291cb23ba443c02787ab10461a6c35b86b1238e47841009413859208dc9ffc88712e6479e41d807691d3013c09188e89047472c887819d10453ffe9c582f499db044464ac2bf05e92c5e00d811091d30d5c2ae93ff1ff5208e027800923ba11f434586df04b6471c35787eda352477412d91c704021a2c3d5800908fa40047fe839100ee4e7442191e51266) (ReplayFast.packedGroup 6 0xa0c33b54a1928e1b22a4fc54308b55276054828481ef014407b549b882610e207bc1df01ed505e09194168a0f18fc28354998a9e2e7aa4bc41b079552562fd87d0a9270ec40ec54918d22116aa47c057221d521e31d8506a90b1084a41c62d255d52069b5894527d5242e283890b0da1052e0a5812c8e4308e4390846aa8ff14ec22c547d875a0de2a34c03928431a2c22b541f8b9e1932a0ec6b30dbd504e0f38419083a0922a06c3e72531502e20981e6a80f025c6834dc39b86059c6cc540384ba018c04f53fd8d6601e29fcc20500414f9e182812ca7b32dfc0fb8b009d27181c0ea4c9f9d264e4464f53bd8b9e19229dbc4e30a9e3a429d0c9230b3718ec2cd539d90ee1702369c45708aa1a542a246d18da6194c36853918c4e07a29c7c54325794e260328474a6bf3a640b38e32a6bb2cc427f8b34a6b718b40f75359896a02c29aacff71ff2177a178c41705e14c6e98d8ffca69b1a8423452d380a64b4a9a5c6a3046d242e485894ca63b1a84234931ba712141a94ad2951ff94c663488456a61b030401052d9903610ea963c627255d4b0e2fe81d4a2f3138c2709178a54303d4a058236a53701548ef86af058e4a56477885f046d479635e824c8017216400551e18d8611e24c3c6b508f103b6076882481430144050497b8d824ef24bac04b273925ce02c942092e31a8ca06496d809a50124b5c489283925a6351939092c31a8c9c7495f8d4651a2128c04d04a1119e02d846692b3081498e49518f7a4a524a1c7bd253515ee242857a92830124969493b809a03ba3c8c05b0f2124e621f941e9267016ca48493183fe25a2497c7b126a924b63db935e8faf1f5c264492b89fa4d723e4c7b10f91084e0ff8212842307fc108421783fe085a0e6c1b5039923961be92c683c306dc0f04233840208ca235c43f08d508de1008236846b080411a47e18f661f823f3c7b30fcd1f8e3d987e28fbf1ecc3ef47c58f621f12236c43f08d91f1e3d887c68fcb1ecc3f2487791ca21da437c8e510dd234649d88d0814b24ec05248fb927624e246dc93b11f5211646d8844905b24cc41648ed926623b242ac93310a91b964af86e49053257c414403192be00c247cc95f11f11d464b8875080bb25c402e48b592e222d2425c97b109520c64bd88308e4f25ec39348f592f623d2469c98711a522f64c388bc925325644b6490992d6242243dc96b10f521364ba884c903f25cc40f475192c21d42372c9510dc919864a18660924f250433045c19262170246bc92b0b81235649685c091a7249c2e048d1925e1702425c9290b810eae46b83aa9093234c1d5483991aa0eaa418c8d10755029642580a490532124052405d90720172018c8310061002e414800a904f209c005481f903e002a416c82d0015477e357805b09c611a28edc1bd2905474e35d847282db01540b651d18bfa4ee28e5c59f27f13fee02d8ffa8703121c1c051c7840a4f628c9c20327cd45de3dd93b6842b1a0c10a4ffd80b64e824b7c1bf26b5253e3db934a9123104497148618f724d32423c1bd254104b60e0812c8ebb1eec3ae4285840e0a123f8c7b90fe11fd63dc87f48fef1ee43fb424d840a0932125c2050495074e0de81d283ab06f40ea41db837a076a116c203045908ae101822a844f080c1134229840608a2124c20504911bc63de86f08fab1edc3ea47d38f6e1f4a3e8c7b70fa10c2e104830a83d306fc0f441ef837e07ba0f3c1bf03cd1f663db87d890430f84961465580da4c62232c6bf28250dde0368846857b106c9ac40e98f7203a20b8c0712619043e30292d88013071c58240078d4210fca1f84648007001c8e9882100b6471c1bb800903324744001819b23b6121402a917700c205c404e8099021e0afc17191e1239620ac21491df1291043e102810f02f609220b8c0090006001c8e9882100b6471c1bb819b23b6121401c820500aa45dc0308171012e0af40bb8183004203ec124417180120ddc0cc91d100c2001c8e9882100aa45dc02d91c70006064c0cd91db090a00e48e58429040a3ff40b880a7070b05cc01042bd9a02118c681417180120ddc0cc91d10852000c00391d30336476c2428193104201548bb806127663ff2003d40300120ddc030931b00120ddc003819923a1001e0b891c7280600241bb806108ea501c1bb80090326464ca01806108ea05dc23b86630cde15f401c858908ae008425a800682e3471ca01800906ee018423a94070006151c98991e50d464ea444888db129e25bc3c986550d9502860ef842902e20e140508860856f0adc1d882bca35304bc0d5437786ee00248d493fd00b2474c03186c308ee500e24c8008a7fb51f41bb50018d86221e24c847686ef46a48e3888700ae2084004849906ed240e2e083ab200224ba1bbc90323b6002402b882100ca000c1bb819f232651fc02b820113264ff4a01547f86ae4794490c6bf08ed240e00480571042000c35192d123ca0d5ca08889111b6253c49086cb00050dde1bb8008910f46a48e391d1069a000ca08888712e6231c48143778a8e15441bb91e4a8fb51f40049463104151f6004809d28d951e635d8476a8c7019498d54478d3e4e34a1252d1893a15c41bb46818d221a028f1c41725a1477e45682f690db21b41d590019276235a490c009000619f4a3148eb80c609642ad485f91b6)))) (q (q (ReplayFast.packedGroup 6 0x469c6748319062a4a348f8803716671a5c11548ef961a002c87190df094e097447786b7034247c4a0a91a7251a0c6c6744b0d801650b41bd8b0d067e2c4e0d0800a961b437c87188ef04aa018c5868b13049d2c3686f90e311de09540318b0d049a2c4e35e8744961b0bfc1bd800b082e066c1b9482785fe105c1b9400b904e002a4b9c2f527261b4209fc5c30b09002e0058065027e11dc485c6bb0e8921661f592dc827f522c005405182ee04b2005c00b012e49fc92e8051250e12144138d0680a3497493f813f00a247c442c8263006e1a3411583eb104e002c917890b2322044c15c83b9254e25cc91e8af5885233d24b9d17310b20fac413925d00a247c493f832f0332469c0e991c30b0e071c2a78c32921749cc86f90e300a247c4477920524ba49fc271863b263523be131803700c60d2242cc00b012e01448f880372981209e04c800a80a3002c93f922f00a2044c9399173005a0a54413925d08fe216425292870cfe24c43508883a652528242cd27f00160144939811304160adc9179173052a209c92e847f012e331a413c05f093251e4992874480a349cc02891c3232249fc31d8061104e014c02a920520024972413c061104e216427184e5297e497242cc82700c249fc9178859250e4c9492e847f25362c346804859a4fe122c4854805929a1b42028d19124fe0144939863b104e20149438859110611fc42b48838c76077c0af8c9e90b3138c42b4805a3220144939927f0c76209c0ef815f0916201492e8065193e1394a5f482788fa1264252925d250e2016271931c8f971734324400b807249fc413925d001604fe23f92728143071c579400ba4fe002c413925d100a1f2c94391f100c248bc05086530cf21a1494684a511de4e3ca018459234e481428d802f00b625cc108887d11064aec42c80ef027e46440e394b7014e45ca4b9d27f050e0a548b99273253618ec8c893db171d02863e5928723e225cc8f8922f061a064c0cc91a7247a00bc21480a1042d26ce02d86af10b925ce2528b6311df0184a5e8265032648f418a91a68f9747c435084850cfe066491e86cf128e4ca49b187ca900b002c93f88ef250e00dc4b9809d100925ce030946d013d23be005927f245e098c0cc923d24e610a431d8b35165a217e40d864e904f002c93f849900c220149929286900b49cc2458b908f97064c8d340a191920e1a005c7cb24ba0194005869b104e11da005c7cb24ba002c2a384992711002e8e1800b23220144917885f240a0b1c11b888d27f62014917819f247a0d34050485f8f96497424c87cb28c649723e5c00b0f9649fa402d417234d1f2e8e19191173e49ca005c00b22e600cc8e1927f00be1f2c04f847d100a481402b849924ba153c357846b11de217c499923d033e469c091897303ba4f4415f8236900b017c3e591e5001645cc019809f100a129494348058d8e1d123e5c00b22e6470c93f880523e21f2c23e89b3240a0974943867f0932497402c854f0d42520423549b388fa26cc02b80a700be153c357846b11de217ca5a47cba4fe470c0059173100a47c402f922f0f9648f412c8265240a4a1c02b867f15ea49742c384850a9e2e3257acaf512d252fa57ac48b24e5231e23b925c90b7153c23f846a8f97017c01991c3100a47c4053885b118e4ce495d894b16262bd4943825d240a015c3e5823295eb0dec8f8805f0d8e19fc134914d295a2bd49454b1380be0d141a69205280652b4943928b0cfe2bd634e86ca90b7216c1a28af5069a4a1c586c25d24092bd61bd91f100be00cc91786c70cfe09a4a56928b0d3a1b2c4a3932926c6469c2148387062e4e3c946485ba8ee48ba402c0a700be097c12a8263247a48149438057221e0d3444693fb266e0484402400ba38648bc0059191104e2bd4586825f04aa098c91e9205250e015c887834d10b52c36059922f23e20adc14a8b4895eb017c01c809e904f209c4d9c49924b9209e93f91c3013a11742a785871665002e005882713660274075922f0116067ca0981e7247a10a4902841d08264e9a4d9c09d234e48bc07580b30116504c0f381c7240a0eb420e82c703a62bd2413c00b238602749b243498d6e1a3414cc24f049a08ac8f1822881731a64115400ba45e03ac05991c324fe002c8d38035033e48f421481df104e2c5421d87fb01720a2e1f2843302770ee415c40b9a45e470c0ef8429162a04ec8f880eb21ba438405c829905160d24953919286930fe4208840f082a2c3c5898b2505960d243f0d3c30fc1209e0f381e92722104c3158b7b170a164c5c1413b81d602cc1058295056e02e659f940b1619002e91780a3238601440598123005646a40e3800b23e20adc0ff8295133a02e442788268017470c091927f04be00dc21e809f251a0194290925d0b0e04ec21f854f1366002aa60c699045152fea3c928a90af215c92e548b80ca522a5cfc15f0b1a1174271854f0b0e2e7aa5dd42d0342066ca5d54bd8072129404f4cef86f60dd41a68ceea977470c8d3944b251952e60a783ed0c0e4a6294ac6af00b60b242709294a96f1abc02d92bb296b1f2c11b54b3975a2ebca58c58f174d52be38a8744a95b0b8c35e9316a3cb0b8c8f254ab88320dca0b5c12302d514ce02c85328dd70e3c21942ab85561baca4e54a9913220e2a53c2ff06715296360824ca947) (q (ReplayFast.packedGroup 6 0x1abc03391c30016450c02686b10d1a04f491e86df08fa517209ec00d0d1a08a414382cf00ce470c115830d01ee1ac48c8920500d64974357800b2286013486e90e127a2535419891a7251a048c36f873d08fa49cc917929100fa141c41e883b107e137c26c8f97257622b409e81391ff608dc17c85230a3e0f4c1a983550582240a8c8c06923c9443e35186ce92770f9c21942f7809201da167c2f7221e481400591432322012486e90e112764e3c93f87ef250e4e6c8f8802928c619fc01486a3009220f441d9329257624c410b8941269608e417e83d7059a0b3ca26c6ab11260a929cdd10f240a0bdc021938f24fe14ec005914323221a648f3845924ba11f4939865f23bd4e3e17b944d250e49cc9cd938ea89b002c8a18491271f51dc88792050016450c8c8883b25764e3c9438941245d4e3e420892310764dac17b8043221e48148c880f70d621a2c939939b23be497424b84590a3611cc2a3859892770bdc021910f240a4644005914329be4a1c35194e1271e4a3433e893b24fe1244a26493ba9be4a1c17b804329c24e3c946910f240a1a8c0059143232214ec22c869923e2538c444893aa9c7002c8a1802526524c6c0d1923ca9c311f488792050016450c8c894df250e1a8ca50883b257624ee49d922ea9bf0bdc3f7927f0016450ca6f925d090e4644012910f240a0124939938523bd537e34582f70fde03dc3588043092e116429a94df0b9e4c94239806f0b09537e17b868b0086125c22c8541173e02cc26b54dd807e134c22b416b807a08a2076c83b28aa4aec41e820117060d34091865d046603b40b554db862a0842a6cc42b25210bde8d382f7250e5364917546d8d3251b2a6cd10f240a002c8a1802723220124969888f2832518ea31807a85ef002c8a180272322012403b910f240a464441f88ad245e0b1c07b873d05ee4a42a6bc685063601dc43f8216a9ab01049d354d38eae0c2aa30c03b28c10a6634c8045053153460368365049d02ee07b86bd001602ec8a1433780821a5c19b822aa99724642af547f807e11528f3c49528fd443e0059143232248bc88791e7299603dc35e8071299f1fcc4029476a99b19fc5c754c58d32011422d5387881e4a9a8f3c00b2286012407b92870dba1cf412b825b252247c491e802908564e1c41e883f10824ca4456933926360be4946829522e600fc9c791a7062a0e1a887d191245e03dca6292870e7a49cc94880f723ce48f435e94cd049a0afc9e8800b22860124887807b107e22b417bc42f05ed53368f3923d0016450c024807124ba138c283c00b2286120c9e8850700f5479e0059143009210ac8f3807124ba120c27180810a0f20fc4848506a3cf002c8a180f70d7a438c86f824d057e0bdc4579419270e008c01491e6a98b002c8a180f70d7a0124a6694c523e200a4a5e925d08ee11f4a6154c5808a03dc35e824d057e002c8a194c524ba11dc23e94c6a99b002c8a1807129974974a64c489298f201404054c589121a84040883f283222b44a682f50d9a0a1c33c8228a98701ec402d419100952fe45682f4a97b1a8424480290cfe4e4aa5dc285079552de3778284817711f424480bb24b952d633886650efd220e33f869d11062e3aa26d44d29430094024807aa903094c9b05477801602048a154278ae6509aa36c04508b14a2e012869d272503de07b92870016450c9459463891e49caa26d419289950fe005807b22854a2e94580f7250e002c8a19417810250644a6882aa82725349fdd41901014e4ea0d86cc8af7150c93f857b2519215e34e84e110ad03de9c9925d16264a2c9c9925d245e03dc902929524e503de945939324ba1a9c005914301ee438c86f8069282647c401493faa82701141a4540380864e3a9fdd3ab09c249ca9edc4c511f223529cdc00b228612343f7927ea72703dc035932ea3cf47c41a4c25706912176354885c82db050401040f7a45e4a2c005914323220b2c0b6923d23ce4aec428939b240a0ddc8e1939301ed479e0b6923d27a2002c8a1804923cd4f460059143004600a401391f1234e4e9e130868d12c70cbc115416d8016450c917928b12c6009c8d387ef24fe05b441d8081091a49ca0b6c00b22864aec9b5939b02da481492e8071265d05b6589816ca7371aa449d531b862e4c6a4b1d22f25160b2c00591430092258c9c3539389ca49ca9c3c00b00ee450a98ec06f26494c6e3428216a3c712cc37851a985fe0dca464c8c90705453634582e0a21f002c8a1848328e64972800c6b5092e505264fd39b046d30ce35a849b0dbd2e7e24b8456971b1b0c1264b358d4e013c01284e1270d2c4e0059143118f120c93944a789021b32005c00b094e069491e4857a87e11a2253c00b118e48145899287094e2cd43578856966b2cd45c64b8f805a0a549b34b3580162e3c8f8868516692e3e5899287118e48141bd800b04c6066c8e18375069a33ca5c6cb13250e231c902837b171e470c1ba834d170622249948b8d23e2098c6794b8d96264a1c005942d0fde4a348d3831917192e3e0cd800a971b00bc10b4b8380ae0d3411c4b638ae64e2259ad42d25192c4e00588c729764812463c00b0946231a586c52911df244446b48c7918e2c4c8d348c7961a09548f888ef250e19fc03193632652251c59a86cb0d42231a59ac69b0d952c36586800b0342) (ReplayFast.packedGroup 6 0x20fc45682f9052a45cc43d883b26d6096c90283830256497435789af057e1cf494885330c72470c033813c8af703dc05d922f0e7a10bc948437f82720724105852301ee0b3c0fe80a50016450c18a807d10824ce41bf80bb01ee1cf4a6c922e86ff0dec1bf834503cb0eac13341c981ee0b3c1c1812b24ba002c8a188c7017602948f88261247a002c8a181e5234e03dc16783830256497412b92050d5e48bc29181fd21ba4384a1f896d107620fc15f82c1058a4aec9b5887b115a3fec499846b068a0d1c8e18547065a077421481f9038e072441c8899054e0be20f2c04101ee0b3c1c1812b24ba02ec0528257240a1abc130923d0d1a148c0fe800b2286438c86f87ef08b249fc243943f08ce25b441d91c3057e4aec9b58067024a3fec2359337068a151c057832d03ca4f92291c0f7059e0e0c095925d017602940059143004600a4013802527a247c48d39173247a080c12b87ef014e2c4c902927f08ce470c283c0672561137e0fe82cf01ee0afc171920509371abc11b438381761b740524363862a0e0a154d395171d07f607b80bb0d620b3c0059143008e012c026804f2386481492e82e302e2060c23d40bb859e03dc0059143250e07f48f882a90096013402791c3240a4974a4082e3017605c491e8843245d0b96053811e85530aa492e928701ee1aec167806b299d0aa60fe91f1250e002c8a1845d06c6008c0138025234e45cc34c849b05520b9422c81a30951126e943800b22861224a0942e58a7615ea154c1fd23e2029416780f70016438c86f826f00d2029c34c82030042049c0a18145045a531415682a901ae0f2c172810a875701a4a564363a50e002c8a18489287e50644a6800b22861224368432d80ce2c5c0c843298cfe00a441e883b26524aec498821726960f5c13a80b885c300a49ca94cc83fb002c8a181fd24ba013ca5e928683fb082c05282cf01ee002c35d806b08f607f48b980a704e209aca5682e305c20d8c08883258c5607aa170d4ad05c6063c08841fda50e03dc35d82cf00d61fcc00591430052082c052922f299a09c41358885295a50641b2807b0096470a05cc6a3009a4d2c11c82fd08060b5c4518838814b04e4005914301ee0b3c8c89205009a02e48f8802900f650644a688411246029403586bb08f6151c095927303c64a1c24d859b24fd078e35181cb8cfe1b32052c1cb24ba029407b82cf232248140059143017247c402694bd09424a1a0e5d25d03c603dc1679191240a1abc21f81390016450c05c91f10052013410090dd21c249fc9d5807b107a20eca0c884526524aec9b5894d26ce085c7fd823708d614cc1eb82fd057e100c13a86170a922124460835b26361b3c3a892870e7a198425781ca83c7029405c91f10cfe4a1c93984a124fe03dc39e82cf2322481435781390016450c014804d275601ec26f84d910764aec9b58ffb046e11ac42d82bf080615240e5c1390016450c07b82cf2322481402680b923e200a403d883f10f649fc93992910c72072c3278cfb085e48ba0e5c2cf2386019c07590dd21c2108c09e917303f607f40f081cb273904f616780a7022207740fd40a5817247c407b813d250e1ac40528685282a4a32052c0f7027a4a1c91782cf23224814357800b2286013409c80b923e200a4939807b10764aec11b82c1058a4dac2358ffb107a4ca49d584d90e7a10fc10080eb21ba43849cb8217171e0a4c17982fd10920eac67a88c1014a10ec40f837b02c60d6a09ec2cf017247c407b9191240a002c8a1804d297904e616780f708fa04ac589925c825701aca3c40b981ee002c8a1813d017211f4a3c88c724b902e609591a7066e4a34005914301ee0b3c8c892050172497409e9479092e4a1c33e86a328261b3a095c13d0172497407b86bb059e11ec2a394790016450c8c89205009a1254939927f28524e8442040b9827a0b3c05c92870d1a0b840958139065a011411493372762029c15c413981724a1c346832882570b8400591430272469c01380b9250e1a3407b86b1059e464490286af027a080c02690e321be0044115832506620cb409591c3025a144c03e883b26d614cc371927e8257006c095875d0cee1bbc1e582e503c60442170c0f7001604e405c92870d6206c434682e0827302e4943868d01ee04f40059143059e4644902804d00824e9c11582290a0e0c9c1998125027220ec291807c8e43151c1a287208273049407b82cf23224814357800b2286013487190df25764dac7fd846b068a151c0c881e327620f2a05cc13912d6469c020832f017125ae09c800b2286009c4818331251a19f44b549038d320ca6022822a827303dc1679191240a1abc09e800b2286013487190df0a0e240c8d3802700fa25b441e883b28320afc7cb92bb26d6253434c8ffb08d60d142a393c5251a01141158229061a0ca419a8139003647940f181908273002c8a18027059e438c86f8111266e078c09083cb02720aa40e39172a3cb003c05693330455240e09e82cf0016450c19b8125251a19f44b58523804a45cc0539336827b0b3c033806b24ba002c8a1813d250e122428380f7232248149398523001a02e2291c00b22861224357804d065e0cc48d3928d004e19f403e9419129a129a283c0f7059e464490286af2386002c8a1804d28ba48f209ec0f7059e4644902806b24ba))) (q (ReplayFast.packedGroup 6 0x1e9c3c691c4a73b0dec4d1864f0c921fec3068e5d1bf238cc9af8e991d460ffc17e94eca1c3188c2d286489b7310544099540980b17eca98432386463014650424b8d82092a602cd071ac636e4aa890e107ce0f8c60250e1873210cc1db8df9273a075c0a781d30672080c10f8b91012e03040d881a70b6205dc8704db99b72554640d86eea8ef1da41904db9873236e4752c7fb087536e674f9551073255546dc83f9086536e6aa783992a3e1fa43758ea51b7251dc71a55559d3e5544206954f0732547c3758ea11b6e38cca3bc27505fa51daaa9c517025955461f3939caa9f1044970554d87ce1baaaa5c3e910320722aa4c1a30c9d551e1f49302aa8b0fa440c8438aa87188c2d285850b8a1922956c621081a1e34956554187c60e5421b553f80d20922a86d50d12f954f60c18372aa77103431087e4aa7318943254df7812e045a602cc0503e637daa9bc14f03a5148e16b852309e954d620892a6aa670f74414876910de260ca8e553190324c0aa97c7590a3154b61f188c8a55b059c3f392ad03c154ae4098924aa530c4c0e655278bf2268a330c5f70cc1131626285bb0c81549609781d2aa4716340d8552187ce10daa8fc81708754bf606a92fcaa3b1bdc2f887c8aa370fd498155198be224baa8bc3f503ad54561d28289063d46463b49190aa2704bc2935511895a1312a87c097072e06c2a86c9110a51091612293d68e071c3c3818676aa17023408f550988021f8a375c40f0dd5541e1ed87690f890c8e1918ca0aa0b0e34219550387e2034c0e98141029a020c04b93b1287d533e1f994ceaa0301bc0d754ff8bf21922a7dc0cf29f553f610c8338a9f7030c01054f98b9e135aa7bc69108b153d64688980a9e74b5c3e254f18baa135aa77c355097d53b63c6835b277f4efc3f154eb81ae047aa74c4ad097d05b62fe816c908f203c327416d908e4a6401d80c702d9539e17e919187b646443e254e58b4a193aa67c5fb299d538e34a8456a9b31ccc20f82e900d20bb2191c323172151e61f89478a9ab26143f243238646536472e83f129a95386a6a8e5ca9b30c8c87194d91cb9537e289812ca9b351e4a6ac1f11869533e40a9272a903205432754798bfa0b12871ce9f03ea3972191c3e517220c8c20a90e3086610e4953838f07321fec4068e331d3e51e49ce943f81a650faa3cc2731bf2101417e8ea128ef06dc3d885e707b61aac4bb87c50ed24e740eb8e96a87f074c15c82b3029a50faa31c61f01e20782a1fc693045550a61f290e286470c8c75153d1873202240d753c3882a0f944068438a74f053c19e53a184320cea9cbc3e511914a46287858286474a441f29397039210e421d83b9072a0c8c5c8939d0c120b12191cea106461ff474f432386464e729cbc81725220f949cb939d1722034c0e9819f023d4e6e06992f2a72f1fec750939727364e7674f81f318694e6e1f28433081e0ee4191c1d7064538be3928e2e86473a7c7198b911bf23a5c2f380d305fa0f6c3b481d305661f14097820b12fa22d4191539787ca3a7c5c881f3186a053c9c7c0d303a54a4640d929108754e0e31185a50c954d2e0418110a66712b427a52f1a77a135a958c15706794a461cc8d06a51b01a4010528785820d6293fc05f022149ce3899302a4bb260491ec8fb0c8148be38a80d70571481631392be85474fb415149338f661e3417e89328ea310743a851f18d7e11ca8f2c61d095a46328e1c7550efd469e39287e4a3234bc4190518d8fca4adc27a517386820efc15a514381660732871c415102610e2870c1810041437648b88f29f2f4b943e24b1791b6263a589c8d1131d25ae488852492674f0c3f348c9882210e2463c41105d9211630e845f0f1a1644286855e908717f4a0648418f1a1f8a41cc2fd0d551986311866090530f5c2f580b70fe704d40e6475182024b1a377c39908751b8e4098415261519862cf864a8b374b943f1457b82020bb2291c8a71209137e48d898e86ff1afc411435591b62602167d18d03be46fa162c0d303b10a4e29e877c83fb10340f087e302be1e141b941fb847a0b9a0f2c5fd25f507462fe81d88393103c1c78436827b013424386af027301f49c1846a81ef4c6c18b88c8817721fc04040a5807605740de81d10bbd002e07b82cf014a02ec1c1812b24ba002c357920504b60792005c37f0272072429180f7059e0e0c095925d03fa02ec05280eb0016450c86e90e1027a470c91782a903ca096c902807d03fe10fc41e883b26524aec9b593671ff611a4235829305120d541a9816310722094258882883cb0b3c005914303fa04e4291837f039248bc1549173014e082c05d80a501ee48f4133806905c601f4088883f03ba21ec939842903f61cf431f9290827b48bc07b82cf070604ac92e82c510764aec26f813d234e019c1bf81390392082c29181fd014a002c8a182a922e6029c088819502f607921bfc13d234e07241c1868528064a32162c13928ed04f62bd80f7059e0e0c095925d014a02ec1bf923d04b64814357922f027207240ff8523087e07f4075800b22864374870927300f64eac4d7883d107620fc26c82c1058a4aec4568ffb05f20a54149813d02460d4c4128829107104f609e927f06fe48f40ce91c2827b0b3c05d80a506fe48f491781c90af6002c8a180f724e604e40fe852300f6) (q (ReplayFast.packedGroup 6 0xae411080a112a20a6c2ee85cb0072135c78e84bd03fd02860e081c3266e02841108023205a3d0c3418f4111022214456941905ea0afcad282f71e753d0681693671e850286050829b0442008c7a084bd212e011400194cd11022214456941905ea0afcad282f71f113d062ee85cb09ae0a6c03a83b3078a0ae40ff46a588fa123c095907e83ff047c5a140a18142088401181ff0d062e3c44294190d4a349e02780768d4b1a0c5c7888528322204427829b0046349c23e8077000a012405e84bd0d49349e3418b8f110a5064440884f05360aa4a508005017a12f47c49079092e04aa352cf89025641e20ffc0a10382070c3529337053601d41d983c5057217742e58d2709ae000c0ff86dd025635742418ff69a4f12f400146a585360ecc1e282b90bba172cacf84d7000612f466441ff87660f1415c85dd0b96135c08c8003097a2d0a050c0a1057e08840ff86a512a300e477c4723a65222aa352c29b05ea22ac9948215008a00e478341ff878a0eec05082e905da0afc11080232b3e40b40ff868326ce1a76a5f888083ff008c2ee85d30b96176481686a505ea22bca0c808100ee11f4027872281430884acf902d2b4e56ac0508f0703fe4e2c7f541ffab3e56ac0508f0707660f1415c82212b4e40b401181ff0d4a4c5c34e825b1fe6254441f8993915a10a417c49518102008c2ee85d30b96176423e8077009e012c9aa8fc90306478234ec0231e0e1a94138900506ca3f2402580770d3a19ec2ee85d30b96176441f9419115a2534ad486cd1eee11f4244872386864d52352c69b0d861adc7fb9005009e19ec244939283ff070c0df8cc3059604447bb40a183fe0884acf95a7205a085444088ad2b5256ac81682210086070c0df811107660f1415c81bd1ee6045405041ffab560ecc1e282b90442567cad3902d0b96174c2ee85d912a2008c7a18ef90d064d9c43e92bb2b2a07fc7a3804d10b907fe3708f430d06008c9b39329128e21f4a2a89931ebe1adc12d93171e9e3d0c0ff801307660f04021868b1e7a0ce433b83150e9a286c693893d0d4a1c8c7b787971a7d264e34e86cd08fa12242488f531eb6010ca1391e102e23cf47a08547068a012c4c9559587660f1415c81c3037e565466155ab80720882ad4c2cb05e9569e8068f6700460854442941900723cb42ee85d30b9617640e181bf05ee04447ca538b85921aa402682f5271608daacac2cb02223cea816d02d2b2a3d8a816c295053640227bdcf7b05960b1c8164f7b8bba174c2e585d91ef60b247ca55a5838606fc088422187660f1415c85dd0b9608848258f4b2b3e135c7f7829f144e12f481f559f8382070c99b4221ab3e07040e18221052e0a6cad1d3371e8550160e181bf02220afca024a278382070c5138020ab434bd40e081c327f3008404b8a0a84430ecc1e282b927f207040e180212b42088450555a18386070401086690bba172cad0559f87660f1415c93f90bba07042e581c31ec60084101866920120a54505959f2b43135c22b559f87660f1415c82218ce619bc33a81c10386266c04d8220ab3b126424b826aa7f307040e193f8ab37013c03d5599a652565e4a386caab2b0a5c7a1492d8c020fbc496548d8a9a5234a2942998d8601c414c559382ae0e5c0d642218dba09ac1018021044219daac8c7010e1a19daac7c7bd2b1b1bb42ef558ba5e600eca765589830e063401055878c261ecc0da85e91095561614082ecaa231794a8855838e161bfc33b55818ee21dd433b557f883218ac0c781eaaafb19b4331877eaaf710640bd81e6aaf318ac0be81e8aaef13c4abac833123955ce315817d03d555c62058725256955be20c818b03cd438e34a940308b2036c0ed45d58baa173c2c24afb95f607cc58a4085810a04722cdc3f50fa90c8e1918ca10b36438aa8dc6092a3553b630494ecaac30f441799560aadb025c08f556b8d2e08b2a98c6092a6155a61c8824104cd559e2de8526aacb1d7c29442ef89fa395a175c2ef07720baaab1c15123b554de1f69536925f179492e892eaac309d4152555f8166045a2cdc3230b363972aaec4ad29e9556628688d2aa7b203ca70c7332ab1166e650832329c2166ca9e555b8bfa268aa9ec5fd13463a8aa03c0210ce612da9afc79f2a792c363be92308b3717f42cd90e11d31166e6508b9126be166c74b81510b56501a2cdd5571bf218841ff81b70a1a166c3c2878d1c662c3474780d525e607449618ea1075e0eb43ff85ed2a0e0dcc4bb815f032621c40f080eb022d2c3655095571bf218842fe81b7161a556c75092f329da03040668141032e00841ba82411a0d556e2f586210f6606dc3ff950712ee556c4694b0d8bd61ecca408e951d4212b43ff94f52a0d166eaab8df90bfa166c75083f525e653b4a4080d5025e3a3c2c685eb0a1a1eccaae87e30ff61f5474a875f095a2c32aaec9891096556e2568e948b371ffc2f6859b2a0d501e9af94070361556620f87f6a6bf0c8c650935f29c2555e2fe92caaaab262c3f15531829e53b29afc323194254c49af555181aa4bcaa98ce5d03e254c2405c5fb0c4a202c32655318bf6205432781a3186a53b61fa929885af1c9416b535fa6be0e44683535f86464d7c650539d81aa07529afd35f0bfa53829afd0e1273a16ac0ce877d1d2e37e47508e3326be3a643b489a31d46) (ReplayFast.packedGroup 6 0x12548f085a108a5349e25c81c30382081401080431f6e4cdc80283b3078211f4246850123c2114c85985390b3e432c1a0831b1a7102fe7af81c303824cdc8028295040a00840218fb7212e008c693848d2166509c7ee80bf1e9d349e7af81c303824cdc8028295040a00840218fb70046020405fc83d109a071c05f4a0f9e02096c78a94db110222b439f82f908563cda4e4c0431f5d271602693ff10b91a96997845d020e02e41e281c10766070c7af8f25212e4094012804d138a431c99b82b3200a09ac14a8b2702321a9415486532809271602681c103860b2442e888b115a0bd414a93372009266617495a487031a9c9d542f7805200947a14139809e4e141c041078142041c373813908fa02e41e281c107660f042ec81c30d224cdc15982f71df23c1c78e8295005a5334240848b11023c64790884f0d7604ac11d8efd023215c40ff899b097219dc229871d0ede1d7217bc1c3038204e499b810708fa02e424784891eae508c0019079299a04ac4428f8928320bda083c1c103864cdc09c80b9038606fc4cc8ef91e5a3c1c14a94cd110222b4ad482f51dfa0afc08f810693331244247848921223d5ca11909f000641e414a94cd11022214456941905ea0b2480f94271e9e3f5a4b4c83d00ed23ae09581188fbb19c438e465b809e52f231cc11f25e9112e02d8968853b111c0104139817207040e194c71df24cdc78394cd2652251c36840bb8dce47f205cc0bb208e02e409c9037053a3c3c2488081107a5064994894d0382070c99b87dd1fde008433f82050d9e1a8c80b429d8176411c05c81390cb60a7410182051fde405c134867f0d46283c36789450896126481d429d853a02ec82380b90cb6042214ec1c1038602540104139817202ec8238f4b0382070c0df829d0cb60c8c09c819f013a3e940e38021037a271209cc0bb208e02e414e865b1e9618e482b81391f9e07040e18f0f0096008405d9047040a405c35182031fde3d2c0168f0f04d6501408a8998827307040df819906d23c3c0c880250a8e15fc81d86a1009e04e231cc1c1037a070c31c8199032a3e940e380210406081413589c48c73411c0e081c31f9e008410182051fde405c33f9446853b02e42c680bb208e02842e985d91a6e18e480b88eb20ae27242c2829d08fa12148f0903a853b34dc14e88e89393415c0cc8f0f0922272404048eb9a6e06fc4758f0f0922020441e93290d22349c22483228cb7122c81f46398c72124401c8f0e8c731a8c69b86cf053b2534a0c803901023c3a05cc0bb208e02e414e80391e1e123c81f429d817200e405d9047017234dc14e802320863c3c31c865b00f534de33f80451fdd196e41e93291392415c32d8d27804601140218fef1f4a085c186831b2792414a32dd329004601147f7865b042d2726a0c894d11d31a7c36747dd808a010c7f793631f4918e6027804d009640ec80b94271f9d0a7634880a08173410c05d90471dea3d2c05081c10366070c81f8021040608143348fef202e00b433f86a30c721b344a38945129a4ca495d941926ce085c14e828f0cb653dc9bc84951e1e40ec59a94a10171196e29d85391f4a0c6c829463984063fbc33483b3078211f422c853b0a723e941a090530636298205dc1c1038602ec0108639208602ec05086871e96080c7f783b3037a0f043f784a11f4a116429c905306820c6c0e389c88c73028481f858d0ba6172c39f905b0c8e18e456d444b840a405c02d86af038206fc95d936b0a6611ac7e7854703220d147fd42218382070c3ee416f85d2044205dc02301421a1c7a583b30ba60eec1e080450072010c7f78f0f1f4a02ec2508221207e05bc80b87390e7e1fdc36f825b206e0ce421a8315089614e43be87112681112e82d83b30b961f546f781ed9c361ffc70e416f809a05bc81d86af09064eac27194051efd05be02687ab130e07b47e7854720ae048c7a783570cb605ba110cfa51e1e1adc35a86b3202e40ec82b88e91f9e067482b90171f4a3fbc1d983bb078240dc19c826706e20c541a78ce08177088405d413d8a9a04f2110c0391e1e11f424b903f20762cd439c904e817700e47879043207e123408440a1844202848258f4b017601147f7829f00723c3c01182151102221442794190896411c81f84bd091e02f4002807a8897011402184a11e96412c7f7829f1f4a0ecc1e282b90bba172c1e084d7207e4d0425e853920a60d0418d8d36817700e47879043017611f424384910895214e43f8076817700e478780451fde02ec10a444ba08e4c9481d40a184420ecc1e282b90142112a084c1bf064502460e181bf02560244084444b9ec6008c0228039008640b48048f291f76112c4298f41216e3d3c7f08d272186020403b8489009a420ca1390289a4f008c7a78fe10f56349c8414f4f809601da7a0c081091a426a429cf63107a20ec41f932925764dac4569367299a536c32986790d0a430c83590d91e8242dc42990832002096c81482f5009a03bc15f95a51f253d062ee85cb0a72135c2294853809e121c1c08cc708d6437c1c8854710a5112e01c8f29008a4024011844b08923d0441e883b26524dac9b38211299a1a1418690c321b2125c2509083216e0e043bf875321bd3d0623e808092a30ecc0de83c117be359c66481351a6e0e5c19c41ff814602f2050c3b3078a))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc27180f1210601bc35d847b0ae642dc08b86490c762c7a07ac0a30092197486a885101ea138c841806f26261aec23b838308fa1ab464f94a090a3012442a9409111e20fc11b94a10d5e1ab423e908308ca437a32ec2d10d52139495040f38402214495d8237046603cc32e8161103d266e2d785a508e5088611084769333138c31c495180be0282466c00d022122be0348110915733ec5e881f118e521fe5d7884f976621364008b868d4b17d41f087c68ca701c45c6463996022d1405b8b928ab74a745824503858e330a17bc48316690aa68148fe1210641ac84d86af09065172108c4bd1ad107fe1648fff10b9041e0f88b04812319a40104005800a0244102829c817f1a74a6640bd81321b7a048c0bf055202fc04892f4817312640954091817e02e4002959f07660f1415980bd0122041c04c812a820f17742e985cb0bb23d4c14a9354812306f4ad080350122023c7d581071ea502fe05e83b3078a567c15980050172028405f82f71ef61ce4281802d052a156ca668881109e1a4401c829d1336084404d8457097207fc7c280390442221a2adcf8f058e4092281cfeb058e3dda17bc0b9017e0eec1e282e7017a0eccacf82b3000a0bdc3378a15052a221c7fb42f7800a0a760e081c30072008205fc3bb078a0b9c05e800501723d4c7a38f3b058e07040e180390442008423b8a0d0136267a05ec0bf000a02e41e281c10776070c05e82e7053a3d1c79d84e3058e33645218b57011e008214ec3c5017a0eccacf82b3017e001405c80a107760f14173829d0382070c01c8221004219cc17b8f7b0e6e156c31c8a230a062a6231cc3b30136266c17987e9134d156e5058a110a070a542718f7685ef267c51f809b14190a760e081c30072008417b87391ef62854521829522f1042627182c71a5902f61d983c52b3e0acc05f80050172028414e82a9017a07040e1803900420bdc084809925e90bde1d983c108fa120423f94f7200a42cc29c853b052a432c7db834106362862154c3c50776266214ec45d03820ecc1e081c31e8e3d0c01c8021053a3d7c252810908fe3d6c3f7942d0e723cf47b5834105ee0c6c52c429d8d5e016c0e181bf0902078c4a292bb28ca08da0b7c203006e008205fc0bf0382070c99b8f57000a02e41e281c10766070c1598003052a05bc9fc42118382070c505802082df06f401a808f1f5e041e0e38bc4817f4bd480f8f57000a02e41e281c107660eec0e182e71f120b1c4cf8021006e0acc00182951675001605c83c50776070c0df80bf000a41e4108909f020e0ba480f8111059204647c484ed16ad041e0028f1d017e41e402782a901723d5c08386a5078a07041d981c3040a05bc1598003052a0a7412d88cd20c23ebc42994da853b000c14a90790d6e08140e085d30bb2070c010829d06ee156c2c58fd7215a1574666429d80060a5483c804f07660f04830829d08fa5054852833b088f0c5c662429d852a01ec41e932929b627220b7c0b9020e02fc35286b704220f141dd8257049a18e417640bd8e720282002c00502de0aa414e84fb0172041c05f86a5014217740e085d30b9617640e193370e720bdc2239355210e0a5405e93fb115d111e2ee85d30b9617640e181bf009e1384271900d1f2a0a54088807b057e500217bc4471ea50aa60e081c3266e0bda14ec16f017e0aa47a984830172028408386a527561a9c14e42a982de02e408380bf0d4a02841e281c10766070c99b82b30386070499b85dd0ba6172c2ec82a926aa0a546ba42a98386070499b84831aea0a54693416f8172041c05f86a501420f140e083b303863be478c933705663c1c39c82951e5a13845158021008605bc78040058382070c00282a9266e3c1a154c3b3078a082c15980051df202e414a80a1020e02fc352816f1e021ce478c81c103863cb42708a2b119905be1d983c504160acc77c80b9052a00b405f8f19020e1a9405083bb038606fc09782111e5a13846658b45141e05bc08c42118172028408380bf0e721a92002c0a10172041c05f86a50bba07042e985cb0bb2070c10884831ea64cdc9aa8295000a02f439c9086817b070c0df95a905ea51947c24005804a22ac457884d283202f40028076842302e408380bf0d4a08441548f52888f13847b342a98382070cad1804f014200a403d883f1212140c14ec7391ecd084667680b91a6e0ecc1e2820b05660a7405f81bd04222f7c5a18a271aba046402184491ace25441548faa84230ecc1e2820b056607040e182110042047c4cd421187660f1410582b30172009405f81bd0086111c2278b4117ba358408c82a91f5604d4040887f04210aa601281c3037e013c59a82a900f6194c41e932904220444a0281351f423efc11e94ac853b07040e18a0b19920a746634d378172041c05f86a5014217742e985cb0bb2567c9aa8d27966a349a281c4e10a0533b605c82950142041c05f86a519da2cd4acf8d278e724032676c2950382070c99b8ff68d4b3d7c792909720fe013c24180250382070c0df9337200a0a5403d82a9107e194c45693ab09c633b47c740bf820e02e405083c503820ecc0e186a5040a0084011932f1ebe3c9484b8691266e010c15990051f6e0a5405f84b91a4e34dc8598081107a20fc99488ad29b60bd483382bf02e20d141b283671fba433c2a894389a6f) (q (ReplayFast.packedGroup 6 0x224ab4408581fe02126b0c4fd2a2135760138f4e9a6f0fb49d347b587d64e82077c05301dd1b963da86e48e4f06ec3934aa98c422aa2420c4071081126e02d849a9a5b17b4a834d2787be5472162c3f1058933b602191e69273016449c4cc988264b1a195c3e703ad0ac634982b086530cac19442a98d2a0aa2641c045298130161f48c048b3718242cd4c7b894a51a2638c07123c131be0229192986718b40748975257e1ae43d44bdd882655ca5cfc6270b56192a5c6d32b0d020aca59ad29903b2029c0a44aa9881a1f8a52cc3ef02ae1ddc19e4a43847a4f5a420c619108128ae229860721c505b61f8816c944f034ca9b4a1990222182508c0d52ac5283e7ae8f5b0bbd28361dc83ad0569282e1f681d693a3034cab649c9902e4c1a4cfc627103619324ccc58f25a907ee20b81fa92eb18b421087f48b8312b42f585c092a305ec20c836e92834abc191488b877e0ebc10c82b490b70ba417680a72519215638a82b88c73010c9f294f68bbb181c0ec45d98e36253a2b7c41f0e664bda251c21904e1125e9e590b0878310849ad42b1807a0ac411643a1899613442ef435f8d1e02ea1aec35f07420d721ddc6c308f618ac8e381ea873f0e7c1ce88d48707185c28695770ac10e0601d81cf28d65182194c12729a50aa6021949e853b15c43d342218636085a0f1c00d08ed070e9c682368367019c088416f8732099a0b1c09f034a09a207ac4e1070103ce01f80e6812300f404840a1830606aa048c693056208a2043c2d109da370c63d40738382070c0484005800a426a023c6ad12e900160508f9301ea420c27180f3000a3d8c01f8047078a07041d981c3037e0ad403981630646021c04d8a110041058e0508f9301ea420c27180f3008e40241d983c1037e120423f90c3216e50b43f790d906823eec18d8c8314b2077c14e80611fc103d60028f63007e03cc24c8065044103ce0508047000a3d8c1e283b3056a047403940ed8382070c10280710041037e9ca93668143412c0239009000a3d8c1e281c10766070c15a807302263ca401480a100d6037c0108205205203b423e812b138a4352076c04d008e402401481bf064601ec24b9419218625340f140df800a00fc7b140a1800a3d8c0e081c321060284814820500d200fc01040a1800a3d8c1e2804707660ad403981131e52120c0df8323201200a402d807b1076506495d936b129a17640f190c280e706f40e1803f01bd011e0e081c3266e011c7f080f52095011e079908301da028481483c50776057c0238f9309c6412c17380732731011e825805f1e52028481480f3210603b40df879121be020419180a1205203cc84180ed252a435435c86af008e20eca0c92bb26d6253411c846b0bb20d142a390c3264e1b3433e90d881eb03cc84180ed014240a4033929b1f2501ce1e283bb01d6138c163807305ce021c6d940f380de3f840358f9300ca3ca402380ed014240a41e283bb037e03cc82582e7058e31a466b847119b6059c2b740f39f263f8407680a1205200147b1803d01e6430c351945d20d6412c16389411116223c456941905ea01ec143802723260cbc7dd40f39fc23e4c81483c507760f0424b826120960b9c835836f058e0d346cb40ed814240a4acf804701e63ca4241848f091a0e0c84190c3216e3f8403587ef1f263eec01380f504c23d3c076906a81eb1a3461940f3ab3e11f40028f63007a0ecc1e080652106120423f90c3216e098c34687ef285608ac05ac1a5067902860508f2900c605ba050c0a10382070c241908300e24cda050d59f008e01a4031807100da3e4c79490831fc2138c050908309c606fc0ef8c708143095c86186a1275d001605980f31f2603d400281b309463ca40798f9301660ca486180a1004a013403d883b26d64aec41e822f040217742e580b309ae06f40df806b00ce420c7f082a9087e1abc7fd846b04c2059c0b18c6f176e02d44124329894606cc0798f930bba172c05984d70382070c36393372656531403582e18b5a12a20d9c4a31e5200940798ef70366402431c90c3091e19fc42a9029009a4a2c03d82e1065121560798f93016601a4050463981e63e4c0598639000b40a403480048c7318e407ac4a31e5202cc07a463989463ca4026802501e63e4c0df807b10764aec9b583230bb306fc24b84a1210642dc3578ffb10b611ac11b83451fc2151c15f832c894703cc7c980b312a105be0e081c302dd03ce2ee85cb0166135c0798f290946138c841806500720a7424c866908ad128e0798f290bba172c05984d7078a0ecc0de85d30bb22154032806121063f844cc863905764cac2518583293242da4ccc065210606fc043832328d21204861485581e63ca42ee85cb0166135c05983c503820ecc0de81c3053a4cdc4e88aa9057602dc51540f381d617742e580b309ae0f141d981bd00ea03cc00282b9023201c44cc908281e702cc07980f58bba172c26b8483091e420c861868b173e003405040f38146012481480f51fc20094a50883b01e60b1c8254851865e151207ad02900920e0ca50883b26d6477c8418851257608e41a280f490a31a8c35690c321be125c23243838906123c246908321861eac85b40f5907e242441d936b01ea07040df91df210601bc0c88573290e42da07ac0f50146012432e90d500ea03ac05985d30b96) (ReplayFast.packedGroup 6 0x17140964c6798d20bcc6334b29867a1d4c86c8f76964f2c9c59455778dba4d02ab4c60f0abd2c9e1798b26aacf180c162551f802e00340ae551d8c36059c0f05515812e0472a88c60126ae1f52a83d2e50f8d541617e949eaa071a5c3bd54f982520f2a83fc421037a1ee41fa92df20fd536e06c836b829a074a094c36b025145e60079178a9af06640f554d38c521fda3acc7590bbd04a609494bea9830e5c10f809304cd52fe3ad830a8fe70f642f787f2a97b03acabd54ab8c0e0534a554a4382ea290a95cd2b910814b361ea837d1a5a4786966936e9edf0e3c21d47c382ce4f021d2c62b1edd0a860da83a505420732187c40723c10a3e1eb828f062e0c3c3e154b781664bca190c3cf064152b602082b2a957036c0ea54a987aa1f1a9bac6bf26e93d762e78f5ca9470e64a8f54a1880a1034727549f84ea0f5c41847c987b61f22a20c66d2881526e3b49240a9330f9ca4d45d987e6176294bc5ad252d087610e82b6a90f087413450478db6411aa41c01b002e042aa3bd3df0a8951ae20188388eaf1d5c3bd54698f3e50c2a32c71327261f4aa04ce852812393218fc2fd063d4d7e9af8e4c86131eec18483ca81c3006c00880e09d87186430e8ec2a8c3103ca8251e18c324782a2ec09304e151561a382d4a5c3104c9705447860a0dcaa1cc6a30471509e209942387ca10e2a0ac7110fa150261be8e16a80b0fec2008e4ea8031b743a5501f8836407a9ffc6b50ced4eae3af93aaa14b1434293431188324292150c315062252a415043a587ae0e929fdc7532afa1e929fcc41313914fb618982a0a7cb204421d4a43860a290a871c5130a220c2a16ec2dd21c50e96432886b0d5622641d2830f05414f4e0bd9474a783101c3c693c110811f0e46c89830f854f264088fc8a08755ec0bd904312a14f1e13d92dd056a00f4346822aa75f05d4a6f53ab84160c7a9d3c13528ed4e862fa813523214e66331877aa72b1a243bd539385720ad4599c03d16654e364048fc8a70b3934776935f8f1a3b829adc41113914d664c295089fff0e5c7ff534385da0ba403493b2a66b005400680e29fe7087c7f9532f87de1ddc30087d8a5eb08a401b833882d7053c0b59536a5ab130c1aa9518a59f0f8c9d252c988de12a2950c28101924d62335c6710cd61ea294ec207040a0ba2946c6290ff108a619c90d904514a2e9f682a6a3cf08fc17551e18f1a1f9a0c5c18b030a00828efd1a700da0b9a7ffc2ff1ffd3d3e3dd8f4ea34f0bb417386bd049d464e2ff9334a31b10847c25179801a042a871c0ad296d3e567ca8eeaa0ff1824a8d907f0dce03a27caceed0ffe3a120c7c421031e3e5286fc15f045e0dba0b5d0d902d60ce286cc3390d2e0cf286ac8f5121e13042de8524a19f181438887d8a003054c80050cb84ea0a82863c6b7262d430e01f93e2a16f185c9828917216713d42de8562a15b104c95750a58c56063c0f7509f8d7e1e9284dc4030816393a84bc413254d410e8218372a12310242058cba886f105421b5087850a0f2a380c72b0e0110de4088436a10718748c6424582fe091283fc97501d21ae49a45079882610da835c8170e261d0a833c5cf018e02c279ec0611e7941860f58067255d416e1f5815901b2074a82bc97720a72614420504fa7a6079a825c7790675411e36b8676859b0d1c16650438d8201a4126503f931221023f0c6b30f49146628c85de864f0c9c1e542cd88060d3c16687e0a07723041ae4f7b8c5a3dea81bc27104d2018c9e3502d8be212f43e3424b849605c4124806d0b0d25964b2876c92b318b42108958a05318b4074897503d64abc38f878502be03ac964502587aa1f1280fc79f0ff1405e0be81aa8e031c048f1500d84320ada39ac7352685402637982a4a00b1c5415b5001843e0cfa7ffc23d12a13fde07582d29fe7054c19c494f8e22253a7f7c71f0f0a3cda7f5c61d234d3f8602f806703513f760ce81ea9faf060423885869f9f055c1808fb69ebf08247af4fc98e6603a269bc3b71a6d3efe2e194f8870b05e41c24fbb80be027a7dbc17329bd3ebe0d881ab00c2027a7d5c5a10a1e4fca7d2c1c106024b3a7d0c5a7035d3dae0828f6a9f2b1e7c1b94f938ff654627c7c20b06713e2697488209f0b4abc0538f469eff18b495f4f7b87964abc0568f469eef1de419e4147828e05640104f298dba3ca27b9c50d0b813dbeac481ea9ebb12d47a3495992b201a4a4143c5877e0ec41e28f5c9ed7040c0104f67828600827b1c3030eb930ee2f885f518753d7e18080209e5b1e747964f5b85d23d6c1764f57a5323d5c0ec4f5da5be528c1e54c8f87fe0fec6474d9d87fa36727adc069049d3d5e01d80e29ea7076494c803b279d36761fd8d9c9e9f0c0c1e54f4b8cce198c3d44f4783d64abc7a1c06702153d0601f845a8eb31d6433b4f3d80be0f02142c0ad05093cee11182b69e6f18b421087f89e5b1e5c33b4b358c062cd2794c23d013a09ba792c7330dba1d12790c71f01d13c7644c956083f70a040fd4f1991b6226a78ac2ff29553c3e1f692988e5b1cb439886769e0f289ca814f01805e535a619cbdd18651976029865c8b6f16dcab34efd890e566a09cc48702713be61eb951490af120442b44a78d42129a515c695145526663078998877701c41dd4ef78cfa23a2110c68504413bd620d935e9b87))) (q (ReplayFast.packedGroup 6 0x1274b06405d80ba08e634d962080bb095412f961f00a64aec3dd87b900ba0d2c969823704720afc1a28599084e1afc2bf87ac884f4dac95d885d04720d1411b82bf0f721e9c3de87b90a8e11ac2134599868a587c95d885d26d6097c2cc907520de58b482f9453033641922ccd61f257621749b5825f076a17441de85c927523e64873962d08664234214939f0a8e064c1968fc32532027404b8c231f0a071c7b8434b80ba0954b0f936b0696407423584690a8e2d8cb14859896c740745add02f09c240822ccd03328a6066c811434b84aa1b444a589232c42198c24c85890a36516c2a385730b32408a02ec05d26260d2a213d62321110d2e12a825f2c3e014c1a583b5077a10cc214809d012e2dea02ec25504be587c029805d06960f0c1de8371076a1ee42198429084e40cc715809d064639843c6817d1cb5109e02d908d069e38aa1a5d05f00b6406a05cd02100b641ea02ec3bd04aa097c0af961f00a601d41da87af08ba02e471a80eb16c658b45ad82310806406c779903300ba40bca2b834b0586212421384331cb92d6e1de83c705d22d8c5ad8db728af408c80d9021076a17441de85c928ad58b61de825f16c6098c3de87bb076a17442e482030d7619dc349874b0866589632493ca96b72d8cb128db720ca418c2e885c90136192431d8b5aac4b2d8c1da85d1077a17241a790bf215e36dca2bc09b0866192431d8429170938d605c825504be587c02986d1129222b495d83c7077a0b9c71a945725a63e641a78f82a8af515c80d4e3584621ef43dc8f7d059640bc717c6bb0e6d02e604e825504be0f0c1de83711c65014e95d83bd0786406481c86a32c4a0dc482c834f27523fec11a8053207a02e47c04b63893a2d8a05cc7b9093202e471a8e2f20a1589695d936b2c4a40f4b15c6bf2c4158963dc849b1ff63ff49cf82bf068a151ca21905109c24102b0fc263128a587c3689048ac3f251412f825504c61b4483490272c3e4204b12943b0f2242d40cd8fdeac4b098c12a89450da2409cb0f90810d5e016c8689625046e223c476939f0a8e58acb14c6b92c5158ae81390c9252a4262b14c7bb0f721e8ab13c6630f45589613190d104aa409c3de87b9057e0b2486496238d721cdab10c7bd0f76080c34c8676ac3f098c12a825f1b2d587615f87369b2f409c83487bd078e176c3dd83c90ba20ef42e483c304061a6424c93750cee43441b886bb069e0ba486482c91b2d5116a2293c521b5586e35086a320395866811904525a63e32b00c3e92c01070e02d81c2ac2f0a5c9b3561580a60b1c0e1514f852e453ab09c063006e095404f47238e460be2a84c8012a1158461f381d2ac1f1ac435e826a83871a8c0e1560d83d60c8ab05c627082607aa599c331166558261a292bb1ff5581e014807aac0b013403d539f8d5e4e7a948c6232521580e1f487d2874b104c1d2560190321f52958c2ff07164ac2affc3e50dd557f620e862d290a07ac0b98f6aabf717a458255f98e2220243e855f787d2205c4a755dd86fa10c28f1c6b508e51c1638291e2aa1b34b43b4950caba710340f053d3871e4f4a794c3911e513bf60148efcaa3b0f4caee543f880a5472521c39114853b0e3098ec2a0030e5c800507987ce41e27dbc1451f6d30ee2f38c3a9fd7102c7f54b9f8bee2e7a110c02f0441480e014800283fb18840fe485ba53a216a499c407126547de1f8943e99df057c677486380b6218a0a5c44902960082184c4071b2907060e0830899ab10042058cd4a39b10041fe83fb1b45463e10295d2a2fb0ceca018338a2f747348bd918f059245f28e6d203239a47daafac3df0f8957ce19e95f1875a0dcaaeec3dd2bb957be00a800d01cd57b661a859318b101460a18050abd707dc64e55d78d16575aaf4c5390679579ea8c8b3eabcb56bc36f4f418d8619da26ac4d51e81578e32a858088f3198c23c55e1809a25c2aeac2032ba9577e30487d8abbb0f846ac4883891e220a0a5c5130295576e389932eabb3051c94c49af859226baaebc03f08b1575610382b48a2f17942f18e6480a3145c02855d38d865642ae8c5e50bc62e52ae7c297052a4592ae6c6890d1a0ceaaddd5bb172126be35489aeab971a2c22c55c9880e0d829dfc78d1cfd0d869df8360ab8f210471355c58bd217942f18c36ab8732cc2c78cb4ab833b9c2c78edcab7f0fbcac087d8ab7b0d3c679415987da056401f81d28fbb199c3ee5297872e055c94b55af840656baaddc501172d56e6068802082970c040a5405186020142adbc1f32b6b07d461655b3993a56c60fb8bc0987f179c2f485e5187d45de1db917698db2dec0fb8afc95e32cb40fb8af0976f31b40fa81f7176d56ae2f385e90bc63152636d5ab18d93d9e01d8f66ab5f081413355ad81ce047a931d24524c6122489555ab83e62f2a8b9c3eb22e5569e34884529e831a447a04c6798ce31b2ad2c3d307a20f545f455a380ca00dc04f54978f720bfca4b55a1877e0ec41a04f779eee39fa57dc301028604b2577cafb03ee07d4577559f96aa0bcc5a155958a0224ba593cb27165952ce032811ca44718c4a59520385960b1c90151cd85a2488a825c2030412412a8aac6d908b5177606a85dca09719d4334904aa1b3455414f91cc9e2339e42ca8e5c9e1b3c4478686aa9d57179c2f285e31d553dde2c78e7898d3) (q (ReplayFast.packedGroup 6 0x1b0c349867692cf03bc09c80531e361eb636196208cbf3a0c3928dac88d31af43de87b909c61cdc1718efe81df11a409c825700a603bc79386a11e26094c78b87bd0f760ed41de87b90d3258848fe82430d823cbc79a86d1128a4dac78f84e126da10cc2148e250f1a39d2234c13904ae014c0778f2708ba3f02077c13904ae53244b3865f299204e412b96210f7a1eec34c91fd21921a6c02780ef08d11666256861711dd0db63dd87b90d820db43d6429da8264f1212ac7bb0f72166209cc053053a3c2c09c8255203a40846cac48f2c421aeca0b902e84ab014c14e8f0b04aa04e48108d95206219f424489b3a826129a237c2b1023d0cbe3de87b90e6d0a7602981390d460cbc7898ef3128a4aec4d9834526d60a747918fe71e3611bc2458f1e88df58841a290731e6a3c4c1e383bd0d760ba47978f9d059211bc6db50738f761ee484f4fe78f72016c2429453273e4cfc79a429d8272014c19782551e263bcc4a292bb053a3cd4a12819d1e093f069c08f1e9f3b3c4c1e383bd0f720ba479782c91bb21e346e749b3846a3fec15f82c91e36365c797429d853a0d141b494111e090a763dd87b9053a4b9c78d89b31e5d3bce197805304aa04e435186cb0cfa36547984e5b9e3e122c79145998d7e15c43d1432f8b324aec4a281390d4609543dd87b7065e38d63658233091e1b422ccc04d0272166423e848f0912377a718c04d1bbf4104969885d214241ec0958f8a9b2f1ef43dc8e2e9b2b1eec3db832e970b1b345c1d1dd2c092c7e41d936b267e4e7a2ccd4c702710cbe198950282732c7c12a826100a63c9c813804d209204e4864885d111e07fca0c828700f6009c7dc832f18dd04e612a826121322c7c8138b630b325884130908100a63c9c10186b921a21e447ef8045170604e40ce90b49707019c01280271ec24f347dc4b63a04e41243de83c7077a1ee41738f910e6e4a6c35d9080963f095413080531e4e2c7c5adc96721012c7eb10825504c2409c0298f272092254c35d8c6f21920cbc7dc8b03804e27124b3c4832131254eb1086bb21920a1c02681ff20911c862ba87a28d5f1abc02d87bb0f721e8c39087a492731ef43dd93fe91db00940138f3e91531a643dd87b70ec5218eaf4946c8ec714e43bc45998d765882213c5710f590956029826f0dae588211bc34f06ae3f4a02cc7bb0f721f82029c25504be014c23e823700b20dfc21383c3077a0dbc2e887b90bae160c3d3453da0ca121482f442788fa51b41e183bd06de1ee42d087a6824714f43bc4059846e0164029847d04be09542cc84270ba2175c2c5946d285a146c29d812320ea40cc7f38fc3289643b2091c3b507860cf4b0d83bd06de1d8c80d8fd320be3ea4839812310c51d8eb0d87631f9a40747d1903106a2157418c8dde8ec70d3c3b18fe51f3a3f5433e83190e9e259c7fd4763a91e223449487630aba422ca258fac8ec70d3c3db89531c92377c3c987631f81109e2e885d70b160f0c1de836f084e41f482f901d1faa42341a685511c8d166611b805308fa17442eb85990b0a4e222ccc23704be0ed42e883bd0b9210cc0f586990b1215fc94c80970b5611b22bfc69919d9041e0838b8688db2bbc58f8b8503e22c0a11bc05308fa08dc236849d8ae6516a236c3c3077a095412f805308fa08dc2328371078e588435d82e9093a408c8229065217e11b485d449d84aa08dcb1086bb00a611f412f846500b2122c1e383bd05d20f0c1b890af2082408483190a108db0d3c235c2c91b3d08de02c8053033608dc213c4850697120484a4237a0fa122c83d42338cfa42a202ec2f5115222b495d894909361b2c33e903080b3097c12a82630f7241a4813904900b2420402d86af00ba0d141a790d12c421ae4864885d111e23b43d3854708da03be270909880bb412483483b5077a017421984291c55017681383c7077a0f0c1b896210d720ba48649049059241a41da83bd086610a46d7405984c6412412a902700a611f412f805900ba0b2416390c902563e4202ed02720d23f7c1a683c3077a0dbc23e83c701de04ac174805c81df409c8348fdf069a0f0c1de836f078e0b9c02ed04920d20ed41de805c80b301641318255204e097c834805308fa1194868834f07860ef41b89049078e0ed4b1682e900bb10cc2148d9480b3098c8248255204e0b24b1690c880a7098c029805900ba420202cc05304c6587c95d825f20d20954813904900b23f7c9b587b900b61abc24d8ffb273e217407782bf068a16642a3944321910176131825504be014c6cb904880b31ef43dc805717060d3442e869b046658748644053ac3e4dac95d825f04aa1ef41de87b90786014c02e836f00b21a8c969834b046e1eec2e887b90bae3f4c7ba805f084e3f9cb158fd50b06016c3d6885d0d723f8a213cfdb0ba2175c3c2834f2876161411a8fd505924f547f1434ba5a61a8c1a58fd31eea109c7f3834f1ff608d47ea82c9093a04ac7f144278f724b447ea805b09364e7c42e82bf0a8e510c7f1434b8d461ef43dc823780ae2e0ca12823710ba41bc83a82bf2c45016612a83c3077a097c02e836f2c3e4dac3dd87b91f9a0d2cb0d901d00b224e423584692066151c3d686b916b50d2e02e82551f9a097c80d83c3077a0dbc2e885d72c421afc819834b204616142a88351013a38c21a5c5d1077a) (ReplayFast.packedGroup 6 0x1e3469142c18386014c16081c30d32014c64180870f7a1eec101929521ae43244b18715265514261e383bd1e263c2c79386b105d23cbc27082c90daa36ca02ec08700ba14247898f0b252a3cba284c6c708ba588436281c300a6021c3dc804f0a12156403d80250a3e02444af904c8ab320ecb048b1e8a3f3d3494a8f688a13070c02982c1a05640bc04882f71e91017636381c32c42014c04386b900ba013c160902b01220804a6142c1809e588435c81c309c6021c160960489c71b1c34c808700a6009c100809100163ef44b8804120d90b06043880484031a640438053004a23b4020890880bb588435c871f087e070c34d805312060c3464182870d32021c3d78ef11e263c2c79a820100b625c478b833100823cc4781874f1dee19f402e8947128a0b049da893f26d61dac3b6939f1ffa17b428f855909b21b9446a41c3ac421bcc28485a909c6242c78d805319061bcc1e383b50572021c34c96210a1216a42718f270cf62d8c053869b0f6e1ee422e8b311e16256c0e186b90d9a0afc79a89450f221bd478280d71e852cc62d486f30d321ef43dd8b3096c73c4c79387bd0f763bfcb0a8f0b166347f43a244e38b52014c64186f3078e0ed415c9621010e31ec6cb86bd16c6138c7c39081207a407433d961489c7365c0298c830de60f1c1da82b916c6588435c86bd0b521a6c0438b3109c63df47cc8f9100b619ec3668791128a3dd495d936b0336514cb0c4b3180a6320c37983c7076a0ae459880d701324caa6cbc6f30b521d125b1c053120601141e185d704062d8a63dc05319061264ad180d726552d8e02f8113014e4ecc99b83851ece04b22d4c05319061bcc1e383b505721424b10869b010e17441de82390d621adc174895b094a16a463d495b9e363c4c7978f0b0dc21384164895b1ff91e262e885c92c49142637985090f1124267b08f491ee257847a84789ac421e2411c890a8f13014c64183c7076a0ae4b1080870f121b5499580d7165d1e260298c83078e0ed415c80752c42021c2e883bd09521d1499587310b53035c065c0cb1bbd1426b108f410d7a365c25086f30d36014c64180870bb617441de85c90e621e2431885a9298a12e426b80d71f0a04345b1867b0d9a252448485088f13365c25086f300a6240c1de87b70f721e243a54f419b2e128437987449bbf3d1c1914d9780a6176c379932b1906172426b80d7010e2e425c2c6a317093496164896c9a1b50cc8154b5b83365832595c2bf1b2d2c0e82f83bd07861acc35b908d08fa40724c9c2bf0592194c785493d8d7a1cda3c4d2a71039015602a84e326991bd69b592bb087e08047fd939f0f121e3449e8d250dea34324b3c05321b602447b649638daa19da4afd29521ad254e0c9960c90ab139c46943678f761ee436083670f4921462e883bd2c1911f61b8936884af016c4af40418082258a119c2c919ad021e23e932b04ae021c119847d00a60f1c1da85d1077a320cb10946d050e1adc35882cb245e0ba429e8f850a760434428868d203921461e383bd05d21a4c78f8f2f1e263c2c77f82c90f591a4e2418fb32042428458190408d1b3c6c844938b207914f621e8f1b20f6123483e443d887a3c7c23f8f22887b120c24390948597014c64183c7076a215212bc257010e08cc5ad8f2684af021c11980b5a7023c7c244907a810f014c481847d076a0f0ca3681570596021c820847f208a069421e408784ae018c029847d0d32588404182cb0a7a51b402f8061016a021a29ed02108fe408c0d2853c810f11f41de83c705ce17440f783c31eea3e2c23f84811f1a1a340d2941d0b421ac41b78086816b0b2c02982572c42020c1de83c700be018c173806107860b1c3d68fd916ae13b485086b10d1a1a4c05a47ad89c62d5a165c23304ae588404183bd078e017c03182e720f63e1c80e82cb207a0b1c8408b570d62139484442cb84ae01841198fd500c640740418053077a0f0c349905f034a0b2a349c37b069a0dbc595453d876a0f0c29e9022816b0ed41e180b5059514f60d0843da85a0cf2165c23308fa17242eb853d28da10f44284087810e3df47c186931f31021e043901b206640bc2ae83510596366a043c08720de439c349c55d19dd1a361de85d103de3e449b28fde84af11f402980370d1a027a119c47d04661a4c12b40b5a85a02d2349c0532b461a361e383b5190648bc99542338466109e11c82030d323bcc813805312a6320a119c47d091e124411982030d323bcc81096210d361b2c0268945257611746ef423388fa1ef42ed83c90ba2172410186791de64dd48108053077a0f0c481946d04660cc429c837120ca56f485f4257847211f40298f2719064cac12b867b0e2a3caa12bc2030d3217442e487bd0bb60f249ba8f3504723c9c78f847d28da146cb10869b00a6240c186848b1e4614e4798874f0eda4ed4acb41399e5e3c2c1e383bd05d204e478940b5834202d211cc2030d1a24e209cc2c919a503be3dd87b90d7e109a029c139047211f4a19823901de04e412b80531e364204247907a853b264c4a4423992ce03bc09c8257040608e434b8ef3298e420211cc1390f5a0a74379823912ce03bc09c82571e82420214ec23912ce03bc09c82030d261a64779829d21153d06a0994449de71ef43dd8f408d2703bc09c82570f7a1eec1019081218a)))) (q (q (ReplayFast.packedGroup 6 0x126c87482e905920b2c2148da48d5f01043dd87b919a61f8481b4363a0ee010480a90f7069e064c1b18fc689371ae435782cb88fe42c211ac7bd0f7208d4847805b093621749d482bf21d2588c87b423588ca43dc356834f059608d459590e89f831ae4357447d877a0f0c3c2847c817f0a5405f4fbd818a56e27d9c0cd26193e7675c88011cd13e660a794fc904f0e2c4134f8d883205ec1c591a89f07117c9264f7daa2653b27bac1012af53dc648888f690ab18643d9850d0bc6190449a8985122e1f8c3ef855f074621522bdc41d0af53d3631583c89e8717242e8864c9e830f840e64f038c5a377a1b0c2fd06c10e2620783889def10449764ef187ca553a71ac0d30565377e40688609b671ff4a8c4389871246a26cbc58f0d91365620a92f69abb0a7c14a92189a4b439414b905c98f701040018297208125be1e3896e976f0e3c96c4b63a5ca5462448c38f11212cc61db92a68247048c19c4b1f87ca4b824c9c29704010f2608083c892e7541ca9d497181d6557a4b7c0410569259e20a880d260d258e080948492c3117c277495f90064092445c41f1115056e0ad864092bb026408e495b8e22546a4a4c8110ddd24fe4088f6e92170e24215490987e61c4c3e948ed87e649ca455c6011153205c389954691171ccc1764863822254520edc3f503b51c8e1f1872290571084ab948058c0e4e723f6c39508751ebe1ea94f28f230f6c96b8d2c8edb02640d8476b91161ed2391c2ff07120cf237dc4fd125d1bd61a081a306751b964bc8d2c8d9b184ca8446c9a68a1902362c86f0b81095e12b8322859f0b3c907467d8c46160a32fc41312dd16a690891c9053e45422cec3b9056515fe3419616870f138437083868ab317ec31186468a131074ab943878d4e0e1a271c5c32531125e1f287e8886f0a548b6442b87c610da213c45f0cbd0f2620e92ae870f016c164895d10b90cde43489110a4d0b3e912855d235d0b2e1a782c904690b06024848f00f5037e027802901bd0a7634187ed26521bec10987bf061a1dea14cc3e71191095e313864a84731ddc95842018d0a0c5c2148723042507fea71854483bf4cac06b8c828387070c0ff8201091646dc0ef9182840346d40ef918083ff11fc24082ce8387070c0ef9187230a12148bf41c3a37646cc24291b882732f4c065c1f318e902e62fb8648810f2edc455405d8bf65802029c045008203b414c404184061eec3de8053010e320c34c89032c420c3402e80cb212a010483181390a36531482081c3213202e48fe94ae81731ef42ed83c90ba2172481080b90b124dd478f8251215d02e6810907b017250ec4b090af0d7242820e1c05d0082418c06590952c42021c11c86b30d6e41ec857943b204104e602e80cb212a58840438139213208e435986b720f602e4a4690ae8273032c02e90950082418c0298903061a021c82086d112964ce449183870b3a108c2158631092d0106065805d212a014c48186990b92175c1988041215215147d985211a29032e065805d02724262065c0cb00a6240c1da83c309421fbc431413980ba22a4854867d01960174831962100a6240c6418087076a0f0c3af833d0afe14ec83d94c50272428435e86b92042095c85741398d8e1c7ca5740cb80ba588434d80531206021c1988139215219f4364805d00a6240c19890a90272588406586c1215e19f43a786c320f61a640208fb3061a021c4a3894d276a50643b6851b26f23c7c013959a8273588406586b700ba4262065c05d2c42014c6418087078e0ed42e883bd0272426435884a105d24cac165922f019504e609c805d00a642bc481833121524084043867d221e251495d9425033a3f6209cc05312060cc4b1086b90d661afc02e8087208241ec85490212132428433e844a80bb0174029808728dd03d684490e70a9a42ea048d03d20b21534822405d8d32014c02e8091008203d409c84272c421a6c04390811f5a1ac435b8027207a4224692901c827303d4029869901220104481833100ba588434d8c83050e021c3de87bb0272422c7d6867d004e40f45c286cb203a25244a691fd115a506484482f52b52357415f8f871faa0d94a9f413984061a6477980f51b2a5884029890301ea080c34c8ef30ba217243de85db07924dd4048833103861a6c043804d09c601eca0c894d1c6903d6029805d19060a1cb1080871e3608e435d8f131e4e3cbc4c9897281230174b10869900a61ef42ed83c90ba20ef42e483c30406024478d8f171de64dd435d8f0b06e23cd41a78138812301740298c83050e588434c80870f7a1eec04886b70d8647f4840903d20be422414e882a812301740298c83050e58840488427210240f480e86b1009a07fc8444091810e531a02ec45d2c421a643de87bb00ba1adc8fe80910952014c64194af26550246100804f2c4201743de87bb0d3247f435b81c3010e014c28480f521ae02447b486d1004a506a07ac509010e014c16080f5066e14e447684d50e8914260e18053218a432404882f71ec10b0602781c305ee215c33e896684031ef43dd869900ba47f40e180531e563cbc04884e1023e2e8202ec1c32c42021c029805d0a120804826904901221ac47a682f720a10806043962100ba142402781c300a61ee416086b10d72431481390d10122080403d883b25764dac7fd939f0a3f) (q (ReplayFast.packedGroup 6 0x4f61ab846a81eb0f0c1de83790082403c7f690131f960b241ab8a3b01231b6c49c4061852e4e2a02cc05b00c20164119873d0e7e069402083c7076a0ad41de82e90f72024407a8d0919ae340409e8cc68467018402087bd078e1eec1da83bd0f72099439e873f0dae1b6c17482b50cee024407a8a99154e288c51f813d8e4a03dc82840f58fde1a4a048cf1f1e163c4c79783871e55016602d873d00b60164030807d04ca0f1c1de82e90bae17442c087bd0f761ee436b86db087a19dc54e8aa7153228fc39280f480fb175c2e8858100820f1c1da83bd0e7a1cfc17482b5012201f48109023206640bc23f84e10a9a3a42048c5d70ba2160482280912082414423f84e11d2101f603e80f70592335c66c845f19b503de020900f052e435a03ecccb198e117c6664061a03a0184132873f207a01047fc9085052e1cf43464061a03a01047fc83c7076a0ef481e873d0e7e0ba484482b5210a0b2414b8cc280b317442eb8059027a0da42c1813d00b21acc3de87bb229a0e349e5868b0b3e19dc009845880b7016c869807d00c217442eb80f70d66016409e83690b0609448a640f781ee01f484785d10bae08cc2c0858b033608d2128c07d211e03dc02d825121a508ce11980f71a32016c869807d211e09460308265046b3ce424190b08467016c869807d211e01842a3813d21ee15342ae90c1033a3fa209ec7bb0f721acc3d140f780b6434c03080f7206a096c68340f780b6434c3de87bb01ee43a4358868b154219da07bc0f70e3e08bc1e383bd20ba0ba411940f78e3e08bc02d90d30f7a0f1c3dd83bd20ba0ba41648a3f208d016e03e908f0ba2175c07b90c1090a08d40308367206a01f4847805b21d203dc86084850082405433f813c80b701f484780f721821eec2e887b90bae016c81a897b00fa423c07b90c1090a17442eb8235a1ee1604980405b890a010480a867f00b608d487b88e9287a514a11ac4851f8104f6225905c81ef03dc79c807d04ba423a07bc1a500c101f63de87bb027a430403e90d30d6a1a2c9d18677130e004c2d0845880fb01f487b8041202a19fc34f80f71f8e566412840f7827a43046768663046a42c424780f684a3010480a802f0f761edc10b8221061a4f748794235827a430403085d1077a0674b06413d827a1ad4869823500fa04f436186b504a240d41a282931e71094687b90350b1a17441de83c30bae3fa42c283790aa20d5c723413d8b1a01f487b8041202a17442eb813d21a619fc12888e9128a4aec1a78fe90b0a50946389034869f01f487b813d21a6010480a867f04a223a44a3932905263ce40148931068a40d41028ef30d2234921a2c041202a43dc869867f11d200a45c1429383320182128c13d21a608d624590b0827b1ef43dd868b274611da03ec07d21a61afc49087bd0f761a2c9d1407d8d7e01f407bc8231e7101f62328fe900c209548608041202a00a4025849100fa20ec95d836720e640d41a2943880c3018479c80f7027a434c128823504bb010432d901484a343dc09e90d301ee018479c8041202a196c847825104e25222128d077008240d413695bc827b41dc020901500c23ce41da83c304ba430414990f7027a43cc19d83171bf22984128848706be40d209ec29321ee018479c825d2182010480a80290f7a1eec344834f0cee24e435b908f027a40d21a7c29321ee018479c907700824054102903504a20c54a018fc6852703dc02c425d81ee097402c90f684bb41dc23380f700821ef43dd83b50786048c19d8de314c20d3c165903481ef018479c825d040a0a4c8478ef30082405483b8029068a03dc34a90f286bf423c3458ef28527097410287bd0f760d8c020901500c2196c79c425d868a41dc020901500c23ce401483bd0f720f0c81a837106de11948478ffb1112223c994941926363bf487990c1052615d410b93fd0cfe434a11ad073211d018683b83c70ba20ef41e185d720ba08d402f806300ca01847cd82e7206a423c7f4836f058e0d3435790f70b1615746cd4235a0ee08d41af8467086a01041da83c302460cec24d825d19d1126e3dd83bd0f720f0c1b8836f0d661c82091c0410f760ed43db83c30245119e02090150f761edc1868317272a43ca21ac35f046a01041da87bb0f6e0f0c21a81238d12048c9ca443580b243dc83b8041076a0f0c19d8ce904ba40d41a78de286bf41dc11a835f0527010480a87b7061a0c5c18a90f305263f1a1afc235285a434c11a835f25a2423c02083b507860cec6fc848121610d7e87b804120ee0ef41e1835f206a09a41b895bc86bf434c1da83bd086a41743dd9433211e42c41af84811b6e3974179874b0e92358c38780ba86bf434c0209077076a0ef421a87bb078642c42408d071cba1d2c3a4823d25660d7c19d4235846a40d4a1987bb0ba21ee42eb846712f61602233d0c1211e119c428836d260243da233c2050f7a1eec2428363a1a60b2e35b868b0ced08d68609077046a3fa41b1908f0596119a1b1c3bd078608bc1b790731fd208bc860804120ee17442eb90f70b0a15444c3826919dd08d6117804120ee41741da83bd086a0f0c11a888d12520d8c23290f706e21ab41a7849b04d233ca24dc7bd0f76261c35a85470f261d3c87986890cee10a45344363a0ee41748608235111a4ce411783b5077a10d41e3908f06c6) (ReplayFast.packedGroup 6 0x4f68248429027a2cfa0e1d0490082401c1e383b51ec20acc14a8b3e80b3010483483b50786070c8be8058838701048038317062a4334a018fb882c701048039069076a0f0c13881630676433418b8059a0920104803813d198a0a5c14a805882c701041388f2720d2070c84c81cb2866409c0b1847d21a1070e020827120d241241da83bd038610cc57a41c39e4e420424381c2839712340e1c1092169058e3dd83bd0f720f0c23286bf06de1e9204fc3171bf101667b080558d024312024c5811d310096020802500b2012433f8ff0809301540128049013e016480c910f129a506402680412c0e3fc202ac055004a3c4a02ac09f00a9016602c80252091027e02c802520920124012809e82131eec3db86950ec5027e020901920823fc4351848f091619fc3658f13208a251ca16932920aa08840d18fa68123396c2478491212901260128059012217441de90492082012404f8941091e0694789409f8ba20ef409583ab00c20d94b0640498f761ef48fe86790d7a01248209045091617442eb8f810212027ca68903d1fa2160c9db4109891601047f882591e2600a41609419129a23a41b3905881230164012809120824144084903d09c23a52084c2051de603d63488744813f17441de93612c190246a198061a0924104240903c804b016c3dd85d1077a17243db85d7004a00e4030869129ee067c0d286490a8a1dec95393ca80c3009403085d1077a535a030c32300b20094048813d078e0ef4030806300ca017c0e582e70106027c1638b3b00f60a5c3d69084813f08447c8406180b601640128091007204f402083c7077a03d404f82590386058c0e58745046642648629081052e1a0c03082e702123e42119c05b00b204f4012809101ea027c12c81c3007201040b181cb0e8a0f1c1de867f00c20b9c10882c71a6601ec14b8481210908467c584811f0d0186a1680390bb6172408984d700c2115c22a86630a76084444088ad192a0cba108cb8f04263db418d8f3e8397409c80e84812041070e07a809f0ba217241cc9624813f00e42ed85d1077a17241e185d70332067c04f812d034a535c0e584d71f7a044c0e189e4839717242eb86d281eb1eec1da85d10b921ee42eb8199034a19243a2823b0b0a4b9c37593ca81bf4084245902281230104001900700aa122c0d2900280ab17441de81992c19009609e805900b60104012809101ea037c001900720163c247fc848f0cf6129c6638745128a09ac9b5805500923de206fc04101be02d433f8cc704d61b444a3894526524dac498800100523c7c78d8857269a11a479740dfa132431479390810d06120c06f40f5812204f43de87b70d221a0438e873b01ea42647938f6121020bdc86440f581ea01043dd87b9016a288c6b28cc71abe5644135869b047e072c69589470e4a4ca4a668f6881eb0104108409180820244340873b01ea08460018f091ff23d1417b900e81eb0a547b08efb0cb63d52048c04100f602fc048900b218a196c8424091817e010414b90071ff2123c33d89b280931ef43dc86bd05c61cda012c05900b601040128049017e02448038297218902fe0208f09052e3caa048c05b00b20094024807b0082123c048900b0cfe00a45c28d0c812301ec24780410cf60a5ca198fed2c2a1d140958f7880f731ec84e404988ba0104024807b00063c7c33f8029012224c203dc02500f604ac3a2407b809204f4012807b28663bfc02083c7077a09ac17385031e1501ee2478b410e8a04ac08e4049817e009402087bd0f72401c84c90c51e4e1a0c0149367110222144aa88ad28320be417a8423057e012425c86fd1c5e4322024c03f027a0ed422b84550cd201247c8806b014e2cd407340498082401c0148049058e01ec813848d18e242d42cf93ca817f009409e85db0b92135c03080bf213243147b084bd168623ac3a240bf804a018409e80bf01ea084477d40f5891e03d2108c0610b92176c26b80f5091e08447954061808208cc030900a84670a5c14a8f6481eb1d144758b40817f11740208003213a3c7c7ac8683299a024643e93292576251c71880910d3e1b2a012c13d00821ef43dd87b70d221a0438e873b231e09ac119802500063d648509021059202fa012c3c7077a0ba401280411e163fb481788831e91009602086a3046a03d4784900f1e8a123c164802512d903d633f829501ea3bea11accc71986123c1648f2e846701048038f271ec243248138295271504f602083c7076a0acc340896e81ef17441de8b5a81eb123c0148b84812342bc1b3902080b31ef43dd8059040a0b2a030c29b1e89016602d80590e7a51cc07a8041078e0ed41de82650e7e0ba415a813d00c23cbc85d90a101ee1234511809080c3010411a82332006408c7918061217108d60208003204208d484e4233808208cc7858f091e5608d61648297142a0242119c041091a08cc815900b05921aa40268c9f2c0d08ce119868b127108ce0208a23147e0a5c1648fec827b099482290411e261234550809081eb01041e383bd04aa1eaca39826505d203d480c8ff120b23f441198f1281eb0f0c1de87ab06f21eec07a813d205e3f34785804b005201dc41e868b19da4ca439f8fa3205608843708297053a40c209ec251027a439c11a8f3484a31eac7f18f05046b00a44e2413d827a3cbc119c029008d))) (q (ReplayFast.packedGroup 6 0x46620edc60903b5112e4bb82c3930a1aac16187e4888f1c9407892ac887b09d49b8443590da20a21e1c5310cb10ef633a866f0f4a2acc37b800b15d229d43c68ad2870f189c3264371869e26e21b6d231052e47ca1b3cae506c70d8c530416f86ce05bc509436982020b9a1b3ca13012e26e21b1c769159505be102820302dd0d862fc92f086bf057c9e0434f812e56ba1a5c3ff0802281a1a2c1b70c3e12b49ed433d837a1edc1fa92de866b1854310861f1d990cbe1d6836e862f2a2c17cc80315c90bde37f82f70fee170c2e7930307621bc217bc3ad07724c0c2e386f085eb3cb446542cb8f360802160c7330ff102ee17680bb05cd0ab6176929d1ed50a76209954484770054006823a85270bfc1c5833c84db1ec42f6884a84bb189c04f425585061c12128c41d0202079a124c2f326dd08ee313838501fa07a211bc6891175037e06f87f4842b03e428341d187ce17f40e88215253108d63cd87950ced08ce3d984d909c2212c4c487de842b582c09e8cc88427189440984150fe9080631487f08397025c0d840958bfa54e2045c0950116008209ec0a70076141a084d2af01ef0eb40ec40ef8bf6189c1fa929903a2562c96381eb014e141a06fc6b9269e4c0a05fc06b08e902d66378002815714343078560813f17e4326409182ea05fc7de407d807a0ab419a956a80f71ea4a4b87a280c300fc26a845b0d2a1f6202dc6e9015612da02ac4830101009603288868003009402a800100b6018403e849d021201f41de83c306de03bc3638091203640cc8108fcd091e0d4403d8f0a812301f4363809080f701041e183b506760ef41b7807b04d23382048c04107860ef41b780ef012209b40d3853b00820f0c1da833b0f6e33a46908cf31a2a08dc3b490ec812301041e183b50676068409e947119d101f602083c3076a02d4363942d067609a4674807b834204f2030c05b00aa1b1c012804104d2341a02dc05b00fa016c07b800080b7018402d802500aa000404886c7076a0ef421993cb007201ec3de87b91279024602a94330169018602a943300c202d4030807d80aa1b1c01280411615018602d8025000201542e883bd16b61b1c01c83b5077a10cc9e5806105c601ee3a285ab29ed0186a1983bd0d8e50b40308041078e0bb439d807d0902418c00190a900f6080203ec04120be3fe484589932109016628680498bda5432017c03908a9001ea528373049100060489433012202fc00085d70bb601042e885c926aa001c06f802f0f0a0122017c0910002175c02085d10f761ee44bd9012800f01042a3854d0a9e404c1b68fca8003009402a809101be081402087bd0f760ed42e887b90786175c33f807d0d2a500c33b83390d361b043678581128e4ca40008ce51bf637d410b8243005e37743c68fc28003015433f80250122037c3dd87bd040a01f434a86770d361b3c4a58923128a4dac4a393290f6e01041e183b528060ce43c0851b0bae174436085810ebe02fc3dc8059013e514c2a680011a063a7474d80070b2e24c411f85e72bea36d40e1c977024b26147f5409fa0be0c547d6405980b241d203ec0550cfe009404880bf01be081411780410f7a1eec1da85d10f720f0c2eb833b013e1a4433b869b0d821b3c2c089451d32341c7518df926d61864121807d0a6638cc2a6840706c1027e02083c3076a009419d80df024a41b404f90da824b009402a867f012202fc06f82050ba20ef40e1807d027a1a849f58043128e25144a6932926d6506410a853304263d447e9806d024a072c0104213862e3bf47f281931e61070e02083c3076a009419d80df1bf102fe06f8055004a01042ed85d10b92175c80190650cfe070c83e93eb128e4ca49b18fb5280642f405f931b042600b4507868121720a5c82241cb814e25020e1d4330121037e02a809101be50cc1a5907c81bf1214245943320f5024602a80df0122015436380250082037c1368d0682474b9455440df804a010402a86c704d2070c06f8193077a0ed42198123039608cc2148ff120323e9c33f86a32b324d8a0e5c04107860ed419c83bd0f6e33ac671837127be04f2091c3b500820f0c0128339077a10cc02a81cb0246338a0e5c3b500820f0c19c823306fa33a206fc3bd076a10cc02086c704d217441e1836f03d6072c06f8233a0ca122c83140df81be0d347ed848b1fb1072e2e885c919d631ac0fa864919e1070e1de80250082015436382690ba2254c0128041076a0f0c19c8ce50247048c09e416386fe160a091c7bb0f6e4f7205fd065062e42f203ed08b062e417a02ac055004a016c02087bd078e1eec1da87b70386048c9ca807d0e7e0ad41088163017e072c3f7813c839701041e383b5056a3394662807b0906072c14b94731ff1072ea39908482c7058c78981cb20810846ad79046839733942419473207902fe0208f171e1202fc2238f3080fb016c012868b0f7a1eec03e412380821ef43dd83b507860cecae6812300fb072c49c86770d6e1acc29e86d700fa2c0a0e5c66f2bc9070e02a805b004a0ef41da84330f120ef43db805b004a0ed421987b9103a1a2c01c85ab08b1058e02090391fe20c5c82a413d808204f47fa901106323e7a09ed37f062e0c6c7d440598082404c18a8fc280ab00940b1804100b2401c8349049076a0ef42198429012e070c09e829700a9) (q (ReplayFast.packedGroup 6 0xbf48c846738636259410b401380261c8206fc01301bd19a600986c6842b004c10a413d802604f211dc01304750bd600982f48117004c04540918026024211ac0130469074600981d08cb7004c7d945d180263ef2283c0130a0d146600995fc874b004c1d2414b8026052a233c0130d9d0ef600995be870b004c3ac4371802654421b6c0131ecd051e00981468317004c0c5436980260e121b3c0131ed50d8e0098b34869f004c381434b80261cb21a0c0132b110c4e009931485f3004cac1428980265642110c0132b01052600981488413004ca7d416d802605b2103c013285d081600993568407004c3eb41cf80264d220b7c0130ced0086009802080af015c40340bd8ece1f5203bca1101aa53dc1b0401f83a607541d6801d8b8607aa00cc6052829004e00989b9003205bc1b4801f0179006600e86310032004c509816f039e19a400c867514260d8c00e89b904121dec04b863102de0be41028203239e47e488f92310052013403b8367107a05449948220839f196c40e40e388164ad200fca8b05e6292a00ec01314260d8c56d85fd003a0eb494c801f0346474200fc2050406099c0d091d0803b189c102820303d64ee47ee819b04cd0066509867906c5004e0e78a1306c605bc33482050026080c00c880f003a174404b8a1104d61b7422b401d94260d8c0e78019101e05bc2e88a130cd208140098203012e0c4a00cc67902de004c00c801d003e558c47e84670222545407195270ba1007e10483670cd219d43bd816f040a080c00f82f90ba2025c1b6826a803f1ee40de80130032007c33a801d0bfa1894a938095280e169428c41cf94260d8c0b786690cea073c33c834104121dec103834f0ba20a241b39231248210a44d342078cd2284c1b181cf0cf219d4104877b02de0d043398205040e080c1c8834b0ba21a6c04b826b06da0d9c51a8fab14221c741de87e1151d0db61028203241247cc9189147017a00a44e2836d25261ce4947434b94260d8c0e786690cf219d4104877b02de0d04101828906ce47cc91880bd06da0a5494784d522e9073e509837114260d8c0b78669040a004c33a82030cf20e5c40e877b0bfa0a240e79299033e0c4e13586dd08b10a262fe85ab02a21f2c2a241cf937205bc1cb867906ce0fc41d686750cd21dec1bd87fb040a080c04b956d069609ac06a873d039e4a745258a61159628d457282f30f21073e4f68a93036e1ecc1f68a53151e287c1e686730cd2080c38e8a7f0ff2546491691ef12ee0a5414486ab22e20c4c0e791a48d3f035408f467987ea182433c8669040a19d4101801d2a2e54c43bf875d0b36433c39f8f57012e09aa337c5fd21c1196e3378675003a1084316882b08ce4afc3d487f510121a7c7a3453d8b5602e21b1c16f151614f44ed81f113fe20ec1b1434b90ae10041a5865b06d226fa42bc9a71526103420589ed06d228f2428c37b12a120ee31393ee8ff32a3c37b8a7e8fe30fb42ee47e195be07d450142a387be546437b82a286830d0454547bd8bce497469647ad85fa20c218bc627097a3d1a104c3ed04110be618b82f9150d1eaea4495e28dcf1d24373874a8f47168c9fb44e389c607aa3c9c07106791a762bf82970d391e262f781350a511e0600684748ef31bdc96a4763837a18a428786588ebb0fd4aef46878d121a1c3e840f783d2079c2e180f68e43030ca7d9315275d1c1609a80588dfb33f45e981f118e90d2631483488deb35748a946f1944e47da055c58f01550d260c19468867b01041a442f790120bda077c33d01dd0b0620f82c084730fbc11c46e98d124f82267c6212ba50f161dc83c480b7133c02d46d3880640a2147c29f051d0a861ee82a0859b0b4416646d18c3224ca367c3ed2bb11b2e1f093a6878f0e5c7f943c5878e0f12363c629046a1fd206fc62907d2105406f46b1860e1d7206fc80d01be377a357c809129d1a862f38d20842b513c10a94848a673e14ab140bd8406081c51a89b90d3602f429986a08cf30fcc33c46a381ae401205eca351372080c103869b299e02f4350c16f15151a7e33782050cea080c1a78097103a0e44135862d0f521cf43fc4209872e082234dc3f11c691a4e2d793b88d1b0bf43e146838b5e193a33dc37d05fa0c8233cc7132ba9119e102820708cd196e20083fd14a1175e2d290168ba326544db81f5134d119e20f84668b2f1ff4420453d817a14ce4ed836383ee2b6a1a0c34115d102f629980bd0b4a188c337867506c648140be87a50b0a17149dc436386c6276a29dc0b30fe514ce4ed80bd10560d8a05ec9db03e227fc05e866f0cea48143d48503901e25d2253c62703d502f64ed80bd240a0d8e0f889fe8413082410184a6817b2ba41a080bd15a6210453a40bd8682276c0f880bd13fd0d063ff8ae4817b26244bc8ae5017a0cee2fb85ab277102f64ed86690cea1de44dc875110420d8c10182070d4a1bcc95286270ce619bc3348013003a1cdc3a2833b075a07ac1a093b90bf2039c08f956d01790d060cb8fdd067d0cee41083630406082419d86f509b10cee009820904060074352882106c61bcc1a0833b2baa067cad644d98bf24ee225ec6252a79129e19c81572095126e2d1864e88fb179c4af446b82be1582234c6052bf1119e39982e886d30814103841d06d1119630987e485f30be456d42218442) (ReplayFast.packedGroup 6 0x95e2c6859104ad0176468805d0ebe3014379861912da110c21f84410a4a24344898917132a23e42b081b7097e057cb0589f28eb323a44b7896d0bda17ac30c89b311a210fc22089b7137e273c55b81d105321d644f98a41121a03c4392930509f126fe468896d0bda57dc4ef92fd137926e613a8522936f2b0cafb8aaa92df26cc4db48e98f6626cc468896d017223a44eb896f07ce26e42f585ed155e253c56b49b9817223440e889f9036e17f4a06812f136625b4221844111ae244429389b78b1a193a474c7b31366248c468896d017210fc22081b50bde23a439688ff157a13c427780eb0e3e1c94523841126422322474c0b911d1248e468896d124617b44db881915cd26de4b689230bda17bc2f588d1136e277c55b81e501aa26f24dbc8d107d2248c4b685eb129e2ad2491c9231367206c4684923853a2a8c46889232a562bac491864d0c4e1834327858d11a225b422184410f6626dc4a089dd036a235c49988cb12221e143c6815f0a4e29dc09a89b8928323444b68443087e50341f3812f0392149c4868917132a157c0db878d13d5248e327858d124617f42fc89410bf6193c2c688d1136626fc30b84fb15722adc10989d38f621e1449949bf8bf22aac2fe85fb11a225b44e98ac51586105424b8439145a0f8ca998a5a936702e455784fb1579248e2fe85f9128202e4491861911d1248e4d9815f13ba25b422184410f66235c4888527026a26dc499878511a225b428d80b9124626e61c48a62936f02e456a49b3817225ac56a4941836a273c27d8940934f1c7c3c28986932b110c22087b30c32234a4c9c2130f0a132438f8ac1130f110c21f84410c2e13bcaba855e9267110c21f893292f70cac566496f8172186431089d703a227e24b6c8d1159a16ac42f496b8f66186446549658bd613047b885268173169405c495f896605ba4aac32b1559254e22085f129de54623ebc8130c9d02e605c87d6928306d44e949318c4653fa468c0b91519232e221843f11952206aba84f8907b113c01040b9907a2bac05c9527156920f64dd80b9156a110c41e858d11a22014aa885dd025e2b9c1f687ff14c6012444048d1907a16343d98443087e11044ee81b50b4a220456a85ef0c32235c488882f0a4e14942b0855f025e04d43af815f0f0a1e345318a7705fe0e2caf9483d937602e455a85f92772280414e883d00ef52ac03b4779807e4af2390c47308ea198c0068456817302e44988846812b203c04a40b9817224c4a4040b981721c8457589412ac623f40598ae7053a1ffc46889f113ce1de427d89f491a317c43d9829d088611040db862111a223544c088f92a32130451284fb145902e63138721126202e249ed57902fa50c428789218b061afc1a14721927a189c498872115a2192c56787ff0be224842fe89d5036a26c43a88a45157623ae3d98443088223aa490c9312771192e2fd864a8e4324f449893b90bd6171449e87210c4e4afc49884b9053a2bac4dd892112452536221894b9a5a251e3b4937c8e4324f456689bb053a2bac55184010ea211044a28a4d107655e457380eb15821ffc27d8720924308ec9fa817d1242160a49ec93d159a0a744a085fd21c20c8c4a2c59115a9250641e8a00927b2b342f58aeb0f66110c2208a01036e1884469890d12ee149c097883d0bfa24f457387ff1a5a3c3c531464b902a192a49ec29d102a0fd4515859a92731f04292493192622bacaad89dd0b5618942d284b9053a24e495f85031e96114a49cc1f1140124ce39694ca926316943d9858d0972110c2208ad50c3216ac56685eb1246481450081b703e2234c4ee890d2aae14942938a63025e1da4494d4ed15cd248e5668ad50c321ecc14e8443087e110453b878d0abe2464487884b0a4e06d409789dd28fe4b0a474c61d157922364778526910316ac56647918f66110c2208619162621023c0c78108a90a7614e849b8b5e211a14ecac113762234440862707921e0c14e8791088611045738aeb149a2b343ff861d1fd617b44c4890f12f209b469681b514c6126c4ee83ed0b1a17f4a899298911b20ec440488585fe0e2c77a449b940247444ee429d951a0a742c6885e853b22344408a8d2c16057c14e888511d2206c24d48eb9fd6187458948e98f6606d4221843f15ce2b0456a85f50c3a232e39689190ac12236546888d15d522164428a8c915b546437b888f92fe23e4263488d90261a0a443c90f0a4d22163c88a0103a22772441c6270bfa1932440c791140121f6379875c90db2abcaa889d68f2316bc32788150f212176221843f0f1a15a23c8c5af0f221f5e327881b15191e462d7864f0f22203c3eb48578132047a3c8c7fb15ce1ec42d781b7088611043c888d312ee40943af8857159a34b453195571079215e05c85cd27e620f60f889dc900f02640d447f9825e06c23f0c79f0b0d1f5e30f862115891e4657385f10bda2ad42228acc8ecf278c55c8a1113811d6602e875f0a5604bc42195f7139d16d64b588d68a5f1d7c02e452b8a5616d429747399f2a1ce440188011ddd1ce67ca87391d1107be1b381ee8e731ff4745472d8882110c42547218e4a420a38ece990b2a3b52381c65b292602c237ad5cf0de91b3e0a0865a8d8f385c76c87691dd51a6e3098615197d19e60bd957b034e03e407e83128cef1bcc3fd951a8ceb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc221843f0a4e2434489891711f255a427989f3125627d2279d4ed02824bcc059958b00ea2504279878d14da24ac53744f3958a24ac55c44c9a9da0504097958b00ba110c21f8ac913f6149c03a8941121a2b8c53989170c321e342af447980ba16d456485eb156102ae02e80ab0bc216cc2dc8eab259623a457040ab80ba110c21f84f3025e05340a080ab140a2b8456789231282149ca428a79121a2bb448b878d2ad102ae2798141029a04bc22184410f621324293890d1226245448b88f9106e02ac05980d3119627cc23c89e69197034c06080b300ba248c1b4940b126622344788ab08157053c0a0814d025e017405589fb14be250407b87230ed229cc0ca87fb0cf641e454440ab8282053421f80ab02be280407bc92301ed132602e8ac913ee248c4a0948514e21324568878d074513ce02e8443087e13cc5648acf13ee2ab430788cb2c22074c00f8a8307e2057c4018a2f0ac2247ca8c48cb819a0304465893289e701742798ae1156227ec4b280cd018223c44658a8892cb0174221953703a6297c1f8876914662516292937b1a4d23c602e84410166033406080d306d228cc12886f71492131c78c956089e723c44b28a05156e2a444b580b3019a03041b4825128a2293c5618aed09e625124b5c43f088207540e9801f0b860eb40af92af01d62b0c27e838292cb183c221843f126654dc0e983f112ca24642b0815f003e27bc4f488030e452596221890f12f214943b48a5714aa286c401951892671ec430780b3019a030406988ad06d20944a28893315022ae45148a411556200c1d182750e4a0bcc3c680e3297a29b2499c9331442285c5168a37100625164958b171fd524ce22086f7098e23e44bf95191b66200c54a48ad888227bc4f389f3100622b2478d611019a030450088cb86d200721c4c61f0712018457345b58bc6179455643898c3606dc02e844308821ec42da92cb2a6e289c2f080b311a624cc46588f312ee1e140af8167071222340fa8a3308f22ac2446c441144211e4540438987121fb45368f93143916d63df87b10c3606dc4748eab111a232c0b388f10b6a298a478d54d14e123a602e8ac90b6a297a30fc05d0c0e26ec50892fd01aa4b2c9798805295605040ed88e913f62b8430f8ac914be06dc2da48e9825e23a457389ef100623c20edc1d9075a248c0f3810902f2076c1b4492381fa248a4a0d57b0a5e248e07c802091e3110c4fb804913d123a6307888d11a307d4548488d836e07d454185b514a921767f081e68eb310741b381e68e4717b44a6461f80ba185c55f45b58f62110c22085ed0ed216d22c4c4430882178c446456586d251420c2c52f0832180c0f392af030a173c32d870308d514be07e956e8747183c221843f2ad224cc41783a32aa913ce401880115d9132656787fd15a1124e57587fd15cd11e637b84c688d705248ed41db8b9e1c0a030c3f50c1201840ed80430552116c348875c853b221c4c4425780ca11e42c4401d88260074a0642138bc6110c9799611140a04bc3fe82038a4e516432041e589fa27d20e4c05d15b902e60af945080eb514497994ed027a521202ec8d10172017403a81c915b21b8c4eb41c992de01d402e892311a225b40e489e30bfa0794a0683e7016604bc1018ab90bba2702101c443088225920e4c96f1246264c468407592da02e414e8075153e251403a805d01722b64101896d0bde110c44381c8840723444b680b9026a36e452e41c9839201d405c88d100ba2b64264871f124623fc55e843f088213cc30f80eb290a27e20e4c0750172234402e8ad904062b5c264871f036a248c4b68443087e110413688ff09de2af203ac8d100ba01d412b82130c3611ac0b38a7b081e057c4b685ef036a26cc1c781c92a960ebc57689d306e511ae4b685ef036a2344221843f0ac2232c48c87b1121e2bb429785248427186c4b685ef036a2344221843f0406084c3c2855f126624643d8890f0a4e36e409a8a6484af25b414e8591154501d614e8aa312da017449188d10b2201d402e892311a225b421f84411992582c075815f07062b144688cc901d625b421f89230882582c0af83830bde110c10987850aca24644878527026a36e452d407594121324109871f0f0a261c4fa405d91a225b422187b311d2186402e81b50bde2654486807504ae16444b589330a4e14940af878d025e04d43af960b13d61c8c4f442578c321ecc396891911a20a744f8960b02be21749028a6a80eb0a740ee832300ba23a44b685ef036a265448688f112462344221843f0b22124c4b5852700ea057c0978135034e0e54531405d93ba01742fc875911d218644d988d112da0a740e8825713e216444a0425791a201742fc940d025e26cc3ac88e912da0a7422181b7132a243412b852680bb1d6447486191366248c468896d053a01744db846b152e273c2c885fd03a22502235c75911d21864468896d053a110c4df81b7138e23cc47b8917122211ac2fe81d1281a27c409785910a4d11ae468896d053a110c21f89cd13861644235960a938f26cc49188d1088212fc26086f7016607944e39427138526fe3ac88e91366248c4688441132a23cc25f84c10de61bdc05981e5138e0f9409d9422936f23442208ab713be07940e880b3140a13040db899511e5017647489b3124625b414e85fb00ba) (q (ReplayFast.packedGroup 6 0x18cc092821312ee234c0db82a9030e0aec2c7861f074a076c41589c08553179c22084430f6202ac319810b042625dc46981b7024a146c0eb95630ece23a41da87631422187c2c987228427049431e85e704260cac0eb83cd0f8a1d7c7d582a915022a14222859314f90aa610985e70c7a075c1e687c50ebe3eac28d812503ea23a450884450551084e092863d0cbe07d40c394b9057634b41098a66857727dc0ed89b08427163c6968a5d105627a20c3cab913e62ab4415858f155d049631d863d0c66179c3d884430882049447b821311a623cc26080b3030d084e319863d0c7623dc2f3839f0de6049425c81b7111a084c57581b7111a531431e82bb007e031c1ce856513ed0e762f3863d073a1f143af8d2d14c6053c8b94213945e28dc4f3858f105628c20c3d5632a6e23c41099563145e0fc424b81d3150605340fa818713ee16d410ac421042923de2f3839f0de6049425c87b1088611044bb897f11a623e426080b32ac654dc47882bbaac6531415d48f195a2299c4788a36857754dcab181b70bce0aec47b89e713d223c61f8952511e123de210957310d90aeeab18a2f13ee0fc415d945103a609f40a6836891e3110c3b48d2d11df4dec296465f90da2bac415865f0c2a280232fca8d10562b342f387b1088611045008ab5036e181ca5c88d3281a298c486865e855326d42c989a8821702ac08582a890db2b542c78acc85532b5415485930b1e1ff431d897b10da07d44748125111a2a6c2da8a2f01a6215a446c8fd03ae558c4ce888d13cd23a655689f3135622b60eb9563111b0ebc1d680cd01820e22436ca83150223f40928a2085532b542c9858f05521c8e2da844513510aa697e80d503b60aa40fa95631505076e40280d50c0e076a154d5630551187e2f387b1088611044bb88d3036e27e430f80d51369197e09787690a59187e3038e93136a076ea55814103b50e7e2218441097e23e44bf839f0f8d16d64da858f13610aa64fc858f13ed042e3fe86130bce1ec4221844102160cac0eb88fd2ac63eac1d683cd01661d7cab987c512ee234c0db88ad01aa265a085c7fd0c2602ac2c68acd0b2a0aa40be95732af2007c1d683f9083a16d432f806b0216029c0ec85c50c3e4fd232fc7fd0c26161c30fc7850fc626244bc8d2d1349180e05381a91fc200cc01045b5aaf205f40a7953700a206a4053808b15450aa630985e70f62110c22085b5055252e4a9b80b3132e06dc469863b11e613044d545b58b1a1324154c3a50ffa184c2f387b10886110446982a88993053c02895370cb6060404181a8874b06dc50042a992ee084e6968a62830f07d44d889f7003f007cabc814d0282248a0a3c27501c5049637b8952815702ac4ee81870392132456a89bb028e04920f2c3f1271d049640285e70ffa184c3d984430882007c09281b703ea234c4bb81e5079a0fc41f387c714421bdc54041e58ffa007c09285e70882110c30987b3036e234c49a864112ee20140e980d3156a36cc27e8a2c824b20142f387fd03ca074c05980d3024a22b20f2c80507ce0fb42da89e90e4627da00fc17d2ae655e400f83b7075a03f494c8c690cb5051e3fe86130f6604bc0a3804302a2084c391888d036e053c0a081e513d1084e54181f5029a05044fb81e5924655e20a3c12f0bce184c3d9844308824bf409281b711a622344bb89551b664bf415480431f564bf422d94c5145e1a4406982b6824b179c22092fd024a584405980d3019a051a092d2fd0bce110409280b30076034c0a3c0c1074a27cc4f386f7111e36ca092c12f25fa1ff497d85c30c0607944f98aad0826197c7a6812520c203e40a341e5a5f6180c309861f13ee0794109461f8c06170c09787fd088255fc209865f1e9a418407580f9028e04945388abb148a101c39284fd21050496391861f14b628e4092890c8993277449484c9151a02ac56a81870f660724309812f13ba05445ee8acd140206dc2c444c9830e072440089dd015607d44748ad7136a545c4368ac7099213f455e48e991d228144cb95172aa20182474c17d2ae655e41db83ad083a075c477814d028223a449189a091df53b400f9299137a03342e2812d124523a6221812f029a050449189b1135a178c14ec29d1fd5232e0af84ce911b110c22085ed11de187e22185ed0a4d061e0e480ab13ba061c30f8ae701be2baa41bc1f51401037e06f80751401037e30480df03ea2a3237dc8092a36166c37f820505971cbc165461f81562b520c3c18715a9063630886fa830f2bac0e4818703ea16cc5464187839228044dd9451031a061ca42865b01f2248c2358acd0086179cb0881d3151a0fb4401894d14c516d630185e72ace075405988ac8b671054408930a89e7546417991e08993179422084c9296e1302264c44311ee24447be43a3887e110430884f0815727744dd861f00ba02ac195951711fa075cab183af075a033406083890746132455b85e515c1132602e85e70be22ac21d1c0b300ba110c22083a315c22ac44fd8a330f6206dc30d86f711a623cc26343a38166110c220860f074606dc57387b103ea234c479888c88f305d40bf865a874724cc50243899f6e248c1b481e68157187c1c480ab25e653b4ac580c1028211e426484f313ee01d4491894106d22b44a058a710f662a0c3c68801074513cea7692f3025e) (ReplayFast.packedGroup 6 0x6c23f0c1830fc127ae1df812d276127a6314901e93cf199c97549e585721d1413f962293c74c64a0187d893bf1e640b746b18a2a1ac24eed43306fe0dd2358c7990d61276e39e826e93af09acb07931693ab01a402f826e8dcf1d24373873683830704384471780421c5c05849d3970e200c5d849cf8db6521a100c10b046a05bc3978200939b0f6c1ec8c2e938f18a4a7049c3846a08024e0cc350b2a314a278c611095a13f427849bf9a5a31824decba109fe2e424ddcafd09fe2c02055c629015526de2f18c52923f247c65e49b58bce17a461749b38bd2178c61449b1a8da0ada490c17d0c5624849fa49ad8dba0b822bac57528a126ae28a8708935300e402181a8934f12a4345845a934b2e8c27e8b98934309ac1cd499da96a1d72376c6ed015e12da4cbcdef1d121da473c49959fd62e824c9c0b31255261e5ca84fd173925ee5c08b891a5a2d824b8c4fd174104fe2e2813e92df2da46968ba692db2e9c5d8876916d125aea718faa8e330bfc1bc47098e321c240b746398c72135a193c041064d25963928dae86131004205830883df10740f749438302250a38bc0c70e2d254e389875c924f178c2f28ca4909b169c7eb481f8ed23292159cb2103e62c12032c95303e6019458240d983024f42032c06507e2036415987fb272e249c426881f1715247e65988918ed2321a159c91f07662ec403283f101b2207c5d98065123e54d41f881d701b22e9c59082b312ee34b45b442b391220fc4aa795350822203413d89852a761c7c7ad866304564d0c159495583ea2e1a4a9c0d9164125362809350903f09ec314841f0e660b043ca879b103d250e0bb802080cb019448f83b3092e24ce5d987fd17611e7e65f87fd1979019648f83f106561e7c0328b5d123e24cc9e18bb301b22c8406e8b9712522e82499c91f06562e9c5ae891f092e24ca49dcb9b09fa2e92499cbb316d22ec45d081c3838634b2494c40901e210fa032d2cb2a62053c1ca80512a6e17142e180c7004206040d380650b162cc4594492781b223c248fc0d911ef2e1c478c1f5164121fe30884fd0f79112e27e8b7e86833fac5bf40d98c5623c41f8844b083a09ec95781eb02060d0406c94ad03a5112e5ee8b3710562ecc478882b0c6221fcab983f907720edc0c3957f0c5623dc1cb891f103a2ddc3be86130f662e1c5ae8ba716d22ec41e782fd259a1da469690ef089523de43f88f7123e20745bb877d170e2e9c5b48bb106fa526a48fc0dd07e206fc389860925e61d744a182b5018e1a5c25b91c291ef0fc47cc48f197ba23ae5c388e983ee2c12093c01b024e52ea46ad56b05621d72468c7d10ebe19ea454c197272103be20e80ee911b22541e783fd04ea4fb4a4f471781b20082107c20d041e1c32383c7170e0e05ba440c41d04f60fc440684e30eb20d9c1b49067255d138e0b9814109c521b681d898a90c33f7421d485d8b5e53fa41bd3410e8520b67f58ec4904b0eb47c247c98f92384240fc34f26864b72406c3f129b51f263b48ed48e472044a70470d8e1a1c8a3cfc14d01b258423c8c7bb26791dce10c92a48ecf04b401047638ffe3b9a396cc5d1fd6311202ec05d103d1c8e02e89268e1b017441646d980ba209234ad2a31fd5197e2f687690f9118d6131874a8c6751fc9a392c28c3f0d9c95045d98c2231121c9c393094501ee7a7807a8b6b1ff477345898c223b222b4c7fd1dc9124e21087b7037e0fa4781880d18660b749d6897488870bfc8214441a93a0f2a0a3c725028d0d5637b951906aa358221fc72509fa47921dac40f071a24ea1d9c60911510e962fc899e87472044a4c439f901223b21b5c65b06d50bde35f82f6873b03acabc42a98c52143c30087b70fa24c0c3b983ad076619a4ac687f683930fcc2ec84532b4e1a543e940b98d2a114a02ec05d039207dc0f98a8d140226ec5ee8ad5158202e45759451290a057c0758811055102e605c805d039217a40da879111d629dc7ba8a4c817302e41ce805d039207cc9fc8a0086e30ee44e440b9873e0e743fd80b90e5621846ca86291ede19aa05cc39d073e105456083710ff6072402e866903e618f431f80b915ae28144ba89a701d102e61cf81c9158218443d88ad5017228021cfc49303910dc60e4863d0ff601740e485e9036a110c21f844107460dc4560861115ce1ec43fe88d515d620cc27781f30e3e03a450043718cca198c333839d0ff60fa41cf837104420e743fd81c900ba06d45668a63026a07cc31a858914021ecc6198aea87472b040e484fd09fe2ad438687fb15461b643a5439f8e16580a102c601040a1f421ceca8d039207dc02e40b980ba06d40e485e90e5a24643fd89750f0a110c21f80b885ef11ec989806b07810aee41984f88553185c221843f088225d407487850e3e22042b440b9817215a2092c7110ba23efa085c72b05ed02ae3cf82c080bb01740558adc81bf52ac06480db06d22172055c9dd01be184c3d98125021602ac221844105522b3c4de85e30b2a163c5528ad7003e026450281b70e5a234c47f88f315860aec55b92fd11a10aee49584fd12e20e8a154c12501560aa454689bb25fa0182154c86d1376007c41b40df95d602ac085812515ce037c43640db8192036c01042138cb64bca0c3c1d7075a55ca092c10b2a2e2b9a085c10b0bce1ec405584430882))) (q (ReplayFast.packedGroup 6 0xbfc1c581f1197614bc0bd957b0832410c3b7c0f9012e1d6e0a981a6875336142f983fd05e609d405b81f11dda1ecc19488a105ad0e9e20c904285af32e4abd80eb05ae3b2a194c2f307a606d4433888d03990c8604b83910cf10aa615482ab98be54c470b42a998be0c3430483f525324bcc46a86cf1b86346a142cdd3050a3612100c10b10120802142caaf0556317c0f880b70be60bcc1e88d9d021620243db8cb9037e18b44159485084225d407480eb050a1bb47a5871f0e5e4fa40b787d511421d6c43383cb039a0fbc54c42018552080433482350ede45da155c2f31b3a042c40487b7037a182403a95172a620fd4ac5951b2532166c979956b0de61c2c097875f065202cc15586cf28120f2cab08893112e226c438889f116a236c1908c851bc2380c078943f27d2270c70743218106042c190867b07520e9c71f8e3b0bd612b42608cf1151a0c8c3f5884d1c892abe404841b155e3dfc559caa519711f5608587b70c023d2c1c2407b837e5214210897501d20a1403d42cb90120b2c3ea4aaf837a4bcca8b953107ea546c2cd82ab0f222a9e385877e8de309ec55786f0945b4afcabd860d14591c5e13d8aa681ef034c49180f702f21c5a558c1f1188d2abe1f8880d01a6074c6fb8141148107560a681d4955b034c783811e955711e40d347b58f661434589830e844b100495c421985fa0df43e1414387220fcc10c82ff0f6a0ce43b8814304491fae3f581cf0d821acc1354aa784a23dd420e810102e605e453482091bed2a960f88c5e9547074c09794e695431b1c5864a9f810600823ecc3f30fb12a760f88968953707c465c4969a736317a36cc6d912d1054e0a1815300412a6670b81351db12a5654a811e8aab155427c4a97825e450a54ad5ef014e0442549c82f0acd14ae7b8852a868b13ec1a2457584ea0bccab845038a0615d44234a8f8dee2a3ca8c4a8b8166292a310c27505e618845454a91a0ae5462547cf1d12fd1b4e9b788dd113e22f43694a8d8c2e5562260c5eb095a13ec2604a8b8e4a03c4071435386a6133a4b0c617095a13ec4b046c5836a20a428686c493871c7c4e14a899036509a543d35910c92a161d882811ead0bae17584729507569c9a0874a914b246c45242bb88ba0aea511c80906c51eb623b834329650bae05f86bb28660baa342c3db0f5919ce6ff88031bcd118e5118e68805700ac342867285eb198c39782f488c31184231870c95030a040104a7f81d6148a53ec865122e26621b1c0e90e5e1cac4ba8713121229e410287530efe062e344874a830b389422f8e20829314bc0c280f906c611ac0a483af019a196c0c594de94f70a0401945b598c21ff463145698b6a15a22dbc86510d216dc469487d877251922b4c5691dd11f6615a93ab0fb108563af887d1ac100d601a821494f32024484810b12ea03a435c822080f71ae403d45b7922216da53bc84116ed26564ca8b5c94eb190449a898514c62ff2093c7b725e6562c09380c103160942539d3bf1c5529c62f28a6f89fa281a536c4fd0f1a2152535c4fd10a929a608091df04a1299e4208a6317d9299627e8bf494c73fac624499d89fa48f2233ce732a323542093d2f3018253b41fa8609037a1064297865b0292119c09386ff133929863a487450e26207201ac035023d297e49a8a5d930a36bc7458a5b9fd639c252bc841192129567f58e3c94a71c9462445898c1e1622154c691055129466b08e70949f087c1384a4d8c22184c73a4a4b8136047a522c67b148a358251eca3d10063192398c73123cd29266c688011aad291eaf38b88948b236c45c49f38e6227ca520c0fb01fe008251fce1b2a3234ea51ecc2f0ffa30c251dcc6f04d528e60c68cac8067046c08e803301cd13162f288fb11b61312512c0eb099d27d62ca87bc9157205c1f489090e2622ac15c82b516661a5c1988a2513e928deaca8322946b23e46b047df89fa190449a89851fd632fa364c6130d921f7a41cc275107128ce20587b32a0928c640882bc945f375ca8c8d3294132ed4a8c8b4c8e0f18443098cb0869f0f84383424186e60dd41df8305060e090c120834f14111c1e1ed8bb8844b082438382b9056e09fc9d8822502dd27ce36a874893e3029c45749e38086278a38bd3b10e2d194e5108e70887f102c21f436b80220daa18bc421062d092e329824a939b20444f8433389fa27ca100c80904010c9e199832691ab00f446a4499879e273212bc49904ad1e4e07687928da7108436942338c3a08ca147c7b1051d0b363d982cc90ab163c42a42ad883a0ab2516c0eb01c528ae1f987130fb128a61fe83ff18f91f56404810b0fa92896a20877e8fab0fbc3ea82210b8a1f4c38582f9046a3d8a511c8031d6d28864018ece85df0bbc73184ff1ca90bbe28082ee943f1ecc50b47d587de08843ea4a1d89fa39a250dc6310e71285e13a8434942b17946124a138c263b42124c3d1049113ce1ea84f2941f0a5c6b04a0984120ae221ac3dd036a0bf421a4a078d923faa502cb930dee2d12225c44b16f9280ead289cd1a69280604e86dd13dd27ee20389fa93ff2dcc3928b4e8ca7194ca2f83650b0d27ee2058b4e8097012c78049f9a6562e3415a49f18e5627c24fac3e50e2627d483549f79a461ff469049f584c20ad24f9c611266527c620a866893df0e6413749ed8626) (q (ReplayFast.packedGroup 6 0x4ab468b422b80fa004c351804501ae043c34b956d0455004e03e83f30026205c25086ef10fa10e2108c1cd025e06ac0d380990b61004e03e80130422346a13ec2b70572088c1dc827d06d207ac0f385cd01fa054c4f542118e261dcc04b839704221daa009c07d00261c5c44940139d0a385c0098eb2868f05fc0ba82088483090403e83471d0e4d6c1b8c81708760dc4455434780fa125c742424180fa0fcc12080d70e361a8c35783472ada240a21ad57900a2248a1b6c3690b8a170c0f581e9076e03f4491836d02590d1e03e900d1a3d090e4a185d484833bb4211824104863aca120c07d1012090203ecd850a4657dc74287d500fa0fbc1a3957300a255e41db8923078e346a1a3c52300fa0fbc86787750ee21f543fc84350a7210041e887b3129e1fec36881b51c9a3b846e9884104ea0bcc4c4898d044a20c44518d1b068e3fdca8a47f982021074128834b023a561404683688fab148cafb889286a710343d982750e4a03c4418835305b11d06059956c8da3148c03e83ef0bba317a29cc07d07de148c3578eec86071c94181452380fa2234250c8170fd901ee40483ef02163f24415807a886b0bfcabd817b0a5e0e2c07c8153065f069c194c09725e90a161eb82750da101f66c283291d0a224c03e8285065e346a1bcc5a10a1e1114105432f812e5454ab680f901fa0344189832f06d23edc0d483af0a72433a100c1bf10120804316897501d2521439786ed0fa90816388880902161abc10283ad0e5e4bdc3598740865f18043fc42d781f65612155c3af065d0496182814529bd01f6155807d102e0fa4afb89c91192259c37586ef07f2385c62f8d1f1ba61ecc13a8e4d1db210d4759407d9c2e3a14449807d05560de416b84a11db2374c7768509079209443d98ecb1dc23b0c0bc81730d8a049475944a197f6148c5e842d780fa0aac4498379280a0f5c13a8c5f036a393477682d715320bf43d987fb050a21243028711116a23421bcc809021620ac4ba80e91e961cbc0b7875308d20a1203ece1700fa224c17acf751ba501f615f82f510c6224cabd817b257e1064abf852f0b862234388894f1f7e1f441d7807d022655f4250837891270aac5598e8490c7218cabd817b257e55fc44687111f7e044c6378d1b09430e442168271094216c2446ce85050b0a14759486385ea0aac7768e8519721fec3108ab085eb0afc15588090216106c17a8f7f111a1c4423486af040e031403e82bf010e370c43142079f7e081c3fa42ab85560ca6a518d1a8557071415583291ba6554415f888d9d66004c74247f98e2215ea3f3c809021625d407486b904091f661798cdc8af717441b144a3813216b40d844938ff20732221ca33131110b604b92c487a7124ca42436389ae0c7622784b50041090e54e82848423128c13f87710421050e29782ff07161064221814304862542187c0991f410c0e18792b712c1082e490957880270f3c186828507e61c4c0098d9d041623b448486010ebe25a40da81f1048239347768a991db20bf43d9867b116222e4355883504e64aac3f9424186c632e2105c30d002650246ce83cf050a4e6c38987fb154a317c0da83030f66082c3008dd31c9a0bf412089891fd63b2a120c8b3048220c2105c5f3036a0c34a0483cf1ba6393454c8ed919720bf476584ad0e4a3fac30e87b513123b844599573063a082c506424184e61f62009c28512d2004c47685c3257e2a6a009c28512d220240f88241002655fc639401390120c341f98713197214bc95f817b2af610642e180f914564e4c1df83792afa004ca85838886f301e4126837884830c3465c83f3257e09042e18a2a84831064abf817b07220c84120957d00f10c0e4048eec81770efc18180ba850b0a1421683d3055615ec0e287e7197210740808a7b14d11f9e65c81012a2915ee0f882aa87a70f4c44684010f6606d41e78a9b0a120f24128935f0c1a057c72682fd11ca22fc4608831131609cc3f3871f0af522361e981f11dda4e3465c41cf821615bca7085c3039d148e62f860907ea4a6497980850d9d10b614283d31eea2a6a1e9cc5f065318241fa929925e61b3c04180ff02390a161428dd28553112401042859b0a0aa419482851dda0aac7268e1707de148c68d83d300a207c465c95732af20edc1e3892287a709d417983d3036a1ecc1fe8ee1085a21044c4898d1d9620c4451872528a9148e13a82f307fa07c4446805119723b2c0be9579095a187439280eb01fa03e4491852302a6023427d81a90b4e3a7a446c2f307a617cc0da8ee10c3208943fd892d1db23b2c426c4ad0e4a1ed21d4c4ad15190ca66c283cf05520ff414282f304ea0ea42f980b703e23bb43d983290542237c12487fb0f6602dc0da82751c9a32e417e8435289a3b64379860126060eb4ab98ee11d961b4639286d08cef0c4c0d443a99dda0ea433b87fb079e0c3462f94091c9a18241fa92990b3652dc097875f0fd70a9433d467785e60f3c1868c5f2812393465c8225003e3b821d4ceed0f6609d417983cf07fa06dc1d487fb18be3934979951b05fa02cc379944c875306dc16bc30d281239341248a3311bd0a9613a82f3116e22cc44c88df054a19dc12442a9850a0aa41d48d85036a0ff417982750fd607c43d98cb91c2e0b5c95f957f0472229c3068ee11d963dcc76c47eb9c32) (ReplayFast.packedGroup 6 0x26244bc83dd947e37f21c4cb631fd508461e380811c3a020469d8081086a4bf46078e051fd6262443385e9036a102c3d9863104ea0f7441882fb19d22f7420983992a2a55b407c80b301a20e241b482108ffb020c07e811c8c6f26244c69587140e1526419854883cb55e40f28de884bf2124351825f29d510d60408b68878f02040638dee846738743fe8e1a8103031c040842104664a9c1e342f785ee4f5479b43c78b3a2564a28948501f20da4a608cfc846702041198421254d08ce0638b868103031c515909701023a2a087ce7f0b263972040c6130b3a233431883c7010218dc3fd87391cfe39c41f7889b125a30b473c8e2b0e4a39a40da8a3c810316741e38a730f4e39c47f5898912f2020408784fd09fe08cc177929719ed08ce31d88cd0c6222e4468881d250a16b453d8e5f104233d43af8397117e5452087c59d078e1e9c738808114e62334318810f046617a450a42338b3a020453c8e7f0b26397494b8cfc821f22e440e927681033fac4c5882f0c2623347bb89b314f213f40408e671cca30945398854810313fc30988cd13663fac7bb898d1146262c41787250816077446880811cfe29cc42a8e591aa6026413a8cf9072e1b74087951481033fac4c5882f182630ac6148c2303f24efc286809910f608cc41f80811e650f1e21a9573076e0eb41e38cfc94f7309c27f8c2294f3184c5038e70947b12b43da48558bd206d4286858f04662152515c0c7212e2e1a119c2330abd28363c28f8d14e527b627f85930c8127ae2c78c5293cb163c2c98e58936f1e3460e410f821e09ba343c78d16ed19ce25695870a931524277410f81d608bc16c40c7818e043c6c9403581aa00d4402420590120812063c0c7021e26dca4280eb07fa108c0fb89e513d61fec40180e90e3e19cc607807501ee381c69e861109fa12b434346738ce601d460349eb83ee51440b984210c5a418441589eb1c0a303c708807501ee196c70d8d3b2ac606342c78e0893d737f44f2c1db181d270e1fb8240936f043c4db89c293b7558478c8d609387270c08780c703ee381430889db13ca303c70e8dfd1c22545c7f585e509fa365c70449e59c0a27947f58989181e37f44bc80f7147d27964ed86111822380470a8e1f01ee13f469f892f09e616342c7859306f638346fd81510ed9276e00f95791822301c0f2c0eb087d03de0f282c5101a05042e380f69387031c0ed810f138526e606b956d10911a1e17989b8840b25d43028469040a1c443a9877f0d0e1d2a4e1c1f7181d26de4008e1c92d351b435148b987de22e2087c10f018e23344afc1f717f91dbe104811e8b3b106417f957b071605ec821852f0edd0fae27e864084fb184c3088c4c821f031c087827d00f729e403d427d84fa200c46681f718c109f6316842104fa5214a289061059b03e40b982092a160da213ec62d08422334a42945120c203e40a98369011a088c0fb8c6118922f9c61e84f3031a0deca914223a8a2521407c8369011a05cc210862d20c2050e2e8811e821f031c16683eb07de1c4c08781430ff623b413e80c306d9050e1f5939b0b3a576c9cd814311a2088c0fb8c3d183a314c62c8a6d1891236e1e882f321950faea9883eb11ab20042ce43ebaa620fac2cec1f718c50fae309953103ee2f9c62482f304ea1c9407180eb2a2a2f4a166c4230c621ce416680c703ee23346318613119a108c31888d1044630fc40e8c49187a31647f5872509fa12b421f898d131e03ac41988fb2af613bc32087a70a9a49da111c3eb086a55cc06782230b391cb6533872c91a3035c1f5871504f90b36063842303ee0b3440088cd14790b360fb88cd059a318a45fc0f901fa054c19f88bf0ba2044c0b981a6859b23340fb82cd17cd0b563968b6318710b3613a82f303ee184c46695a507fa108c31888d1103a31646248feb0e4a26344c88a2d01c6228c4718c1d0f4e0b549b7878d21ea0b32468c8cd2af203acab88c48919b4b2ca9b80cd01820db245fd56d1905031e0638b5c91731ddc86748ab9006386a063c0c716d1229e83f88e8818f031ca9888e8914335ec2ca8d6291371fec4a7488d8bd226da063c42313a623a444694b92a6e4b2c40680c70b860da48c681e901d62e845cb843f1765223621189d3297254dc059888c912f0bcc5a34893a2f24f3a446cbb116922a3c5cb487d90063182431c78d1082137e26f899890b706345ab484992061a8a3fcc179281509060df87b9084203a44ba9485048251423eac78d2b911e5e11e80970dde553c1d887968f3b16844f64797873210444ed82e88ee703eca8a46bb8bea1ec41eb80b70d7654644bb89810d5620d4a94476b81aa046a3b3c1a7028205344a0436f8f3a1e5c144836e8e871024a31471baac6054455546e981aa55b2368c7330e911af604881250ba11aee37b80b72516546234bd56303ae033423c83b1024a216a2eac08d033e1d9a29cc6e927c21a3c3a1452382ea511a228c45100410dbe99d844d12bd0cc6170949085bb0ebca3e4191875e04b2008c011001a064213fc3f70795090616e94f8845744b493184852241046600788cc821f033c79d407d800e0dba009c07d07e609043ed87130026035c08786a3245e4b741dc827f0456576c8068221066251b436a94af13ca1c7c35e86bb266209f404c8119095203ac2d38cf118e6)))) (q (q (ReplayFast.packedGroup 6 0x16c497a8301011501e631b8a01061a2bbc040841d2ae62eb47ff839713e21e9c4db80791f9e1ddc9978a5920021c2c1b380ba80f30c34040841d2ae609541cb8fff0c6225540af817902e601e41cb83672aee087a03cc30d010209545d6873108f601e44c384df14ed01e6364923b249a48748c584ed08522dfa01bc12d034e01e41568037067d280658481f7171527c65d692230b264a5c63649b7941a07dc4db4955872e1074ab981e7020604140a98ac3035521b643688408c6f425c31b48bf9082306231bc16b18ea503c1f183950fe21bac95383b72a6a0cbc186863702d62abc1918a01149627c4a8a47f182d62c8211ecc7902d707d40b588bf1416077411e8b8715761fc44aa8e69031a39c255dc58d158125560fa816b1aad08f60b5823d03ea3a2245fd5b702d7503c11e816b117e255455d8a0b03ea3a2473c885503ba1fc40fa8d571c562b247348e7f1ce213242c6818c957705ac0fa8e8a94f302c455980ff0ba2542c01048bfab6e05ae11e88bf03ba18c455d816b061a18c455d83390c6e52e41ca8a0b07c629e4aa68b771592111c5ce4a7983e629e45cd4acd81d650fa45fc3e3047a07cc0ee830d0c620e5455d863706722c1495386eb076e2b341978acf18310cbe18683390a8e055c1978011117e08a2567c1f318ae111c6214acd861a0ce40f98acb98c62b2460e4abb872a2aec21d4ac982ce218a11ed531094256da0fdc0972b2503ee1cb82ff047a290c12294c1004203ec0fd4ac78b2630d2562c935126e26144bc8ac52a32322c653884119552b166498cc1108232da561c5b1013a069a10fc21f28b92b062648f7690ab0e2c42a4abf93d6316255ecd810b1e35ea35bc03f29c5093ea44824f0d6e12a255dd2cf1039293ea448a4f049d2ae6ae686de88cf09440bc81731eea040420e808d012e119a549c59315252ad62c98b909527163c74b4a818c5a0b02148c2910d491c66123871881630a0407d84b5018a02c2527c6c10b0d1626309858892674c8c37c489b8906493a3bac5c529e11dc60f381eb27c63efa383c03f1f7d023e0478a4e88cf2a048d343bda3721574922425587de1c4486786050eea1dc41a582550e8a1b5c1de43df8c624d74597406f80de0bda19cc9590102119c1f183290672125c25092a7175a15a41dc8a27245e32d40f98c5d187224a46224339a81e12845d6816b270e15a465a81f317ca316c62e8c1b07be0d4c622432988ce25641948395281e0ce438387ed0ff62ac40f98a928e0f503c383893307c60e54a0781f300ca1c1c53c892916021c1c0a7953701660f8c1ca940f03e6019453c89290f6610240db8ba311362d1253cc409036e2c245a6814f2a6e09d40598a788e0f07cca988b04867312e41ca83e312b2020455a8433076e1c1c0ab866d26560ce255bc43f197d1c1ea0784a10f3e2adc3838cbf197a32cc28e8cac956f0e545588bc0956b02045904a9398c624a4624489b84ea226ca8c4a79976a28243d8889b87be1bdc153432988ce25640408a9303e60ca461e839515622e5a194c89b2bee52e4a0781f3072a0f8c55a92a714f20edc1dc8323245e0ca44e095ab18c622646244ab5abee52e4a0783e300ca2c245798b0707be2c041a986eb15f12ace08e811b01061742558c051029e54dc06080cd0cb6250c04181a69527119c4ac8081164232a41ca83e329721284a07843314f20edc1dc8323245e0ca43cf8a93155d0ca62d0815706512abe65f8cad113216546594a9f811a2a7a53cc5a70cda026442b811d027b04f40d748998c2613fc50342a792ee25fc355889905f63e3c153446788ce020453c81f5196929e62338e7e8a3b06d42f284fd095a3fac503898912f209b428e882088cf2abc0fa8466942b3aa42ca8e8e88cf2abc23381f3185a2854028814f2a6e196c0418181034e0e5c67e4a15909e0b2c4e94467955e119c5058a1488cf2abc30a8a79010207cc61683ed029e074c2338e6915662e1c6ab84c90b1a169c51b446787da053c0e980b32a622e247358e7b0992289c2d383230a024d4449b88f512f213042334aaf81022aac5578801153a0b2c65f4aaf955629e44ac808103ee2abc5e083ed029e074c6548ab11567034c0324ab187da053c0e980b3151e31e2557ccbd2a6256c2555c08119390d4e0db8feb131226344c788a310ea0d4a53cca7901021fc4adb4aa59dba16547514a9d993a200c65e4a79810229e254dc0d710ae25a254cc3ef0d5d29e653c8c9c9527179c2f48bc294f7046c93f811e94f307dc3f88bc0947f02340104a3d93123faa3f8c7f129722bba515cc9d142b07cc61649598c6e364a42ac2ff07da053ca9b8479065d18de040863718fa07cc5fe8b5d144e05ae95383b7270e0e541f1814f10aa05ac19788bf812e0cb408e489b8ff61fb2194c329258121561ca83e3029e584419780c1019a250a336c5a70ed918de0408c7d03ea36ba21acdaf1006375a1e3c3ef129d07961c7817b0dd64f4c19083af000d031e4c5878d105e2152040c0c70102364c84b8dae8103079404080c71bde20443778ce88467117c54942118cda4e620f2c08103ca0f1c9fc823283cb10d404080c7042226e407b81e5163e33a20f2cdf31bce300c5268de90bca079427e84ad1fd61c9431b8dec8a9326244c685492b0d084604083c7042238749fc8e051fd6) (q (ReplayFast.packedGroup 6 0x263c4c888fb11c619040dc8be109fa2f7a0dcc3d705a613f46138bf50372305a169c3d717e6309460a81b985e60df49b7405d98822fac6108c31189a2ffc1be84fd00ba092208bcc07010230442848f75181a30245368c00806322340188ba70062045c169882b175a183ca28817302be3dfca42862d03ee06d401b858f0a1a06e41ae8723102202048bc8975026a05743c280491f8a158c5a58b7916be246417e8403293d0d765b08b89026a0122169c11700620b4c5d3834183ee06d401b858f175a55fc5ee850916da280459f8b6116a228cc4c4834085a700c45d38117006200dc169835d07df2f745d6850d16d204d40248bb086bb07dc0da8037140225ec59f8b612a3a2e243d98977026a01242868bad2afe14245b6830910722d42169c1f7047f57dc5c3421f83ee2e1a0dcc42128a218b43dc81bf0c0a4e342348f5d2891048610f8c1e822f2c14018c2230062045c09081b500f202045ee80370c6257dc0dc823f1dba3b547208841088635ea11fc589046209542c7823e84ab3b946968977130a20b211fc1350a1a012476780c71ca108c6ae08ee7026a14340248eee8243088c03c8dcb02422f742c48079010200dc31881b91bb2373c2c781350a1a08c40248dc6846304d428680c700923682090c07917ba04846e58dd90b12373c6cf80c71b89045e0188413022e08c4316948528a2418407c817306d21744a85423180f202045ee80370c6257dc0dc816b18a506e603c8bdd08260e3c0bd86eb075e410c04b842d0b621b74637827082d7318c396898912f226fa090c3e90dd5045e03c8bfc8063088c03c80310102045c0fb8daf006e04840b58d531cda39f473d8feb131225e44cb95f482d755fc0fb813502d606e473980591cdd06e67f5898910ce25e43f98d2d016655b467f416b9d1a3a0c02cc58f00b104860fb81b5010205ac7368e7d024228f20b5c081093207dc0da8231037205ac0e18d50837306e404042319d1a38b46ad87b11a5a100c17e843c822f00c403c8081022e30a46178c2717de34b44bb8223130a3fac6184117806201e404081171efe2ff41188c4317c6315c392827505e628b2118cf7f18c6080c0b581c317c1080e13a82f314a628b208bc03100f20204111811717fa080c7f58c4318962f8460b820d85e64b32101c9910406238c5f181f91831080e4c4899112f2238c696816b183e07e61be82488377163c3de403180f200dc01881f7040a02041ec871103764afcabf852f02f617347df80b30ba20c14096812f1eee07344328869130a24440fc8a5b1cfa429474141f99b5642946d641bb810236bc7458d57037339c40da8feb131228cc7154147946640fa063c0c7108104de09a858f0a1a080a090cd531466389a018c037040a00c202ed3530c81015630785d8806301e401b8031257e55ec297817b0b9a1c447df81130ba231bc182812d02422f2cabf812f2af603ac13e808100aa2ff412a805c82430e4421687ef04e1017620083cf0832410c1bd843111ba0484a6a405598ae2fac5ff8c5d04ea0bcc1fe858f0a1a149c4868915113e238c1698249045e2142018c27d00f202040ee814718522f6c4e58c2703f2304c6188bef04ea3fac392887910f6101c4c4898d107e28cc4518833179616fc0dc81bb2a2a55b407580b305b2420c27c823100aa017410681370061051e03c91cd022e08fca8a80eb028e2ff41798be6828f473413e808117fa0d745ec8147182d0d761e7837d08620cbe46e898514c508fe11f82ad978e09561798bc4847f2f2404083cf06fa10c446e898508ca04865e387251799045e04083cf239a31345f589e118422ffc13a82fd06fa0bcc21888dd11be227c44a8bd5012e5454ab680eb01fa3c3405985d105a6236c090823100521b642588726806f00dc2f092cb2bf600dc2f092cb0bca17a461e830d04aa020401b85e12596178c2f485e7022e0ab411f83e3072a4a9c37583b7065d0ab601b85e12596223208bc1f5022d095601b85e1259617a4a9a8c2d006e54d403c85e12596091e0fa95b2847f22e44da4117978622e45df407988ce0944080817902e6174408b4037861a01e40408037047b0404233811c843f316c4208c6482d72fa40fb8d5880f305ac03c8a0b006e087c2c684c92b85087e11e8079297254c410f42398a0213fc651421f82d632f4654816b147105660ab84a280f305ac31b95b280230044af7931f01cd00de01b830d0fe20204a5c95372596170c20e92af02b24f3a01bc63700f200da045c641126a22f41ae9267242e27148954079861a2bbc0408f7f083a55cc28c87331e6e2bc480094c1047e4c9a01bc30d0c6e2bbc040841d2ae601e495f82ff2af63e341c5824502f61734081895102a6091c16d82e3006d01e631b8af10c6e18c403c881d15de0c34040841d2ae62eb450089b70f4e0e5c921923308522e1a03cc30d0c6e2bbc040863107de01e410f838b02f608e4045421f8c6e01e412a8a01061a2bbc040841d2ae62eb44db821e84ab0c345778081083a55cc5d692230b26055c7e78777125a4cbc636873b19061124ad082ac843f18dc500860f061a2bbc040841d017621044c788fb0c82095438884df1172057c10f44df83d61c1c3b8425591d2112a10fc841131620bc4cc8ba681772db40fb8af881171074ab981e7020604140a981ab034e) (ReplayFast.packedGroup 6 0x7c1248abd0702178c0ea80810b12076ca7692f3025e02cc0938341042a36043c68d7514d635a210acd77042a35b2124c381000e0754040801f0b12076c01b82f304ea0f4c3be828f04920a8c7628725145a391a151d5c108610a3e2118631103a09d417983fd0bc6163c1528431088629bc767876909e62a3c15190ef051d110e71c8ea7087b1c9451644319d723b441f7c87f1ddd0f4e1c0800703aa020400f858903b653b4979812f0166049c13e8e470bc6163c7298e3d14de38e21c0c00703aa020400f81db0702373c2c78dbb1b8a0f2643f8dd68703001c0ea8081003e16240ed94ed25e604bc05981271b9e178c2c78dbb1b8a08546cf435d85e60f3c1be80c71dbe13cc756435b8bc60d6c7f58a07131213f44bc8d2d1ad50d6e6c7887f1ad90d066a68d4514de350a10ac4fd0c8224dc45988f5042a19ea124c2f306fa4b341248ee90d2a3b1a152c2f30b1e178c1e7837d018e4b341248ebb1da62674470427d84ea0bcc1e7837d054a092433d88df0ebe2254804875c83ab0f2412881010b86173c0bc81730cb61c0c0ea802080ab00dc5b440498e5a299c5fc403186fa3072003c031000e09f47bf8049168e0d040408055036a07dc5ca8b7516b22e0413a840307a61aec5d44341800e012413e805503ee4f245c0404984fa51440af948501d620ac00380312b8a0d04040805503ee04d45d6860f0b1e1434024832f07a62e6402e8ba2868309f4a28815f290a03ac41580070062571402a81f7175a4f24197c60f16fa01745bf429d887e2e7213ec007174e001c01895c500aa0a7413e8bdd175a02045cb860f12e204da14ec00700aa00c4ae2827d068200dc1f780312b8a001c02a935b04fb0d040fb803714022cfc5b08b7d0c2620a44338937089619020fcc037181d01565828007806257140038963290a20ac07c805503f207dc0408ea9036a51440b98f7f04fa0f4c76d829d157a372c72082d384ea100c35d429d9d7a06346bd427d81020f640da945102be5214075862d0f7206fc01b8d531b56389c73680b704ea0bf420186bb1cf62024085824101d225d425b871f0f0a54bc19985df11fe24043e78867293e23040e690f106320d6a0fcc055000e258c040882b1efe00c461b8be317ee306462181f918520f4c62a8abf031907e61eb82f306fa13cc369880918a90156003948501d6258c040882b0062571402a81f703f23abc13e83d31dca54cc6b88abd10fd09f60408d551cde20a4a9988651d024c1419988091e4107e64b18081026a5144a42815f01d6183c2c7850d009207e402e8e7107a63b3a0fcc081026a163c28680491cd20f4c75b4055800e258c040882b1efe00c4ae2805503f22fe460d8c3917ca311427e827d18560f4c62d8abf125d09f61eb82f306fa4b34369880918b507e602a945102be52140758c3d189201762c784fd095a190449a9305122e13d47f78998800f00c4003805d03ee07e413e829d17ba3b5214ece651cee55e428480eb1b5610fc736427d9cfa2f7476b41f980ba07dc00380312b8a3b7475481f904fa18ec11e8ebd04fa183c2568dcb1fd61c942a4427d836a08f4040827d1ade370420582750d764fe475f427d8c1e13f45038d2f125e4fe46e641f9836a00dc6f58d53016e39b40fc858d0b26396404c827d1b5610fc14280eb2af6389a13ec3d904a23dd40af8e2705fa21049e0898906f6219c24941f98c1e13f450386411b5624d47ba89852b8d017600380312b8a30dc62b81f900ba313a0fcd5790a1203ac5fb843f1885017602e8c42822f0bcc063c37d0449017627e89eb0c26281c3208bf7126a3dd44c288be800f00c4ae2800703ee01745ee8589018e045c0fc827d047a4fe477295331a6214746b8427d97ba3aba0fccbdd0b12360c7588ec9105213f443389372b82190208bc03717ba3842063cbdd0b12163c28680c7026a012411e8117026e07e427e93f91d9d07e675381350a1a163c024829d27f236f208bc0c7026a14342c7804917ba162408b89370c8207e427e93f91da507e69fc8eba822f219c75c88291b19031e11e808080bb01747458117018e06e6abd957f01d6399c6d6843f1cdd031e01b80c7036a06e40fc8d511aaa0b4c69441f986121ecc4148865130a11944b28e25142e36a20dcce631c46353c6d3816b88863faa08bc037018e14247338d551cde02dc414886b11f224aa063c0810a1237b202ece8b018e00dc02e81350f6614342c7860f036a045c0b58a1d1cc635442db882882d7190450389371cc635444338828822f369c69486c51b51031e01b805d0f66183c1288f7502be218c7118e250d8a350202ec60f01023dd46f480c71bb5001e018803700ba08f408b817b071e14bc20986eb27a60ebc00380972ada0e040d34117806e00c4ae2811700ba08f45ee816b18ba30e45fc835d188905ae13e8bdd0b1e318c533898f11f6190419793f902d5017601895c5047a0174abd957f01d606e462e8c3917f210fc62241b9aaf603ac95f860d0b1e318c0fc81b9065e31241cec2750e4a10fc51682f318490cbe5328bf28373163c53a405d8062571411e805d006e045c6318bfd065e06e460a835d182d0cbe5f08bdf17ca0b4e1ce843e83730cbc16981b906bb10fc07595792a2a2f3a0fccbe117be29bc5eb41b983f2309a02ec037022e163c307805d14ce))) (q (ReplayFast.packedGroup 6 0x31c08a816b04060a34169957b0a5e05ec13e80f9024a0c4c010808d035216342d682ef125e355a169cd4b2a321bdc05b897712fe261447c8a551ac23662146c007009201bc0b58e39064209f467b42039ca609f4745416b83ee045611280c700de012400388ad02d6080c14688ad185a09f453340c780de08940248f75018e38e46a595190dee02dc4bf88f91ac238f2063cf7500de001c4568c1c80df08940248007041a22b4037811501020b5416980c71b9d0b4e0da8d831d620b4c6e842d597ca0b545fc411580de08940248007041a040423381150166360475783551d8901be11285e70f7e1ec40248007115a183c11e808105fa0f6c1978407108226244c68979106609440da883106b228bca8c806f1ae90d666dd82751ad10cbe112823d010201246ec816b1d72363420182fb84ea06d435d42c784ea1aea146c98912f2094661e951917cd08960248007041a0894128828d047a0b1c0dcc27d03723a0a163ce4927f238a2128c2250092001c3078251051a0b1c2f4823d05f655ec297817b04fa03e40928313004202340d4858d0b5a0bbc3208935130a39c47f58dae85f738ac9fc8e50858f0a3412882250092001c456823d058e55ec13e8c2701d62f6c1ce8bee858f307c9fc8c12851b094411281f70407001c456828d17ce2ff41018c1c851b3dd460e4251844a001c1288e5304fb55ec297817b071e03e40928a3f0cf109461468e8a844b001c10688ad044a09440fb8e7f000e08349fc8ee484a3316c13e93f918550836abc80fd01f20c4c0be85a1100e0832112c049044a094416381b5047a0bec2f48841131a20cc4c4860f065e35a46ba806f1a650cbe04081b514664fe46eb42fb810239c46d782851aad0b1e00388ad18c2001c456822527f230b2128c2251d160cbc77742258092001c456803707f60a343c68841131626340fb88c11066094404082fd06fa0d6417d8bd7079e089416482c717c20ccc5ef42fb87a2045c5fe425183ee1e34128815f11ca303a146c1f702d7001c4568c6280df1c9453784fd0c1e19ca024c00703b601bc040821506f201246e78ee71c8e031e62c8ec51b0206d40b54049800e08541bc87a7018e01bc04081db00920a34205835b183a29546a581b5000e01bc04083db0bce1ec42ff898912f2527c3e382fb0de63edc3fe857a86b7179c3c68841131211141ad8a331aea0d046b1435b836a42ac62484ff18690a3600381db00de020410a80c706f201242c48e530bce1ec417e840318c6363476881b5293e24dc22289ed1d4501263d38dd90092367c0da83db0bce1ec417e84070f1a21046998dc5131225e441887c7051a487422284ff1b6d0d062c988988093183c2a385e717ea01244c788fb088a27b45f84215aaf614bc0bd80f9024a20f2063c007018e08541bc8ee4842b001c03780c71bae02040ed8eef18c239440da840b0f660bf44208989293e362a063c00703b608549fc8379018e09f473f423f83ee306a063c00706f216249fc806f0102076c0638e8b081629cc3f189891c5630b40da8a331aad031e0ed8341047e001c0378081079e076c06382f303ee2f9a1a0c1f703b6318a197c3e925c2348a13ec1f718b108fe0fb8c1c842b001c03793f91b5e001c03781db12bd0836287820a824f06d414240e3879e031a037c251016201760bc81731079001e00380e3105608345d6860f00ea01bc755805d042a3aa4093898111f6488c4c38640842b01d476d4127aa3235ea02ec00701c601bc7bf882b024e08345d6945102be5214075807507460172106c00701c61084316906128a205cc32d94852a16248a02ec58f0c1e02042f1832f042a08fc02e8ba3168a08345b9423f97322dc4acf92cc842b2d7c59d885b16a9049e00380e300de20ac03a896304fa2eb2037d45102e61084316906110561ee40df81db0c0e06447ae80db00de177c749952f032e064c4ba8f370e7a12a431c40e381c6049c5d340e3824e08540718081047e070a152cba316be10fc5cc42a393f621044ff846481c7038c0938509175a08fc13ec58f04fa0a3e5d88b9710fe2e8213ec037167a2d9c5b2818d16d508fe003806101c7038c00381910102085409381c397422d740e18bb081c7001c0938215047e184c0c8808125e602cca76812f17422d745a4827d0e4a0bcc13a8b77297a038a0c8d4ab032205cc30f8368832310743ac81eb0282138c2e6819084932e946b08b9a842b2ecc093c007003e076c2c481d5024e0854124828f1b960a8c7548d7b1db60e2475e42a388260f9c271958b0426248c3fc428f9eee145c6d58e6514de39b2124cedd042b001c0ea8081003e0854124828f04aa0a3c0038127042a09242f181d50102007c2c481db0b1e0a8c5378e7107ce4b8468842a39d4e3fac4c489791a5a3ada147c215000e007cae081db1d723b440ea83ef010109260ea801f1b9e075404082491b8a163c1e4424983aa076c6dd4215800e076c0304127800e0754040801f0b12076c10a8dcb024e3aac124828f157a35bc5378d66851f3b5413a82f306ba3af421e8e4084933b7c6be8ec11d5a57040c64127800e007c0ed81d5042a372c040858929da4bcc09780b3024e09241478abd1ade29c46b3428f84fa3902124cd7d04fa390a10ac00703aa020400f858903b60e041248abd042a0d6c6ba4215800e) (q (ReplayFast.packedGroup 6 0xdc493816b2b8632f40ba897d122232cc44885250a1a32d20bad51908fa207c640416b820a018401541478c52051c3dc81bd0b423eac8c9844f27be12d4121414787ea1aba094c8410ebe3e5a092c4ff13e904160828b87020a001c478410580561ba467e802b0dd2001c0fa8c748207001c65e40df8b424b6a05dca4314f1022e0ba812480bb001c63c40558c220faa024c007006e321a015c02b000e28aa015c007048d008e0118c7f03e6300a011c1f503ee2ee2003c05d00aa0124003851b006e008c1958bdd1efe521407280bb22f220444ba8c331e961d343a9822d0116037c408945127ca065431d91a1250645bc01591ea81bf01540118811084218b4430408b809201540118811000e017419580e5011502ee02a93c900470154210862d0092001c01185330371022e2ad916880470154003814700aa20ac02e804900460154094800701be00dc04595ba8047015441580550252001c01b80df0046022e045810505ee040c18981b10952112436e8369004204941cd402380aa008c045c0390a31008e024805d175a04a4082800702060c4c0b58c3f01be06c41bd860f00aa18b416087850e660124a288f7f0a32057c0118ab5011602ea0b5d38d00a904a6a42805481bf017402a8049000e521409488932ac6012402e800700aa037c094948502d600dc1fb820282d718b43dc81bf1e6e1bb429b412980aa001c0948147aac600fc28c4129800e16b402e80492b76017406f8c3f000e01242d08bad0c1e16343208935122e012402a800715021e142d08bad0c1e16b42c6945102be159c9ec845f18d9037e02a948500ba18b43dc8007037e180408588090fce03a44ba870b0d7202b6376838480bb015402e945102e618b42109061000e1ee40df81870a222044619405d800e012402a862d084202b402e8147290902b6ab181911f09017602a84210f72012400381bf006e02b41fb81ef00ba04a41e0948322f2087c9f1836e80bb00dc0038055015a07bc1fb84210c5a1ee406f805d0782040c082831327be05aa06fc0070092037c2d689bb27b207dc27f8b7a83df037c01b80ad07ee012402a8bad000e17fc210862d0f7225d479b8a810e5e1cac39d873d088a11cc55a81ef047e0f04167948322f22c9c9f183631e7a01a451d423f8bfe06fc0bd817902e6061c1b190e3088107be2ff84210c5a52147ee948322f24f8c1b189d507bd04a6024805508421ee40df80370251037e0f7805501be00dc05683f70092080e1019450843f19aca5f9086840710843dc81bf025304a47bd41ef80aa037c01b80ad07ee001c21087b900ba51420b5c5ff0a8a144c22781ee80bb06fc09483cb0502017206fc0492bf601545d6860f000e17fc31687b9037e3cdc06f872f0e562c1422281b5156a11cc8498641248a49ac49b8553109612ac2ef8511089a05ba06fc0551e6e1c7c4ba80492bf6001c01b858d290a19040758a81126a45e439d930527c64cec05a84ab0dea13d45a240ad80aa514402a804902d6001c01b817b025219ac7a580df0bfe108431687b9037e3d747a383850d7202b4074416b82d601520c3c5ff063a177a0b5c80912e9037e227851880ab012402a821f02d6001c02a8049175a061c06f8c3f006e280c315817d28621e14101823f134a112c366898912f21f1c50284fd03ee2bfa11fc16b000e01540248bad030e037c61f8037140618ac0be94310f0a1684287858308ba080c309957901d655cc28483f9054a1f8c4c4898d12f220cc3e38a0509ee1c942788b5481bf001c02a8049175a05ac06f421f97ba2eb20b5c007009201541bc8bac828f168428784451241037e315817d286216842878583037e1edc300853f01be0c44092892100d602bc15440df8c5605f4a1881bf0b42143c2c186010f6e14fc35f87a50ce212dc057957880ab051c06f800702d6075c1d78fb7075a0544ab1832b2a2e012402a823f0492057c0bd821f16ee0bf41be93c08493180c0f3423f809205ac003951701be051c1959563266a075c1d78fb7075a16b411f817b209e00fc3ac423f8c6220742a387a716ee1e34add9276844b07ac17e837d06bd087e5be8a4720ae2db20a3c0df02d6001cab180b32a2e01245a68b9b14122ed44bf86f711f2092206fc00702d6075c1d78fb72ac60eb40a8832b2a2e151c02494ab0322111406480db01be0da4040858d03ce02fc02f8b49034e2ecc3d9837b0c6220742a3822507221e9c18482a3028e262410f878d05fa452487a9261293e120c5a94225806e2c9c6379199239e0c6c3508b2d167233543d741478c1e0a8c4c788fb0c8216e42f3814682d705ac0248b4882d70124112816b0372104c5d989c9172e02dc5d88db30dee25fc47c8d61174108961128049000e11144de4225800e01245d9823f10822ddc0bd812517423fac1128b5c847f0124afd860f000e263c47d8641088a2ad2112c44f0eb1051e5bc814716bd087e5b984ff16dd080e0248bb2837305ac024821e815b12d43db81bf255e3e1405687cd267505ae0248b04822b46f4935854f2499012602480c7a90a03e4a28836900df023401f811e8093001c10688ad0092089403780c7022a05ac04081b91c6e392c6a38c1b1b9e06d420582c682d73dd47234115818e01bc1128049000e0834456823f1eea07dc16a40c780de089402480070c1e) (ReplayFast.packedGroup 6 0x6e40ba809700560e643098007006e321c02495152ada03146378267045e01a4189879d0d7a069c65a8c9102be0bf43ea4175995202dc0ba41658056001c40b80618dde31d2024c0491af601245a48061009200ac0b288a1157a063497e81fc82cb00ac024806102ca00dc0c6954d0b664bf430a8d3b1b1635a46c68d4b0f7a14045648d6303fa36020c6c1f317cd059603080490056259c9ad95f71ad234cc6c689291ae901860038c79009301245d3802b031a059403080370092001c5b4827707ae2c840db8d2d12ee1ec41248b5d04ea102435582fd16ee28c40e18bb284930f9c1244165805605940308049175a163c01b85e317622da402c812f281a181c1468b9682cb01840248bad000e00dc5b4816500b204d4582427780c201245d84249aa9e2cda11fd54d16ed080e0f98b20831b012400382b282cb2c8c0f98b06824b049486c829b229d04968f484372441048e0bb81830615012601580490b1a0634092818d00560594aa685b307ce4bf4024858d000e00dc7048123142a2a9438e85e51966080c20681b70f660f5c76d8e412a321bdc17e897712e621c4355871f04e609d46e584112a9e231c17480eb01fe232c527420380560634a518d14831b00ac0b292fd009216342c78203013225740fe811f031a0e6468c420380921654003832282cb00ac024858d04060594092c09912ba047c092818c82cb01244e08203000e0592107c0972ada545409ec13d0361080e01580490b1a001c2ca83230132257408f818d073204e20c6c099027a1db20b2c1f31965058604c8a9512b904961cc8d148247164c74b40498056001c02488110b661bbc09c4049831a00ac024812325fa07f40b281610c2a001c51b8e8f1d52049475341fd8132169c4ae811f014e03344a181a90d9e11c44d3418d82c21854030802b02464bf475583e71d6e3bbc690954f1bae29bc767416580c200ac09192fd006e386c01b8dfd031a38120b0c02b02464bf40308007197a28e465441238056018402495ab03fa0e6411f81230306103ca3083af079a0dcc3c282030491048e11f81f300c208fc12482a303fa56aca8a80eb07ae4fc43e2897d116a25dc43887b1036e307409189d918c6101417e878b0f0e133c355816502c20d4413b8279041e0c7a124c2a5047f07f40308007006e321c0038bc1197a32cc6968981106a14ecab64203854607cc091d3f118c6048c3e241fd800e04e20dcc00718e901860158007006e0fa4afb935b102e1fa44e486eb0dde0fe40308055047e092465440558372321a024c02b000e00dc0fe85e50092015430a82a90b66553416382d3125e1404191895d01d60b5476a8099023e02cca8c897f11f21bdc10185bd098d0b56a8c897710e250fc1468e4085a73b9476d8eef15923942163c615058e546449789770a0221c4191895d01d63844a1f8de2858f382c7098e1f15923792154c037009207f402a81f3181e17946308c5318b20a36286820280ab00ac02481fd0bca12e40038037051a16ccaa68ac500aa32b20f7ccbf14ae32d2024c1fd097200ac00383e926b61fa44e486eb07f2018401b8049049207cc0f74249978232cc65f8c7d143e3242024cc8703e601220fec02b000e07f497e85b32a9a32a47578ea91d722b2471c41fd8056001c01b82492b560a3415282a303e61ec430a81b7187a314c62c8d2d0f7a14344bb88d310e22614154838f1ede103c3758811075e318c0fe840d0fc603ac3c2852315650aa662c8c1d287e137462442a5806e06e2151c1f318c10a366438cb3196a2f0465e827d826a0162124c02b000e57dc61e81f3195108fe0f98bd283df314c5658c58837307cc60740499822302c6068ac9180100ae024802b1aad04160c8828c80bb1a3c3bd402b80922e1c02481050056001c01b81b90f7e08fc37b805d03de02640c8877d132e092431d927109aa047a124c191132e1df42d3809924fa4a0c124873f0282257408f84a900d6196a0f7c32303de090c78841efaa3225fc47c898111f61bdc0f78501125e131430a80b32ac6326202ec23f037201240158007006e01741468f7704f90a3604c815123b616b425181a908f20e6c36e82e118de4c3cace427d806e001c015804903721efc2f3823f2a3225dc4be891100ba02644388c9d1cfe09f40a891db0b5a128c0d48479073638ac566951484fb265c73c850d0a49017602e8323021e5652124c5a7013206c40d48177030606041cd865b1495090e0a891db019a25aa11fc049020a39a20dcc04903723a2210fc3310e8906ae2f2850d0a52244c47c8a5080bb183c30a8c9a809307d4024805c832305440d591db089203044a1404983ea01240b5c0071641040e0c192c4809307d4015816b000e08fc0d58cb302d608fc00381910092040c63a80972a32260447d897f11f21bdc2f281ef043e0c8c05985a71ac210b40d781a906f604bc33a8c8c847f001c015816b0322040c63a9519130223ec4bf88f90dee05dc0c0865b2ac632cc10fc1ef14960c8a081c1b9020506ae0a885a10a1e075c8ed81ab03520ebc06080830ba9080e4a3951883df14042f2894d0b7612fa0dcc02b020a545c030417582ea32f20c8c007020a07d4654418787f657720b5c02b020a001c0fa816b02a2545c8ed80b3197a32a40bad5190dee25fc47c8d61195905ae0fa8007020a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac17781f884bf0cb44ae41f98c1e07e448e8833066613dc22f8e5483f3279430785671332117c72c41d58a1a24e4a7441cf83f207543fd83f50ade1ccc0e786b30e9107563fd825f03aa0a64145c1f5153909f62568a8d11e653a212fc1f90ff61ccc14c827d04be194a13ec0d5142252ac42b94f70e8d097e0fc87fb29c2170c965856f0e661bc42e6841f03aa0a642a3846309fa097cab181050d2e033413dcf4b08ad097e29c86f10532151c3188f77132e097c04c89f312ba047c89887490e8e486c93a80ff0562480c4e286dd0fba196c36792010caa4f9c3d4425f8a8e0bac2d8925508be0c8a118c62f0dfe084a0fcc1f90ff6546c37f83f5129e166c0ea821f8a8e18c43178213aa2e54c40c641f98ff60a6450d418d8d1e18240de877f0eaa12dc00a801b0425056e06b871504be0a2a0acc0d70e2a1a8c4248635023d04de4bc886707c21a940e686f301660a2a015c0070056056c09b9535043d04de00381f9005704dc0f9802a826f056c01585e9000e09ec169813700922564151929f195a32a49538395031a13f420a8159197e570c5034137800e09ec24b8137000e056c13d82d301320dc44ae811f01d6033c0618239046232b455b8ca8846303ac003815b05a602640158bdd01fa0b0c118828d1d9e3af413e8ec4851b3fac21f89891d6e1b94754423184623b7209bc2f7000e056c13d82d32bfe0f9404c802b0bd2376463e8dc51b3e36ec5ee8413051a0bf427e8dcf086603e407e813706f6372c16393c084f700ac00382b305c2001c0ad809904f63274a429451023e03e4067836885c30b8413d8e8b1ce2056c003895d137203ac21f8e6885ef184450942e1805607dc6d742d381ae215a163c15f058508e61b481b282b7056c11c82b9892e001a159c30d00920b5211cc23902b50a8e0248c868473001c01581f705aa082467e41f98e2e0b54015415b800e056c0fc8717064507e60ad8323000e08e41f2815b25c20a340fc80eb1d4636dc74a843f1d1d08e611c815b064508e60ad800700920c344dc823904f707dc0154239805617a452682ef1b4a398472b8a07021e0834788415b800e00ac0fb81f302b608e438b8c9d2a6a321a11cc00702b61c5c13d802b061a26e416a83e513f1056e003815b05460acc01581f3058e256411c8cad0d3617a450382b919550b1e2c98155190d0ae634d85e90fbd0a8e0ad82c7005607cc00385e9036a0c341ec89b919520b541f295ff195a31f465e8cbf19221ec42058feb05fa262441888f512f209cc3e386f313260ae20adc2c7005607dc2f4800700920c344dc815b17ba0834abc8a4d05de03ac151415b800e012418689b9005607dc2f482d307ca57fc970828d01d6056c7538dbb1d720d04757415b8b1217a4688850105c23b9c22f859302b613c2170c43f1b3e373c420845f131a20cc27842d38b1217a417782d2858f001c170802b03e607dc163871726b63272170ca9b117226e2163c00706e200ac16382d583e657aa163c02b03ee17a49fc8a4d05de0b5478882c685ab00ac0fb93f905de29342f480c505a7043c163ca5f0c810a962788427066500ae0038aad00550a8e15182a50b2a27d44ac8de9140e37ca152ce7d1b5639b421f8e6485473a347398db1087e39aa110c3f30e26042c404839f0fa61d1c3a585c30d121cbc36e822102de4e4c3a983b90fe900ae00382a30132047c06b8c3d000e0a8c04c811f0186033c15284970aca00aa152c2a312ba03ac1528c4918c630b421f8bfd2a6a0a941638007054625740758631043e309c25684fd05a5087e04c811f019e09ec06b83e52bfe2324778821f0e76240c15a421f882209ec77b8f5b29121b5410f42d398622eec20690830e3e298436e8bca854b0a94163c0070546257407587171892318c21f8bfc858716b433b42b38e2a035c4dc900d03f10a8e1518007092e2f4c0158209a90a514407e8173041255b2154c40b0f660b0a151c00717a6025ca758c3d05522f4c15180071de200aa151c2a3055330d40038049061a26e461e8c630552001c38b8c490bca22645fe42a993820314af642a583ea2f02151cbfd18c631244948bc083f31c5435181f91536035c151933b11a2046c08f84b526950a8e38a86a303f2035c42c428da816046c0bc8173041109e63c6886c84ef21f461642498a8e29ca062c62b0189061e1e78186840b2a6410241cf9012073a0fcc849190506e65138854831b151c19441759eea16720b2c9591b210556186833881e70fcca3240c58b4224f205ec7bb0179012638b8080805756d45e04007818a001c01581f318f100ae062802b00920cac5f340c582ca07cc015804902aa0124062802b065602644ae811f014e111407940c582ca07cc062416b8dea000a062c0c5005601240aac32b160903160b281f3005601241958c35031a0f5c015816b0dde204404b839902ca01241958c63018a163456381b1035e31640aa8183128630743b98bfd06a63122062c02b00920cac0b586ef1022318c0ba85e7012e0e640b28615000e28dc61e95152ada03ac62480c509fe22643208bfd126a1e5c0428871183a1e74a1f8c5882eb00ac0b586ef102e05d20c6c02b00920cac0fc416b805605ac024417580920cac630416b86562f4a0b2c16b0056001c0b2881100c10596003804900560cac0b28bc1197e) (q (ReplayFast.packedGroup 6 0x1fec0878e7f138e055205ac7fb020a049c05a810b0d5e11a438883ad031619a205ac30d0ff604140ac80b507ee09dc12081aa816b0c343fd810502b2355c09386290c7e03542ee83ad0762534c3fa87010e5e1e540a38289040e265c05a9271053e459a082c7fb024e20ac3148105021628ac0dfc59b0426546a082c12710562a7432981f304ee06fc0828242837f20ac54e81f304ee1fec15e8e2b05fa271c21a80f1081206dc186863f0c7a265c3be81cf037e355c4068454837f0c343be84630ff6271c21a81bf11fe0ccc38f81c8839f169c93441c98ff6569c41b41bf8c7e429ca4f4127806a39fa030c3af2be101562868961110e23fa01ec32d034d00d601e805526b600d401e80550ff63dbc3fd88c9076210ec20880610b6a07cc3778a690f3d0186368856f0e661acc174825b1eb5015601e805500c2125c1b84061806a1fec01e8055284e125c0e485b480ab1fec01e87ed007a1fec7b78061007a4fe44b3803500aa00d409381b703e62ff45f38c6318920a1460e412798f22f0465f8cad18fa049c64840618ff600f437781bf00c2088c01a8138839307cc3cf41bf8ff6075401e4061806a1fec01e86ef17a607cc01e81bf0ff601820dfc7fb007a1bbc20a843b0c5a30cca4294511fba1f7407c8239190600fc31e807b824a3342024c00d262d00f603d803511aa18f403d87fb037e00f41e38f9d125a0c3401a8e79185a0b540ba80810092079c0808e711492257405b81dd1cb900f603d803511aa01ec0e4803d0b5a00d461685470c7a18fc16a8cfd06421e9c0f3926a807b01ec72e8035185a1fec0df81c90a8e18fc16a803d129e08541d68e710f4e079c0e78f8283cf092474541cf88ea516c03581e6807b00d403d8c2d0ff606fc0e4860111da29247ce80b705aa18fc72e854719fa55b4a8a87fd014e03ac0808e7108ea039c152845f241a00f447f800311ea283a0e4c1bf006a151c3fd89b30392181438887d10ebe3ddc73c8c2d0a1a37bc3c481cf122a21bc3f980b310ad073e28687fb037e181438887d1006a183c16a823d036a1d7c31f8023026a1e24486891510de1fcc05984d7280612ac7d888d2839306fc03d87fb0392073c52483f312121c4ca5a957d0e8e1d2c36e93c70e6d073e01a807b185a39e47ce860f1d161ecc6f786c51ce1072601a807b185a39e428685471eee3e744d981bf039229240e78dee83931fec0e441e986d207a2011c0810045073e09a8337105106fe318807b0e71043e4558dee81d30a243a3407b80f607d403d81f3006a30b203dc10f006a1fec31e863f00f610bc0fb84252b663f247bf8205144608040e7407b821e01ec1028c9c80f71fec074807b1f923272074c10f0ff60e7c1108601039101ee03d8f7f193901ee087807b0402327203dc10f006a1fec61680e9192e01ec0df40e9806a03a455541dd8a1a117c26090dd2ad103a631f863d0ff6355c73c8e692b6620a44ba80e9290a514443287850e3e03ac0af90b6839f183c4ba80e901025214a2887850e3e03ac0af81cf18862f845fa8999114a4fa20e7d45102be521407580e90e3e25d43c281cf11ca2f6460a8bed04ea12b414641cf91862314419891b216506fe7318c971aa239b46f4897528a220a43c2815f14f9043e01a8277021e088c0d5410f806a09dc0fb803504ee06ac0df84630c1e151c3fd862d084225d407481eb255e1e1438f865302be05cc07589230666112448081f9021e08ca0dfc03504ee151c3fd86310c1602b40d5c1f3153902b63dc81bf0c5a10844ba80e91efe4abc3358f4b0e5e02b201ac7fb006a546c2cd85470c62256c0d585b327f208c20d5c1cf03ba06ac01a87fb2a361bfc4ad821f0b35073e0d58035039e0b0c4008cbf100253b40a0812f25e602ccac587fb12b6546c379859b0ebe02044a082a31b4636fc5228dc8854720043fd859b12b61824476951b0de61d7c7ce8e5329da04bc97980b306fa19ec15188b7146a35da161cc9d006a53b40a0958b12464bcc367808302390ace29584c2835700d4a8b81aa85470f3c97994ed016604bc3f541ab806a1fec4ad951b0de6166c3af92f329da02cc09782a303ea39a42a38f77035639e2151c03529da04bc0e787fb2a364bcc059907f0c1223b44ad86f30b361d7c65482a318f231f44ed8cac8547151cae181ab19310a3607494850e3e29fa01ac7fb0c6200d439c81d588760e644fb40f78ed2251201ac03501ee035442b403581ee00d42d981d5153907e672e88031d4107562a38631142252e42d88a930efa07540fa899683ab18fc93440f78b66118c0e787fb01ee200c0ea8ea1020a3b6c145808128a225d47bf815f0f0a39444cc92ff11c9075651085010b26200c256845f05165144456948502be3b6c075838281ef16cc0ea810508c6073c32980f7153a3a240e7843501e206dc25685e50c1e1fec3d88e790a1a2a342e0884b12ee21dc47f943f066638ac38f81b908361fdc4cb85c31a4e0b146ab410591fa282c08240f788c613f421a87fb010203a445680f7119a3dfca42871f1aae265c3be8e2b01d60ccc13a83d7214e428c20182fd11b224120eac5b303f22a7423181cf086a0bbc32980f11d12151c08785e51cba117c27888ff11ea243c0ea8e7911fa558c6ab80b30dee35820fcc7fb28a225d407488ad290a057c3c2871f0ca6) (ReplayFast.packedGroup 6 0x16c9028095019634b44bb8dd920a6367a00ac139021e005402d80db00b20254902816901ba054444b815482d31fec5cf81688273043c02d80db00b2025409c410f8a8e016c06d8059012a48140e880150f7e0c343d381e7021e03740a8877d132e39f47138d531cda43ac142410f80b601640e880db012a032c087416d875a3d4a087cd2d14ba25da06ec5fd0c4e4b0c4129298802b016c06d8059012a17f40e892050c4e1efc18683f102da23f44069299002a05e40f4806900d6037408741698ffe3b720aace4101c63b7209cc7bf17661ffc0e1410f8a8e1e9c3be899703ce481c8e2925f0a9e4a042d781a3030a0d3491f40f38f4e02b49194095a8a2521404a8317032e029c96140db80b6016431385fd17620fd4a768037299e192c7a988a881971fec441405b9642036c065805b17662d743ff80f311fa2d243108ba081e7016c06580db01bb2ecc3ff87bf03862e9a06dd55b00b1032e5c380591086206caa492d880c7558c0eb81510116036c0bf81a900c60b7205ac0071ba502b60039384810317b43b484bb11de197a03ac5ed0ed2243c296405b96ba2ec402c85fd00ea0c340de955b006e2054a67951725e6166ca8d80b300b61a3c379877f0eaa18345d98b9717422e9c5a487b30a1a558444e8b21036e170203acb8700b22ec440c80b480cb001c76c4059800e2eba01bc81512b500ae0038e848047001c775401f9dda001e05681f70196007c00380231102043a011c0ad003e00ac0fb8b0500ea008c040801f0056001c0328bad11fa037401b8b5716b22d542c7887e806f008c00f800701ba23f401b80750bce0204056802b00ca2eb43078059173a2e544c380f30e4a3fac2568a6f01d62634abd883316ea13bc17e837d0a9e4f0202cc023003e001c1f8803700ea02040158065175a34b402c8977025e261494c85971fd6170c95f8b72806f01d40118081015a007c015800700ca2eb40fb8037161223f406e8bab1276055203ac0ad003e00ac0fb8b0500ea007c0158995003e00ac003806511fa488c06e95d1175a183c4c4898f121e23ec32089a5130e53b44a9850d0271008e056801f0056001c0328bad0c1e07d421180370c6211b40118b2511fa0374ae88b1d1632163c5378b1a821f02b400f802b11e102b6056810f02d2007c0038b1f003e00ac59b4169803e00ac10140ad815a032a079c037003e2eac5ac829d172902b60c580ad003e001c06e88fd0056261a056c18b01e6007c00380ad0c7600ac0328bad0bce14340c681691312243c292875f16d20e5469b92a6831b14344a5418b803e001c47e80f3005602b40328bad0c1e179ca588641126a26140b4c01f000e00ac0328bad006e08fc2cb8bb281e702b4616801f000e23f4015816911022e0406e8065175a00dc5c58b1515922db422580f282d3007c00380dd11fa00ac0328bad0c1e179c01b8b8b17022df45a8858f14de2dfa079c01f0056001c0328bad11fa2e042c780dd16fa0fc430785e702aa19045b08937029e54dc14980b30ebe4352056c0ad18c2007c0b48817000e12840794169815a30b2093c3ad03d502b6093801f015a043a065c0cb160902b61d9800680eb007c0158bb3006f05a400f80370f72062c210807501023e944b180ad290a0d9c82d88ea8317007c01580ad11ed05a600f802b00ea02b400f818b02d2001c03a8881010105a603a80ad02d1062e57b81f716c105a65b081f516210556307801f0375051e3c781690e1904e6097956480eb01d409c410f803e00ac5c34075821e02b403a80cb11ed043e087801f0056019409c83f103ae0374911828f174d04e600f80ad005623aa093c01f00562ec2087c01f000d032e00f802a815b0ae400fc0cb015a007a079d4230dde0ee4079410ba5de211200fc01f109d04163438bb2815b02b4065c01f0ff602d63778b36815b02b400f8b86815b02b400f87fb114e007c47840ad803e274a011cb0f03ea2d4200fc7fb003e1bbc011407b88260c9201ac7b30f623bba011c023003e00d43fd8ce92a5a0552011c0231d4a007a011c01f00f64d6c0118bdd061a1fec31e8cdf18ea07cc5e994ed015a068c12540ada6b6259c7b7832b0b36546c97994ed27f655f436781950346161c17c806b288245ea03dc9f7003e008c5ee85b30271008e011801f006a15a49fc807b2bee1fec31880b503e602b205ac59b0462546a056c03518b101ee01a8cb48047007c2d9803518b2008c11180ca80470c3401a801f0b66316431e81f3196a007c4b384970ff63dbc2d984150c6218b44ba8c33015a5144a4280f91fba3d2c3ee860b06d2089c03d844929b9007e05a8801004600d477381f703ea318c00f8cbe816b18c401187390ff602d44a783ad12b630b401a8e7f2ae60b5205ac023006a18c439c80b51bde54c461681551cfe142416a40b5806a008c7ce8e7f0c621ce474580b5185a28ac0da95732af20834284957f1ce20eb41dc80eb1cf236bc7158725066623fc4338a330fe629240599308816b18fc31e80231f3a18c439c87fb0b36546ca8b92f329da1d7c3798e79016604bc1594023804600d43fd80b5020a08144ad8246820b042c0fb81f5020a18a40df882b2b65041665a907f18b102d60118803006a3b94415828a804700d43fd80b5020a042c09389c7059618a4011859b2a36256c37d818c820b))) (q (ReplayFast.packedGroup 6 0xbd472640318032202c00c8075050e0fdc0ac81bd050e0fdc0ac803103921894a93853d03e232f46549533196500c66078c610c4a211ca93853d0b1a30f401b8c52803301d400c8ee718b238440da81f1196a48143a88e471b9e28cc17988df030e1d8c41d8ee48033006441d80190ea2481403a83d1006a0cec01881b5006638747778dd91ca63b7413a837d05fa51ac0df403380ea0064902875100620cec019875101c61fec12e805481c71d44313920507a204a4a7f858d02d2045c0718dd682d339443828e4082531d4402a40338c4e48140f68e1b1bc6382454888411bfa262c42e882f1c0a21146fc403187a2318c6078c61183a2ff43ff8116803300c49f79481102a16ac2d78019150500c603a80310066072401a83d103e232f465f8cad0bea18643ff8129123e075404a8a791922290c63a41298bea16ac2fb853d0b9a05a46548a790116051464881290a8905a62fa80b702d25462019ca29039200d401981f1197a32fc63e891f0bea1ffc17982750f5e0a843a086fc806716ac2fb853d0c9e17343fd81f1197a077465f4031806a01d46318bc1181e31843ff803103562ff420b83d1189200cc53c8a4317a500ce0db8619050e30f412886f7095a17c44bb897310e22614469871f15520b5c2ab8a25006506ae3ff8621189105664078240821f01ac9ea4075800e01d40878ee71b02316477081f1039e32d2087c00700ea043c62f8d851dda001c0f88cb90412346a087c1d100ea06ac0f4810f02b2362c77782091a4105660f9945102e65214491808d047605620f9c5f50f62189c90281b51b1a394c4dc837d05fa3b4429e8eb91dba12b454681bf91621b2a087c10f037e18942fa87b1036a14f40f88cb3123e211ca93850d0b1a32a465685990f1107a65f38c6313721894407853d0d062a0a0e8c00700ea303c69d8e1d1c2e07c464381cf84765144166948482b3203c3b789c280eb001c3ed81ab00ea207439c8c5f1dc23bac6c281f119721c5c0ac8dd31d963acc7f58725131226344bc88330d4a25843798e9f2802346a03ac1ab00ea303c7088d3b1c3606d430c89b90bea37f40f88c87240a189c3a88de30a7a364c702884d1c1106ee30c87430e4a03c42aa4075835601d46c08be71b1606ec3ff92050c4e1d446a5853d01c501d64dc8075037a26e403a81d10b5617dc29e864f0b9a1fec0f48bc10062073c5e941e983e226e40878cad195212b40f481cf18e907a62fa81b50c320f3c3ed87b30f4e07bc648898906fa0bf43c6809510ce25e442593c10ebe152c2a2926b025e40b40e641dd8bea0f3c6568c7d1fd62624433897910421d7c63a8545152e55b20e8c9b900ea07443ff8cbd03e231820e8c6190f6607446298bc1187a318462485ed0a1a34b40db955c83a3074408741d58bea06d46598ca9010304d42868d2d12ee2604469883501021fca0e8c5f5036a18643d981f1196632b4654850d2aba34b2087c1f1197901d63ed87170c4e14f402a8ed51dca373c3b1825480ab189c29e920500ea48141e7805518a630740878c6080eb1fec3ff868303a101560da920500aa4ee42f081d501c6367c7208e3d1fd604d428680751311038e0da83cf08021ecc1be82fd0f1a038c42093a11312262c6e5883111824a1a0eac6191d6e39446eb8ecf109a3b6a02ac58d0b5e07442fa81d51b3e38e47198e411c7a1c9409a805483ab0df417e93a11b963a5c75e83031d51074675b8e511bae3b3c1818ea0839f55b41a3842c839307c464341c389d2157a0dfc1f1197d00c660e80310d1906f665a81f118b106ee0f88c788357001c00994cf107606aa00cc71100321de47df41ab98f2065e0f88be682db00545d6957902da55ca0c6c0071a72361c6968d78819305447d595630b421adca5581a91d2603244a1418b8c52107c16082e9050608d20c2d41d0b0d05fe003877d0d8e49020bcc0071d3d042e00a8bad01ef19bc02c40ef800e2a8205ec0071c99018e3ff8840802b0054aab8058802b00545b440378a1a17b407b4015802a00dc3fd8299006e02f40aa8059006e1fec05e80630d060054077951729da4bcc2cd951b12b604bc059875f0de62e1c5d98179192232cc6568ca1021619ea0bcc7b3174e2e5c5c88ba10a1a17ac1a24063802a016401b80bd0ff6018c0aacbb1170e1ffc5d940bd806e1fec02c85fd1249018e20b81bd07ea545ca76958b0b36546c0a0868f0efe0c1c3c882810042193c0d18244806f016400a803707ce0cacaa786e300c602f46908d2307b633cc0878d14817b553401b40639086104440c95492a4100de02c8015097a00dc5c3806316ee2ecc5908627083a0892031c015097a055201bc059240a2e1c5908059002a105c01b8bb1017a23f4ab18063169202cc5cb8ba12a3217c40b4c6f7095a223a05ec01500b2105c01b8bb1017a0ffc30d81b7097a00d42a3877d174e25bc28687690bda25dc4c288d30fca2e8427384db09d6492c8c4806b08ea3ca459b40bd897a2eca031c5ab02a217f4a7f80630b9a51da01bc5fd037a0fd4a8b94cf006e205454280bd0b362a9ca8d415596ee08645d94139800e33c468f8a911a15043e3b485ed012903760038d1a81b7001c6c240cb800e32e200ac0592aae00545b44095a0ae1f1202dc0071c2d005604a801500b2016c06e81511b95025606d801500b2) (q (ReplayFast.packedGroup 6 0x5e45c883230c4e056c0b38c35036a14f474b8e9502f24814719883b1d4217c43a88db70f663fac30e8725095a262442587b50a163a642d2820a82cf05e45c8832310763a843a88db702b651e46b19519047625da0adc1790fb61fec16985fb070e0c8a07bd46d22f9038ea3c810a80db03dc0cc811f01c605dc036811d014e00fc01040f781c603dc071817d06ca016431182b90f560e64083c107164104de08e846c81c74c3c1b28377033212a409b822f02be05e4327837b01c504de1bb81990455038e3fd81791d3238cc40782791d45030e3d884ad29ea349a04fc73101c502067f581be806701640e98081254e105400f808101860e4c04f92a707720f94917810118760fe484b9535072a0a643fd8203037e07e40e881370e4a00cc07884ad025e081c841866d09f6073a061c09f01024a9c1dc83e5245e040420a90972a6a0e5414c873f01b2047406181b3034e04bc00f8c3b0ff6056a09bc1d5026e06fa0adc0b500f206ec09bc13714790206aff809f05321fec1f281d925c64e941fc84150826074c0f6815b020230ec03c80cb066a037410d82b50e7e036408e80c301d604440d98081034e02b40978137131221cc55481e1044a059c10f42b587ca07649d292e30826074c06e89ef023e047406188ae83db076497183b907ca0ad40e982990e7e09c406e41d3812e037204fcaad0215022640a8558806f2da40e980890ff6091c01b809f132d074e04482472ab607b401b8996813f53940184089806e02244cb8247123e0b1c6078b692ab6027c06a880503a602c408f8141153d074ea3c8d3b1c3a364c3108e04813f091ca3c83dd12ee37f42fe81b71c3638242f687b121c21f241d48e04806f381404482471c3638243d881d3181e0aec18487c9060e50a431288131a76027c6fe86f7006d0aee5b482471c360b0415d87c90613169442f42c18c4a1f5c40985af013e37e427d8dfc8577022448f8247058238720e9c089123e091c70d85fd0dc60f9c8708e1d0f920aec0e98d92860f3874123891f16d20b0615d82c11b250aee1238447176e378a044c24701121d445b44089848e364c15d8089074a37f2044c2bb003a303c0da82472c16057c70d8bdd0f923814704850d1c3617b43d88247095a185c46b882f011237e4181c81b0d050aee12382bb181e17f408581db0d2618ca15dc997048e386c3d88e0905761fec0f687c10d06549c4158df91c0a37f43e484fb006d0aee0e28997048e189c1818dfd12da00c441585a52af205f47028e1d057203ac3928feb0c3a12b42c182bb13190c0e1238997058e247c0e285f912da4ee42d28030858f07c44cb42c38b4a06a2158c191149603540fe4101859a008a04dc09b14961b7408e87490e96040407e82b113ad02861c580a08583206c181425581060952115c22b05860b04163912283970e640e543038876104421c83af0606193c2d585af034a51fc08f4303813e29e432785cd033a068c09642f98ff63dba17bd3f118c10bd6333962685c30e3c96c82e085df16bc42b8099050a0472176c98912f2089c175d51901b50b863cb80dc85ab17ec00942d39d421ffc75142cd802601620bfc739103a05fa165d151038e4652163c2c3090244d2161c22b0582122c23f91248583123c246889a845708ac9318491090e491a15cc5c50f950ace8e587a308b10a962a6854f23810a8e62c8e7f03e232d2150c5c7283d0a7e2e393bc853b010c0d842998dde0372149c39701b9079e53981e71d0508ee4c28feb1d29042611d86270bfa1b3c0a6892302110a3ead389b0851b189c3c1428b82ee0514aa94285822604f20ecc39901b9074e40d88c8803b2f7400e8015802a2eb200ec1d303b2502c00e80fd0d9d07660e980c1019a0da209cc207027208020e9c41307ce074c0ec85c3215a07ac07c814d0a0d0a0e7f581ba81430bfc00a814f07da282ca988bad294e2ca40c180a106ea069c2d3961285031a2c348874a84fb00ac03c827783e2032a12ac1990ba9093604180970499094625293768497105c3d08718849318742ba4007800e1f62009c0070025091e00386c68483001ca50423f800e502211ac007212108ce003909a8463001c6474227800e3aca112c0071c9d088e0038d7e8443001c770421f800e3b8a10ec007190908660038d38842b001c70c4213800e3522104c0071ae5081e0038d16840b001c6734203800e3372100c007199d07e60038c7283ef001c67d41f5800e34720f9c00718a107a60038d1e83bb001c68941d5800e2f420e8c0071a15073e0038d048393001c28241bf800e343a0dec0071c0506ee0038eca8357001c75a4187800e37520b4c0071b110566ab18151011616ac0608479153e06a209dc70f043904a63cd8734822f168c49840e386960f1417640d9875a04ea044c6170a1a164422f856081030e6400b8089030203640d385a102b901e60038c5e80eb17d43d881b501010156018802a806f06d42f9827c806b105c2918a78806717c43d8861b036e12b47f58989131a263c425883310ea06ea018c00700ea0a1c018801318be0fdc0038ee10066004c775828703e232e44b18f7f0482088c6e994090ff613cc7594033800e3bb400987391c2e07c465c80331d663b2c01a80791ba500d600383d105e609d43928117145a3932019c00700263bac05b8a91151e) (ReplayFast.packedGroup 6 0x33408e81a90d9e01ac0ea40d3818e00cc556827c8157040402c80ab01a601e41498ab081a7034c01580c704ed034ea0780ab815618a450c89cd10220a02055c0c701a60b6c05582bd13d21cec09380590c0e0a12093c1090215034e06380d3073609f4085956d018e034c1cd827d02160354158947e81a7031c13e823f0216049c1ea80d300b5049e08480d52ada07da084c1450141034e11880bd00ca0bf43df877d048e482c21780d320e21ec4696897712fa1aac45a8ef901b5031e0638058815f0594179821880e302bc03840e381c6076c08540e381ba038c31385fd02da04249619299019a03041b4812681f71ab43a780fa851300a414442c18dc20b2435487288513214c2bf414d872e00c20a0c2c1028205340a8828901aa03043678a9f023a028403585af03ab059c34581d48583210c40292c3019a0b042d588ad057205644ae816a85832014160809901410b0696180c1100a17f408e80a10d2616bc3418fe1039e0442144c151023e215c0d0807701410a1606a82d282b3282c2d581592ac605440eb828505723f8408980a7019a0eb41d8839b02d6044449989ac849344dc10f9250832f543c1cb950102a503c60788249032d09568f891d328b60bc2125c1cd03e217bc659424597ce31e40f88d5683f30b0468c40e992420c42050d47f005e047a028c0510b4a060c1c58255035d014602c818307160144a1989dd06ea15c40d74051a70e07e4442881d00a2060c05085c30b8a162c2c187a10f321684305828901d21d2c11b88850e6e199436f90012b950146442818300a20e2c9c380a103f20bfc2e185c5104e0914125881d0f3211dc2c185a10c1603a4058845106950b7e2e185c527761602003c00703ed0b6e7bf827c85b30bcc06d42d5881203c43928feb131a263c451887505b2437c3a142d391ce29ea08ac115077a15442a691b2859f0f0cae54225a2ae08948b14049a8da572c0248266858f51b413842c58b4a4be2160c51f19e50aee15d911b0456483215dc1f30476446215ad11f0476487a159c62323250abe3318822854b0274096429b859a22ea07dc05706ae51ea042c00d08b100461cb80972ada545404280fb0022029c3ad425ba71202fc08e40d387e2042c16280d30bc22a8a12cc25904b6059a147cb9716921bdc5d8412d825a03740d2885e84f34e0c12ac5c5027e0dfc33e41ff807211540b5c5f703fd04960b5812503e605e20b1c6230572058caa1412d825a095437e425d95f64f9c1cd425581ba042c0cf85fd25320ebc96181a501820ae412a412d833203740cf81a5166e189c0f583b72722023449182b90259094e32d91da84a307c403c407f89f601fa11dc48d00fd08be244807e8457121c03f4225890a01fa10fc48300fd07f6240807e83e711fc03f41e1892201fa0e0c48f00fd01ee245807e808301ec02041ada64607820c5c733031502860dc80a0831f51fc147410982820422018c42300610626006836a82e35204009416f8d160942094c6290251052e41d8012828b06440fe410d8bda17d40f94007800e0802076c2cd103902be167854f0a9a46c203dc2a5237e157493d4071a3560b3c2a89212808346dc927855124b5009602086c3004a01c408e8058808301143c9810d05c601043a240718d32011403886c308f6014e32882b280831b0c37c807b298a1344029810d05b60b7c020804501da50cc24a82530d321b0c012816f028a1734057814b045a0abc0e0414b86020c9caa9414589a2132c02085df0a2a1c2463783270359043603d94c500a6094c020804501da50cc361869902e2052c0a28189099650d429f810d0c563c542ef89ab0459043603d8189021a13540298a4b2865062634c8053286601eca62814b028a125436186f902e21b0c0c487751f7e135c2c284b313bd062603880a7077604420a2c5f909a605120a5c1710d86052c0c486f882970114076807b298a0104a1980530d8601c401080a70296239c37c816f8af215f41d0414b8bf20516525805880f7010402280ed0d86009410f82250a6a01ec115850680f7089429a821f0082011403d8145015f03b40388021148202bc02c821b0bbd01ee361807100820114076821f044a14d423d85432866125402982530d3200943c981710d6205bc11580210222052c182807b277218ac0c7822d2b1e2982115c0a7015e177c10d811f00b1089602982530d860094a1984950361087ea19849500a6094c36180250a8206c210dc6c300e2188c23d420799f22f2c09a8ce2803755f423b40178036005c088413d827a047a0fcc2d50bf601620f6c1f11839078698786f905cd076622f807e83ab094434f845a839f02644ae85af10ae03fc0e784d5007e45543a241cf8e7a4f540b341c3820a2eb20bcc5a902f2452c14b915c82f30a5414d91d682cf12a4115807e82b70a0422c407f80fe3a8c0b3815b1cb9059e19181791036104c00e93f904ba2a244cf9541186a3a847478d630bee37e4a998e9680ff05e43128323084201fc72e881310c2193a03fc179101e2e441918975084610840bc8751094e521403f80f92ab6140c01882392982341a0adc15b02f20c8c3138b910ea236dc41d8ea102ce3a3c2fc84d90b1a3a547f5861d0e4a262c417920503b614f48708e33186a3a5c4b48e99036a17d46b1850d0f1a1ed40e1857482cf)))) (q (q (ReplayFast.packedGroup 6 0x4bf41da803d12ee261404081e8807b00f417581d0807b0b340fa4027927e004e003802a8023001caff802a800f01640038aad004d001e003801f0026108c008805901860b6c04581d702a2094c1d894d880230164009803d084600740238049010e00c402c801d002101260098733083e0164061803d2ac6075c0a880cd076253640d6888b05d2044c02484a30b5a09641274049a63250843a2404780b2030c01e804700f2051412140478026107c399928d0f2a04a402c80c30b42143c16b87b90846007416681c5010e025c02380490316027c1e28069062651dc2e5812280931b6c07a40478b42055ca87403d807a01640618a11004d00f600980070846016401180bb03d1004e003801f0026009e03c801d04ed004e05a82d900b2030c009956302a2284406e80972a2a075c1d780cd018200f40d494df0b4216b4129806904f6089c0dd807f243a446c8d691f5232e009c023403d803a06ca009c42300b20b6cab181d702a2030423c83af007a034a003c423059a1f6c40e8059000e008c00e806100aa004c0c1830f00920e4404340558e961d2408e811f021e059c26a85ad0d01001e21182cd0fb61ce440e802300b2015404781f100f206e4030800701de10a41668059004606e440e873900c2001c0bf803d87220372003c059023e033423c811d155a022c0a8871b148206a41c885ad000e00f202ac4230fb6008c02c80130306026436e804908460074043405180fa2082024c5a70322049a011c055011e008c080802b009202f402c81f100f21bc402880eb04420164a1f887310ea25e44c7806301361ba40f4405180b207c403c86f12a2a1dac09c404980b2074c047802b03e2047c03c80cd01aa05144b580a08047023c166873900b200ac0118aad04a1008e02c802b0046025c100820303d218840df403da43e447c0e0821f2456478c90a4023807a0374166881d01e6012402886dd0045012688f921f059a169c2d081c101de48ac1cb86d7009100f6015803d00b2061c179816903d22744128403d80b200ac055803d144e094201ec02b000e09441cb8059012e0074558814f007a5452055c335020200ac1ea80ab000e02bc05a8059012e06dc16682f30426082422382fd01e2088c15482b112ee03240c640ab805602d41418059059a26244bc81f100f2274447e80ab0409038e04c8943018f0b944ae409b82d254640d5408f803a032a02ac2cd0e71008e96486e6803b016402a820d00460374047801d018e03b404d806f02b5015602c802301ba023c00e951501fa55b404b80c700aa22b432d86cf02e606a42d880ed0135023ea8a80fd01f2025c11e839702a6069c1b494c1218e023a00ec0dd00b255b4059951501fa025c0638023020208f400e841325524c441cc86ef00f202d43fd8233021a04bc0d381730286038c0a481aa820701bcae540f78c2e11842b081470abd02ae0ee8d2d03e9004e00994e500c2004c02c811f0156037e01f815a8157047c08e80a70306168406f8313020601ac140818502cd01f69748f4080c3074c02c4051856a489a009c18300a216942d080ab00c2004c20780f70106025c170807d0dd503de02885a500b102ae1c7801380b2004c061881c80c3014403085a1058e01442d280dc80c301442d281830e7a27a4076838f0fde069a028c18300a201840d787e1071e0b7c87080ec80c3060c0b18061012e0162030c18300a2161c03080ab01d3017402c808305c25294a3a40ab80c201443f080ec80c3060c0b14051830601444ee805d872204b2028c183286601441ba838f05ba04fcaa181a900ba01841a480aa80c3207486789e280a315dc07487a108ee060c0288343035e1eb41c7810b026d01460c1866f21c2472c0d480512a3d017602e86230a7a01742d2862300c2192c3be406182da017602e8059002601843be8885270e2072030c01303060d242d0881d270e0b841c79475035e0844126405d80ba0e440a580dc80bb01740a5805900261df417f818302ea018407b4175853608dc347874a80bb052c02e943300b2060c2d0858702ea004c9ef417580b207ec06e405d8296060c15583750f321e842d082cd057a016402e82ff03f64f5c55c86e680bb4e5402e874a829719840ba838b02961df20bac1750b4a195a0bac5a5030609e20b6c05121c1059615b8b48829717ec9c1414982d20bec10a4123862616840d4950f024609fa069c1a729be2a7a011c0592afe052c011814901a5052e11e8023083214bc0f2407d875e01f2086c5f51e8221944c28283003d038e1768282804710640bd9573021a008c0718015012e0e443b3410d82ea0162011c079004605ec3df814b0dd60e3c9e983af00c210ec12386c10ff620844c0883500b2008c086807902f608f412683a7034e06bc09785b115163d020a5c05500b1008e02c814b0045034e0ba80548187030c06983ed03b5034e06181d502da034c05580c703b654dc0a781890182059411483bf06023d7c54f94d9007a04720b2c16d03aa059405580c72a2a083c04b85b1034e3c9419641db818e030c0ea842b04f9075614980c282db030c485816c82cb030c0ea816509aa54da0ead40f018505b60dc82da818702ac11081bb018e032c06980db02da04043df824701ba1ba403281b70c2e17b428680c3044d05b606e894902cb031c13e4127823e) (q (ReplayFast.packedGroup 6 0x2c00d802b014e49e411d926c8057478c992800d012a572a00dc00b22761a2c35a801b03c6115a00dc0230d6a1a2c795800523c64c94a1983430116003488b910108b2020408084cd225e00ac87f873d0146197489f400b8182002c89b807b225d002e03480bf010251b4888867f0ae6442c2b8800b0ad6022c2a38f2b000a196487f9433005a445c02b88892652085c18680fb228250ac00d40bf98e2445c89780bf220212746f891d32216002c89f835705a2139471e82551b8903060e081e1014e4992042c475010a11ca053c07d00fe030423a80858cc60212034c07f00fa1e02027d19b03fa467a00ec01d22520704926404d82824582001c077000500a6024804680070474023806f023e029c34081510122053c01981670ba6508425c873d01ae04f4001920f24a2494c02691fb00d20cf445791d5057e00a434e404d8d024944907938b009a26bc14b842923aa056491a400382a200cc2e980910d02029c037821f009e485c9329267027e47fc9c589af052e10a4001923902b309840ef413f80d20cf4457800324060afc34e413da256447489b913922461b8435384e10392241c4ab82c10e52444c15f88ae81af011c024811f00de05440a781672842035c06a80910d020aec0ac813d0006058c115813f225d058e09f9248827b047c0a8814f027a059a0acc11f02a2053c15d8047009201bc0b3942101ae03540488681047607cc8938245052e443409ec1df04c204f20a8c079004651fa008c91f03e200420a7c0330116096a0a5cbbd155a31da0a4c07f008d051e00a80c303850516580807d03b22eb20a0d15903fa45aa086d34108a600bc22a866303c6059a049d5cb02de0a7201bc315006d007e00f80230175007e00f809d012601f422b8455055e043200fc07d0116007c59b40c3815a041a029c07d0186014c24f847101e61b740a08153035205f437e4143823e041a0a0c07d0186014c24f80f3018e050404c81a902fa041a0a0c0530186127c06386dd01e603fc9b940c380a61ad403e868b0dbe0e5c061948b00a5030e98e81ae80a703cc03e808b01d2160c0be805300de041a029c68b00a50096137802504e102a605d80950152030a09cc049020d030e09c8141013e04e40a080c300fa022c00f80f3020d0506045807d003e03a4079812d054a0e641058106827301f405d8095035206c40c1806d265a01bc09c8141072e2cda0a0c0bb00fa008c04a94c5008e01244d0413980fa042639f80468153010c9964099834603a41cb81950116160c2388153033e031c59b408381ca02a495240778272026403b80830136558c9a340838272007c04c8077010617343678108822f045c633413f852e091209cc0470092007c02c80970df9045e0f882ac821b045c28781930219001e5db8006826f05640034135a92a001a094c141000d048e16180068237126c0034117a522001a089c303000d04360b58006821307fc00341018566001a07fc2c5000d03f610d800681f3073c00340f5822e001a079c66f000d0226044800681e30bbc00340efaa86001a029c053000d03b6150800681d30ae400340dd853e001a06dc28d000d006600c800681a71a0c00340cda9fe001a03bc077000d032e1b0800681931a4c00340c38bae001a060c99b000d02f6aab80068177438400340b79346001a05ad527000d02c63308006815f211c00340ada40a001a055d391000d027e96c800681374b0c0034095a396001a048d3b9000d023e3c180068117188c00340878c86001a040c59f000d01fe2d5800680fb169400340798bee001a032c5af000d018640a800680b7203c00340598c4e001a024c81b000d011e3278006807b193400340338c92001a015c647000d009e3228006804717e4003401f800e53fc00380990a7a028200ec1fd045e44ca008c2f7006d000600380010ff63d0a003c0070056037400887fb0ddd004e237826a8023001c015801110220a62008c0270022040400985f507c206d401187b100b2007416680cb003e02f411380330482036c023804900b60bf40308989155254ec056871f00ca0734432886f0d56260c1398275104202d412380b114f2231c07f83130079019602c80b32ada0372030c5f5036a1ec443389790d0a0a447a040498022008c009801d0066036c05e801f019604041f08048808f00440118013003a00cc06d8027044e02f400f80cb02020f840238049aa6a02d41a981ba808f04bc00e80cb07c20164166805b026a01940238221007a06ec53c83530169011e17e85f507c2025418c87c2807b144c2d0828b119e11343ab40278022040400985f507c206d401187b1003a0164065801f017a00cc12080db016e1bdca8c8a911302088441a8f41025e009c02d953300ca16840e580dc804f00cc06d83e32a6a0e5405a8275054d004e03c801100460cac019801f00b24bf408080bd01b6089c548810904410046009938700260be4013801d0026016417080b5046a004401e8079008e0124080822705f6036a024c027003e0074065801300b20b8405a840f0506263c1c7887508660124a8a811b023a2acc04880e90a4501261d7801d00b203ac00b84cf02be0aac1b980690d8209340a140478026016417080b50022086413a8027042a007410e840f040a0e34a3083af05aa06f201ec0270026016417080b50022) (ReplayFast.packedGroup 6 0xe000885700ca01dc063895d000a1b740018197021e1d1426a801301fa023a003c00102362ecc00280150002044c00380230192041a003c00b000e000408987db02aa18640068b370dba02740028015172e53145d3802b16d201d4582400b800201e4005400d800e2ec2005c0c9000a005401e40078002018406940038002019404e94368003002c003802900020014023805b001a000c0b3873f01964cac008400380062eb4096805d033209943d38018801b00148f19389000a31c400380030052005400087210046032c048847528b61a4438a800d035253dc0ab822d04d64dca005c09f0016003c00291e32712009200cc041022a07f403d814724ad003e0078007000a000c00a80230122007a007c0070032059c01c800f0016001400180150002115c09d855a8033006c02280188037001c0008011000e0422008c003024a0592007c00b000e0004008801b04c6519c007401b809a08940f9807b22b50046008801b22ae08ac87d401b847607cc87c4011a2c2456410f90fc801f002c133826900720062005c005000e000c00a800b008600640078011035d006600380dd008e000404994210e7e4cea008d45b02cd003e021800303263eec007400b800606c401c8fae800f002c0028015160a01fc5d38bad014e0004003801101da51b40ad8a830086008c05a84d717421e9c082871503b247645a482cb052a457a008cb77160a06d42f78bad0a1a16343fd80610092016c013808717622e1c5d9810500c618640838989131625e4136882f295212ac2b186f309ae057c14780d903d5001e0028015000e030a000c01100fe575c000400f8156041a000c011014e004403f800500020544340803f08b202dc17a800f003a051c024874a801f01fc01f84590cc6001400a81a50336027c0838059015607ac02f90c31f76471c4e74001805e004403f800500de054422c947f003602dc17a80d512d20064000801d001e157473f8d19029a0b1a017c01100160014008807f02a21a0401f92bd08b251b405b82f50e96001403f80610092051c00e925b24be47640d081a5009e0cfc01b923680230014001801502a2024409c8046800b022c03e80cd00fa0044001810b002201f40018005006a01240628106800b00bc05c947f08a6569c002804b026a0a3c09d8b368097569c017800500c2063c14740358162004403e810c80570e5c138401f8006041a008c0f30226025407a8011003e00ac01a94c504e21bf201ac011003e03cc08986dd01e24dca015c0650022007c079811300ee041a00fc01f01fd004607a811b012a019401580ef002202b44f389a908b50046025811301e60194044809500560a940918099002200d408f40118022265a025c0f3007b044c083403580ca011c152802b0246026409780e9011603bc3c280bb0bc217243fd80f501ba046c04a808901e6044c05980a5006a0384143803d196601440258cbe80a33a245dd8c7f1f121fca025ccb30802012c1a7902512ee26044c288350fc6092c30e814a80972f0c6578c890fe61874543403d8f0a178401e8c63155226244bc8c2d204a318201ec1f100a23a2201ac0e50076031c073402b854a03d404a8065030601b401594c504d603d404a8183298a06040bb80a901e6044c1cd8035007e00840718082806b0a940be80f30226050a015c1130dba014c1cd4019834220140328097034a01fc00c8c830ef20cfa00cc09700fa006467e400f801e00aa016c129175900ae0159104801f003c8db81c1236500ae88481fd220d007600e926f227a087c92d4001807e1164333856d28fe0474000806700e6196404380de801f087c11791ba8017019403f81030016003c03f807d00ca00ac0d08097011a51b405092bd04ae4de4402833f1e9600c4402809f016a081c0f3804f234500ae032807d00fe003c00582c7023a015402d87a728da01bca7b8745000a04ac1d581f9003a47b488a9229051244f2005c07f00ca002c037845880171994331800b001e019403f807d01421a4405a87450e6e0bd401a400b80fe002a007c07f00ca02840d2811f00fe0194068800f003701240ad400f80fe0194a3681a5023e019434081a5023e03440d18805023a01fc03e80652b96003c018801b072233f200dc39b04d60eac3a2400f80ca069408f80d100fe11643bc95cb0346067403e839707163d2c042800f016a07e2007c01d2382468c944913d009647b2005c0650205002603281a8800b00ac01693410046572c01f8fbf0012001401e40098012002c007924904564992007c009001608ec12440058056002c01693410046572c01f84d70bb6010ca368009000a003c02b821f0035015e04d924922ca46740e38144805b0024016821f045601fc932402d8012002c924823b00fe092200dc2b702f22d22004c02b001600148938f2b225e07cc1248009001e0524081400f810e040c08f806f0a621964a104009801600ac893912f03e609243f78f2b000a00240169145010e1cf489f84e1001e440c87f809b003500b60059127225e07cc124802b005a00fcae58081175a07645d0402d8ff600240118fbf0079003e01f82ce8013002c0159127225e07cc12487ef28424d0401f90ff001a003c881846b001100ae005802b224e44bc0fe913a805700ac0e0821f24b100ae936822f2491006e0e38b008017))) (q (ReplayFast.packedGroup 3 0x31ca1f8015099e057c0048afb0076054c520806b00e2269c54d811719d5004e0f7801303ce2aa47454013802607c463180631839005e438898503de50fc0f68e2a802b38b40f88c2080230004032800700ee000c4ae80f10016003405e804701d2215c0638113000a008c07c800f02c2033c4d3806b0042054c008825c802732f40f881208023001c005800d0002019401180f10716011c00280f904be003e42b806500ee031c037836c801b000c000811301e20e6c056806510ae25740238005001a03e406a803119f900360328077018e04640888239002e3f84093815c801700044ae8445000a036c08981370dfa) (q (ReplayFast.packedGroup 2 0x215c3fd80eb0166002c00680bd0716004406480330c1a005c4328977002626244c5882f001232cc2868cad178227f46488cbd036a17d44108f4104da1d943b08521026604c425784b101ed00260028001022601940b880af008e1fec078800b001a02f41c5895d01d6004c4c788750f4e000c074885700ee) (ReplayFast.packedGroup 1 0xe00040898005175a000c0788009015a0324007839a801300040028113005a0a8a003c00100ca044c0028007008e25740b880af01e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40813 : (runProg 6 (evenMask 217) (s40813,get4 s40813 0) p40813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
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
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h76 h80 h88 h98 h103 h104 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3274,(R Z6372 u104 104),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4243 u60 60) u124 124),(R Z7609 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z5115,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),Z5624,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3491,Z6580,(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1082 93),Z4519,Z7830,(R u93 Z1082 93)⟩,⟨Z1824,Z5238,Z1824,Z1824⟩,⟨(R u49 Z2527 49),Z5741,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z334,Z3683,Z6743,Z334⟩,⟨(R u93 Z1286 93),(R (R Z4760 u8 8) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R (R Z5374 u20 20) u103 103),Z2041,Z2041⟩,⟨(R u120 Z2763 120),Z5962,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u76 Z547 76),Z3878,Z7138,(R u76 Z547 76)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4852 u8 8),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2236,(R (R Z5496 u60 60) u124 124),Z2236,Z2236⟩,⟨Z2997,(R Z6124 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3318,(R Z6420 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z925,Z4327,(R Z7668 u88 88),Z925⟩,⟨(R u93 Z1595 93),Z5137,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2398 45),Z5653,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z194,Z3538,(R Z6616 u104 104),Z194⟩,⟨Z1116,(R (R Z4578 u60 60) u124 124),Z1116,Z1116⟩,⟨(R u98 Z1858 98),(R (R Z5274 u60 60) u124 124),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2578 49),(R (R Z5786 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z406,Z3725,(R Z6848 u104 104),Z406⟩,⟨Z1330,(R (R (R Z4781 u8 8) u60 60) u124 124),Z1330,Z1330⟩,⟨Z2152,(R (R (R Z5415 u20 20) u60 60) u124 124),Z2152,Z2152⟩,⟨Z2803,Z6002,Z2803,Z2803⟩⟩,⟨⟨(R u76 Z606 76),(R Z3995 u8 8),Z7277,(R u76 Z606 76)⟩,⟨(R u29 Z1473 29),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u76 Z2272 76),Z5530,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3045,Z6182,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,(R (R Z6464 u88 88) u104 104),(R u65 Z69 65)⟩,⟨Z970,Z4387,Z7731,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5164,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2456,(R (R Z5690 u60 60) u124 124),Z2456,Z2456⟩⟩,⟨⟨Z275,Z3575,Z6652,Z275⟩,⟨Z1149,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1149,Z1149⟩,⟨(R Z1946 u34 34),Z5312,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2616 113),(R Z5822 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3773,Z6875,(R u76 Z486 76)⟩,⟨Z1358,(R Z4803 u8 8),Z1358,Z1358⟩,⟨(R u98 Z2180 98),Z5443,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6038,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4047 u8 8),Z7386,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),(R Z5559 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3169,Z6224,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3428,(R Z6502 u104 104),(R u65 Z116 65)⟩,⟨Z1030,(R (R Z4458 u60 60) u124 124),Z7796,Z1030⟩,⟨Z1782,(R (R Z5190 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2505 49),Z5716,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z295,Z3618,Z6683,Z295⟩,⟨Z1192,Z4703,Z1192,Z1192⟩,⟨Z1983,(R Z5340 u20 20),Z1983,Z1983⟩,⟨(R u49 Z2682 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z524,Z3837,(R Z7009 u104 104),Z524⟩,⟨Z1386,(R Z4827 u8 8),Z1386,Z1386⟩,⟨Z2211,Z5466,Z2211,Z2211⟩,⟨Z2952,Z6080,Z2952,Z2952⟩⟩,⟨⟨Z750,Z4185,(R Z7542 u104 104),Z750⟩,⟨(R u29 Z1510 29),(R Z5094 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z5593,Z2329,Z2329⟩,⟨Z3233,Z6274,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u120 Z3292 120),Z6382,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4251,Z7631,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5119 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2365 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u76 Z175 76),Z3500,Z6588,(R u76 Z175 76)⟩,⟨Z1096,Z4535,Z7840,Z1096⟩,⟨Z1828,Z5245,Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R (R Z5750 u60 60) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3691,Z6773,(R Z348 u103 103)⟩,⟨(R u93 Z1299 93),(R Z4767 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5381 u20 20),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2770,Z5976,Z2770,Z2770⟩⟩,⟨⟨Z554,Z3882,(R Z7149 u104 104),Z554⟩,⟨Z1440,(R Z4857 u8 8),Z1440,Z1440⟩,⟨Z2240,Z5502,Z2240,Z2240⟩,⟨Z3015,(R Z6138 u104 104),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,Z6430,(R u1 Z38 1)⟩,⟨Z932,Z4335,(R Z7676 u88 88),Z932⟩,⟨(R u16 Z1623 16),Z5141,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2420 109),Z5657,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3545,(R Z6620 u104 104),(R u65 Z226 65)⟩,⟨Z1127,(R Z4590 u103 103),Z1127,Z1127⟩,⟨(R Z1869 u104 104),(R (R Z5282 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2588 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3735,Z6854,(R u65 Z446 65)⟩,⟨Z1342,(R (R Z4785 u8 8) u20 20),Z1342,Z1342⟩,⟨Z2159,Z5420,Z2159,Z2159⟩,⟨(R Z2810 u56 56),Z6010,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4011 u8 8),(R Z7312 u104 104),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1479 29),(R Z4887 u8 8),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2279,(R Z5534 u103 103),Z2279,Z2279⟩,⟨(R Z3049 u124 124),Z6192,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3366,(R Z6472 u88 88),(R u1 Z89 1)⟩,⟨Z983,Z4403,(R Z7771 u104 104),Z983⟩,⟨(R u98 Z1753 98),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5696,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z282,Z3582,Z6660,Z282⟩,⟨Z1155,Z4655,Z1155,Z1155⟩,⟨(R Z1950 u34 34),(R Z5318 u20 20),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z5827 u103 103),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z492,Z3795,Z6883,Z492⟩,⟨Z1363,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1363,Z1363⟩,⟨Z2191,Z5449,Z2191,Z2191⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),Z6052,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u16 Z683 16),Z4138,(R Z7503 u88 88),(R u16 Z683 16)⟩,⟨(R u93 Z1498 93),(R Z5076 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),(R Z5565 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,Z6238,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,Z6512,(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),Z4470,(R Z7800 u104 104),(R Z1037 u88 88)⟩,⟨Z1788,(R Z5194 u20 20),Z1788,Z1788⟩,⟨(R u113 Z2510 113),(R (R Z5722 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z299,Z3645,Z6700,Z299⟩,⟨(R Z1196 u88 88),(R (R Z4726 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1990,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z5862,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z532,Z3850,(R Z7015 u104 104),Z532⟩,⟨Z1396,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1396,Z1396⟩,⟨Z2215,(R (R Z5478 u60 60) u124 124),Z2215,Z2215⟩,⟨Z2965,Z6088,Z2965,Z2965⟩⟩,⟨⟨(R Z772 u80 80),Z4203,Z7547,(R Z772 u80 80)⟩,⟨(R u93 Z1530 93),Z5100,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),(R Z5600 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3242,Z6292,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3299 120),Z6392,(R u65 Z21 65)⟩,⟨(R Z904 u20 20),(R (R Z4282 u20 20) u103 103),(R Z7655 u88 88),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),Z5126,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2384 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z180,Z3506,(R Z6602 u104 104),Z180⟩,⟨Z1105,Z4547,Z7848,Z1105⟩,⟨Z1838,(R (R Z5255 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z5762 u103 103),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3710,Z6801,(R Z352 u103 103)⟩,⟨Z1310,(R Z4771 u8 8),Z1310,Z1310⟩,⟨(R u109 Z2115 109),(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2774 120),(R Z5983 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z564,Z3886,Z7165,Z564⟩,⟨(R u76 Z1447 76),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2244,Z5516,Z2244,Z2244⟩,⟨(R Z3021 u60 60),Z6148,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3334,Z6440,(R Z61 u34 34)⟩,⟨Z953,Z4347,(R Z7686 u88 88),Z953⟩,⟨Z1628,Z5147,Z1628,Z1628⟩,⟨Z2435,Z5666,Z2435,Z2435⟩⟩,⟨⟨Z244,Z3563,(R Z6628 u104 104),Z244⟩,⟨Z1140,Z4603,Z1140,Z1140⟩,⟨(R u45 Z1886 45),(R Z5291 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2602 113),Z5806,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z466,Z3741,(R Z6860 u104 104),Z466⟩,⟨Z1348,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1348,Z1348⟩,⟨(R u98 Z2164 98),Z5425,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u120 Z2820 120),Z6020,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4023 u8 8),(R Z7341 u88 88),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2289 u124 124),Z5540,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6203 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,(R Z6480 u88 88),(R u1 Z99 1)⟩,⟨Z988,Z4418,Z7777,Z988⟩,⟨(R u98 Z1757 98),Z5173,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5705 u60 60) u124 124),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z286,Z3591,Z6668,Z286⟩,⟨Z1167,Z4671,Z1167,Z1167⟩,⟨(R u98 Z1967 98),(R (R (R Z5324 u20 20) u60 60) u124 124),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z5836 u60 60) u103 103) u124 124),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z498 76),Z3806,(R Z6973 u88 88),(R u76 Z498 76)⟩,⟨Z1370,(R Z4815 u8 8),Z1370,Z1370⟩,⟨Z2199,(R Z5456 u103 103),Z2199,Z2199⟩,⟨Z2916,Z6060,Z2916,Z2916⟩⟩,⟨⟨Z715,(R Z4158 u103 103),(R Z7514 u104 104),Z715⟩,⟨(R u29 Z1502 29),(R Z5083 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z5576,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,(R Z6248 u88 88),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z6521,(R u65 Z130 65)⟩,⟨(R Z1041 u88 88),Z4487,(R Z7809 u104 104),(R Z1041 u88 88)⟩,⟨Z1800,(R (R Z5200 u20 20) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2515 113),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z320,Z3652,Z6707,Z320⟩,⟨Z1200,(R (R Z4752 u8 8) u20 20),Z1200,Z1200⟩,⟨Z1999,(R Z5358 u20 20),Z1999,Z1999⟩,⟨Z2731,Z5874,Z2731,Z2731⟩⟩,⟨⟨(R Z537 u12 12),Z3861,Z7028,(R Z537 u12 12)⟩,⟨Z1408,(R Z4840 u8 8),Z1408,Z1408⟩,⟨Z2223,(R Z5482 u103 103),Z2223,Z2223⟩,⟨Z2979,Z6096,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z780 16),Z4215,Z7559,(R u16 Z780 16)⟩,⟨(R u93 Z1534 93),Z5105,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2337 45),Z5606,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3258,(R Z6356 u88 88),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3306,(R Z6404 u88 88),(R u65 Z26 65)⟩,⟨Z920,Z4318,(R (R Z7662 u88 88) u104 104),Z920⟩,⟨(R u93 Z1591 93),Z5131,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z5646,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u76 Z185 76),Z3531,(R Z6608 u104 104),(R u76 Z185 76)⟩,⟨Z1109,(R Z4558 u103 103),Z1109,Z1109⟩,⟨(R u98 Z1848 98),Z5261,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z5776 u60 60) u124 124),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3718,(R Z6820 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1323,(R Z4775 u8 8),Z1323,Z1323⟩,⟨(R Z2133 u97 97),(R (R (R Z5405 u20 20) u60 60) u124 124),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2779,Z5994,Z2779,Z2779⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z3986 u8 8) u20 20),(R Z7237 u88 88),(R u76 Z599 76)⟩,⟨(R u76 Z1456 76),(R Z4874 u8 8),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5524 u103 103),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3041,Z6164,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3343,(R Z6452 u88 88),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z960 u20 20),Z4371,(R Z7705 u104 104),(R Z960 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5159,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2452,(R (R Z5677 u60 60) u124 124),Z2452,Z2452⟩⟩,⟨⟨(R Z268 u8 8),Z3569,Z6636,(R Z268 u8 8)⟩,⟨(R Z1145 u88 88),Z4619,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,(R (R Z5304 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2612 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3762,Z6865,(R Z480 u12 12)⟩,⟨Z1354,(R (R Z4797 u8 8) u20 20),Z1354,Z1354⟩,⟨(R u98 Z2176 98),Z5438,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u120 Z2867 120),Z6028,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7370 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),Z5060,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z5550,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6212,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3417,(R Z6488 u88 88),(R u1 Z103 1)⟩,⟨Z1023,(R Z4438 u103 103),Z7782,Z1023⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5180 u60 60) u124 124),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u49 Z2494 49),Z5710,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z290,Z3596,Z6678,Z290⟩,⟨Z1174,Z4691,Z1174,Z1174⟩,⟨Z1978,(R (R Z5332 u20 20) u103 103),Z1978,Z1978⟩,⟨(R u120 Z2666 120),(R (R Z5844 u60 60) u124 124),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z502,Z3823,Z7002,Z502⟩,⟨Z1382,(R Z4819 u8 8),Z1382,Z1382⟩,⟨Z2206,Z5462,Z2206,Z2206⟩,⟨(R u113 Z2933 113),(R Z6072 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4177 u60 60) u124 124),Z7537,(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),Z5090,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),(R (R Z5585 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,(R Z6264 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3469,(R Z6570 u104 104),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1051 29),Z4507,Z7818,(R u29 Z1051 29)⟩,⟨(R Z1815 u97 97),(R (R Z5219 u60 60) u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2522,(R (R Z5735 u60 60) u124 124),Z2522,Z2522⟩⟩,⟨⟨Z328,Z3675,Z6722,Z328⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4756 u8 8),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2003,(R Z5366 u20 20),Z2003,Z2003⟩,⟨(R Z2755 u56 56),Z5954,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u76 Z543 76),Z3874,Z7091,(R u76 Z543 76)⟩,⟨Z1412,(R Z4847 u8 8),Z1412,Z1412⟩,⟨Z2230,Z5489,Z2230,Z2230⟩,⟨(R Z2993 u124 124),Z6116,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4231,(R Z7577 u88 88),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1553,Z5109,Z1553,Z1553⟩,⟨(R u109 Z2357 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3263,Z6368,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3280,Z6376,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4246,Z7614,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5116,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),(R Z5627 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3493,Z6582,(R u76 Z172 76)⟩,⟨(R u93 Z1083 93),Z4527,Z7831,(R u93 Z1083 93)⟩,⟨Z1825,(R Z5239 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2529 49),Z5742,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,Z3684,Z6759,Z340⟩,⟨(R u93 Z1287 93),(R Z4763 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5376 u20 20),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2764 120),Z5964,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z548 76),Z3879,Z7139,(R u76 Z548 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4853 u8 8),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2237,Z5498,Z2237,Z2237⟩,⟨(R Z2998 u124 124),Z6128,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3319,Z6424,Z35⟩,⟨Z926,Z4330,(R Z7669 u88 88),Z926⟩,⟨Z1606,Z5138,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z5654,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,(R Z6617 u104 104),(R u1 Z195 1)⟩,⟨Z1117,(R (R Z4579 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u98 Z1859 98),(R Z5277 u103 103),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2579 49),(R (R Z5787 u60 60) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3729,Z6849,(R u1 Z408 1)⟩,⟨Z1332,(R Z4782 u8 8),Z1332,Z1332⟩,⟨Z2155,(R (R (R Z5416 u20 20) u60 60) u124 124),Z2155,Z2155⟩,⟨Z2805,Z6004,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z607 76),(R Z3997 u8 8),Z7281,(R u76 Z607 76)⟩,⟨(R u29 Z1475 29),(R (R Z4881 u8 8) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2273,Z5531,Z2273,Z2273⟩,⟨(R Z3046 u124 124),Z6184,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3357,(R Z6466 u88 88),(R u98 (R u65 Z70 65) 98)⟩,⟨Z971,(R Z4390 u103 103),Z7732,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5165 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2467,Z5692,Z2467,Z2467⟩⟩,⟨⟨Z276,Z3577,Z6654,Z276⟩,⟨Z1152,(R Z4643 u103 103),Z1152,Z1152⟩,⟨(R Z1947 u34 34),(R Z5313 u20 20),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 Z2617 113),(R Z5823 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z488 76),Z3774,Z6876,(R u76 Z488 76)⟩,⟨Z1359,(R Z4804 u8 8),Z1359,Z1359⟩,⟨(R u98 Z2182 98),Z5445,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6046,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4123,Z7390,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z5071,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R Z5560 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3180,Z6228,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3430,(R Z6504 u104 104),(R u65 Z117 65)⟩,⟨Z1031,(R (R Z4459 u60 60) u124 124),(R Z7797 u104 104),Z1031⟩,⟨Z1783,(R (R Z5191 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u113 Z2506 113),(R Z5717 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z296,Z3619,Z6684,Z296⟩,⟨Z1193,Z4707,Z1193,Z1193⟩,⟨Z1984,(R Z5341 u20 20),Z1984,Z1984⟩,⟨(R u49 Z2687 49),Z5856,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z528,Z3843,(R Z7010 u104 104),Z528⟩,⟨Z1391,(R Z4828 u8 8),Z1391,Z1391⟩,⟨Z2212,(R (R Z5470 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2953,Z6082,Z2953,Z2953⟩⟩,⟨⟨Z767,Z4187,(R Z7543 u104 104),Z767⟩,⟨(R u93 Z1527 93),Z5095,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3234,Z6280,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3293,Z6384,(R u1 Z18 1)⟩,⟨Z883,(R Z4254 u20 20),(R Z7640 u88 88),Z883⟩,⟨(R u29 Z1568 29),Z5120,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2381,Z5636,Z2381,Z2381⟩⟩,⟨⟨(R u76 Z176 76),Z3501,Z6592,(R u76 Z176 76)⟩,⟨Z1098,(R (R Z4542 u60 60) u124 124),Z7844,Z1098⟩,⟨Z1835,Z5249,Z1835,Z1835⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R Z5751 u60 60) u124 124),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3694,Z6774,(R Z349 u103 103)⟩,⟨Z1304,(R (R Z4768 u8 8) u20 20),Z1304,Z1304⟩,⟨Z2083,(R Z5385 u20 20),Z2083,Z2083⟩,⟨(R u120 Z2771 120),Z5980,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z555,Z3883,(R Z7150 u104 104),Z555⟩,⟨(R u76 Z1442 76),(R Z4858 u8 8),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2241,(R (R Z5506 u60 60) u124 124),Z2241,Z2241⟩,⟨Z3017,(R Z6140 u104 104),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,Z6432,(R u1 Z40 1)⟩,⟨Z933,(R Z4338 u103 103),(R Z7677 u88 88),Z933⟩,⟨Z1624,Z5142,Z1624,Z1624⟩,⟨(R u109 Z2421 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3546,(R Z6621 u104 104),(R u65 Z227 65)⟩,⟨Z1131,(R Z4591 u103 103),Z1131,Z1131⟩,⟨Z1871,Z5284,Z1871,Z1871⟩,⟨(R u49 Z2589 49),Z5800,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3737,(R Z6856 u104 104),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z4787 u8 8) u20 20),Z1343,Z1343⟩,⟨(R Z2160 u34 34),Z5421,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u120 Z2815 120),Z6012,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4015 u8 8),(R Z7334 u88 88),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1483 29),(R Z4888 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u76 Z2281 76),Z5535,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3050 u124 124),Z6198,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3368,(R Z6474 u88 88),(R u1 Z90 1)⟩,⟨Z984,(R (R Z4410 u60 60) u124 124),(R Z7773 u104 104),Z984⟩,⟨(R u98 Z1754 98),(R Z5170 u103 103),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2484 u80 80),Z5697,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z283,Z3585,Z6662,Z283⟩,⟨Z1158,(R (R Z4662 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u98 Z1956 98),(R (R Z5319 u20 20) u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z5829 u60 60) u103 103) u124 124),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z495,Z3797,Z6950,Z495⟩,⟨Z1364,(R Z4811 u8 8),Z1364,Z1364⟩,⟨Z2193,(R (R Z5451 u60 60) u124 124),Z2193,Z2193⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6054 u88 88),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u16 Z686 16),Z4145,(R (R Z7504 u88 88) u104 104),(R u16 Z686 16)⟩,⟨(R u93 Z1499 93),(R Z5077 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,Z6240,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,Z6514,(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),Z4475,(R Z7801 u104 104),(R Z1038 u88 88)⟩,⟨Z1789,(R Z5196 u20 20),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z5723,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3647,Z6701,Z300⟩,⟨(R Z1197 u88 88),(R (R Z4727 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1993,(R Z5352 u20 20),Z1993,Z1993⟩,⟨(R u113 Z2714 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3854,Z7016,(R Z533 u12 12)⟩,⟨Z1402,(R Z4836 u8 8),Z1402,Z1402⟩,⟨Z2217,Z5479,Z2217,Z2217⟩,⟨(R Z2968 u60 60),Z6090,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),Z4207,Z7551,(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),Z5101,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z5601,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3244,Z6350,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3300,Z6396,(R u65 Z22 65)⟩,⟨(R Z905 u20 20),(R (R (R Z4302 u20 20) u60 60) u124 124),(R Z7658 u88 88),(R Z905 u20 20)⟩,⟨(R u93 Z1582 93),Z5127,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),Z5641,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u76 Z181 76),Z3527,(R Z6603 u104 104),(R u76 Z181 76)⟩,⟨Z1106,Z4550,Z7850,Z1106⟩,⟨(R Z1840 u34 34),Z5256,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2555 113),(R Z5763 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z380,Z3712,Z6811,Z380⟩,⟨Z1315,(R Z4772 u8 8),Z1315,Z1315⟩,⟨(R u109 Z2116 109),(R Z5398 u20 20),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2775 120),(R Z5984 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u76 Z593 76),Z3892,(R Z7207 u104 104),(R u76 Z593 76)⟩,⟨Z1450,(R (R Z4868 u8 8) u103 103),Z1450,Z1450⟩,⟨Z2247,(R (R Z5518 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z3023 u60 60),Z6150,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3335,Z6444,(R u65 Z62 65)⟩,⟨(R Z957 u20 20),Z4351,(R Z7687 u88 88),(R Z957 u20 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5151,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u16 Z2442 16),(R (R Z5669 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z247,Z3564,Z6630,Z247⟩,⟨(R Z1142 u88 88),(R (R Z4610 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5295 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2603 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z477,Z3756,(R Z6861 u104 104),Z477⟩,⟨Z1350,(R (R Z4793 u8 8) u20 20),Z1350,Z1350⟩,⟨(R u98 Z2170 98),(R (R Z5428 u60 60) u124 124),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u120 Z2822 120),Z6021,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z618,(R Z4025 u8 8),(R Z7362 u104 104),Z618⟩,⟨(R u93 Z1487 93),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),(R Z5543 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6204 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3385,(R Z6482 u88 88),(R u1 Z100 1)⟩,⟨Z1017,Z4426,Z7778,Z1017⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5175 u60 60) u124 124),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2490 49),(R (R Z5706 u60 60) u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z287,Z3593,Z6672,Z287⟩,⟨Z1169,(R (R Z4682 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u98 Z1968 98),(R Z5328 u20 20),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z5837 u103 103),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u76 Z499 76),Z3811,(R (R Z6974 u88 88) u104 104),(R u76 Z499 76)⟩,⟨Z1374,(R Z4816 u8 8),Z1374,Z1374⟩,⟨Z2203,Z5457,Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z6066,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4159 u103 103),(R Z7531 u104 104),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5085 u20 20) u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),(R (R Z5578 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,Z6252,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z139,Z3462,Z6524,Z139⟩,⟨Z1042,Z4495,(R Z7810 u104 104),Z1042⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5203 u20 20),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2517 113),(R Z5730 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3671,Z6708,(R Z321 u8 8)⟩,⟨Z1203,(R Z4753 u8 8),Z1203,Z1203⟩,⟨Z2000,(R (R (R Z5360 u20 20) u60 60) u124 124),Z2000,Z2000⟩,⟨Z2734,Z5902,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z539 76),Z3866,Z7029,(R u76 Z539 76)⟩,⟨Z1409,(R (R Z4841 u8 8) u103 103),Z1409,Z1409⟩,⟨Z2224,(R Z5483 u103 103),Z2224,Z2224⟩,⟨Z2989,Z6102,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z781 16),Z4219,Z7565,(R u16 Z781 16)⟩,⟨(R u93 Z1535 93),Z5106,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2338 45),Z5607,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3259,Z6358,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z3310 120),Z6408,(R u65 Z28 65)⟩,⟨Z921,Z4319,(R (R Z7664 u88 88) u104 104),Z921⟩,⟨(R u93 Z1592 93),Z5132,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z186,Z3533,(R Z6610 u104 104),Z186⟩,⟨Z1111,Z4563,Z1111,Z1111⟩,⟨Z1852,Z5262,Z1852,Z1852⟩,⟨Z2575,Z5777,Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3719,(R (R Z6821 u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1327,(R (R Z4776 u8 8) u103 103),Z1327,Z1327⟩,⟨Z2136,(R (R (R Z5409 u20 20) u60 60) u124 124),Z2136,Z2136⟩,⟨Z2780,Z5996,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z600 76),(R Z3990 u8 8),Z7263,(R u76 Z600 76)⟩,⟨(R Z1461 u124 124),(R Z4875 u8 8),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5526,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3042,Z6168,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,(R Z6458 u88 88),(R u65 Z66 65)⟩,⟨Z962,Z4374,(R Z7710 u104 104),Z962⟩,⟨(R (R Z1657 u80 80) u88 88),Z5160,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u16 Z2453 16),(R Z5682 u103 103),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z269 u8 8),Z3570,Z6640,(R Z269 u8 8)⟩,⟨Z1146,(R Z4623 u103 103),Z1146,Z1146⟩,⟨Z1934,Z5306,Z1934,Z1934⟩,⟨(R u113 Z2613 113),Z5816,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3763,Z6869,(R Z481 u12 12)⟩,⟨Z1355,(R Z4799 u8 8),Z1355,Z1355⟩,⟨(R u98 Z2177 98),(R (R Z5440 u60 60) u124 124),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u120 Z2868 120),Z6030,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7371 u104 104),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1491 93),Z5062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),(R (R Z5556 u60 60) u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6214,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R Z6490 u88 88),(R u1 Z104 1)⟩,⟨Z1024,(R Z4439 u103 103),Z7785,Z1024⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5181,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u49 Z2495 49),Z5711,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z291,Z3613,Z6680,Z291⟩,⟨Z1186,(R (R Z4698 u60 60) u124 124),Z1186,Z1186⟩,⟨Z1980,(R Z5334 u20 20),Z1980,Z1980⟩,⟨(R u120 Z2667 120),(R (R Z5850 u60 60) u124 124),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z503,Z3824,Z7003,Z503⟩,⟨Z1383,(R Z4821 u8 8),Z1383,Z1383⟩,⟨Z2207,Z5463,Z2207,Z2207⟩,⟨(R u113 Z2934 113),Z6074,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z722,(R (R Z4178 u60 60) u124 124),(R Z7539 u104 104),Z722⟩,⟨(R u29 Z1507 29),Z5091,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z5587,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z6268,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3471,(R Z6572 u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1070 93),Z4511,Z7821,(R u93 Z1070 93)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5227 u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2523 49),Z5736,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z329,Z3677,(R Z6723 u104 104),Z329⟩,⟨Z1254,(R Z4757 u8 8),Z1254,Z1254⟩,⟨Z2031,(R Z5368 u20 20),Z2031,Z2031⟩,⟨(R Z2756 u56 56),Z5956,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u76 Z544 76),Z3875,Z7100,(R u76 Z544 76)⟩,⟨Z1413,(R Z4849 u8 8),Z1413,Z1413⟩,⟨Z2232,(R (R Z5491 u60 60) u124 124),Z2232,Z2232⟩,⟨(R Z2994 u124 124),Z6118,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4235,Z7598,(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u29 Z1554 29),Z5110,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z5616,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3264,(R Z6369 u104 104),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3286 u56 56) u60 60),Z6378,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4247,Z7625,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5117,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z173,Z3495,Z6584,Z173⟩,⟨Z1091,Z4531,Z7832,Z1091⟩,⟨Z1826,Z5242,Z1826,Z1826⟩,⟨(R u49 Z2531 49),(R (R Z5744 u60 60) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z3688,Z6770,Z343⟩,⟨(R u93 Z1292 93),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5377 u20 20),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2768,Z5968,Z2768,Z2768⟩⟩,⟨⟨Z550,Z3880,(R Z7145 u104 104),Z550⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4854 u8 8),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2238,(R (R Z5500 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2999,Z6134,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,Z6426,(R u1 Z36 1)⟩,⟨Z928,Z4331,(R Z7671 u88 88),Z928⟩,⟨(R u16 Z1616 16),Z5139,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u109 Z2411 109),(R Z5655 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z218,Z3542,(R Z6618 u104 104),Z218⟩,⟨Z1119,Z4583,Z1119,Z1119⟩,⟨(R u98 Z1860 98),Z5278,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2586 49),Z5788,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3732,Z6850,(R u65 Z434 65)⟩,⟨Z1335,(R Z4783 u8 8),Z1335,Z1335⟩,⟨(R Z2157 u34 34),(R Z5417 u20 20),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2807,Z6006,Z2807,Z2807⟩⟩,⟨⟨(R u76 Z611 76),(R Z3999 u8 8),Z7284,(R u76 Z611 76)⟩,⟨(R u29 Z1477 29),(R (R Z4882 u8 8) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u76 Z2275 76),Z5532,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3047 u124 124),(R Z6186 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3359,(R Z6468 u88 88),(R u98 (R u65 Z71 65) 98)⟩,⟨Z979,Z4395,(R Z7769 u104 104),Z979⟩,⟨(R u98 Z1749 98),(R Z5166 u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2473,Z5693,Z2473,Z2473⟩⟩,⟨⟨Z277,Z3578,Z6656,Z277⟩,⟨Z1153,(R Z4647 u103 103),Z1153,Z1153⟩,⟨Z1948,(R Z5314 u20 20),Z1948,Z1948⟩,⟨Z2626,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2626,Z2626⟩⟩,⟨⟨(R u76 Z489 76),Z3793,Z6877,(R u76 Z489 76)⟩,⟨Z1360,(R (R Z4805 u8 8) u103 103),Z1360,Z1360⟩,⟨Z2185,(R Z5446 u103 103),Z2185,Z2185⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6048,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z671,(R Z4126 u20 20),Z7395,Z671⟩,⟨(R u93 Z1496 93),(R Z5073 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3181,Z6231,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,Z6508,(R u65 Z118 65)⟩,⟨Z1035,Z4463,(R Z7798 u104 104),Z1035⟩,⟨Z1786,Z5192,Z1786,Z1786⟩,⟨(R u113 Z2507 113),Z5718,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z297,Z3620,Z6688,Z297⟩,⟨Z1194,(R (R Z4722 u60 60) u124 124),Z1194,Z1194⟩,⟨Z1987,(R Z5342 u20 20),Z1987,Z1987⟩,⟨Z2705,(R (R Z5860 u60 60) u124 124),Z2705,Z2705⟩⟩,⟨⟨Z529,Z3847,(R Z7011 u104 104),Z529⟩,⟨Z1394,(R Z4829 u8 8),Z1394,Z1394⟩,⟨Z2213,Z5472,Z2213,Z2213⟩,⟨Z2963,Z6084,Z2963,Z2963⟩⟩,⟨⟨Z768,(R Z4190 u20 20),(R Z7544 u104 104),Z768⟩,⟨(R u93 Z1528 93),Z5096,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z5596,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3235,Z6284,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3294,Z6386,(R u65 Z19 65)⟩,⟨Z900,(R Z4258 u20 20),(R (R Z7652 u88 88) u104 104),Z900⟩,⟨(R u29 Z1569 29),Z5121,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2382,Z5637,Z2382,Z2382⟩⟩,⟨⟨(R u76 Z178 76),Z3503,Z6596,(R u76 Z178 76)⟩,⟨Z1099,(R (R Z4543 u60 60) u124 124),Z7846,Z1099⟩,⟨Z1836,(R Z5250 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z5752,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3707,Z6797,(R Z350 u103 103)⟩,⟨Z1307,(R Z4769 u8 8),Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R Z5389 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2772 120),(R Z5981 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z556,Z3884,Z7152,Z556⟩,⟨Z1444,(R Z4862 u8 8),Z1444,Z1444⟩,⟨Z2242,(R (R Z5507 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3018,Z6144,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,Z6434,(R u1 Z41 1)⟩,⟨Z934,(R Z4339 u103 103),(R Z7679 u88 88),Z934⟩,⟨(R u16 Z1625 16),(R (R Z5145 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2424 109),Z5662,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R Z6622 u104 104),(R u65 Z232 65)⟩,⟨Z1138,Z4595,Z1138,Z1138⟩,⟨(R u45 Z1873 45),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2590 49),Z5801,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3738,(R Z6857 u104 104),Z455⟩,⟨Z1344,(R (R Z4788 u8 8) u20 20),Z1344,Z1344⟩,⟨(R Z2161 u34 34),(R Z5423 u103 103),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u120 Z2817 120),Z6014,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4019 u8 8) u103 103),(R (R Z7335 u88 88) u104 104),(R u76 Z615 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2283 76),Z5536,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3051,Z6200,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,(R Z6476 u88 88),(R u1 Z91 1)⟩,⟨Z985,(R (R Z4411 u60 60) u124 124),(R Z7774 u104 104),Z985⟩,⟨(R u98 Z1755 98),(R Z5171 u103 103),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5699 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z284,Z3586,Z6664,Z284⟩,⟨Z1160,(R (R Z4663 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u98 Z1957 98),(R Z5321 u20 20),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z5831 u103 103),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z496 76),Z3799,(R Z6951 u104 104),(R u76 Z496 76)⟩,⟨Z1368,(R Z4812 u8 8),Z1368,Z1368⟩,⟨Z2197,Z5453,Z2197,Z2197⟩,⟨Z2893,(R Z6056 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z696,Z4151,(R Z7505 u88 88),Z696⟩,⟨Z1500,(R (R Z5080 u20 20) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5570,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3199,Z6244,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,Z6516,(R u65 Z128 65)⟩,⟨Z1039,Z4479,(R Z7803 u104 104),Z1039⟩,⟨Z1791,(R Z5197 u20 20),Z1791,Z1791⟩,⟨(R u113 Z2512 113),(R Z5725 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z3649,Z6704,Z314⟩,⟨(R Z1198 u88 88),Z4731,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1996,(R Z5353 u20 20),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3855,Z7017,(R Z534 u12 12)⟩,⟨Z1406,(R Z4838 u8 8),Z1406,Z1406⟩,⟨Z2219,Z5480,Z2219,Z2219⟩,⟨(R Z2970 u60 60),Z6092,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4210,Z7555,(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z5103,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z5602,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3254,Z6352,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z3304 120),Z6400,(R u65 Z24 65)⟩,⟨(R Z906 u20 20),Z4314,(R Z7659 u88 88),(R Z906 u20 20)⟩,⟨(R u93 Z1583 93),Z5129,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),Z5642,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u76 Z182 76),Z3528,(R Z6604 u104 104),(R u76 Z182 76)⟩,⟨Z1107,Z4551,Z1107,Z1107⟩,⟨(R u98 Z1846 98),Z5258,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3715,Z6812,(R (R Z400 u80 80) u88 88)⟩,⟨Z1321,(R Z4773 u8 8),Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R (R (R Z5400 u20 20) u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2776 120),Z5986,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u76 Z594 76),(R Z3982 u8 8),(R Z7229 u88 88),(R u76 Z594 76)⟩,⟨(R u76 Z1451 76),(R Z4869 u8 8),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2253,Z5521,Z2253,Z2253⟩,⟨Z3037,Z6154,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3337,Z6448,(R u65 Z63 65)⟩,⟨(R Z958 u20 20),(R (R Z4358 u60 60) u124 124),Z7698,(R Z958 u20 20)⟩,⟨(R Z1654 u88 88),(R (R Z5154 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u16 Z2445 16),Z5671,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z256,Z3566,Z6632,Z256⟩,⟨(R Z1143 u88 88),(R (R Z4611 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5300 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2604 113),Z5810,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z478,Z3758,Z6863,Z478⟩,⟨Z1351,(R (R Z4794 u8 8) u20 20),Z1351,Z1351⟩,⟨(R u98 Z2171 98),Z5432,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2831,Z6024,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4027 u8 8),Z7363,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),(R Z4903 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),Z5545,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6208,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,(R Z6484 u88 88),(R u1 Z101 1)⟩,⟨Z1018,Z4427,Z7779,Z1018⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5176,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u49 Z2492 49),Z5708,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z288,Z3594,Z6674,Z288⟩,⟨Z1170,(R (R Z4683 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u98 Z1969 98),(R Z5329 u20 20),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u120 Z2660 120),(R (R Z5840 u60 60) u124 124),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u76 Z500 76),Z3813,(R Z6975 u88 88),(R u76 Z500 76)⟩,⟨Z1377,(R Z4817 u8 8),Z1377,Z1377⟩,⟨Z2204,Z5458,Z2204,Z2204⟩,⟨(R u113 Z2927 113),Z6068,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4163,Z7532,(R Z719 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5087 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z5580,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,Z6260,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z6528,Z141⟩,⟨(R u29 Z1044 29),(R (R Z4502 u60 60) u124 124),(R Z7812 u104 104),(R u29 Z1044 29)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R (R Z5205 u20 20) u60 60) u124 124),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2519 113),(R Z5731 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3672,Z6709,(R Z323 u8 8)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z4754 u8 8),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2001,(R Z5363 u20 20),Z2001,Z2001⟩,⟨Z2742,(R Z5907 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u76 Z541 76),Z3868,Z7035,(R u76 Z541 76)⟩,⟨Z1410,(R Z4842 u8 8),Z1410,Z1410⟩,⟨Z2225,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2225,Z2225⟩,⟨Z2990,Z6108,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z787 16),(R Z4223 u103 103),(R (R Z7570 u88 88) u104 104),(R u16 Z787 16)⟩,⟨(R u93 Z1536 93),(R Z5107 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2339 45),Z5611,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3260,Z6360,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3313 u124 124),Z6416,(R u65 Z29 65)⟩,⟨Z922,Z4323,(R (R Z7665 u88 88) u104 104),Z922⟩,⟨(R u93 Z1593 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2396 45),(R (R Z5651 u60 60) u124 124),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u76 Z187 76),Z3534,(R Z6612 u104 104),(R u76 Z187 76)⟩,⟨Z1112,Z4566,Z1112,Z1112⟩,⟨Z1853,(R (R Z5265 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2576 49),Z5778,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3721,(R Z6822 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1328,(R Z4777 u8 8),Z1328,Z1328⟩,⟨Z2139,(R Z5410 u20 20),Z2139,Z2139⟩,⟨Z2785,(R Z5998 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z601 76),(R Z3991 u8 8),(R Z7267 u104 104),(R u76 Z601 76)⟩,⟨(R u29 Z1471 29),(R (R Z4876 u8 8) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5527,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3043,Z6172,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,(R Z6460 u88 88),(R u65 Z67 65)⟩,⟨Z967,Z4378,Z7725,Z967⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5162 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u16 Z2454 16),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R Z270 u8 8),Z3572,Z6644,(R Z270 u8 8)⟩,⟨(R Z1147 u88 88),(R Z4627 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,(R (R Z5310 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2614 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3765,Z6872,(R Z483 u12 12)⟩,⟨Z1356,(R Z4800 u8 8),Z1356,Z1356⟩,⟨Z2178,Z5441,Z2178,Z2178⟩,⟨(R u120 Z2871 120),Z6034,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4043 u8 8),(R Z7375 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5065 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z5557,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6216,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z113,Z3422,(R Z6492 u88 88),Z113⟩,⟨Z1025,Z4447,Z7789,Z1025⟩,⟨Z1765,Z5182,Z1765,Z1765⟩,⟨(R u49 Z2497 49),(R (R Z5714 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z293,Z3614,Z6681,Z293⟩,⟨Z1190,(R (R Z4699 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1981,(R Z5335 u20 20),Z1981,Z1981⟩,⟨(R u120 Z2673 120),(R (R Z5851 u60 60) u124 124),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z510,Z3825,Z7004,Z510⟩,⟨Z1384,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1384,Z1384⟩,⟨Z2209,Z5464,Z2209,Z2209⟩,⟨Z2942,Z6076,Z2942,Z2942⟩⟩,⟨⟨Z724,(R (R Z4179 u60 60) u124 124),(R Z7540 u104 104),Z724⟩,⟨(R u29 Z1508 29),Z5092,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z5588,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3216,Z6270,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3488,Z6576,(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1076 93),Z4515,Z7824,(R u93 Z1076 93)⟩,⟨Z1818,(R (R Z5232 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z5737,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z331,Z3680,Z6724,Z331⟩,⟨(R u29 Z1255 29),(R Z4758 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2032,(R (R (R Z5370 u20 20) u60 60) u124 124),Z2032,Z2032⟩,⟨(R Z2757 u56 56),Z5958,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z545 76),Z3876,(R Z7111 u88 88),(R u76 Z545 76)⟩,⟨Z1414,(R Z4850 u8 8),Z1414,Z1414⟩,⟨Z2233,Z5493,Z2233,Z2233⟩,⟨(R Z2995 u124 124),Z6120,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R (R Z4241 u60 60) u124 124),Z7599,(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u29 Z1555 29),(R (R Z5112 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),(R (R Z5622 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3267,(R Z6370 u104 104),Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3289 u56 56) u60 60),Z6380,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4250,Z7630,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5118,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),(R Z5630 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z174,Z3498,Z6586,Z174⟩,⟨Z1095,Z4534,Z7835,Z1095⟩,⟨Z1827,(R (R Z5244 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2549 113),Z5746,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z347,Z3689,(R Z6771 u104 104),Z347⟩,⟨(R u93 Z1293 93),(R Z4766 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z5379 u20 20) u60 60) u124 124),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2769,Z5974,Z2769,Z2769⟩⟩,⟨⟨Z551,Z3881,(R Z7146 u104 104),Z551⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z4856 u8 8) u60 60) u124 124),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2239,Z5501,Z2239,Z2239⟩,⟨Z3012,Z6136,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,Z6428,(R u1 Z37 1)⟩,⟨Z931,Z4334,(R Z7672 u88 88),Z931⟩,⟨Z1617,(R Z5140 u103 103),Z1617,Z1617⟩,⟨(R u109 Z2412 109),Z5656,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3543,(R Z6619 u104 104),(R u65 Z221 65)⟩,⟨Z1120,Z4586,Z1120,Z1120⟩,⟨Z1864,Z5279,Z1864,Z1864⟩,⟨(R u49 Z2587 49),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,Z6851,(R u65 Z440 65)⟩,⟨Z1341,(R (R Z4784 u8 8) u20 20),Z1341,Z1341⟩,⟨(R Z2158 u34 34),Z5418,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R Z2809 u56 56),Z6008,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4006 u8 8),Z7285,(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1478 29),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u76 Z2277 76),Z5533,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3048 u124 124),(R Z6188 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z88,Z3363,(R Z6470 u88 88),Z88⟩,⟨Z980,Z4399,(R Z7770 u104 104),Z980⟩,⟨(R u98 Z1751 98),(R Z5167 u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2482 u104 104),(R (R Z5695 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z281,Z3581,Z6658,Z281⟩,⟨Z1154,Z4651,Z1154,Z1154⟩,⟨(R Z1949 u34 34),(R Z5317 u20 20),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2628,(R Z5826 u103 103),Z2628,Z2628⟩⟩,⟨⟨Z491,Z3794,Z6882,Z491⟩,⟨Z1362,(R Z4806 u8 8),Z1362,Z1362⟩,⟨Z2189,Z5448,Z2189,Z2189⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z6050,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u16 Z682 16),Z4131,(R Z7493 u104 104),(R u16 Z682 16)⟩,⟨(R u93 Z1497 93),(R Z5074 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R Z5564 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3182,Z6232,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,Z6510,(R u65 Z125 65)⟩,⟨(R Z1036 u88 88),Z4467,(R Z7799 u104 104),(R Z1036 u88 88)⟩,⟨Z1787,(R Z5193 u20 20),Z1787,Z1787⟩,⟨(R u113 Z2508 113),Z5719,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z298,Z3642,Z6696,Z298⟩,⟨(R Z1195 u88 88),(R (R Z4723 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1989,(R Z5347 u20 20),Z1989,Z1989⟩,⟨(R u113 Z2708 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z531,Z3849,(R Z7013 u104 104),Z531⟩,⟨Z1395,(R (R Z4830 u8 8) u103 103),Z1395,Z1395⟩,⟨Z2214,Z5474,Z2214,Z2214⟩,⟨Z2964,Z6086,Z2964,Z2964⟩⟩,⟨⟨(R Z771 u80 80),Z4195,(R Z7545 u104 104),(R Z771 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),Z5599,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3237,Z6288,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3298 120),Z6388,(R u65 Z20 65)⟩,⟨Z901,(R Z4274 u20 20),(R Z7653 u88 88),Z901⟩,⟨(R u93 Z1580 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2383 45),Z5638,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z179,Z3505,Z6600,Z179⟩,⟨Z1101,Z4546,Z7847,Z1101⟩,⟨Z1837,Z5253,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R (R Z5758 u60 60) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3708,(R Z6798 u104 104),(R Z351 u103 103)⟩,⟨Z1309,(R Z4770 u8 8),Z1309,Z1309⟩,⟨(R u109 Z2110 109),(R (R Z5392 u20 20) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2773 120),(R Z5982 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z557,Z3885,Z7154,Z557⟩,⟨(R u76 Z1445 76),(R Z4863 u8 8),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2243,Z5508,Z2243,Z2243⟩,⟨Z3019,Z6146,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,Z6436,(R u1 Z43 1)⟩,⟨Z936,Z4343,(R Z7680 u88 88),Z936⟩,⟨(R u16 Z1626 16),Z5146,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2433 u103 103),(R Z5664 u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z3550,(R Z6624 u104 104),(R u65 Z233 65)⟩,⟨Z1139,Z4599,Z1139,Z1139⟩,⟨(R u45 Z1885 45),(R Z5290 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2591 49),(R (R Z5804 u60 60) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3739,(R Z6858 u104 104),Z459⟩,⟨Z1347,(R (R Z4789 u8 8) u20 20),Z1347,Z1347⟩,⟨(R Z2162 u34 34),Z5424,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u120 Z2818 120),Z6016,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4021 u8 8),(R Z7336 u88 88),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1485 93),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2286 76),(R (R Z5539 u60 60) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3105,(R Z6202 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R Z6478 u88 88),(R u1 Z92 1)⟩,⟨Z986,Z4415,Z7776,Z986⟩,⟨(R u98 Z1756 98),Z5172,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5701,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z285,Z3589,Z6666,Z285⟩,⟨Z1165,Z4667,Z1165,Z1165⟩,⟨Z1960,(R Z5322 u20 20),Z1960,Z1960⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z5835 u60 60) u103 103) u124 124),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u76 Z497 76),Z3800,Z6952,(R u76 Z497 76)⟩,⟨Z1369,(R Z4814 u8 8),Z1369,Z1369⟩,⟨Z2198,Z5455,Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z6058,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z714,Z4155,(R Z7511 u88 88),Z714⟩,⟨(R u29 Z1501 29),(R Z5082 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R (R Z5574 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3203,(R Z6246 u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z6520,(R u65 Z129 65)⟩,⟨(R Z1040 u88 88),(R Z4483 u103 103),(R Z7806 u104 104),(R Z1040 u88 88)⟩,⟨Z1799,(R Z5199 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2514 113),(R Z5726 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z315,Z3651,Z6705,Z315⟩,⟨(R Z1199 u88 88),(R Z4751 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1998,(R Z5357 u20 20),Z1998,Z1998⟩,⟨(R u113 Z2720 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3857,Z7021,(R Z536 u12 12)⟩,⟨Z1407,(R Z4839 u8 8),Z1407,Z1407⟩,⟨Z2221,(R Z5481 u103 103),Z2221,Z2221⟩,⟨Z2978,Z6094,Z2978,Z2978⟩⟩,⟨⟨Z776,Z4211,Z7558,Z776⟩,⟨(R u93 Z1533 93),Z5104,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2336 45),(R (R Z5605 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3255,(R Z6354 u88 88),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3305 120),(R Z6402 u88 88),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4315,(R (R Z7660 u88 88) u104 104),(R Z907 u20 20)⟩,⟨(R u93 Z1590 93),(R Z5130 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u76 Z184 76),Z3530,(R Z6606 u104 104),(R u76 Z184 76)⟩,⟨Z1108,Z4555,Z1108,Z1108⟩,⟨(R u98 Z1847 98),(R Z5260 u103 103),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2557 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3716,Z6813,(R (R Z401 u80 80) u104 104)⟩,⟨Z1322,(R Z4774 u8 8),Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R Z5403 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,Z5988,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z595 76),(R Z3983 u8 8),(R (R Z7230 u88 88) u104 104),(R u76 Z595 76)⟩,⟨(R u76 Z1453 76),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R Z2263 u60 60),Z5522,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3038,Z6156,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R Z6450 u88 88),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4367,Z7703,(R Z959 u20 20)⟩,⟨(R Z1655 u80 80),Z5158,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2451 16),Z5674,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z267,Z3568,Z6634,Z267⟩,⟨(R Z1144 u88 88),Z4615,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5301,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z479,Z3759,Z6864,Z479⟩,⟨Z1353,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z1353,Z1353⟩,⟨(R u98 Z2173 98),Z5434,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R Z2839 u103 103),Z6026,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4030 u8 8),Z7364,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),(R Z5057 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R (R Z5548 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6210,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3413,(R Z6486 u88 88),(R u1 Z102 1)⟩,⟨Z1019,Z4435,Z7780,Z1019⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5177,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u49 Z2493 49),(R Z5709 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z289,Z3595,Z6676,Z289⟩,⟨Z1172,Z4687,Z1172,Z1172⟩,⟨(R Z1974 u104 104),(R Z5330 u20 20),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2661 120),Z5842,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u76 Z501 76),Z3818,(R Z7001 u104 104),(R u76 Z501 76)⟩,⟨Z1380,(R (R Z4818 u8 8) u103 103),Z1380,Z1380⟩,⟨Z2205,(R (R Z5461 u60 60) u124 124),Z2205,Z2205⟩,⟨(R u113 Z2928 113),(R Z6070 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4167,Z7534,(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),Z5088,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3208,(R Z6262 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3467,Z6532,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1050 29),(R (R Z4503 u60 60) u124 124),(R Z7817 u104 104),(R u29 Z1050 29)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5214 u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5732,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3674,Z6712,(R Z325 u8 8)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z4755 u8 8),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2002,(R Z5364 u20 20),Z2002,Z2002⟩,⟨Z2754,Z5935,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z542 76),Z3873,(R Z7087 u104 104),(R u76 Z542 76)⟩,⟨Z1411,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1411,Z1411⟩,⟨Z2229,(R Z5487 u103 103),Z2229,Z2229⟩,⟨Z2991,Z6114,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z793 16),Z4227,(R Z7571 u88 88),(R u16 Z793 16)⟩,⟨Z1552,Z5108,Z1552,Z1552⟩,⟨(R u109 Z2356 109),Z5612,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3261,Z6366,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R Z6418 u104 104),(R u65 Z31 65)⟩,⟨Z923,Z4326,(R (R Z7666 u88 88) u104 104),Z923⟩,⟨(R u93 Z1594 93),Z5136,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2397 45),Z5652,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z190,Z3536,(R Z6614 u104 104),Z190⟩,⟨Z1114,Z4567,Z1114,Z1114⟩,⟨Z1854,(R Z5269 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2577 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3722,(R Z6828 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1329,(R Z4779 u8 8),Z1329,Z1329⟩,⟨Z2146,(R Z5411 u20 20),Z2146,Z2146⟩,⟨Z2787,(R Z6000 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z605 76),(R Z3994 u8 8),(R Z7270 u104 104),(R u76 Z605 76)⟩,⟨(R u29 Z1472 29),(R (R Z4877 u8 8) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2269,(R (R Z5529 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3044,Z6180,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3353,(R (R Z6462 u88 88) u104 104),(R u98 (R u65 Z68 65) 98)⟩,⟨Z969,Z4382,Z7730,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5163,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2455 16),Z5688,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z273 u8 8),Z3574,Z6648,(R Z273 u8 8)⟩,⟨Z1148,(R Z4631 u103 103),Z1148,Z1148⟩,⟨(R Z1945 u34 34),(R (R Z5311 u60 60) u124 124),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2615 113),(R Z5821 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3767,Z6874,(R Z485 u12 12)⟩,⟨Z1357,(R Z4802 u8 8),Z1357,Z1357⟩,⟨(R u98 Z2179 98),Z5442,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u120 Z2877 120),Z6036,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4046 u8 8),Z7377,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z5066,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2310 45),Z5558,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,Z6218,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3427,Z6500,(R u65 Z115 65)⟩,⟨Z1029,Z4451,Z7794,Z1029⟩,⟨Z1770,(R (R Z5184 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2498 49),Z5715,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z294,Z3615,Z6682,Z294⟩,⟨Z1191,Z4702,Z1191,Z1191⟩,⟨Z1982,(R (R (R Z5337 u20 20) u60 60) u124 124),Z1982,Z1982⟩,⟨(R Z2678 u124 124),Z5852,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z512,Z3830,Z7007,Z512⟩,⟨Z1385,(R Z4824 u8 8),Z1385,Z1385⟩,⟨Z2210,(R Z5465 u103 103),Z2210,Z2210⟩,⟨Z2946,Z6078,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z729 16),Z4183,(R Z7541 u104 104),(R u16 Z729 16)⟩,⟨(R u29 Z1509 29),Z5093,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z5592,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3232,Z6272,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3489,Z6578,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1077 93),Z4518,Z7825,(R u93 Z1077 93)⟩,⟨Z1823,Z5236,Z1823,Z1823⟩,⟨(R u49 Z2526 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z332,Z3682,Z6726,Z332⟩,⟨(R u93 Z1281 93),(R Z4759 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,(R Z5371 u20 20),Z2035,Z2035⟩,⟨(R u120 Z2762 120),Z5960,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u76 Z546 76),Z3877,(R Z7137 u104 104),(R u76 Z546 76)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4851 u8 8) u103 103),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2235,Z5494,Z2235,Z2235⟩,⟨(R Z2996 u124 124),(R Z6122 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4242 u60 60) u124 124),(R Z7605 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),Z5114,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z5623,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3268,(R Z6371 u104 104),Z3268,Z3268⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40813 ok40813)
