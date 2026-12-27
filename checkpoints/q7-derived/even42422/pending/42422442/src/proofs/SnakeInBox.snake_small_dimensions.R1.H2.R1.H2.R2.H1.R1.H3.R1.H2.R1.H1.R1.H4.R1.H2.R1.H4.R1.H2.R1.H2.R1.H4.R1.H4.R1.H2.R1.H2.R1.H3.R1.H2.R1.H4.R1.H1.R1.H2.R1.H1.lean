import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s37336 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 936838888352776228) (lf 57349)) (node (lf 10773348927598900822020) (lf 864776900026302492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115941660810297348) (lf 7896107278036934131756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821469) (lf 1044920335634071572) (lf 17248821469) (lf 17248821469))) (node (node (lf 891803995751956615) (lf 3522881) (lf 9076870070726705397868) (lf 891803995751956615)) (node (lf 8707709974640019669132) (lf 954873081829687368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 900818886755680308) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 882806692436803640) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 3309943) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 819740899323330588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 918844280381472840) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 138004682096728) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985488019) (lf 954858784151855150) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 8264961087021922041886) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 138001997414408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805189939383) (lf 140753058463752) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1204357) (lf 3326231) (lf 9076861034940148318264) (lf 1204357)) (node (lf 11745419399) (lf 10604380190) (lf 11745419399) (lf 11745419399)) (node (lf 56630687948871) (lf 123156845821996) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925349) (lf 1130531059885998102) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3178833) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 14362476630) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 7527136373262611120182) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908967) (lf 107762542116932) (lf 1908967) (lf 1908967))) (node (node (lf 5570224147) (lf 3539327) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 7822320292945868685340) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369429) (lf 1135019264605536332) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153052362330144976) (lf 1130534364192292972) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 221195) (lf 918839882200670272) (lf 221195) (lf 221195)) (node (lf 12685058221) (lf 7822338308443889827870) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 17180876808) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 8560172032700990390284) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1153049061109858372) (lf 1409392645)) (node (lf 15570763942) (lf 864786795630952494) (lf 15570763942) (lf 15570763942)) (node (lf 57729259987013) (lf 7822284274044454305838) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 137999715860516) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093899) (lf 3375457) (lf 112710479093899) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 86871887822876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806795) (lf 123157516910646) (lf 61028331806795) (lf 61028331806795)) (node (lf 68726792429645) (lf 1044943975603830854) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14295408787) (lf 138549405024380) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558581) (lf 117658213859356) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 17046683726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 140746883694600) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 963880282359513160) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 9372080983420424912926) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 1044920335097200652) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 7674584203072756809742) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1543577607) (lf 3277107) (lf 1044949469739286608) (lf 1543577607)) (node (lf 3020251149) (lf 864791193677463606) (lf 3020251149) (lf 3020251149)) (node (lf 57729796874249) (lf 123156980039726) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 1130512369261789222) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582788) (lf 3244397) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64324987297813) (lf 7527055294175667142684) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523156041) (lf 963875879145553984) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906480301) (lf 1044949473161969744) (lf 15906480301) (lf 15906480301))) (node (node (lf 47830836371475) (lf 810742501865848876) (lf 47830836371475) (lf 47830836371475)) (node (lf 1007679) (lf 7527055295275178770462) (lf 1007679) (lf 1007679)) (node (lf 122609976533143) (lf 137998104625160) (lf 122609976533143) (lf 122609976533143)) (node (lf 1103514964915290292) (lf 140750642249736) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1843393) (lf 138546787237955) (lf 1843393) (lf 1843393)) (node (lf 17248559293) (lf 98967589650476) (lf 17248559293) (lf 17248559293)) (node (lf 8523603999) (lf 891797947900542990) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 8707908119275567382548) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548869) (lf 3178765) (lf 9002947946860493013028) (lf 548869)) (node (lf 12148056197) (lf 954848892573876252) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342661) (lf 918828887218683948) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 140747891441684) (lf 876645) (lf 876645))) (node (node (lf 1188989884648439812) (lf 3227973) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154468879) (lf 112159850348620) (lf 3154468879) (lf 3154468879)) (node (lf 1679437) (lf 8265060178308352278580) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 936849887965347896) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206245908614) (lf 3219847) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1499191) (lf 100066027552796) (lf 1499191) (lf 1499191)) (node (lf 5839151123) (lf 13422411848) (lf 5839151123) (lf 5839151123)) (node (lf 140203773452463) (lf 1062977065811017832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532423) (lf 1135014320159031342) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 7379562407478526738462) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 16845045768) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 140753326931976) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1204359) (lf 3473693) (lf 8707755023276515573828) (lf 1204359)) (node (lf 15503515783) (lf 810742500590780460) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 139649520484396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 140754333909014) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3277139) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 1144052853481914492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323589) (lf 9371810780636921724982) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908937) (lf 1062957274601717828) (lf 1908937) (lf 1908937))) (node (node (lf 12013723795) (lf 100065222246435) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 7896125283639350624284) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327403610133) (lf 123158993305676) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753462165712) (lf 1108015261108060268) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1269899) (lf 963875879145439267) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 963857187447881758) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 698140415009931276) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 8560181039900245147660) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 936857580050448454) (lf 4630683653)) (node (lf 3020251147) (lf 963865987433283630) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 7527172397661583638574) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 1062939680268189732) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3539297) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282388627) (lf 6641602571436743295004) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 9372080996614564446262) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944442740780) (lf 1071965573368102982) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 12147990677) (lf 10469531676) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 139648446742556) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254355) (lf 138552693194836) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329169461) (lf 936830091722391560) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777399822) (lf 1135017065582231619) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 7527055302971760164908) (lf 17114341567) (lf 17114341567)) (node (lf 16980353181) (lf 1130534357749841932) (lf 16980353181) (lf 16980353181)) (node (lf 141304359002305) (lf 936826793724870670) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 140751447720016) (lf 2617368583)) (node (lf 7315234853) (lf 12214992950) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035271) (lf 139649654702126) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 137999850078246) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750407) (lf 3260783) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025196665124454420) (lf 9297942725255005323292) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1513254010252525640) (lf 1144019866924728384) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104127393965) (lf 1071971070926241872) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777044239291965458) (lf 918828892922937388) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548459) (lf 95668115193886) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 137998641561608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975260759) (lf 1062958370958917640) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 352291) (lf 1135024762163740739) (lf 352291) (lf 352291)) (node (lf 581699) (lf 819749695416352812) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 1044920335231418382) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 936831191771381782) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3244303) (lf 140748494929956) (lf 155659)) (node (lf 125906229502117) (lf 774706006990356510) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 9371864818334892130348) (lf 125908377182341) (lf 125908377182341)) (node (lf 843843) (lf 1130494776001740822) (lf 843843) (lf 843843))) (node (node (lf 2885787659) (lf 3227975) (lf 2885787659) (lf 2885787659)) (node (lf 7449468943) (lf 1144026465202847820) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 116560312827956) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 1062950677531951160) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940559) (lf 3441021) (lf 14026940559) (lf 14026940559)) (node (lf 65424767508519) (lf 864776895597117468) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 9371900862525073948744) (lf 14295916691) (lf 14295916691)) (node (lf 16040960209) (lf 1099005862830047336) (lf 16040960209) (lf 16040960209))) (node (node (lf 1237141) (lf 12080144436) (lf 1237141) (lf 1237141)) (node (lf 4094074909) (lf 7896071241543333707806) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 138004547862536) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 7305577262904345001996) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335435) (lf 3408159) (lf 8707800059272789360708) (lf 1335435)) (node (lf 12416508069) (lf 918828891647868972) (lf 12416508069) (lf 12416508069)) (node (lf 1035945575462789314) (lf 7379517380278345973806) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 1130511269615927332) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932933) (lf 3277145) (lf 42333143932933) (lf 42333143932933)) (node (lf 20401471532) (lf 6715326497336932417564) (lf 20401471532) (lf 20401471532)) (node (lf 121509793800333) (lf 8265060179407863906358) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 1130538759554515012) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 109964250185800) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 9371864809538799108124) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 139651667968076) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896979) (lf 1108016360619688046) (lf 7986896979) (lf 7986896979))) (node (node (lf 10478164980977407000588) (lf 1135012667535679552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 116558836432926) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 1130494775330652172) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 8707800028486463782924) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 1153035867104346182) (lf 11074117765)) (node (lf 11611234443) (lf 819754097892048948) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 918829986730311726) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906709733) (lf 1130537657895387172) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 3539301) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 774704903049543708) (lf 1482805) (lf 1482805)) (node (lf 61029271330887) (lf 9371846814931498893376) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104127639757) (lf 1107994370387132486) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295670933) (lf 864780749256523806) (lf 14295670933) (lf 14295670933)) (node (lf 12953526453) (lf 7084324430306089467934) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003847) (lf 138552827412566) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706483601589) (lf 1062939679260966920) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302673) (lf 1008918479804039244) (lf 1302673) (lf 1302673)) (node (lf 12819226783) (lf 95669054717996) (lf 12819226783) (lf 12819226783)) (node (lf 6510338127) (lf 698139315632504846) (lf 6510338127) (lf 6510338127)) (node (lf 17249050817) (lf 1153052356020912142) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 1062977062656868440) (lf 4765048839)) (node (lf 103915460010125) (lf 918839886764146752) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747652) (lf 100067638165556) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986864231) (lf 1130533259983028262) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961593105863866925062) (lf 3178869) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702591025317) (lf 810733700068573212) (lf 134702591025317) (lf 134702591025317)) (node (lf 114912724066449) (lf 9371900858127027437632) (lf 114912724066449) (lf 114912724066449)) (node (lf 69826438291535) (lf 1107999867945271376) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282159251) (lf 11543085091) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 7527082316872943042590) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 137999715434504) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 1062963868517138440) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1400995) (lf 16912449603) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 7896071249239915102252) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 1130534357884059662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3482023) (lf 8707908120375079010326) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3162391) (lf 140748629147686) (lf 548883)) (node (lf 10847144912193109418018) (lf 900806796556959774) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 1144008871808450604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942147) (lf 1130512368188047382) (lf 942147) (lf 942147))) (node (node (lf 80396297311661228071944203) (lf 3457357) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 139647641436238) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827885064449117683724) (lf 9371954894725486215220) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621353597059760200) (lf 891820488761327684) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 9298023790048298139676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 138551887888456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248919785) (lf 140753058881640) (lf 17248919785) (lf 17248919785))) (node (node (lf 12349259924) (lf 900827140072210486) (lf 12349259924) (lf 12349259924)) (node (lf 8389107741) (lf 7527172388865490616350) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 138005084798984) (lf 1728667) (lf 1728667)) (node (lf 2056427) (lf 7674584201973245181964) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3522847) (lf 1062957271447437380) (lf 872488965)) (node (lf 12349391012) (lf 11543904300) (lf 12349391012) (lf 12349391012)) (node (lf 1035945575395639430) (lf 9371765740242601426990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 936838892849070116) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720907) (lf 3473755) (lf 86321394720907) (lf 86321394720907)) (node (lf 3691421747) (lf 711654508266242076) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 12214452278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772246187) (lf 936857584546742342) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 1179683) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1144000075715428380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 1144031961552699470) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880275) (lf 140753864188020) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312397) (lf 918844288233209928) (lf 10537312397) (lf 10537312397)) (node (lf 4228309039) (lf 123155906297886) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 1130512367516958732) (lf 15101305037) (lf 15101305037)) (node (lf 141304358953199) (lf 1153049057351761932) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221798021) (lf 3211569) (lf 1153049061244076102) (lf 13221798021)) (node (lf 15771984011) (lf 98965710815284) (lf 15771984011) (lf 15771984011)) (node (lf 48933166948361) (lf 963865983540903982) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 1130504672680280102) (lf 16443613413) (lf 16443613413))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 9371720694350722990108) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929465358) (lf 112163071557696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 140754334302278) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283269) (lf 1134996726899245086) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 7822194193255813709854) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 9372081019704308629600) (lf 135804116164807) (lf 135804116164807)) (node (lf 134705544077493) (lf 107758045659144) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1581213) (lf 1135019264605519939) (lf 1581213) (lf 1581213)) (node (lf 4362592313) (lf 7527082324569524437036) (lf 4362592313) (lf 4362592313)) (node (lf 8523604055) (lf 747682759824424974) (lf 8523604055) (lf 8523604055)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 140753863868504) (lf 13355835527)) (node (lf 846771849111306380) (lf 1135012668878323776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 105565196386356) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 1107976778201088038) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387271) (lf 3211639) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859460757) (lf 9297969746852769595420) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027399313) (lf 9371954901322555981888) (lf 14027399313) (lf 14027399313)) (node (lf 13503584176538449985582) (lf 138004279394392) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429708439) (lf 900827139535339566) (lf 14429708439) (lf 14429708439)) (node (lf 1466523) (lf 9297969747952281223198) (lf 1466523) (lf 1466523)) (node (lf 1549291054346977352) (lf 138001057775624) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 135805995245751) (lf 129749620555784) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 55528894341157) (lf 774704907478728732) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 9371810775139363586092) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 1130493676355878932) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408135) (lf 7674728330355460833316) (lf 3408135) (lf 3408135)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 8560226089090658467876) (lf 90117)) (node (lf 12148121765) (lf 900805697045331996) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 109962706092076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821457) (lf 1130531059751780372) (lf 17248821457) (lf 17248821457))) (node (node (lf 145136138895364) (lf 3547567) (lf 9076897092324469669996) (lf 145136138895364)) (node (lf 1062952877763625100) (lf 13422952520) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 109963242962996) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 1130511270958104632) (lf 15638257831) (lf 15638257831))) (node (node (lf 711647915559436422) (lf 3342711) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002839869819446395028) (lf 7822239228152575868956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7718215763) (lf 112163608428616) (lf 7718215763) (lf 7718215763)) (node (lf 16040911023) (lf 17181139032) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 11677319203) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 100066161770526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 114359611817992) (lf 1827037) (lf 1827037)) (node (lf 1144050111280365782) (lf 1071986461069115400) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1335429) (lf 3375389) (lf 7674737355146901635140) (lf 1335429)) (node (lf 15503581351) (lf 1134993977180651550) (lf 15503581351) (lf 15503581351)) (node (lf 47834057990151) (lf 9298167914032467279916) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990885) (lf 1062934734277804054) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3244369) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 15033565280) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871749) (lf 864791189248278582) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241481) (lf 138001863344196) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 94567664025635) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 109961632350236) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 8265096220299510841420) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753462198504) (lf 1099008061853302892) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1286299) (lf 105558351282211) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 8265060166213724373022) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 17181925384) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 8707745985290935238668) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 9076861041537218084932) (lf 2483134469)) (node (lf 15570763940) (lf 900815592649981998) (lf 15570763940) (lf 15570763940)) (node (lf 40136939708425) (lf 8265006131814288850990) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1044925283906158628) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3408225) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 9297870667660967264284) (lf 12282405043) (lf 12282405043)) (node (lf 44535523139599) (lf 9371954895824997842998) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792233005) (lf 1130531063107223622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626131) (lf 878297595318222876) (lf 99516339626131) (lf 99516339626131)) (node (lf 171527639580724) (lf 9298122869240100470812) (lf 171527639580724) (lf 171527639580724)) (node (lf 1098999269653250196) (lf 117661971955796) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329415253) (lf 1062927584632881160) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551816850382935736334) (lf 13423108168) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 6641611587432091074604) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1130531059214909452) (lf 14832803997) (lf 14832803997)) (node (lf 9408965512754617893054) (lf 1153012773601722382) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 1062963868517204048) (lf 2617319431)) (node (lf 7315234859) (lf 900819990696493110) (lf 7315234859) (lf 7315234859)) (node (lf 57730333745161) (lf 9298167915131978907694) (lf 57730333745161) (lf 57730333745161)) (node (lf 15369543845) (lf 936839992360697894) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 783712102304301084) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750412365) (lf 1008911876090347584) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 1130531063778312272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832446984211) (lf 810742495423397932) (lf 47832446984211) (lf 47832446984211)) (node (lf 94905178124558540946620442) (lf 783713201815928862) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116066455) (lf 85221680726024) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 936857579513495560) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1008911880251736208) (lf 14227767363) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 17248559289) (lf 9297969755648862617644) (lf 17248559289) (lf 17248559289)) (node (lf 15101321431) (lf 1130512367651176462) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 9076861015148939018260) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 90119) (lf 3195149) (lf 9076734923155465437220) (lf 90119)) (node (lf 15369412773) (lf 10470162460) (lf 15369412773) (lf 15369412773)) (node (lf 117111478853765) (lf 7822338316140471222316) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 140754333892628) (lf 942181) (lf 942181))) (node (node (lf 145140366778374) (lf 3293509) (lf 145140366778374) (lf 145140366778374)) (node (lf 7449468971) (lf 954875280852942924) (lf 7449468971) (lf 7449468971)) (node (lf 59928551710733) (lf 112162266251316) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781959) (lf 138001058037816) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 3375485) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796951) (lf 9297978754052024352796) (lf 31339772796951) (lf 31339772796951)) (node (lf 102158438002440724053245970) (lf 1135017065582280776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1144045712696983726) (lf 1130533264412213352) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118209782210711) (lf 1144009973803499566) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 7527136360068471586846) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 127553751547912) (lf 1810587) (lf 1810587)) (node (lf 1144050110474928310) (lf 140753461166088) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1335431) (lf 3490077) (lf 1153030369411907652) (lf 1335431)) (node (lf 100617059360903) (lf 819749699845537836) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 8264952088618760306734) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 747687708499165220) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888523) (lf 3293523) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664227982) (lf 6346391615862070296604) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 7896107283534492270646) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 1130533261996294212) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 105564056191040) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 8265060165114212745244) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135043605) (lf 9298167931624653324364) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753327947984) (lf 1108015258960576620) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 10603839518) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 738675560435449868) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 8707754992490189996044) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 8560226107782356140102) (lf 4630814725)) (node (lf 7181017131) (lf 11678122030) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745223) (lf 900815588220796974) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 1130533259848810532) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293082253) (lf 3162467) (lf 95118293082253) (lf 95118293082253)) (node (lf 16308953267) (lf 6715389547731715719196) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556295) (lf 7527172407557188288576) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484331) (lf 1130534361642156102) (lf 16980484331) (lf 16980484331))) (node (node (lf 14295474325) (lf 774708756708950046) (lf 14295474325) (lf 14295474325)) (node (lf 12416639157) (lf 9372080982320913285148) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254343) (lf 139652204838996) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 1062930883167813640) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671546511) (lf 1144024267454660680) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 783720898397323308) (lf 12819292335) (lf 12819292335)) (node (lf 9298167940976408625308) (lf 1098963530625744908) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249067233) (lf 9076734911060837531662) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4764852231) (lf 3211577) (lf 8707908152260916215888) (lf 4764852231)) (node (lf 7315234829) (lf 1135007171320184886) (lf 7315234829) (lf 7315234829)) (node (lf 128107132035269) (lf 819754093462863924) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986815079) (lf 1044926383417786406) (lf 7986815079) (lf 7986815079))) (node (node (lf 43432789794823) (lf 3285391) (lf 43432789794823) (lf 43432789794823)) (node (lf 99517816152213) (lf 9371729701549977747484) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513262256791060552) (lf 8265096213702441074752) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9298226494919463764140) (lf 1130534362313244752) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777044238822162438) (lf 918841537910636588) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 9371729702649489375262) (lf 1548443) (lf 1548443)) (node (lf 1108003719927611542) (lf 85222217662472) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975260727) (lf 140750776483848) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 417827) (lf 15033720928) (lf 417827) (lf 417827)) (node (lf 614467) (lf 100067101294636) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 1130531059349127182) (lf 17114587295) (lf 17114587295)) (node (lf 3391749) (lf 9076734915458884042774) (lf 3391749) (lf 3391749))))) (node (node (node (node (lf 286731) (lf 3326223) (lf 9076861023945032040484) (lf 286731)) (node (lf 8412526040113556504708) (lf 783713206245113886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 963864884029276204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843811) (lf 1130504671606538262) (lf 843811) (lf 843811))) (node (node (lf 2885804043) (lf 3293511) (lf 2885804043) (lf 2885804043)) (node (lf 25841409253391) (lf 117657408553038) (lf 25841409253391) (lf 25841409253391)) (node (lf 59929625468997) (lf 9298113875234985246772) (lf 59929625468997) (lf 59929625468997)) (node (lf 1908841) (lf 1071957876786708536) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 3473789) (lf 14026940557) (lf 14026940557)) (node (lf 65424767508503) (lf 7822284264148849655836) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (node (lf 17248936169) (lf 1130537662458789992) (lf 17248936169) (lf 17248936169))) (node (node (lf 12416376981) (lf 1135006070465912884) (lf 12416376981) (lf 12416376981)) (node (lf 8389107765) (lf 8265006123018195828766) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 130852286480392) (lf 1826971) (lf 1826971)) (node (lf 2072827) (lf 7674512144379207122956) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335443) (lf 3440927) (lf 9002947964452679057476) (lf 1335443)) (node (lf 15637733541) (lf 94567664304172) (lf 15637733541) (lf 15637733541)) (node (lf 963880284776317062) (lf 819750794927980590) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 891802896575283236) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 3342681) (lf 42334217805837) (lf 42334217805837)) (node (lf 20401618990) (lf 7084261378811794538524) (lf 20401618990) (lf 20401618990)) (node (lf 130305886822541) (lf 112162400469046) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 140750642962500) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 112159850332195) (lf 29139004465171) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 954848888547295260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 14227767374) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 1130538762373087342) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038606868) (lf 1144019869408149568) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 9298113863140357341214) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 828747552983023628) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 1044912086343942156) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 1044943972181147718) (lf 13221601413)) (node (lf 15772000427) (lf 864790094165835828) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 8265060175009817395246) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1130538757407031332) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 3178857) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 7822194192156302082076) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232104501263) (lf 918839882334961728) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127639725) (lf 1130538759688732742) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626117) (lf 864777994370547742) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 7379472335485979164702) (lf 12953526453) (lf 12953526453)) (node (lf 47834326425623) (lf 139652339056726) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461525) (lf 1062940778772611080) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1581215) (lf 13690830915) (lf 1581215) (lf 1581215)) (node (lf 17114325167) (lf 9297942734051098345516) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 698140415144149006) (lf 8523620447) (lf 8523620447)) (node (lf 141304224555201) (lf 7674521155976508391444) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 79187223900077411688054791) (lf 3391803) (lf 140753058463832) (lf 79187223900077411688054791)) (node (lf 130304812884133) (lf 105562780581952) (lf 130304812884133) (lf 130304812884133)) (node (lf 127556839325892) (lf 7527136372163099492404) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449927751) (lf 1071947981182058534) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593105864873598986) (lf 3228021) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702591025301) (lf 7822230220953321111580) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206733) (lf 117660629778496) (lf 15101206733) (lf 15101206733)) (node (lf 69826438291503) (lf 1130538760359821392) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642899) (lf 1135001672419213347) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 810734799580200990) (lf 1564827) (lf 1564827)) (node (lf 53332287348809) (lf 91269867290632) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 1098992666072973320) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1466531) (lf 17046683715) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 8265006130714777223212) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 1098963530759962638) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 9076861016248450646038) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 8707908129171172032550) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 918821195066474526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 548899) (lf 936833944711200790) (lf 548899) (lf 548899))) (node (node (lf 9597722763) (lf 3539277) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 14228258900) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 138550545711156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 197919140266056) (lf 1130512371275055172) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 9371810766343270563868) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 139651399532616) (lf 1744981) (lf 1744981)) (node (lf 15906709713) (lf 140753058619496) (lf 15906709713) (lf 15906709713))) (node (node (lf 1269787) (lf 963877534855512118) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 900806792127774750) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 135250333057032) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 738667310608580620) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1098986069003272260) (lf 1409359877)) (node (lf 127555698213028) (lf 1135001673762045996) (lf 127555698213028) (lf 127555698213028)) (node (lf 1646665) (lf 7379562416274619760686) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 936838890701586468) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743115) (lf 3490139) (lf 95117487743115) (lf 95117487743115)) (node (lf 3557187603) (lf 7822131141761518780444) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132620) (lf 116560447045686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 1130517868967493702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645083369476) (lf 1335440) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 116558702215196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 15033172046) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880243) (lf 140754334679156) (lf 16577880243) (lf 16577880243))) (node (node (lf 14832345229) (lf 109962102161480) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 9371954882630858309662) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 936833944040112140) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106334) (lf 9076861010750892507148) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 882795696851353733) (lf 3244337) (lf 9076861042636729712710) (lf 882795696851353733)) (node (lf 8633859947400709554314) (lf 12080775220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 11677581358) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 882796796832153638) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 6641611578635998052380) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929432590) (lf 9298077853035035983936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 114359611883600) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230220957683957892) (lf 1144003926154002462) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499739) (lf 7895981169550786134046) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 139654889193596) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041812513980628) (lf 1044942872669356040) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1843357) (lf 1144026463994478659) (lf 1843357) (lf 1843357)) (node (lf 1441187619047702584) (lf 810742496161595436) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 1130494775464869902) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 140753998102616) (lf 11208417415)) (node (lf 1062952877763674276) (lf 1144019868133081152) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 9298023803242437673012) (lf 5302231115) (lf 5302231115)) (node (lf 6912794663) (lf 1130538757541249062) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938927759) (lf 3228023) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 9371756723147742019612) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 138551351017536) (lf 15101206673) (lf 15101206673)) (node (lf 13503584176538181550126) (lf 129752774836312) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12282159239) (lf 918829992434565166) (lf 12282159239) (lf 12282159239)) (node (lf 2056371) (lf 9371756724247253647390) (lf 2056371) (lf 2056371)) (node (lf 1549291054346960968) (lf 107762541953032) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310323415) (lf 134148203937800) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773132750418740527108) (lf 783712106733486108) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943860034904130) (lf 7527172396562072010796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401323098192) (lf 747682760227078164) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178761) (lf 7674737337554715590692) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 8707800041680603316260) (lf 155653)) (node (lf 11611185285) (lf 918820095554846748) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 9298059827641410191404) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 1062934734143586324) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1188989884648439812) (lf 3178821) (lf 1153056760375722092) (lf 1188989884648439812)) (node (lf 1433647) (lf 1135017066924834888) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 918833285265195060) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 891813891691561016) (lf 16577847527) (lf 16577847527))) (node (node (lf 783705509597364358) (lf 3449251) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 7896026204447548293148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5704933395) (lf 9371864833728054919240) (lf 5704933395) (lf 5704933395)) (node (lf 17114718383) (lf 17180876888) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782145171) (lf 11678277678) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 9297978755151535980574) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 138002668584968) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 1099008059235991560) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1597573) (lf 3391773) (lf 891820484265033796) (lf 1597573)) (node (lf 12282290311) (lf 1144001176435408926) (lf 12282290311) (lf 12282290311)) (node (lf 98530627489893313900199942) (lf 9371954890327439704108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876131) (lf 1071941933532561430) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3162451) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 16912613500) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 112713566560397) (lf 7822284278442500816950) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908965) (lf 1044942876092203076) (lf 1908965) (lf 1908965))) (node (node (lf 12013707411) (lf 107213927612460) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 918820091125661724) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610181) (lf 116561923440716) (lf 64327403610181) (lf 64327403610181)) (node (lf 130857723298000) (lf 1130537662727225452) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1302683) (lf 105558351306816) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 112160789856286) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 698136016963354636) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527037) (lf 1153029266142167052) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 1153051260133146692) (lf 4630618117)) (node (lf 1400875) (lf 918829991159496750) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 105564793733166) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 1130531060825522212) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (node (lf 12148170899) (lf 9371657643955939688476) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 138550679928886) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429720636300764741676) (lf 1062958374113345606) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136283283) (lf 864780749122306076) (lf 117110136283283) (lf 117110136283283)) (node (lf 171528109367350) (lf 123155772080156) (lf 171528109367350) (lf 171528109367350)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 882786895388639240) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960965571011592206) (lf 13422362691) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 6715398563727063498796) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1062934733606715404) (lf 16980353229) (lf 16980353229)) (node (lf 17249067261) (lf 7674737325460087685134) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 1098992666073038928) (lf 4764803079)) (node (lf 59926403964941) (lf 918834389206007862) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614661) (lf 9371954891426951331886) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041038983332) (lf 1130517866820010022) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750411) (lf 3162479) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 7822203199355556839452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 12885540928) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590573) (lf 1062963871671484496) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447049751) (lf 900814494413422636) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 7822203200455068467230) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951430) (lf 137998238859272) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135041811574325428) (lf 108857557303304) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 303139) (lf 1144030862041055299) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 9371756731943835041836) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114603743) (lf 936833944174329870) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 7674584207470803320854) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 1153035864822644772) (lf 155655)) (node (lf 15369281669) (lf 1134992877669023772) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 8265060173910305767468) (lf 125908377247941) (lf 125908377247941)) (node (lf 827459) (lf 738675561106538518) (lf 827459) (lf 827459))) (node (node (lf 145140366778372) (lf 3342661) (lf 145140366778372) (lf 145140366778372)) (node (lf 3154436111) (lf 13691387980) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 1008905279020580916) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 1044936279022436408) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508531) (lf 9371765730346996776988) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430150867) (lf 116561655005256) (lf 14430150867) (lf 14430150867)) (node (lf 16040960233) (lf 1071984265065775208) (lf 16040960233) (lf 16040960233))) (node (node (lf 118209782145159) (lf 954862082686615587) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389140541) (lf 864777995108745246) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 138004279394312) (lf 1827027) (lf 1827027)) (node (lf 9372058511608756486326) (lf 140753863868424) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1597575) (lf 3522845) (lf 936856480538820676) (lf 1597575)) (node (lf 127005875364007) (lf 864785696119324716) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 98967723868206) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 1130494776941264932) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932939) (lf 3342675) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959233624260750) (lf 6420178592157042720796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 8265042165009354391606) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449960523) (lf 1071964473856475204) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161436819) (lf 109960827043875) (lf 14161436819) (lf 14161436819)) (node (lf 105015642742935) (lf 112160655638556) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 9371954907919625748556) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 140753327317100) (lf 1990771) (lf 1990771))) (node (node (lf 33537050976269) (lf 12885450816) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808193998979228) (lf 1134993975838097438) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369941) (lf 1130493675819008012) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 1153030365653811212) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 78582687194285503361908741) (lf 3260711) (lf 8707800060372300988486) (lf 78582687194285503361908741)) (node (lf 90068884478223274941366282) (lf 1135002773273673774) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964745) (lf 7896107279136445759534) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 1071946881670430756) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308920467) (lf 7379472334386467536924) (lf 16308920467) (lf 16308920467)) (node (lf 43435743043599) (lf 900825483825446976) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726093) (lf 1098987171132375110) (lf 15906726093) (lf 15906726093))) (node (node (lf 12147925125) (lf 878296495940796446) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 6420241643651337650206) (lf 12953526455) (lf 12953526455)) (node (lf 48934106488855) (lf 9372081013107238862932) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 1062931982679457800) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140077751713934) (lf 954875276826345539) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 7822203208151649861676) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1107970729880502284) (lf 1826911) (lf 1826911)) (node (lf 17249067201) (lf 1062927584633487374) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 9076861048134287851600) (lf 2617434119)) (node (lf 59926403915789) (lf 1144014370574942262) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 7822239241346715402292) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047274567) (lf 1130531060959739942) (lf 7047274567) (lf 7047274567))) (node (node (lf 43433863667727) (lf 3342703) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573477) (lf 7379508363183486566428) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 116561118134336) (lf 123709085556937) (lf 123709085556937)) (node (lf 1957999) (lf 1098992668690514000) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044239291965446) (lf 94568939372588) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056381) (lf 6715425577628246376478) (lf 2056381) (lf 2056381)) (node (lf 1108007568553853078) (lf 137998775795720) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975162455) (lf 114355115524104) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1351843) (lf 15033172035) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 864785691690139692) (lf 680003) (lf 680003)) (node (lf 1144037465621446814) (lf 1062934733740933134) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3416479) (lf 1062931982679998486) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3178773) (lf 1153030367398641702) (lf 548875)) (node (lf 1368103) (lf 810734804009386014) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1008900880974069804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942187) (lf 882790749182656534) (lf 942187) (lf 942187))) (node (node (lf 5033287691) (lf 3342663) (lf 5033287691) (lf 5033287691)) (node (lf 34637770711055) (lf 1179726) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 9371900851529957670964) (lf 59928551661581) (lf 59928551661581)) (node (lf 197919140266084) (lf 1130534360702631992) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 114358941237388) (lf 3506557) (lf 114358941237388) (lf 114358941237388)) (node (lf 65424633258007) (lf 8265006121918684200988) (lf 65424633258007) (lf 65424633258007)) (node (lf 14430134419) (lf 117661166649416) (lf 14430134419) (lf 14430134419)) (node (lf 16040927441) (lf 1108013062084804712) (lf 16040927441) (lf 16040927441))) (node (node (lf 1515671) (lf 864791188308672547) (lf 1515671) (lf 1515671)) (node (lf 4094009373) (lf 105563719991326) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 138004682096648) (lf 1728715) (lf 1728715)) (node (lf 2089211) (lf 7231862344203410636812) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 1153035866970128452) (lf 7158066364012550996100)) (node (lf 15637880999) (lf 954857688666898476) (lf 15637880999) (lf 15637880999)) (node (lf 1035937878814244998) (lf 8264961095818015064110) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 1130512369127571492) (lf 1990819) (lf 1990819))) (node (node (lf 9887797121270128132100) (lf 3359067) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 20401618988) (lf 7379409283991684235292) (lf 20401618988) (lf 20401618988)) (node (lf 8707854109071898132676) (lf 9371864823832450269238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 140750642700356) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 112161125957708) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 10469621788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206549) (lf 1008923970718318670) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662547) (lf 140753461534830) (lf 16443662547) (lf 16443662547))) (node (node (lf 10478164998020038606860) (lf 918844280247222307) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 117658348077086) (lf 4362592287) (lf 4362592287)) (node (lf 8389369885) (lf 882790748511567884) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544365527102) (lf 1062926485121859596) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074183301) (lf 3391789) (lf 1062958370959065158) (lf 11074183301)) (node (lf 11745452171) (lf 900818891184865332) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 112161863598126) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 140748495478820) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 3211625) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 94568469331996) (lf 31339638579221) (lf 31339638579221)) (node (lf 61028197523471) (lf 7822338327135587500096) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 140750777180230) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670533) (lf 10940039198) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515701) (lf 7527046288075924013086) (lf 1515701) (lf 1515701)) (node (lf 65426781003799) (lf 138553498501216) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 891820483057057800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1843359) (lf 1135019264605519907) (lf 1843359) (lf 1843359)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 6510338079) (lf 738675560569667598) (lf 6510338079) (lf 6510338079)) (node (lf 17248821441) (lf 7674584206371291693076) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 1108015258624950360) (lf 10134610055)) (node (lf 130303739076749) (lf 954868683783176256) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557309112518) (lf 864790089736650804) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449927719) (lf 1130534359494672422) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593105864873598982) (lf 3277173) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 103915996881045) (lf 8264952078723155656732) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432081) (lf 123158187999296) (lf 14027432081) (lf 14027432081)) (node (lf 69826438094895) (lf 140751448268880) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671546503) (lf 900815587817930787) (lf 10671546503) (lf 10671546503)) (node (lf 2056383) (lf 8264952079822667284510) (lf 2056383) (lf 2056383)) (node (lf 53332287332425) (lf 137999849668616) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421719) (lf 140751447654408) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1351717) (lf 1144052852273938499) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 105564659515436) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 1107970730014720014) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 9076861025044543668262) (lf 1106053)) (node (lf 10847144912192639614982) (lf 86871082909726) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 116559775957036) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 137998776336406) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3359055) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 1135023663994601556) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 139650057355316) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 197919140249672) (lf 936856485035114564) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 5570207763) (lf 3408255) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 7527172387765978988572) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369477) (lf 1008918473160114252) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248919761) (lf 140754334580840) (lf 17248919761) (lf 17248919761))) (node (node (lf 237595) (lf 12214362166) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 109961766567966) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 138005219033096) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675347548) (lf 8707601870102859120652) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 140750642413636) (lf 2483101701)) (node (lf 15570616484) (lf 1144008873016803372) (lf 15570616484) (lf 15570616484)) (node (lf 44535120453701) (lf 7527136368864564609070) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 1130517866685792292) (lf 7852597349) (lf 7852597349))) (node (node (lf 112709673787531) (lf 3539291) (lf 112709673787531) (lf 112709673787531)) (node (lf 7717953587) (lf 7895918118056491204636) (lf 7717953587) (lf 7717953587)) (node (lf 8707854107422429315212) (lf 9298113876334496874550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 108862053744710) (lf 1941613) (lf 1941613))) (node (node (lf 10537312403) (lf 1179715) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 9298113862040845713436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 1144037459110920270) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16309182643) (lf 140754334695542) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 109964249645128) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341879) (lf 138549069316126) (lf 8523341879) (lf 8523341879)) (node (lf 15101304989) (lf 85221547114508) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099734106302) (lf 1153051256375050252) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1105927) (lf 3309873) (lf 1153051260267364422) (lf 1105927)) (node (lf 1417261) (lf 1135006071808557108) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 116559910174766) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676901) (lf 1130511269750145062) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 3178861) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864357) (lf 6715398554930970476572) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 9371864829330008408128) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 114357464399952) (lf 16980484301) (lf 16980484301))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 94568603549726) (lf 1007677) (lf 1007677)) (node (lf 135804116164759) (lf 129752774959212) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980596) (lf 1062957271447273480) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1581201) (lf 116553870327875) (lf 1581201) (lf 1581201)) (node (lf 12953575609) (lf 7822230229749414133804) (lf 12953575609) (lf 12953575609)) (node (lf 8523604047) (lf 828747553117241358) (lf 8523604047) (lf 8523604047)) (node (lf 3195139) (lf 8560226080294565445652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 9003074085033454960744) (lf 13355901063)) (node (lf 1062944631225090188) (lf 918844284810657864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181295691) (lf 9371810779537410097204) (lf 7181295691) (lf 7181295691)) (node (lf 16040927463) (lf 140748629696550) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 3252619) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 7084369465202851627036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1008921229187940496) (lf 139650862661696) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114718443) (lf 138004547862616) (lf 17114718443) (lf 17114718443))) (node (node (lf 14429642887) (lf 918841538044854318) (lf 14429642887) (lf 14429642887)) (node (lf 1400987) (lf 819741998834958366) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 138001863180296) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 17180590088) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773348927599370608674) (lf 810733704497758236) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926090784102505085681668) (lf 900814488709169196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821471) (lf 1130494775867523092) (lf 17248821471) (lf 17248821471)) (node (lf 3211529) (lf 8707755005684329529380) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286725) (lf 3358987) (lf 8781587017975575740452) (lf 286725)) (node (lf 15369347237) (lf 85771571281948) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 9371846803936382615596) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 1071941933398343700) (lf 843877) (lf 843877))) (node (node (lf 1188989884648439812) (lf 3195205) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154468903) (lf 1144024266179592264) (lf 3154468903) (lf 3154468903)) (node (lf 1053954476615417994) (lf 7822338320538517733428) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 1130512370469748792) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206245908618) (lf 3187075) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424645268) (lf 8264961085922410414108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718232147) (lf 963880277192065096) (lf 7718232147) (lf 7718232147)) (node (lf 140203773485231) (lf 17181925464) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488007) (lf 11677491246) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 9371765731446508404766) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 10402594824) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 1108015258624950280) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1138823) (lf 3440925) (lf 8560181070686570725444) (lf 1138823)) (node (lf 15503646887) (lf 783720902826508332) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 138550008840236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1130538756467507222) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 17046831230) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 105565330604086) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241481) (lf 1130531062973005892) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161191059) (lf 95668451541038) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 7822338307344378200092) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972254741) (lf 117661435084876) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753462198480) (lf 1108015258624950299) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1269907) (lf 954868679756505152) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 9371864810638310735902) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 698139315498287116) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 891789697939456012) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 1153055658179723332) (lf 2483200005)) (node (lf 3154485291) (lf 95667175931950) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 9371810776238875213870) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 1062939682415673380) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3514795) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308936883) (lf 6420241642551826022428) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 139650191573046) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788191944845393964) (lf 1130533262130511942) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10537312389) (lf 10940022812) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 138548935098396) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106587207) (lf 9371954912317672259668) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329300565) (lf 891794094777597960) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10551960982613777399830) (lf 13423370312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 7379481350381815316524) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1071941932861472780) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002337) (lf 1153030365788028942) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1107999865461997648) (lf 1543626759)) (node (lf 3020201997) (lf 100065222443062) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147973) (lf 138550143057966) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 91269867700262) (lf 1892455) (lf 1892455))) (node (node (lf 43432789794827) (lf 3211631) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593337364) (lf 95667980976156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 1135012667535769664) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 1130533262801600592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777031044682629126) (lf 900827139401121836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548467) (lf 8264925058224903012382) (lf 1548467) (lf 1548467)) (node (lf 999917328870719638) (lf 85222083428360) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 1044943972181000200) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 85221681332238) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 7674737329858134196246) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 1062939679261392932) (lf 548871)) (node (lf 99517413499013) (lf 1144000076923781148) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 112161729380396) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 747682760361295894) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3162439) (lf 1006739467) (lf 1006739467)) (node (lf 7449468967) (lf 1135019265948090444) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 12080234548) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 1130531062167699512) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697059469) (lf 3416479) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772698647) (lf 7379562406379015110684) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 9298113886230101524552) (lf 16309199059) (lf 16309199059)) (node (lf 17248936173) (lf 1130534363923857512) (lf 17248936173) (lf 17248936173))) (node (node (lf 7896026205551422750854) (lf 12080930868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 7822284265248361283614) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 129752774836232) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 6051198665889813790732) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1204363) (lf 3359007) (lf 8560226106682844512324) (lf 1204363)) (node (lf 8486322024707295297670) (lf 900814493138354220) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 7084369475098456277038) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990891) (lf 882795697320525860) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888517) (lf 3178841) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362461229) (lf 6641539521041959993372) (lf 4362461229) (lf 4362461229)) (node (lf 130306960629957) (lf 109963377180726) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 1130537660042870852) (lf 16040960235) (lf 16040960235))) (node (node (lf 7748434236364146507923) (lf 109962102702152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 9298077833243826683932) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 138552156323916) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 140754334613612) (lf 7986913395) (lf 7986913395))) (node (node (lf 51129237020685) (lf 1135012670153392192) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 1144001175227056158) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 747682759690207244) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 936825694213242892) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 9076734941847163109446) (lf 10000375941)) (node (lf 11745468587) (lf 1144009972528431150) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 109962840309806) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304034852) (lf 1130534359360454692) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 95118293049477) (lf 3309923) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 7527046286976412385308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556239) (lf 109964048269376) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726061) (lf 1130537660177088582) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408773) (lf 819744752982736926) (lf 14295408773) (lf 14295408773)) (node (lf 1515703) (lf 6641602572536254922782) (lf 1515703) (lf 1515703)) (node (lf 65426915254295) (lf 123159664394326) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 936838887815544840) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1302685) (lf 1008918477656555596) (lf 1302685) (lf 1302685)) (node (lf 17114325175) (lf 8264925065921484406828) (lf 17114325175) (lf 17114325175)) (node (lf 6510338135) (lf 140747891376140) (lf 6510338135) (lf 6510338135)) (node (lf 17249050849) (lf 9076861011850404134926) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3309881) (lf 1153055658985029712) (lf 4764917767)) (node (lf 90673421238057828838834188) (lf 900825488254632000) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114362699792580) (lf 8264961099116549947444) (lf 114362699792580) (lf 114362699792580)) (node (lf 7047274535) (lf 1062940781927301158) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 7527082315773431414812) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 9298113881832055013440) (lf 14027432137) (lf 14027432137)) (node (lf 69826438324303) (lf 1130537660848177232) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546515) (lf 107213927071788) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 7084360459103108497438) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 90170355646472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162423) (lf 1044949469739221000) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1368227) (lf 1135030262339436640) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 7822284272944942678060) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 1071941932995690510) (lf 1843297) (lf 1843297)) (node (lf 3424517) (lf 140747555405846) (lf 3424517) (lf 3424517))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 1062940778773020710) (lf 286739)) (node (lf 10846928735012479320070) (lf 864777999537930270) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412634141899923931268) (lf 11543363628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876611) (lf 891797948437413910) (lf 876611) (lf 876611))) (node (node (lf 5033517067) (lf 3391821) (lf 5033517067) (lf 5033517067)) (node (lf 61026049777679) (lf 138548129792078) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 123157382692916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059760200) (lf 140754334187576) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 105563585773596) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309182611) (lf 123158724870216) (lf 16309182611) (lf 16309182611)) (node (lf 17248936145) (lf 1130538761970434152) (lf 17248936145) (lf 17248936145))) (node (node (lf 1515669) (lf 900819991971561526) (lf 1515669) (lf 1515669)) (node (lf 8389107757) (lf 9371810767442782191646) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 134150821412872) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 7305649320498383061004) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1044942872669519940) (lf 1089541)) (node (lf 15637880997) (lf 963864887921655852) (lf 15637880997) (lf 15637880997)) (node (lf 8486466154191170060422) (lf 100067235512366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 936838887815544859) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121271134789642) (lf 3391835) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1466419) (lf 7526983236581629083676) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 1008906378532208694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 140754334285892) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509573) (lf 112159850332227) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 1134992876326469660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 14362001486) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 140754334629998) (lf 16443662515) (lf 16443662515))) (node (node (lf 85837127663780156267462668) (lf 918844286085726280) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523358271) (lf 9298122870339612098590) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 891797947766325260) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 140746884317196) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3178801) (lf 140750776631366) (lf 13221666949)) (node (lf 15772016811) (lf 918833289694380084) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 954858784151945262) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 140754334023716) (lf 15638241445) (lf 15638241445))) (node (node (lf 6346382602072256233604) (lf 3260777) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864371) (lf 9297933718055750565916) (lf 64325255864371) (lf 64325255864371)) (node (lf 100948774286038799349235726) (lf 8265060184905422045248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484325) (lf 140750776918086) (lf 16980484325) (lf 16980484325))) (node (node (lf 117110136348821) (lf 10603749406) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581241) (lf 774706002561171486) (lf 1581241) (lf 1581241)) (node (lf 65426780905495) (lf 139653010145376) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664330421) (lf 936856480001851400) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286289) (lf 1135019267223158860) (lf 1286289) (lf 1286289)) (node (lf 1581121) (lf 7379508371979579588652) (lf 1581121) (lf 1581121)) (node (lf 6376054863) (lf 1130493675953225742) (lf 6376054863) (lf 6376054863)) (node (lf 1157564759124213952) (lf 7305793440084505690132) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 140753326932056) (lf 11208351879)) (node (lf 130304812884109) (lf 12886081600) (lf 130304812884109) (lf 130304812884109)) (node (lf 127557309112516) (lf 8265006135112823734324) (lf 127557309112516) (lf 127557309112516)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663))) (node (node (lf 96216999387275) (lf 3162487) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460773) (lf 98966515908636) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 9298167925027583557696) (lf 15101206729) (lf 15101206729)) (node (lf 13503516619794991923246) (lf 127553751547992) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12282224791) (lf 900815593925050414) (lf 12282224791) (lf 12282224791)) (node (lf 1466539) (lf 98966650126366) (lf 1466539) (lf 1466539)) (node (lf 1549287205854937160) (lf 101165472088072) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 140204310421687) (lf 127550328864776) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29140078338053) (lf 711654512695427100) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 140747891392526) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 7674674287159932289060) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 1153052357631524902) (lf 1138821)) (node (lf 12282355879) (lf 954849992085504030) (lf 12282355879) (lf 12282355879)) (node (lf 47834058006599) (lf 117659287601196) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892581) (lf 1044920335768289302) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3457359) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746023) (lf 1144030863249358932) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 9372080995515052818484) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 1130517868833275972) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422740499) (lf 3506559) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669491) (lf 900805692616146972) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610195) (lf 13690847308) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248886993) (lf 1071986464089030764) (lf 17248886993) (lf 17248886993))) (node (node (lf 253979) (lf 13087719478) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 918821190637289502) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956932425629850) (lf 17181138952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 882782498684698636) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 8707908145663846449220) (lf 4630585349)) (node (lf 127555698213028) (lf 819750799357165614) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933166964805) (lf 864786791201767470) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 90170356072484) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 3318163) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691405331) (lf 8264852999531353325596) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898083468) (lf 117659958689846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 138001997561926) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12147925139) (lf 1597584) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 9371900838335818137628) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 16912449614) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 1062926485121237000) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8117414155484147122316) (lf 954873083104755784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 139648580960286) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 137998105247756) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 7674521152677973508110) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1006706695) (lf 3195187) (lf 1153052359779008582) (lf 1006706695)) (node (lf 3020251173) (lf 1144013271063314484) (lf 3020251173) (lf 3020251173)) (node (lf 48933703852041) (lf 117659421818926) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547845) (lf 891803996086911014) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3195245) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 7379481341585722294300) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 954868679756595264) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 138002668650576) (lf 16980484269) (lf 16980484269))) (node (node (lf 30238650327059) (lf 878297596391964716) (lf 30238650327059) (lf 30238650327059)) (node (lf 516123) (lf 7379481342685233922078) (lf 516123) (lf 516123)) (node (lf 135804653068487) (lf 85221546491912) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041812513849524) (lf 1098986069003108360) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1843345) (lf 639043) (lf 1843345) (lf 1843345)) (node (lf 17248559295) (lf 8264952087519248678956) (lf 17248559295) (lf 17248559295)) (node (lf 6375989279) (lf 882790748645785614) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 1062930883168370708) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 9076861061328427384936) (lf 13356032135)) (node (lf 1062952877763674252) (lf 109960827093064) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302214667) (lf 7527172400960118521908) (lf 5302214667) (lf 5302214667)) (node (lf 16577798375) (lf 140754334040102) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 3277175) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 7527091322972686172188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 9372081002112122585152) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 130852286480472) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 107214061289518) (lf 14429905047) (lf 14429905047)) (node (lf 2056363) (lf 7822239229252087496734) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 108862053597192) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 1062977062656868360) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10773348923200854310916) (lf 819740903752515612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 7822320301741961707564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 891797948303196180) (lf 15101305041) (lf 15101305041)) (node (lf 3227913) (lf 1153030367264423972) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p37336 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168c80382a1233e0c241a2816d07b21fdc0e441b19ff60194800808b100a21dc44a8e3b201622cc3fe8909110e0fa407181b11fca47941ff811523f63fe401f84010a4e47aa8fdc3310d0607bc1f7865500a6106420b851b0b7e02f42bb80350a8a048c09591110a7938ee1f486770a9610a21ffd1e5150506c67fd80652002022c4028877116622543fe8909110e0fa471d8e370a9a10942bb857909a6133428d85a323f63fe4237803f07fe147429384950b023f547cc88b50372246c5918823036147ee0ae86550d520fbc20c91f980ae06628fbc8bf109d47d631d8698a3e71a143c691f18c5e1c2a8f7c699084e47b68ae88d2a3d706447ea51e9851e086a8f3c3e70c92149420051e58d5211d22b6c7b9201915ae2b5858d0ad9478e03f90fea3c314342b451df8e66197c31b51dd8a4e1002465c3ef1195476e18b91d0a3b300f401c8f98a3af19dc2ab8428a3ab46ec03291d391b2022419dc8bf10050ce619c836f067547460f391c8a39f212c408c8fd102147360f3821b239745e404451c98cde01b410e51c787e210c28e2c84d238723ac40e51c180f210d2183c20902b20c0e1838367060546fe0bc85e90ad146f60a585c30a7931ee8de8c7b072e2f528dec38d070e0e245f147658b12160c1e787be8ebf1d94311875ea37719b434c51b98cc6084a8dbc52f0b3d46d604d80d6a3671ccc3ae51b18e66197c3ae51af879a0f44117414387de198c109814302ae00d4060841aa35b0f2c19951ab8c6a00d2136c87711b507fe0f2804304da07fa8d4c1570601469e04d80daa34b048c04d8034a3471e543c987d68f171ccc3b047878f0e18a43c551a183de467e346822ea33b0f1c87c519b87de16dc2dc841a90cf2414433519984f60a0c12880d8a32f0c942b35195813603628c9c1a9034603628c8c50f0e7d463e04d8102a31b07c41288034a317109c8c4d1670115461e032916aa30b0c4410e5183805618da8c0c67b084f0fa4213517f87d201c421448f5908223ac47a517d85860e0a8bdc1ef0d1218da8bcc1090ff545de1b5859ea2eb021c41ec83d22e724243fe485b91fa216a8b8c697043645be08488d2a2db241c42b516b87d2109c8b4c08722cf223c48387faa25b00a4896516588c2111c6c05163849e0a8a486c6370f2e1ce42cf47ed921a1fb446185f4a2c30e2c1ed479d8b4e1e728afc3e707fd4576483888ea2b7162c2ce84b6a2b307940ff51558f2e45528abc3e70c7e114c1ff51558e6a167a8a9c63f08ae1a62434c343108e241c43451518eae1eaa8a7c1790bd20732070c5eb07aa1f0206ec0dd003e03828a6c5bf080a12da8a5c7950bce1dfc3df5149833e0efc07681c8a28f1d4c3a686368aff0e5c36187a0893b2314463887e893312642bf849ca28b06742fa852903651eb62e287aca2871e4c3d587ad0e66196431b514180ae10523efc01b0fbe1f7289fc6b5090d10e603e8438a27b17dc3da913b9232230221cc3f10ac61a2c21c513987a61f0a89bc655082544d6334869aa26719040ff5131879e1ef2296c52d0a62167a897c5ef03c544b60178102a2570b2c1c151298b7e12ea893c2c306694496889886aa2470fc40bf84388f871e543e1486d91d621b2890c3ef03da016401a511f8a1a167a88ec65b095e104a88dc4671089445e88b869891cb241c47251199be237bc2cf5117a226235288ac66300b2105a445c8bf1115444e484883ca2231ccc3c4510f88d22116340910a8fd31fa442240a78352029a458c8eb11614436051810288670fc4219510b87e210d2884c687220f1a3c15250ff87e243fa87dc02f031d20be87d882ea20b1bb415451038fe220d23fbc7f7105d1e763c7879ca2031e5411786890d1a1f0a87fc68f086943f60f7822ea1f7246c460414f8282053c01a50f9849e0aa287bc5bf0a7543d61f88438a1e70fc43478438a1e307bc347822ea1df14342a050ed9112203647e880c913b246c44e481791d6205a470c8fd11c143ae399875aa1d316ec1d290e78f261eb2872c909110d136e37684da913f209446147f18fe2227a42ac90f10a91fde3fb88c10bed438e84c88c2a1b343645cb81d9158943660e990d8a1c3222c45f8842a1bf171425e50dd873a430a86dc865120a209a86cc1cf16351ef63ca87bca1af1a6486ac88712122352869c1a50352040a61dc3b7078230ea488c865120a2442868c24f0549433e12786e7040e09ea866c61f0f09432e3f98914a19302a435e90c2a18f1a143c242ad86ee0ab2862c1f103e60e0a861c24f04fd4306241859ea17f0da415250bd8f260ea437487aea13f1e3c84f50bb80ea040a85cd0a307b542de43d8825921e209285ac203074209e2859c87b10c7243c43150b187e60fd42cf50af81a6083c14050ad82621d0429e50ab80fa10d2854c2c3214f093c1d08382a14b06742da81b2a147426443d50a194fe03b450c509f8b6a1e7a465c65f0831220641d8109920e211a083c107004e04223fac7f511011f6e3ed88cb0c3942760918034a137143429e5099921e243284bc879212b246c4175093923e20de46388369233246c48c5091815209fa847c3a104f5423648c891b10f120ae2e885d517551fce3f9882aa11728e40598a8ca11306742d4838b036517ee0cf85d5076a071a2fcc481096915f62fd857d0bf1421e35d837d0b3d) (ReplayFast.packedGroup 6 0x45061f79140a23b0fbc88e513787de44da097c1a7025d1cfe3cb873e84b707c412d47bb8f2a1eea3dfc7950f7d1f063ca87c0890f0fcc24341bf834606fa109c1ed042510561f7841488370fbc20d46bb8f321aea3d5c7930f551ea63c987a88f4f1e4c3d3443787e210da167c1f3059d14661fa8518839b06940e647af8f261eba84fc399213d105e1f7841688270fbc209522b8d1648aa8a5c3cf229503863ca80e0a1e301fc878511587de445285ec5c5217948de2558416a46b0ddc1b88334a40f14342b251d982de00d2141c45723b109f613e8369050547262c08363240e22ea8e2c06d03ce485c8e291c8a1e7115c879522f8d16442a914c04921e5483e343910aa2e7196c8b950a9879642a2903c8c710e9214643b8850a4071ee43c351e98b0a48a28eec483097540063429000a2e3079c1479170a3b301248a990d521e546ee3b98821a41e20828dbc4772215467e03f910aa1e70f9c31f91dca15700fc044500b8382078a7fcc3e91ff1049e093859ea00b14cc8db440187ce100210ec1e7043908be0f387dd052e08ba800c7b90f050cc603d81ef0662467a7a7c6592405236e402887711b500167a78005200138e643b88050115236e46d869a800b0014231808b000a118c402887711b638e4303869ca00718f48dd4ff98a9a10a27fac1e723d13f96337886e9f8301e487a4f998c7e19a434b4e3d8e66197c9034e398d360012447c07f21e521c6335869684db20141368696903b09b44024167911e241c3fd808a800b3d3c80188710d020fc40b3843b000a207220cd179010500160028ff500c6400c438868107e2059c21d8e3d1c720c5c805900108b23fe432a922f003a01e420c84171f8216fc1468f99238e15b62af856c9f3312942518f9923b24014423c08304d6200e40182b1117e217221ac68108630fc421a4005a00621c434083f102ce10ec218900b2002001440ed0ab1fc900167fa81e700c619e410e884d11d6207442389070ff6153c0b58005010510c60b3843b200621c43408ff500c6079c9158fe5245e01e47e0828d042e211c426890711d61fec40e8430a4570fc403e8563086d10c60b38ff500c6400c438868107e210ec041800502d615142184ff5a00621c434083f102ce10ec9158ff4a46716fc29e5231802203c230ac6f70c2a1dca21ac43b086948be438816708762114801522b80fe10d289ec5d32279005e338801691bf242446f4869862221a4046480f920e203a90dc26b0c8a125490d5201a2da0ac27fdc10b119b0a1415848b3805e042a438cffb2002059c2268f4e8363246c4388362802f1aac3b988f91206242443b88cd1042187400b816a82cf400c0d8816700f23f047a7807f1fea01740458803117e213c437867511653fde0f3828d011645e410b4167a006059c0d8486f83ce21ba7eac7330f05059e7fb819502ce3fd47fb805d1fca3d3c7fd867b07d240042a68429111e241c3fd81971faa402601d808882cf3fdc02e807b00ee3fec7f28f4f1f8240042a69201007604640b38084903321dc41047dd8ce6135421341678ff6241c40c880510ee22543fe89090fba0fa42148167084a184c073801a9fef3fec02e922b00f601d40ba817d02f63fd47fb8f4f1f82400490e900b0cfe1e243998191201219ec7fb8fd5060600ec16f8b77239a48b60769186a4571aa47fd8fe51e9e3fdc800854d07d201740458805100621dc45f8895109e10949158ff500ee08847e08a83189e07440768b9ca4570c3c8c441b183623d3a2a1c773241e214229fc53f0b0a150a90ec071243948a62c18564a44f0fbc20c522581e2204444852238b2a163c2b2516da2da211a910c9071031487e1898772a2e70fbc0299172a43b38ec8fb808d83ce023290dc6ab0d8948662a28786a42f04640b5509d809e427290ac62b0c5a00d2909c3e9062e475c8c491f7a3ee224a908c063011147ee1f8865100a6119c8b9c4b3082d12c625884a50b3d15b62ac859e8363400c2b681b0a01b019471d47f786520cbc1c1456da01a40143228ff907de15b434091728adb3fec3fb867f0ad91fde03290050c864024800808b100a21dc44a8e3b20161ccc3068607100a200c43b88bf112a213c21487f70a8a15348fd8ff4a41f21dc481520d9212233430e48f7920e23da905c7fd010948264438084a40f14dc1798760a30b079c031808d8cf24612045c08b00020232902c3e7007e10020d8d003201a06c2901c7330f461d6a806c719201947ee3c483311fc906c680191fb036148060cb8fd4a3ff209441851fd84ae0e0a8fdc6810d52442a8b9c4670869221e8b98886a3e700fc8f351eb83ce19e418b821c836306c4801518983ce19ec10e5007820a38de0e8810a87ff079c187821d07fe211a459d0070e264032437c28d04351fde1f481e70cf6087421483090a8a1e222bcc285021515b67fd900100ca402c8c48e3a87ff241c3fd808a845f224c8fb821a83633fec80281b11fea19ec0f3900100ca0fa40458805100621dc45f8895109e38ec214821d0436402c2a28309050a0a3c803856d23e506c611a8ffb00ca40047fb808b100a21dc44a8e3b20161fec4838819100622fc42e886f11661a0c0f781b11f8215e47f28331045e0a141ff810d056209ac7cc45799f8238ec80581ef07d238dc2a68429084a15dc2bc86730ba2)) (q (ReplayFast.packedGroup 6 0x446c821426fa102004494c906d00f20fc47c380870ffa1fec3ff90e50212216c305901d03de1bec7dd809b009e09bc01a81231fe51bee422846720864ab437cc233202509be0ae90810c1640740f7801100f21a041f8809b009e09bc87e8035059208d419b91af0215182e33a8ff484df013c0088285056209740dc810d236900468408f871f9e0044810826f021203cc11a901c87b305ac2a290f484df0044810826f1f0e017c169c7fb010509be7c3803d046e404a008cf8721024a8c7dd8011006e00f401f90132086195c83a826f0ff6022c21d845f117e41b2137cf8702124574079826f203a416c03f911a80234a8c7dd8f872102017c95d87fb22ba09bc008905a84df49f43ee40f38cea22e2009c2dd255d00468408f2b1e4e0a447c392a300be4aec3fe87fb11ca1ffc42d92b9101e03cc07880130022024c88982b10566183c1c483d90bc21ecc48e891f10aa1fbc41b826f05a6071c100830b0c160b02307c6f90c1e1bea95cd08109924ae4234906ca5473e1c840829100be00e404792bb0ff6203c07884c909aa4ae4951906ca577020c7c352b99f0e017c84084d520b6211403f8083203a1fec33a810911714ade19d8082a56b01f442252b389124ac6326915ea5331a0494c529f8cea00e494f52af8c960802956c64d22a14aae2629186a553054418052a789021aea952c2c3066d44968928342a54711a482d4841908204ea93ecf8724fa110c0299042a5433e1c22f9074a53f0a5c8e6529da2f2086a94dc45920e94a6623491b8a52f119c20b516b8ce6019401c84c522d549f67c3843b0892110c93e529580be45a43ee5293888e1a5a86bd0d722bd010e021826722b14a4602482db04014a3e16183cb066d4a362c18568a517187c88552898742430a943c0cd09714a160a8909aa50705cc09752818096193493f82db111a1fa4100527984ce49e293fc527080149f683690430caa22fa549c4c7152549ee2a68445085149e6326915921c21002899c37104fd210640b8840897f19bc89944b98972161c25f48518cf601c414784c510a14976024925ca4ef2a8455192758ae22a6a920c6e10e4922463368447084e22448ae88a311a64902939c2a10d1243f28a2d145120d49c61e683369ff301bc7fc526f918217d2936c5f510c2230a912c06b0fba0a44912526b85860bf2934c2cb2301499e12b8636a4cb1c3c30240f5a1aa1a72079c0f5001603ca931c54f0ee5494e8ae9252a4c314dc20d525f8522291a04ec09d04b543b6322808f008a09ac05a90ed22bd497629383fca4b716ec3d352598d0e43d292bc875104549562db853a91fb01a447e5133a2663f92800c7332001494e469891aa4a31abc45b524f828a04ba926c63d0d31241e0228906a49719242005249843a47dc214524189d21a5c2449240a48f18fc46747e18fc203c2922c655082d490e1468894a48318e420b51eda3da1a7291fc09f01b130ce62c8165186548f633f8fd49023181c8af47e190221f8291bc5bf245314ec2ca84b69a0f1534683469d8d3a181c34d52138a6e232a8efcd1502ca32ba8ebc5eb039947560df81e2a39f120c05351719c6638d42cf516f86ee0cf28a8c48f22bd451686a891aa26745bc48d5101923618fc02488d521ca1002843c66d084d3f960348fe4a00719bc10d491b8c7e1a5a487d1f72311242613082d50fdd241e2479156920b19ec146885190a2453a47fc65b082d02e605c803491fb48ec33d828d10a1225607891cf0435214644a8851043523be40b801a886f1a3c21b48eb8b524512468c44f23a9050e0f68142919f19bc8b8422f8ce608ba434c06310d1231e0f79100918b1e6484348bf87de48da45ec44b200522ee02f8fe49173018c43748b787de477a45ac071242522b61f491d691570794899457f8f1e15fa454c79322a106ce0ce81b28387067c0e141c9833e07220fec1e503f907ee0f281fa8403079410041b5833a06d20dbc19d036d0fee1f383fa87fb0f9c1fe440387ce100a0e3c19f038d07160cf81c4842f079c10b442987d210a210dc1e7043508660f382188f6f1e443db47b38f221eca3cfc78f0f3d10961f484248f431e3c3d047b58f221ed2441c457245120e64418838905b220c4164873918e21ca43bc8c711891f9e43b87e6902721dc409480590ee2012403c8bf100d1f9645f87e4912722fc449481f917e207a44cc8ef11310136482804c90cb24144324861921e21823f7c90f0fdd1f8e48787e2912f243c44b4875923621d204cc91b01311fe647587f88fd723ac3f548a791d623fa451c8fd1145217e484885e85832424160424d92120932405c9091015214e48388528fb3241c3ec464f91a2193a30ec8cf0c39160645e8580914b22e42c04875916a1602439c8bb0b01218645b85808a1722b4285485f914e142a429c8a50a15201e455850a8ff322a4285436390ea0d8a3f7c87306c50b0642f82c08fd72184160424d90a6093204cc807013101ce3fc8072809b1fbc02647e38fd6013200dc7e300351f863f0801a8fb31f6400d47e58fca006a3f3c7e7003548ee33d80712473131c21351c18d0e471a3eec06b0fb946260389188a01b113480651b987e247028d7c1ef235d46460f691b8a3031e5c8c841ff8c8e07fa8a7c071230144fe0d2914e87e70fcc89f47ad8f261eb28a4c5df2291) (q (ReplayFast.packedGroup 6 0x87c15353458c3e189c3758724a6871ac4243531b8b924c6a9a0c14906054cfe3308212a67b088411c42ab869e089411c42a785560dc4153533b8a0221d299cc21f06714cde3e593358e0a4caa990c77f26414cce6418341195d4cc60a5853aa65f087c996d23505494cae1e987c0a653043c15447d38b761f4a993c515025d4c961cf90e6a64716142b4532182fe0cda98fc3c30bc21ed2974c13125d11f4e3e990e6a20b038c882531d8cc219743d7531b8756439a2bfc5b10afd24463a48910a63311ec24d5317845646b283cc75f20f14c563bb877d26271b6c3678636a6230edc3d9530f87261d243cf52f587524bd2984c0c726114c3612783d305514c2e10182fca61302ec01a53078b1e12ea982c65b244d4c0e3b3815d06714c0629e92ff8b2a12ea488c39312221e7a97ac5bb25e94bf632f8416a5f71c141e982a500ee0aa297cc9190f694bde288812ea5eb1f3c97252f3873216d4978c6bd0f414bbe0a48300a5db080c17f52eb8a1a159a974c74106014b9e03b8034a5cb1b7c87352e38dc24b86066827e89b3440c26c52df87861ecc84981c8a5bb1a2c8e352d7a1ce1af424d52cf81521af413f52c98dea1ed2488c91105cd4ae61bb827aa33f0fdc88a8497015209f28b3c873123d44961e382a8a10b1dc43d9507f871e16ac0598139036d416e44c8828a087121c2cf49138d8615fc05989131132126a80ec53d0a72015c47f501382ba1d9c19b4fe3843e0a8a7e7c07d08653eee031844d0cf602248b384289f0f193402148db80260b74892485580be020a34dd24b252106f6027815b034606f42cf4011a10a0042190c67b043500467c3907f0022018c967901c80230c8482d80111f9e01e4343907f08623e1c045833b11b21a6c337919f20391a6e7c380111f9e01e483f86870862236c04543218642404c83f8f87083a1a6c01b803f007600e48218fe31f76198c95c8855244e4b2c2558474a57341fc7c392a1889e427294dc07724e548e60e588b380ea22cc0c7469b9f0e41fc22792390676236483f8f87089e19b434d523981123e1a7f9c03d22ea4b32190cf870642416c03292bf20fd0c860fa8fcf002201e41908fbb013608f41509238864341fc00886871f9e01e42188f87007a07d49668243047a210c939833b0642021c0308ff2a4973fd44215249813648e60868104a427190434b506d80f2483a810c03b2012221c879452b8a56492a7fbc54506124922452c03f11a111fe872806303ce00fc31f87df0802457c23f85ab09b21fc44524fcfa5ae065c810906d1f0e3f3c02f92c9203a484c7f9830f1fed484e0c892d6a0eb057c3ef506da0da410c94d8f86a0db41b483a5083821222ea836d0831f7648e483f84cb20da4a8490952399f0e118c909d2b9259240747c38fcf0ff6042484288bb20fd420e96b8057259240747e78f87247241fc33792dd2426420c31e907508c609b613692a2a5bb4b2480e8f87247241fc3378fcf08764a8c3fd810900be087496f92dd20414b7e964901d25ae0c3c0c88ff2a5bb065c96b52399f9e3e1c01c92c9203a017c83a92df20b619ec22692dd08d641b48b49238a5bb4b5c32a80110152015c91384170a664b7432a92d700ae105c83a8f8725be416c2268fcf00724b2480e805f093e41b48b4923aa5bf195496b80110cfa015c23392270a5e4b7c2c78845238e01f42b452dfa5ae195402b8467244e14cc94b801101524b7638a84baa5b700ec22c927ea5b30b6c0fd52d79fc6421496b907ea55f198c95752d7a59240747c3803b1f9e017c20c8fe4a10b421400852d587061cdc16752399f0e017c21d84672472416a8cfc69d00221a248cf8f86a5a3014c20a52c99f0e4b24967d2d120b6113c96752d38ac243d2968c0110d1201fc21892cfa5864ae2966c64100854b2e331805908354b26008907f210b1c4c84252c7a586021a962c08b25870cec46c869ca583216c15852bf8cda113c01e86411e4d467e21d844f233e416a95ec62f0c421d8295dc6410cd2445c02152a38072017c043508180c6182a008d2bb067623649519081002244d483f52bba5464ae60458f86a55f016491352ab81121ff48898042a547004483f8f8708c641d2420c841040149f6244915ea3df205c40051d388ca13428d7c697213b23647fac33b01153cae31f8f27a3a61a5a42ac53720ea22f484146fb8cd213148f744cb8caa11ac26840119f0e004482d84cb089a41d2265d0810022416c3398f8700ca132c82186550df640741478851043641b4427846b0676134404380391f751bee26590432102004482d86731f0e019411990130df600f4955906c8df7195423584d11f763e1c809803d010e1ff48898267008607ec32582352106408416d8fe30df3015c90944d180a622fa265d0810022416c3398f8700ca3c9c795803f230e021c26584d1098a1ff43fd90e5222604248ae860b0852407411990130c9a010c137c40122be16ac280849b11322292008c0111f0e4a64836826f000201840318ff3203a41d422f808b0ffa1bec87290430df24a648368f8720ea117c0f7807907e24ab442a8fbb1fc6026c84e426f802201e421a90811f0e09bc7f1803b01061fec084860b203a1ff487280110df6410c37c88559f0e00ec326927f20e91bee03c911a84df004494c906d00f23e1c950826f007e) (ReplayFast.packedGroup 6 0x36ac6af864722b220ec0848025210236ba012c6ab1b56191c01b9159107e2384362911311aa210c19d883b03ca008c0128bc91b821a0c11a90fd0de636d44a583e70c5a1f6c39686a50c6d18b63398db7253218b2379cdb31b560794011802506d60de402b86551b4e0bf431b82db0e5a258c5e187db0ce21bcc6e6877717c92f26334869708c636f24bec061242d25ae14882b0928739346e3803703fe210c19d8d930b3a164c2c585990352069442a88a582164462201c62506d60df413f859d034e068c2c585990352448402a84bd08063ab46e38e07092a09ac567820917b204e429d8c0a8807162c2ce81a9034e448425e862506d60df413f80550352069c89080370412229413584031af6250c72d895f851e19d4031894d856245b410d49438352069c89082331d4a19a4492909d23e924962318ea0880709ac0d184950c8a486c5e48acf17b2238c147888b22be100c09c8dfb1ace08cc22d8e00914b06a40d39121006e36d46af8645114a36bc1198dc10cd246ba452c1a9034a0a3c33a80630436213c19d810b0c5b21546d2462586d60df413f859d034e0dcc2c581a90c4a18b40f681f5224200d425e83f1124a250c13588a51b8e36d46db8daf27020a941478dc10d52357c221897892870fc42c5859d097a0df40d183731b8a3c7c7548ec5129a0a94737828f12fa02cc4a1494d8ce601141198d8f1e12110c0328f2a924b0dac1be827f0c5a06a40d381ed006a162c2ce9121097a18941b9896b129a371478f8ea9091e2494772937312be04441545373852204446f6494d86d60df413f858b0b3a06a40d3862d224212f40f6803503ea18941b988a5054a2532316c62506d60df413f81a706e606a431691cd12d64dcc15482a503de00d41f7937f12960444492537f9b8a4e0c7235373a39a069c0d4895f26e6253478f8e47051e39bc0f79383006925364af81a9034a042c0d381a912de07bc01a83ef12994dce4af81a9034a371c148810b1b4947368e6937f1b8918b6312836b06fa09fc2ce81a706e6162c0d484bd07de00d40f782a512ce25bc4af91cd0c5a37128e6c26704d6391a4b7c96f05220a34739496f8b3a164c2c585991bb20a3c88c496783520694085462d9b5e36946d5828d04d2257a312c62d06d60df413f89670b3a069c2c581a90c4a09a41358dab03da448401a84bd1b6a0fc46db896f129636ec21e89b913131aa4238496f84d60fc46db81a9034e09a46d591211b6a162c2ce84bd1b5e0df41b98989054636944b7828d0d8625f24c4c0710cf6357c01f84430c6125be6d7837d06d60dcc2c582a31b4a0a3438b90e7131118c60d481a502160a148e6462586d60df413f89670c5a18942c5859d097a18c4869896b0222252a4b6c3b507b525ae0d381a912d225ac01a494b929612442468db4929736ec24a8e9c8c630df40d3837303520694151895f129a00d44b6894b0c6225a24a6c1a512de25ac4a6863181da377c24a8da48c4b0dac1be827f12ce069c0d483ef006a18c41b5837d04fe06a40d383ef006a18944b3859d0b16105c25d81a9034e448438a823c8c6b0444869462d86d60df413f89670b3a069c2c581a91b8a39bc9c9803503da18943168e47272a3aa49cc8ec50c62105c25d93911092444c966938c8c6318c43168635034e06a49b95399a2164e5e233823ca72b0dac1be827f1cde07b47238dc504ce16742c583f71f0e12f441d89690212123c77293911d8a443c11e53918352069433d807127214e4e1b5837d04fe259c6e28e6f07e23b14038867b07de3aa402281a9034a363c22180870ff604249c8c86f2717086c2bc8dec92cf16740d3858b035207bc01a83ef07e212f44b38dc51d523b14022938b1c8e08cc6c78f09271f116c032866d1e554e2e1f78ea9008a099c4b5848f1dca4e2c9c6c7151e114e0e1f78ea90c9a01141f88ec51b1e110c9c1538b87e23b141f78ea9088222ac421833b1b1e4e1e032808692cf162c2ce83ef097a0fc445282690c8e25ac4b38db51b6e012c9c38dc10cda11049c4d11711554e1e2c5859d07de12f4134896b12ce36d424693858e2a36ea4b3c3ef092a12444b38e9ca7070194955496787de1c5c75948a587e20fbc452826b12d612542488e9d1c5e3a6449282331af63a9422784f912cd22966da8db71b5619141198d5f114a37029c0cdc71b8a18ec1b5837d04fe069c1b981a91b5e0a94147895f04d236ac0f69121006a36d41f88db700e21104467495f834e06a44af895d00694dfe1348daaa35f06a40d391211b6a357c22d91ae915317041d288a8a6fb02cc0da537b843e4de61a78240a6ef05449bac35503314dce354823d03da00d41068636a6e315d454153198d9a1b6431b43f587ea0fc42b3505b89c6169405981b520b64c629b7c65b0cb214e29b6c5a721721e829b5c2230d214da61d8831907b621f6433887ca6cf1e649b2c6b50b3d0626277840908ed060e0c18189006911b627786dd0b8a1434202846d0a7217e48a353638ba61e440ce85a910c14d86286853aa67f0bec99f535f84aa0aa298cc5a526314d7636b86cb0c6d4d6e3a787550c6d4d66314861f0ec14d5e23b846f0d0243d29aac6dd09794d4e44f85f6a6a306fc37c84b888db1a7c215846ca69f03440df534d8b2a163c2b4534b83924d2641785f4972f174c2ea8b96a68f)))) (q (q (ReplayFast.packedGroup 6 0x236487291130676022c6af8d67008a3e1c20091e71ade146c6cb80551c730bec0ad4bc99792235434e4bc98cde19b40d381a921ca444c441869d11b20cec0458d5f1afe35cc6b38f8703de35bc02a83f100692c86357917a92973b4476a8f4f1d99189632d8624907f083c13c4633834e06a431991aa8c4b12a420b41ff834e06a490a40258a963eea005c00b1b1e002c1b5837d04fe18940128ea91b8a00dc41f8e4700aa38140ff8f0908b6252c5e48b211e3d2f264b382a1179239ba590c6692202149c77d494b80160dac1be827f0c4a009475480371b8a20fc723805503fe3c2422d8e051bda017c8108efa83ff3aa40ff843b0886211476241ff9d5220fc72381ff0ffa1fec87281091c722c84762894b1e5706a40d2867b11724e2a590ce051d52068c2c585991df614ec92e8527091e3b942348bff01662c8271cc063129708cc737483f9f0e210c19d894b1e1220fc76280650886021a4a5cf8710860cec22d92a3010e4aec6f680631e3e259c1508e6e907f3e1c421888b067610d495192ad1bda4a647724025806e016402b91cd1c8e363c702802503ff07fc77d462d80c2020a0ffc08b10aa113422f84631bda3b1477292991e1100966e287fd0ff61ffc889810910b6456496692d90c0e3c2474882351cde0ac4031886f050a259c6f6400b8c4a00940058d5f1b0e252c71c920f1afe20fc24a862d0c8e07fc88988d50e2a362c336844b0d2d20fe00580250c4a0dac1be827f1abe252c71c920f1afe361c13580371e5618b40ff883f101a420431a8d62a103023c05a4f2b8b3a162c1fb843f097a2fea71cc6250016357c4a5859d0b163cac1fb8495097a38e2795c43b0c5a35ec323846b08ca362c6bf866d222e07fa71cc00b06d60df413f8d5f04d6303a4a5c26b06d60df413f859d0b1612ec6c18491181d1bce3898d9e84db1c546c5400b804a189401b800b0de636dc343894b1b8218ec71c826d1086442c19d843b011538e601b81a70352448402a8db51b4e116c6de90f31c1b38e4446494b804a002c3898dce8de7002c0128625006e1cb46e086f308924e12379c03700ca021c3fe90e522261bcc6d5864704d91bce0d381a922420154379426da39a45646d5404380ca06a40d2810b054236bc33d863080170094312803706d60df413f800b0086252c032826d0e5a37a44b38285054239ac33d821b0c62212422191131d4a07fc02c8e428e5b019431d844f0cda3c9a136c065006e09b43968ea500b2390c0ff8c0ba56e210a396c4430e5909b631d844f0cda09b24a5c037129609ac7608c0b0ffa2164158828512ce21546f04c0b8c7616740d385930b1616640d490e5222607fc8b891211d32125422d915e929716742c58687221610ec23284bd129618d41358ddf092a13e4518494b8e5a252a5f2d1792545252e75288e1a5864a8a021c00b04d6189401b80430922252c7708059000a4b3441f884310b60cec158828512ce21546f24043808616742c584bb001609ac0128625006e0dac1be827f03520694518811511c23b8475c906d0876042c1508e631793018c337863091c309ac5e48bfb11c211da5e4c43b08c241b476048e180b206a40d28bfb11c2042c150939691c338cc760924b2599010e2ce858b0976002c135862506d60df413f841d0086238422488e388ea2fea470c065083a069c0d48ee1257e113c0028bfb224211c2021c0650922252c7708059257e0012005c0250c4a00dc47086470086210c19d8be51792191c0218843067620fc406826b006e302c21d80830016017c05a849111c5302e323804310860cec41f880d04d64aac951800b016a12444a58de51d72119c8364be58e2a00925e4c06501052f0e05a800b0105250e4a18eb908be3af24a1c449089a3b6a471cde520da3ae2470c02504d60dac1be827f0b3a069c2c581a911c2448425e8c0f0e2a252a470c7131ca91cb624a90ec8807238c445915e804b009414286250806364c3968d5e908f444c42c472d84d60ac442c88df2226486c0ff862d9af601646b7440386fa0dcc01282a505520a1431280370c5a4734201864722b24b0441f462d86fa0dcc01282a50552189402a81a9034e448414280370c5a23844238db508861cb2470c1a9034e448447080868c5b06a40d391210c5a022c470c7fd0ffe439442d82b104d61bce6da8da70c8a4b6c6de462d80ca10ec39686f30c5a3b22396c43b0c5a36da379c26b0562216446f921b1d3218b634791b8880700dc2ce85930b1616648e686f30562217419d808b010610ec032872c804b189420191cd128600946b7862d12be38aa316c403004a35bc3128943239a00dc0d481a50de643f447087ff10b625ac31649638baa4d2a470c08b006e16742c9858b0b3210ec041806500c245c4706817f086d1cb68dc91708de7199c34786831c66390c032863b089e3c9a316c10b1ba9009632380250c4a100c4a186ab239a06a40d281ff107e238442d86c512d612443798d830c5a358a379c0250c4a100c4a186ab239a191c0ff883f11c21b14248885b12d6210c15882b5051e1bcc19d81a9034a1cb40858de48e5b06a40d2810b07ae189401b81a3034a1cb40f186031bed1cb627c808300ca43fc6f046f3835206946ec8e630c5b0444080402586d60df413f86250806250c8e6858b0b2616742cc88c5006e) (ReplayFast.packedGroup 6 0x216442e880b06762f0a0fdc4310d320f6421a81fb107a36da452c4c51b8d20f603281a7035220f46d59121267e36d404387fd0ffe4394451915f119a181c6e391870087131c0218da4907b0194005803d010e1ffc45188cd24f107ee34c843107b210d40058039114a3c0c0fd8e990c6b1c344da41fb8c6a22941b5837d03ea09e460783ef06d60df40fa827908621a641ec8435034e06a40fd80350d5225920fdc36b06fa07d413c803908620f640d180570812103c5178acd17fe04546fd8dff0272022c41e81fa9bf700e40d481a500ca45ac95580870c0e1ff488981fb021618c409c8dfb1c0e087c93948a588621a641ec8435001616742c9858b0b3222948b8916b1371229631a80390862002c34c83d9086a3a341198e5f00c6021c3fe87fb10160424840860b11493a3603284310c6a00e434c83d9086a002c043916b0ffa202c84088a584661c342ce837d0b260dcc2c585990352069415288a4936b45ac75648cd898a13a231ac08b0ff604243fe82670862002c34c83d9086a18d4466916b136a26e63868e4c936b45ac87280390b3a069c2c9858b0b3206a4890870d1d5a457c3039187098e446431882331ce523361338e330e1a3b2430582331cbd18d6218869907b210d403280631cbe08cc71940858072021221ac59d034e068c2c581a91b82362c7708ec1007211241f48065086a18d41338e4303da448425b84711d4a2c744da89b9015600d402a8e01241643943ef813507f918d66e08d8b1dc23b0421a8065089200e42ce81a70346162c0d486351c8607b489084b708e23a9458e8bfb137200d402a820f1c0231fc09c8085110e0ff231ac43500ca112401c81a9034a45ac04392ab1e1a1ff4303880b210237a4318810b054239aa21ac065089200e40d381a9034a123c75291211c86099c04392ab0ffe181c42d9187098e3fec6f443d988621a6431a84351b163c6477083d908be3bda1eccdc10352069c8908e4304ce0fc40f7803500ae380401b83d91c3e022c3fe911325b2065474643d98d1e0f6431683090ffe43f442d88cc9e331a6421884351b1618d475281a9034e0fc40f78035006e37047708f031c860154700848f08aa022c3fe90e524ba3bda1ecc061023202143fd922107b13c0e22a90e09c131c3c78c4435886a3822759ceb31d42115476d4eb388b2117c74e4e09a23606a40d383f10c6a07bc01a8431001646ac38c8dcf1e06022c3fe92bb21ca3bd47598e55091e015492e8e08a3572824005516d82fe0662504c7191b3d18d631a84350c6a002c3868a091ae610c46af863506fa069c1b5837303520a946c9828f22da448423382791ade099c5e3516d9b06357c2ce858b096e35ec24786a91891282631a800b141236bc03191ab22da4cfc04387fb0212182c93cc70d1b8d45b68d58a091b5e018c0d381a9224245b48d78dc72497021c8bc860aa35728246d784311b76069c0d484551b6a44848b691af0832371a504c635086a28228b6c6350e1a002a20cc0630832182a504c4310c6a002c504870d00720fc40d381a9220e07b401a805522da018c04387fd0ff64394084860b1dd23ab4703848f24ba3bfa8b6d1070352069c1f881ed006a01547318e5b1bf6123c04587fd21ca497473351078072441c7318e5b1c5643867c390e12559441e01c8063010e1ff43fd91130212182c7268f871d59282688d863588621a640d381a91b82362c7708e6b0c6a3a94890823c8c6b018c01c848f08aa021c3fe87fb21ca04248af86071172086c8b68de888631a6492593811b823c346c580392586282431a8e6b00c6182c424884f22260cec043843b220e37a421881ff00ae01547528f871c8518d61f881a7035207bc347803500ae01547528e431f0e210c19d84310c6a37a2218c4312545282696186992702362c92581a70352282493c9121235549e634c93811b164b0c9258a09220e37046f48f0d1d4a49e487f8e6aa4f3017c94f8bcd88b23bda504ce010b161664232853b1b8210ec2328ea51dee149c93c8e430346022c3fe87ff21ca216c92e8bcd016613e45044bcd8352069c1f881ed006a3c3446689671bd20a441028bcca4f300e493c52c38d324e04925837d06e63b0496186992702362c9258f0d1b8206a40d28ef7089a3cc40858de8a7031c6c005537f9b5e39cc72f8f311bb14dce1528966a67f00e401f8db4a58718d415452bf8ce6461a95dc7fd22263e1c75952b789e2434a440c8810435492e388800a9d7b3af422684431d413af674c84591d7946be01e80391b5543b602a933e9c7f042445c8de8908f01948b4900c8d33002c42387110d31211e42386998d3238fc6c1845d1b0d38fe23184611db5211e34c843b235e43b4231844f1b7a485c77f91071c7e379c13392cd108e25aa90bc59d0b26162c2cc91711d9219049668669242b444c46a8694a1db43b400551af8d32002c8d790eca39b02cc51351af8352069c890800b08b61c74759510786fa0dcc0d481a50216441c8dc51aba1fe08f28b6c28512cd1a669628698a22f427489a51018c5e1baa879c065257d43b638e8d9e8d331a646c34f4f80e2233a798c08f09aa489234cc00b034e06a434c92c51abe35ec8908d6f25763b366c9870f1b3d39e676686890d0a39e2766cf310d1a39ca5e4c06508511a6631f81a703462f2434c828311aa)) (q (ReplayFast.packedGroup 6 0x39bc03a88fd1bd9241e07180809007017445986f31cde158c6e2805109be16740d1858b035201e46c78ded120e3aa425a803f01be09741468803010d241e03e80791b1e01746f68e2311661bcc73785631b8a01444838f090cde0ffc748828d1176212c427885b06760ac4043825d007646441778e04920f388c6f68e6f06fa0dcc1bc8467046e0a8c7488333051a0c3c61848b39b56363a379cd8f0de6069c0d4844908aa3b14754807f22411bce379805d00ee01fc6f68d8f1d8a131c1198f090cda462a379c5631b8a01440f684df034e06a4890803507e23b143798ded098e26f411984708de7158c6e281a900a2137c2c5859d034e448425a810d2325158e05485631bda395451b88b31b1e158c6f684df0152241c784800b00c6085403c8075046e1bca483cd8f0072018c04387fd21ca22cc2b18ded09be16742c580a90976069c0d48693120e3aa4890911500f211d2459cd8f1c8e22cc78484611d1a39bc0318ff29d1b158c6f680a900ee002a459c5631bda02a44598a379cde01dc02148b39c8e28dc75488b31cab363c0548e549167363c03186550072158c6f684df0b3a162c05484bb010e1fec084915d116637ec20b48b3834a119c7628efb0cf6462493d842904360c247118545050a22ca51bcd8f00723c0a2b1cd8f01c6137c2ce858b015212ec1be836b0346158c021827f022a01fc51b8ec48ac702a42b18e5589be16742c584bb0892118422a8ec51e123aa432a92971bf700740054563811e017c73785631c4600e49518db58ff60a3407745639cde00e402f8dab25461ff43fd90e522ba48ec7628db50212087418485629b6b181c33786791e123ca4915846722a23aa26d5c45f1df5158e3fd915d00be069c0d2923b1d8a01f40c78563002202346d54895852e19d426488949b57065474840ef83ce203c084821b042e03bc308815f0fb1367e1468a44946f131c51b4d9b8bc207224b3c07912cd365e03b810a9abf3ba43058e6298b33b24626ce251ce61a6477f4c138b6a0e643d04c01a12e0f6a492c45b12492ffe4da8bc38992131c7644a938b6a1e82524c4c91b8d28de5038a3301662a22504d08b141526d62ce85930b1616646f29119098a37824a6c1a3034a078a477c3d703c52126224916a8de739bc7118ec51d223b9433d844907fd09b6021805d1abe09b46b18077109223bc6c7826b0de635cc4528d9291df282442448e38e1a364a452c28f2402182a424c04304da358c03c8d7f00ee35cc33d80751ad6357c02e802b1b1621241478d93114a360c22388b5228a366c6bd868511c61abc45b8d970c7a4a4c469810922ba462421483090a8a480c6cf48e3808609b46b180791afe362c4528d83088e357c2ce837d06d6162c13f8d8f097609ac24888e2914b010c1368d631abe212414288ee9093358c03b8d8b0482358c03b8d7300ba01e46bf867b0436212c42d88a51b1e212488992cd1ade197400e894d107b097441e494d9ac601dc6b9805d00f235fc33d894c91df06940888106910723bc09d426d808609b46bf807f1ae60a341b980e306fa0a8c6af836b110626d413f8d8f04d6289c08a871f1b3d26d6441804304da35fc03f8d73051a0dcc071837d05461c3438d8d931b0604542648a46914b09ac1584883914a010c1368d7f00fe35cc6c58fe510924394120823d06fa00741b5819706aa361c6b388831af611948c89115095209fa452c04304da35fc03f8d731b163f94425885b10924394120823d051a357c00e8d83120e0ac46bd825d0cc620f61aa821284db361c20e80e30086164c2cc826d1ae601ec6b585670a9a20f46c18115152520f6021826d1ae601ec6b5854d0b26166420e85671abe0df41b581a5107a0a446c9871104fe363c1358b5b01da304a41ec04304da35cc03d8d6b0b26166420e856701c60df41b9883d055222942a68d5f06fa0dac13f8d8f04d628dc38a84f91b16112c60048a586fa038c1b9885d8e220aa241ec04300f635ac2a685930b3210742b3883d1b26135462c483d808601ec6b5854d0b26166420e856714921c546c5844b09f23132136c0430cf6357c047805d10de490c4278109098e135444988d31b06364c13684291c7615146cd87151b1622f46cb90011b3d09b6225826c8d3315347dd46358076065c6d345798b3a164c2c585991b6e099c8b844359bd20a347354431898e37521ecc37d06e64dca0fdc4c7051a25fa021c4310d320f6421a804300161c6477a4043907a26d40fd869908620f6421a800b0c6a13842bc885d091e36dc02188a490bb3a64262870d1d5915e60fd883d136a18d427084310d320f6421a800b0b3a069c2c9858b0b3206a4890870d114a2f0c8b88ec904ce15e47fa885c978716742c9858b0b3206a40d28065098a131c726911904ce042c0438285100522964528db6936b069c0d491af22424cfa31ac83d07b218d46db84490862002c34c8435230e19cc93c46358d3210c41ec843503f6123c4da883d1d32112431a800a936b10c434c83d9086a002c1be81a706d606a489082790e3206a40d39121182e099c72a41fb83f620f24b5c355047120f61ec8699086246ac21a41fb80161a6421883d9086a16740d385930b1616640d481fb089211546db8e99224245c4133883d0af223363868ec88af306a40d2896b056215e46f0483d8072) (q (ReplayFast.packedGroup 6 0x6b475481631c8e012c0ff843b001602240cd8e0502c6391c0ff81ad1d521934025843b070216740d381a30b2616643fe90e522261004100851b05a2056c0de8dfa8017066c70283f100ba018c7378e55009e002a0cdc1631c8e07fc77d81ad1d521934025843b1c1a49fa0b1c163003a01440054163835a3aa40ff843b03f63b940b18f0908d2363c77d8ec5007e019411980891cde1fec42a81091e55058e6c781ad1d5218fc0f681ff0876069c0d181a9007e058c76283f1006a3bec02e90211c0a02243fe90e5080247cc28d8e391e45058e33681ad1d5200fc31f81ff087606bc0b192a3230e0cec26a88d9137a3c7a0b1c0a903fe06b4032866d1d5200fc1f3843b03f635740cd8ded010e461c02187fd0ff60cec03a80770212457446c8e231cde2f247cc91d10aa6175c0b1847e835f01940d68ea9007e07fc21d81fb1dca068c0d481a51b8a06bc6f6810f01b24adc244807722be041c7378885050a3a320d7c1ad1d5207fc21d81fb1aba066c032803f010e461c3fe87fb09a61334872915d04de2f220d6c1fb1dca06b46e28113100506b60fd8ee503fe363c77d84251c0a0b4c72381a9034e448401c84651d8a01941f4846b1e1219b421d8d5d0336068c0d280890ffa1fec084915d17923fe421385d70a8e388c03a807b1bda39bc04784cd03ce462410d87df057e0a5414980ed17ca27dc0d781ad239110961698e4700b207ec77281ff1b1e00e42328ec500ca3bec2358f090876069c0d180890676236445e8f230a6e38e2169c1fb1dca07fc6c7803908d63c24320846511a23b120ffc1ff084a0b4c6f680790c2513ae32582e110810b4e21281ff05a6388c03e861285a713ac75481ff003a07ec77282d31b1e00f401c8e471b8a198c45f42d3910239bc2758ea903fe017400e81fb1dca363c1698dc5120b023c14680ee85a7132c45f8663047903be07782d2910310940ff807f0c273b146c7844d1df510960ff81fb1dca0df41b581a51b1e220403b807f00f637b47628e23120a044c13f8dc500724a8c04787fd0ff64574110842516be2d4c15781dd171110961f4805d044a088421287df0c2648b44ba442582be058461880ed084924160ff888100fe3b141f4807b1c4601dc6f68d8f09d63aa402e81fb1dca06944018dc500724a8c0478a19125a1ff411287df02be298a440cd8f09d63aa40ff81fb1dca22046f6811100f2200c6e28039120922067378d8f034a13ac75481ff00ba07ec77288811c4601f4762867b17ca200c6e280392546461c50c87fb01da3a36084821a97cb07ec77281131b8a2f9445c48819cde363c0ff805d03f63b9444081131b8a0a346d5c0392546023c07787fa9103363c2758ea903fe01740fd8ee5034a200c6e280392546023c3fd90a101dd13ae0ff88811b1e00fc03b8ded00fe3b14275805d03f63b9404387fb22ba1f7478f8dab0cda4e326d5c1ff110201fc76280771bda13ac6c7803f00ba021c3fd915d0fba3c7c19d88d9137b07ec772871512363c22440c4eb03fe363c01f8881120b39bc6c78ec510aa3bea440ce6f1b1e00fc27581ff00ba07ec772837d06e601e403e8ded0546388c146808714861fec08980ef011e371242ac05d0cf61a6471180751bda472c45c44eb9b1e116477d42b3851a0c3c42a9179042d0a5e40687fe83ff002c0fd8ee502260acc78481fb1dca200c754863f09d63b149078f1f03fe00dc6c7845b052e457c2448562852f07ec77288031d52439446a8f9883ff0acc78481fb1dca13ac762920f1e3e19a41f888031d5218fc0d381a3035207fc06b8e55006a46e412e8e6f03da37b47238069052e012c440480380a612ac8c944eb85663c240fd8ee50ac612ac754844103f63b942b184ab1d5212241598f091b1e18fc01f84eb22bd158e1be836b034606a406c80dd00a209ea275c03f00ca4822159c00b03f63b94159910f1d8a044c8698ded09aa1c5478f42b383f63b946c7910f1d8a010c2658ea90886044c53f41fb900637b46c7805f03f6391c01e8dab010e0acc3fe87fb1d22444c8ae80131e4613ac76284c7230e1f7421286771e3e151479490011e5913ae0fd8d8f1b56158c6e282b3137a014c1f78e5504710ace0d485631b8a26f402981a306fa07ec1b5827b01be122472388031bda017c01e83ef1aba066c1b980870ffa1fec3ff91130212216c45189051d8a13ac72a8e6f05463f94437828d1e12181c10b82b30562119c10082b907120ec412f8adf036216a441181b49cab069c0d481ef00fe00d2482c1fb1c8e00f44018ded00be021c3fd915d098e24148c387dd084a39bc33b8f1f0a8a3ca47968323240526f60fd8e471d52193402584df0b16167425a88031bda158c6e281a30352363c22a805f010e241c3fe825d21ca037c0278e0525b63bea483c64d009622ce8ba9158910322048ac480383f6158c6e284df06fa0dac13d810d0de716740d1858b0352037406b8053096907ee2b18dc5034e06a40f680510de639bc4598803224200d475483f11d8a01c433d81fb1b1e00fc31841fb8ac637140d48051034e200c0f6803507e23b143798e6f06fa0dcc6f682a303f5200e40189bd1c45200e40186f302ba39544838dec9cab363c3798e6f10063b1433d805d1166158c6e281a501161fec084821b050a28de0868106937b200c76288b30de6) (ReplayFast.packedGroup 6 0x14ae3269290852703bc14986a901dd0a4e00e884481df002c0778293087645cc492829301de002c21d9173179a3a9215ac11303350a4e07792c5056a3a9401f85791cd6154c760852b0cf6018c04382931c7e1fea295d2c50af239ac03180ef056a3a9401f800b0a8e021c72187fd0cba09d410990e504820bbc1788e010a563c422a9d2c50af239ac03180ef056a3a9401f800b034606a42a9801d00f2151c6f480871c861ff43fd827521ca042406f886f091220422a9c3f1258a03bc0d381a90aa6390c309c1ed00a200d22a9c0ef0af24b147358063056a3a9401f80870ffa43943268547009e154c7004579a58a03bc15a8ea50af20fc472a804f00a23804721864d01163bdc3fe90e525b515e615a8ea5007e002c0d181a91d8201942bc8e4304ea014406f80d7091212b40438ee10ffa43948af810d0c0e37a426391868af3019415a8ea50a8e013c700864d00ca00fc04387fd21ca154e93f8ef68a8f0ad475284d38c9a00fc0d181a9010e241c3fe825d21ca49f406f42b58016069c0d181a907de014c259917301be464c12e82751c8600f42698e6b03de395401a8ec100ba01dc03d80871bd2387c3fe87fb222645748ac87dd115a192c7868f151cf20ad2269c03d00c6021c3fe87fb222604248ac86071172086c6f48285021e259c23a44cd8cb6474a23fc10d034a463a21ac66f0d2d10c684e8f98884b12b42598e9c857f16740d185930b1616640d49171057e3a62169c1a30352377c6ea82bf89660a5613a80de8527018c00e80370c6103be005804300ba03bc15f807700ea0b4c1498295084a36bc72f8e0f007219b404387fb22ba3fe4733442580860afc03b82d3001603bc149829500ea01743378425267e00e401d8db71b5210c46e38da71e9e0ffc31e8db31c7a372a212c04300ba021c3fd810920060a3c021807700ea316214ac04300ba37047358f0d0072492a149c295084a0a4c7604425889e1092169c00b0d5e010c15f807500ee03bc02e87110e1e10d423f8ed505a603e41498a8301de11d223fc043057e01dc015802d001618dc32e823c886b002c3888685086a3b046db8e5f1c2e3ae4768803908c2472c8ed4435886200e421a82931cd6387c45a8f14886b113c96344319b8236a46d78dcd089e22d2169c00b0e1e010c15f807500ee03bc02e8ed505a600e46e08da91b5e113c33683ff0c6a36ca169c04301de0afc03b807500161c3c76a82d31cd6387c34c8ef685a718a4005870f0d5e010c02e859306e6113c33680870676236438586970f7e18f43998f38857f03bc021805d00160afc1698ec11bc236dc047842525461fec407843101e20a4421a8ec8886310c421ac00b0e1e3b52212c461084a3ae2218cdb71bc2002c5e18eb911c2109621d845b035e3a62169c0ef00860174169844f0cda109403d84310072021c8c387fb0676457446c84351ba63fe46f34435808601ec00584c709aa10d470d87111c4910d6336805d001600ac4568ff9086a11fc3888efe88ff085473c866d00163a747748ef10d5e22dc9268eec886b19b448d44318cda113c6d4808b0ff645747fc8dbc884b113c021805d0016109401c8da51b5e08bc47e8dc70e2236ea212c043089e0174005859d0b26162c2cc80870ff604242128dd90c1644643878df6884b113c021805d010e1fec084866d089e461c263800b1fca4dfc3888e62883318fc8af42d3801637a46e082931e62382478642bf81de010c02e800b235e0a5404387fd22260afc7608579115638ca15fc04300ba46bc00580ef052a021c3fd915d057e19b48c382d321e607ea169c00b0e2243cc2188004857f010c11e822900f601748d7800b01de0a5404387fb22ba1ff4889802b1c8637046f48e1f1f0e4aac79888ad1d4a192c7868f15056b4944788429585263b046db84611d721c4490b4293889e113477b41fb9baa1f7472641bd89aa461a079c711001503be021807f047a010c03c807f00fa0174005824103f61c4413780ef01e637bc6f48dd9248e377a079c1bd0ff60cec08488d9052622ec0798f0c852739ac7398f991cb509be23281ae81df002c21d81af267e09bc077845b1cb6385445d884f067618b2077c26f267e370470f8e6b086a03ba137cde908b6377a0fdc04300fe09041b9807906fa0a8c03e805d022a07ec1378de908c23792137c26f08c2386c6dd8e6300722412137cdc11c3e39ac21a803901df023c07741fb80f201f403f805d03f6370470f8de91cd610d46d541fb80ba01fc03e807903fe07ec4b78a4704de37646f78da500721062137c1bd09921fec8418e7283ff379470d8dbb1cc606f401c808f1b6907ee015800b0d5e197401686870c6e01e403e807f00ba07ec6ec8dd31b4a19bc01c80870ff60cec08488d923b61a5c6fa863d0e6637ca0fdc05d037a1ffc42d800b0cba007441e800b0346164c2c581a5056a0f5c93281e2837b021c9518634835f12a488a41ada46205aa0cdc4ad2325058e6198b628017363c77d800b1d8a01940d68ea902c6391c02581ff0876164c2cc819b1c46159c04481ff001606b42398ec51d52058c723864d009610ec1b5858b0ffa1fec872915d23e610048068ff91e46146c79486730ca61ccc91e8f1f0eb61ee4873419b80163b1403281ad1d52058c723864d009607fc21d81911c0a49fc44390088017))))) (q (q (q (ReplayFast.packedGroup 6 0x35bc6b39281046a35da079c0ef000602346c1805d1ac6361c136800b098e111447e8d73046635bc0798d7b0d5245ca079cd871b06111420e85930b320fdc23782351aee4a046b381911ad6159c68340ef800602346c1805d1ac6361c136800b1b1611740778d7f08ea131c035866d22e6109c9298d7a81df000c6c3808d1b06362c22e805d1ac609b400581a303520fc40778e551ae60a3425f8fe51af6212c259885b01be097415840ef9b0e360c6c5845d04da00740298d7b08ee12fc87f8d72811b002c02e837d06e62174005871b01de07bc046800300ba358c6c3826d0016362c0798d93052219a40cd8d7f07e23954266804f1af60a0c6b3419b834e06a420e844b09aa25fc625803500a611ca077c00300ba358c6c3800b1ae601a40778d7f0336362c225822f0e22364a0cdc71b001503be6b9826d099a1c446bd8d9301de1c6c6c540ef8c7e115c467408d800609b4005801d05690176001826d0016017400e808d021e066a046c00300ba01e46bf8d8700ee35cc0058d83088a2144766405d800609b40d2918f000604341364037809619348ac402d8dc20362001c00b01de00dc001802d1d7a06f44a1402d800600dc077800b06fa0dcc1f88e55005a010c03e807905461c344b78321022a291c046805d1dd2117c77f405d822a0dcc1be82a3008601741bc860b109e0cec0fd8333147e07fc2648e1b061e3a220ffcdd3061e37720fdc04300ba08dc8d78082811b398c6ec84c91ce500b6001843b001645cc759800b006e0ad2001c00b01de1c6c001803701de069401681fb011a08cc719803d07b23b240ff8e9909a6017402f88031bc107fe0f7800b034e068c0d483ef096600d406f805d00ee09740438de10ffe0a44960408d800607ec0168037001603bc0d181a91cbe018c0ff81f504ea0afc11b80df007e3a1424480870ffa1fec872810907fa457c046851b0c92252a0ffc1fb0006397c031800b01de38cc01e80870ff6042415941fb805a07fc23f83f1006e39540fd806300be37620fdc3f1006e39540d481a703fe00d40f6802d01de002c8fd870d03f507fe01680ef001647ec1f880371caa068c0d4805d00fa01e4386896f03f609d411b80df091207fc01f80870ffa1fec872810922be181c38c821b1cf907fe70a8e5b1d5a3a0433a83fe83f707fc0fd8e9d1abe00fc8e541ff834606a47268ead007a241c043825d0ffa037c87292b283f7068c0d481fb04ba037c24481ff0c16212c42788a3067613a404384c9007e377a0ffce2b1cb600f490492b083f7229471589071cb500b60018037001603bc328837d06e6010c01681ff03f60a5472a8079252e0a4c15181150e1a25bc8838a471492369214ac0370006010c0ff805d001603bc6db8039010e1fec084829500ee397c159c60b11990a561be83731bc204543868ec917fe0aa492f4293806e000c02181ff03f60174016800b01de19441be83731caa01f403c92970546045499f80870ffa08dc1498daf1b5236941598db285270de41b98333034a0a4c72d8e0f1bb20f9c247808f1266286c83a8a6485270b4c1498e15052a374a169ce811bba0a562478d9e85270dcc1bc833f061e0acc1998ddf091e29920ffc05d005a3ae46dd8e5500fa01e401c8e631c3607fc6f282b31d1107ee2448043005a00dc00580ef06fa0dcc14981fb1caa01e4151811514861c344b741fb8086017400180ef03f6002a149d15b0912010c02e800301de002c23381fb9b6e00e404387fb0ffe0424451870d00ba3b2430584e91cbe01dc5ff400381de000c0fd803900161c646e74003801603bc01b81fb052600f401f8003052a001471784b32326043416984c7244a26e214ac00b01de00dc0fd803f034606a413a823301be035c25984251cb623f40868dde852700f401f81a3035206f499f8e2f095a0a520fdc065006e03bc00581a303520a4c1ec846b037a12b40cd810f01be097413a80870ff645740fd89071bbe1f74756446b87b20a4c032841d006e03bc23582330a56021c3fd915d03f6151c4da8bff0fba3ba22a3c065010e1ff4872800b034606a48c3869b0ce6097406f848909664ac4756452b834a01dc401446b86fa0dcc0d282a5146e11ac20e9187136a2ffc2bc8e62885300b48c14293801603bc3868065010e1fec0848043001603bc295829300f610a433987191e6910a603280870ff645748c384290a8e38942a68efe8a8f13546e9854d1bcd14ae03280870ff64574084804300ee01d423584290a56182c707854d1ccd14ae021807700ea3132235c6730cf639ca190c00b0e3603ba149c41d26fe25bc19041bd88d6189201bc01d008601440278053006e03bc0058293037a0f642a98635046a151c0328811107a2104044852b0ff645740fd48419d5a4a546ef483d803a010c02780371c0e4a546e848119d264a546ee452ba2ea14aa2a3ce991bfe38cc2a38e84900704348c7469b8ffa1fec889915d084e181c33991591c9918d600e847f008518c626292be87b303bc386800a837b18c4149800b01de1c3400e804300a6396c72f8443006e39cc1ec8673037a3762318c293001603bc2a9871b0e1a085401b801d07b215e46f08de510a237ba2bcc063042a021c3fd810922ba182c6af923b1d91154e00e804300a61c6c2a9844308aa3ae22a9ce9908923a722a3c64d0d35) (ReplayFast.packedGroup 6 0x3cb636f897e9e1319f478446c984060e841aa81490d913cae85b83da857f080c1aa82be9e5305ec98b42ed86ee0bb413d4f238f260ffc07085eb0d0a3a42768c3a1041e3b42735c76702ba39aa78fc6ed263d3c661cc90a49e2b078c715c3a11c55399e1e185e11cce4c7a776c3c31dd938e61cc8e389e230b0c1994ef181523bc271ec3990b6a38f2016c02d04f13c3635086369e1319fc3e14f038cfe1e1277fc5db078618d40b28e669df70bac1c14ef582620662778c7f3056938be1cc8e2e9ddb093c15190d101c61bb476a8d9a9dd30f1c772c7cd07c93b56849931e9d330f4c74c45298a521e7a4dac6db13693b4606782789b1f170c6c74ecd8b6212443d04ec98b7e4c02762c8f50e95231e2f583d5118d3b061c6879e9d7b1dfc3e146c99d7a0bf2363c7671079182636486090d8d3af636f83209d731b349534eb382a20c0a756c7670dda1eda754c20304f93a7638491389d331c243838dd49d271b8413e4e91a162450a746c20905f93a2610483029bcf0f4c38482a50d1a364a463c8c71bce364a742c757147d3a0610f83d89cfb053417e47ad8dba1eb273cc5dd259139ce6b589209cdf05f4216856a9cd720f4733d093038d398e41e9013038d397e2c285950979396e0e581989cab05441628e169c9b07cc6ec4e478e0a0382712c3b71c49390e98f91051b3538fe84c92f09c7b1e8486582b49c73426441285b5056a1e8405486bd251138ce2c193069c5f426441283a10b6a204415a87a106ee4b3a715c1491ba1389648589171c4715e46b54e1f82ea476270dc6930481374606a8dd09c2f05bc97b4e158a1a46f2707c0a9225138260d382c5214d38062da83991c0206ca6efc0ff1bbd381e107814d060538160a9934e9c03432c84f4dff89de49026fdc20f232937de3ad83009aef1aa46bb4df5880a12e26f9c3a3235137be84b81c89bdb4b2c1214de987420ddc1758278918f0cc4463807704d9379e94d88c700f607326f2c37706d20df46e34de186ee0da417f4ddf81fa00d26eec2c70e7d376616280349bab0e8485390c5058e18da6e9c5bf080a2f0c29c4dd18b8e06fa6e6c0a3013612da6bfc77d1afd372e02984769b8f431493383829b8b0ed41d88b809b6b0ecc6da4dbb840608f26dac3b1186936ce1638382860b188c30f878885030a041824daf8706431412986369b5701ec4634da9842209f26d3c05308351ce639c86369b4b101425a425b8142096a6cfc20f04f9364e2f583d50f85363e0ab81be9aff1ddc31b4d77843e09026b9c253254d35be1d890b89ad71fd41ed4d678e0a358e35487249abf176c0e44d5d876a072262bc5c718ad341e1d380d504fd316638392a698af0e9c06a8197037d31361d380d52185312e1e683829867080c19082fc9863094c35d4bff8d5226e25f2c1650bb6071a5e6c3a104060c841824bc38b2a12d2524c20b048528fe202853e946f082c31b428186ee0a024dec2c324e126e61018242936b0e84108897f849e09ea4bac6ff0e0618da4b3c5c726a122563c8913c8953171425444ad878e12b2034c0691129252e1c6936c92870e5482d4933889a4e1a423c44d108d1bee22386fa925b19b4949492588a645120a1c0570285241626f8bfe91c70f3c99048e18a1a4cc2468c5c526a9233e2f092de919b0e8c977485f87424bb2403c3ed100d214e1f688528ff30fb43fc450b87da217a0d0c3ed0a1502660d080988fd707ac3f542c183d60b02126c1e9049921761ca885c907b178441e4635877a18d215ac399056922fe02592b0917716b498748ad88b247ca443c68725a501be03788ac845f1974117419b8cbe066a441c3f11ca91f4e1cf87d2886f01fc21b488180b24642254c7930952127c8bb90e690df0f0c84a89190bc220f40e3876702ba15a242ec5b326f921562d983db216e4df2428d11522e609e20aac155037d212e2f0890b212a24640e4884185224c7a41ec3c30f6520461cc85b5104a42640d992e9213d1ffe1d281510eae0c0234dc21f235918d62ec90848c4b17941e787be8c2716e427986048af3178484a8919038e0c4c3d945538ba617d22a3c52b0c6e1e5c16390a68a57088c38190d08a4f173c2d485f489a736fc6de859e899b0dc41b2827a897f023c0208882895b42fc1f2447f8bea11ae89d87b2884b0f2c7f143ff8bd60f543df43fd88f616ac2c043d982ee0f34199432186ee0d9c101827a85a70a94154809b25cd0afe1d092b925d90ad62da81b485670dc41b286e104fd0a5637487ac85270f4c38287bc84db0f548eb422f80a209d410941ff894612bc2cf41fb8cb22c820dec03f271d066e02b926082c7069c0d4861281e7007488540ef880a11da046c075031d017603a810a8007002c1be8373000609b46c3805d1ac602346c180ef01e635fc8fd8d7b08a2066c6b982a3051a06f40b18c4a837b13244714163800601746b1819b1ae60a341b9837d054603cc6bf83f101de002c0d38379035206940fd81bd03da08dc01a807d085a35ac1998162837b000c0798d7f01de09b400591fb06e601741be819b0546358c6b9828d037a065c11c41bd9af6361c2c58599037907ee6b18d73051a0dcc1be82a304da47ec6bd8d870b16166402781bd9ace14ec2938c568337000c6c3808d1b0603bc136800b01e635fc8fd8d7b08a20fc472a8233009e)) (q (ReplayFast.packedGroup 6 0xe5442a4e078dbe4412176c3a1041e381c17682fca78b0e2c0da53c1a78240dc2219052a78707c413d444188823d929e0c44f08b640929dfd2af0971402680491a6a507145494153bd867e0662545c5a50b462a2a9ddc26900094ee60bf8f10a76f09a41338fb0a76b4e0c39253b38ca6195c17f53b1a6a229c29d0d3a115054ebe32a922699df169c2d18ceea75b1dc46794a3d947a293c1578a7aa75716a42d285a3164d0a0602c8280a7532ec42b88bb485db0e841764d539aa615c46a553a7874a4d6c3d7447f8ba611fa880c62322014e960d187d7234617242cf53a38a7614f43ac841694234e8c508538b83da4e2a9d1c9f710ba286a9d0c4e715194e7e104805aa3bf15cc8ef539d97162d4442e8ab2a737032401a524f858a493a941c2c525054e663ac82fea72f169c2d485a5165d46063a89180a72b0dbc8c053938b4e16945474daf874236ba9c8c5130eea15a259ec5a70b52168c59e538f99b22fd442e8b16a71b329c5f28cf2a71707bc11c5387904a21729c2d04920c2113c7b653838cb6104a6d3c65b1b4d4e061e7877724f14dfe0a6805aa6fb0e2c1c4838d15ad20be41781c6a69317549a481c69bdf0ed46f753738cbe1d6a140c3a100a6015c14053719426285a976d2ed19e54db6162813f025d4da60bc8566a6ab01d403b8f10a6a329141578a30a69f169c2d28cda9bb343146ec8382a69721dc2fb533fa6e22a6a995c075033125ae101896aa64342642bf4a1394220abc509530f8baa0ed4980c5f7105e0722978cced0aea333a977cc0103914bb62b88ceca5d317541da934aa5cf0c043998df7989637da721c919212a093c1e58e42a5bf45dc8ff8be4a5b700a400e815a97770edc1da8bba8203069408081cca52317048a387aa85c704e4171917695270e644129099056a2a4c0549290a5b3463c0df431d87060c7415152cf829606fa964c22704814b1e330875c91c3170c470432b8cc21d8a080c12907050236080808c82530cac09451f3803e47ca961c01f003a040a858c5e70f810406017802902011ce685887390b3d1e2e3c587bea583179c995412982524aea95fc355041208e295dc73b059d2afe0ce819f157d47460b891d09ba30e9c6e852b7832a47820aac5c3074e033c0aa52b38bd247828c9c3cb23250b9e15c82e6a5630e343d043198a26167a143c28706312436345890ca3e30eec1e18cc29a0f1b846834e6b8c5247c243ec3cb043e0f0c2f0869b1cd60cd214ac3a905290c6e15c83b122d621f418d52ad87520e0a1ecc21f069e0f628c1d145106142968c190a4a557081c13e52a38d4a3c32173c39105ce45da94fc0a3090d4a561ea8795034a431494a90e6a52f00bc0148104a4030e7490052958da63c8a949d1b10a794a4635e827ca5031cdc3ae527f8efe478293ec0d304f149ee39e8515059d46461e3839d232148b667a922d198149e6165833485cb0ae41725273843e49c61e590d0a1070edc84152678a2e1cfa92fc2b924bd498692187b4a2334464660525f86824da292ec797059a0e0a0b6c02f004203620b4d0951232390a006c16d001a05a2929c7670ad549468bb90cb1175490e1cc9242a48f08141215243923a248491ed1451ad548ee0f681ef04750b9e09c82e6a46b0b2419b42d99216208c1c890a505b2427a918c6dd0f4d48b61a08c9684cb09940d8522586d2416a90bc4ef24171aa439552098e661e12901c3c724030d5c1f251fd86ae3b9275ec3cf1d7947ee340863681df1aa4077518b8e82462a8f9c01d0209062e1e6818aa3b70f0c2f08541038e038c0ae91d7a3ae10928ecc2a5069e475e1bb869aa28b0e648a251d185921a6a8e5c5110a1e0b3a8e4c0e3084946f610f92352672072c21251af84560a8a8d5c2c9070546a682d90c2a327425448c8df306ee390a8c8c24f219224744188e42a31707d41724df589de37d28c3d08b0b2a45328c1c2e1213d45de1c885af027206ca488c5b5027224428bac87b22d70ec41ed50c9873216d441290992191390e1e18e4297cb0eec5f2515b8c3e1d72864c2b521921e828a8c82503650b8e413886505c545164129099214a0b7c84f513d8ca61d7289dc2450361436e1e383e485cf436c173511f80a2013c17e511b8f8a391a88cc7711a9d3fee7fd88789d030d54740510f804e007406d4e7d841239f22bcc3bd0af2208a883c5e10786071a882c3a50eae17043d74d9b878615e22a0c3c31b3512f62df84bd0b2a150287fc42b08e9438626487b4a1a7095406091cea17f195c3298302a1471bb407182a6a14318bc3138788a12f1434845c40521ed421603d82a6a10739cc3da508183e207bc15250758bce1f0a82dc2a9054a01dc8c7502184460a9a809c79923f9061e28685bf080a14e20c0c187030200d2740c2c31d010c561de85e1107a0c540e34db38f2e36ca804c04f00a20c0a746c5bf223d38162e383a31c09398e39990cd0eb5274628a859e82a70e8c0a98e8c939f273c4e880349be717841e190951232398a625c2fd0cc20c0251bc2c31895055e0ab8df306060b1c51b5003906e0d8a3dbc91f0f6d40062e286dd0f5d3fee48c883c9d1305347444ff58d5209027f1c05323693eee2f481cc9f0f428c84f4f398b7e12d20c5c5e90316073279ac68b0f093b961e48ee484b7096c1c14eb98dfa3ae2798c2032681) (q (ReplayFast.packedGroup 6 0x19ec3fe421d8f1a0c3c11b8d8d1cda018c10e8f0f0c16213c452833b04ba021c01f803b1d4e380c315c2ef1101087618782371dc61e3473688fd043a1a1c8368a0308ed087611b8ec30c56280c4cf821d1e2d18ae11b8ec31b1a07b431586851e2e22d4710821d00b219ec4238ef88cf701d401c803b1b864694701421d9d8619ec6c680630f2a3a9c238803f24221fec68d810922ba08743b8917e91fb39b43cc837f06ea1e541518deb0e1623f4540c6871d851e3618782371b1a1e3475384591df11e3618782371cda36345408ec30f1a36f61aa8880950308dc6c68999889a3be23fece6d00c6492c787478d94061a1c787825d12bd0c3e12086a1061d195e9998cce861f07b432b899b13321ff418787990f2e280c31b878d1d3600fc54084551d761c7c76c4a818f2e1e545408e611da64614427833b24211e363c684430d52271a540c78302fe1e12487c90f22fd1e363cb87951cba19ec5408eb10f061e142a283090f1a46248fb8bc8950339748c2884f1126403475149999c361ff40f68d8d0cae1a845018d7d07ee266c6c08d750f321e5c31b89991b3a1e344cfc67b00e21e5c3ca87831fee1e124cccd7506ea0dec3b38311066a267c3548998933f360421e8d850e3e368a4cdc7990f2e0fc48fd49798d0209023fec7fd1d06280c70d86a11d1d1ff61208d790ffa3a1c22181ed0cae1a8472c879906fe1e5c1ba863713360a9474a828f12f1266e3898e9692f31aa44bc47fd8f321e5c0f683f11c363a3c32b91fa8d333afc7518f010d0e280a2b7c7fd1df24394456430f84821a8418743f59d6e110c6d1430f83da0dec1ba83330482195c1fa87990f2e280c31b83f106f60dd4199830f1af239647098e8b1d0e1a64741430f8b22165c1f8856f061e38447308e691cf6152c189899a861f0fc43c6830f1c4e387490e8e18861f0c3c4cf4699807e1a623c6c78d1b123afc2218ea28f1b1e346be844d1d351e3621f84591b010fd63cc87970b221e5433f878d07ea18da53fca7f1d46114c76f4a7f88ae117474f4a6f89e6468c3914a438f321e54343870a945f1a143854a038f321e5c0f683ef0cc618da498c6430a4a12341fd489ba3ea493479247d38fa6378c6ed8f4f1be11f4e8ae81091fca39d43ee8e608e5b18fc31e8eae89db4abc27692ca836f06dc27d84f301ba1c5c7a0449b84d245621f9c2691f3506de7c784fb09e6037438a871109ee137c1f9849b0fa603745178a7f14fa280c23d8395047a44540de85b3092e3e8c44d872d105a00ec0db47d389e613ec38b871501ba3ee224dc44f285d0fce27d84f301ba1c5427b849b0fa61a1c90791c7004e00742f183f31486370c6e08fb308b224c47d04a4388b6118c2f18f9f1b7e36f4498c415082e4014497c65f28191f4e7d484631f4d126e7c784fb09e6037438a87110e2e13dc26f892f126228bc53f8a7d140611ec24d86c3150a16ec87387d30f4e0d941b483a514de29541578a43047a1bfc38182a321da451c8368f9102722a0224dc5b30936226c416885c9f1f13ec27980dd0e2e13dc8f18fad09ee13cc27d87170e221c5406e8fb9089e43cc5178a7d1f4a08c47ce872d0d8600fc01d8a851f2a3e3c2dd86f90f4d3e9612191151f7a1cb401f8fa4a85f11347d946498a4a19243a5542d887a123432284270002457a3dbc5e10782452437a88370f6d50ae2a9849d22d550a627a86e10e4d3a663ca8e98a84f21ec43f9425904a426443b942391d6427aa0dc26911655066a0c941b1ed550861bc83730665507e2af92dc811b04440e5808ca83b5074a0f9057089241a2a0fc44d08be4142a0ecf7d1eea11147b5541ba056116482b5419a8323df4221903ca83310fc2268f60a82f09ac05a521b807a021a8bfc67b22fd100e24a80450806486a47ac8f5040139ce7399310a697174c9a59310a82b16542c38538a827178c97554118b1a1812235c5d308d5503e2df8538a81b16dc84d540b9e3247fc0e352a985860d2c95454098b52282aa03c6dd0f8a1e9aa02c39f0fa21eb2a01c3d30f79500634091c6a54f1b4495353ff8dc61d4c3d753fd81da13629fdc39103653a160a88e84a663170c9984d77869e35da499c03d12652fde1c58bf6a3a30d3c8e84e8986aa3a2270bc1411c2d316612b8c589cf30f0473c5267859a499a443c07d110d30be1be80030d7a0dac13f42d3a1020b4a594cb290ae22c9a1dec3bd185d3cae1c58f2aa4bb069c92e484b8766212a97cc5d325f217d261cc3b707660ec461c53f9a7824e149fbcf5908a63dda9fac2ff0df20bf29f9c3970f3d4fc61ca81b4a7df0d9419b4bf7872a2fda9f6c027003a037a795cf2b03694a0e09f9282a7d7174c2ea8a24a123432c2bf481190220ad41bb9090a2c30ed48b053e98f221fba9f3c8c30bed4f96013801d01ad4f8e41785f6a7c31a3c31b53df8a7a14ec3ac8053082d369e2598da6a7bb096435d4281850210529edd3c108833d642208f76a7b316542c3853ca7af0e540d953d5874a1eba9e9ca3d27a6174c9a5d34b123d11ae23585f6a5f34be446053d3947a4f462e99310a79f0dbc1b282fea78707b49e14dfb874209ec6fd827ea79b17243d753cb876e22529e4d1150a7d2fde1cc8bf69b1f0e8c6c752b981b2083c95c911ea49f14449275181858e46029e3c45b205928de0d28a3690ab) (ReplayFast.packedGroup 6 0x3b2c799854b1e01059e2b38786824719bc178408d9262439446a91f4810b479c86a915280d701ac263908680f71e5c3ca80718d1a0c8c3c2406f80de36142228d8880df11242268ede808b45946c2844f1d75005647888f30fb6203400a80b48077114477c40078076001c21d91e3000e01bc01d82331b023b0c2318ebe800f01c401d823300de01ec76180451d76001c04284311d95021638b8ed880f700ec119800703da021c3308071258a00fc7898ef91c1a479a038c07b000e00ec119807080f7001c037803b046607b4331807a808b001c037803b046607b4022866100f7021c9628ec2808b00ec11980450d1e280c26f868f00fe46da022c07b0d7a0114003806f007608cc0918ec280f70114003806f007607b403d808d0cc6021c0428ece811b01ec0228007011a1974091d09d1135023603d8045000e01bc01d87990f2607b40438ecf1d36493401f892511aa36e48729157091215bc76340878f321e5c1f893e080f701bc01d82330f321e5c0f68ec31e160fc43478086808b001c037803b04661e643cb81ed0cce280c022807b1d863c2c1f880878cba18da03dd2c5000d01160228071a58a3a9a022c607007e1234706915e800f01bc01d823104661e643cb81ed1b1a36041f8868f140618dc31c865d0cc2081c1068d911af2366434e88d7116221b446a90e51afa0f9c03f868f1b1224c429291e71b0a0fec00380450912124c6b0807b1b2a19a4038407b8e2e368a038cd850f2a1bb4355920d0e5e01c487e8309068a0f5c2bd811327a501c61bf837505524ca48d3406f807608cc3cc87970b22165c20e806f1b1a19b40388d890d3a234c8ae8ff91ada01ec6be83ef0cc6280c8bd8223044e1a346ca85650fba48e46b2407b80de00ec1198d8d0cda36241418d6900aa021c6c280710d3a234c8ae8ff91ada01ec0f68da30e3a36446c48d8d0cda1a74469915d1ff235b41418d690246361420e83f708e618fc38b8d950fba100c6b28d610136271c01a4087807608cc0378d8d0c7e01c4336892d124a23544698d6121ca45740468d9501ea50b4043865d1b2103d634487990f2a131c38582a11ac9021e33687990f26421ca1680011b22021c20c408d807608cc0378d8d0c7e24b4469915d11aa439433689251ac201c43cc8793098a1beca1680011b221a6420c408784ea0232038c03b046601bc6c6844b1b1101be01d8233010e26640b38087007608cc0388a030d1a3c5c3cc879707de198c8bd8f0f044e088c3338bc90fba01bc2a28deb24723882038c065010e00ec1198ea7007e022403287fb22ba01c478b867700de109c710807b01ea3c3c3ee84c51bd63b8c78e871d1e16191420181cb1006370a07ac7990f2a1a2438582a11bd6131c77187171e3901c63cc87970f2a1a3403887850a8a087c5e486730e163c3a046c4890dd5021e22792a10d39021684e924c80e31e5c3ca868d0f0500ee03880851aea00ec72e830f010e06f473040879cd20fc422d87990b360e042c8858903da021c73d890d0cc239dc07a88ac810f116c31f803f0f2e1e4c3358871050623546fe90e505de1ff48f3851b065639da01dc0711aea0c3c042823706fe0db43318a030076398434380871cca09bc23291d3222a09fc440835114dd021e2308a030d0e445c73a403b940601640388d75061e021411b841d00ca113c734803b08ea399444884c51cea1a1473d91ed201900ee038830f010a35d4734844f083a280c333837f06ea021c01c803b1b6237f4255819b1cee18f445e88d322ba2f248068ff90a8a39ec7088685064a0a9404687d2810f01c40428d751cd2113c0328a03108e021c73d833b0d0a236489a8e7480e302143378217061e086c469810904320c248ae88d5103a366431e8d8900e236040f3843b08ae11746be8d85035e18aa0f3cd9906121a546ce872f07e2362487281e70f321e5c2c487930b2e07b433d8a030c6e35f429c865d07ce14946c8920d1a921afc1fd467b86121a546ce837f06ea1a1c1528d950cf60a3c2158c4e8d2b1e5c3ca8f3480e31e54038844b1c7645fc90c8d9c8cf70dfc1ba8795054a36541478c690ee2317a10cc21923120a141478d811486365210dc0850d3a085c10d8d7d010a19bc21d86950c7636440d78d8508ba362210dc0850cde18fc34a4217810a086c08488d3042e113c34e8084842f086c08488d3010a19bc18787970f261cb410b86950cf6118434e472d903a1cb43c6481d8f2e1e4c10b47fd8c7e116c902478d8cde1a52315c66306fe0db42c48597255e134429e827f0c551a66244865d0adf09d4375421b80c6021410d846308b6113c2b7467b8c7618f47928eef04de3b3a2b7c60b0d31135603c810485e31a5c10ec81d2421086e9628084842f0bc49634085861e08dc0f68d8d1cda1e34042821d07de016450186670d0e1a147618f17116a388410d884f117237ac33d82168437224c26a421780c61e643ca82171e2e19e410d82850e161a1c761916909ab403477c42178f321e5c3ca8685218e1c2c1848216843b0c3c11b8ea70f1a36341aa803f1cda018c3cb8793258e3c4c2b78088842f0a1410b4085843a1e3418782371b1a39b40318f0f0c16213c19d808521563a9a042ce6d00c63c3c305884f067602146e18051112619d40f683ef0cc6474c77c8ec3229e13547fc8deb1c42)))) (q (q (ReplayFast.packedGroup 6 0x9ec0378e451dc609a4246803b17f5012653f8645000e06bc002848d000e1e4c34b90d711aa01248728df907f60bcc28d875e835f191402582692711042600387931dce392c785804b0c9a114c08481af1236235487291130432080428d82d10ebd06be335866f002201ec7384109868a3c2c00387990f2e199479281090cce19bc31b81ef1ce104260038e4b0096021477e406f846a01ba044d1e31d3501be009806f0e261c7c003837f06da0dd438c82a504f602246ca8f011dd6079c22f896502110226003821d035e39047348d8901123bf210ec007000a399410e8ee6835f001c0d78d751ae2364410ec28f04d2257408441af800e117c0d78e711c960a3c33a8063253a486a0d7c109000e25944bb8269051e38b2084c6a513350226134895e80df004c3898013011204241bf8375054a0d142cb85910aca1e643cb87950e3e1a84352806f0c6e27044e589bb12ee1bd40d741e7800e393c1348f20821339840038e351b0200f403187191d8e191c13491591076042430587131d9502262c885971c26465c0f340138026022476c8da3089a3c1a0f3c7970f2a064e33f87828027064c78e801303ce0d140c98f1d0f321e5c10e8f370cfa1a944e18636843b0d14376821503263c743cc837f0f2e0dd4152828f12ee4a8a0f3c2351cfd064e0448ed90b22165c783844b043a022476c8f070896004c3ca807b1cfe064c3c38309064a079c487419381123b64783844b0cda15140c9917e843b3cf42b28e108327001c72b889311b2484a044cf0701123cf42c8837506f6165c10e8eb7032638a42b4854f086e39fc19e8317195611646d14193843a022479e8193256a3c720c9ceb7002619ac14181931c15087616e86811e3a0bc404482dd0d1e1a0473f821d1b450b760448f3d05ba3c740038e570c820c4443888d52226368c01e88ab043a39fc0f780870cb6359210ec0071cae3cf478e864110e200f410e431185ba3c74178c4631b450b763cc87970caa10a488540898026022478e834f1c2502266d18f07245638a40038e57007a118c030808906762364320843523c639fa009c013004b001c12140139d2e001c72b8da306da0dec78383231e7a004c79d82ff05ba1cbc641898f10d20bc42268e7f1d6e3b6432a808680270d141918f3d1b463c1c0038e57007a1e643cb8653002618dc4cd86831db2009473f401386463cf46d18e971e0e004c0038e5703de39fc1888869132e0b6c22c8e0b0df23ada191ce130027368c0098f1d066a07bc1fa8ed9010e001c72b8e97007a0c2446d8f3b0cbe3adc22d86591e5e10dc0bf8e2900c20c8a009c33503de0fd476c80871d2e001c72b8da3007a194c32a8f3b1d6e004c421888b115a3c1a1fac345066a07bc74b80071cae1e641bf879706da0dec4998f1d0d0618dc32986550ca24ecc79d83f51e5e09ec16e826917ad24ce0038e5721e6368a19ac309000e395c6d1837506f639fc19a833324563b648c4884f067624cc7834e138f2e1e547814e118a963452706c50d0a71271e1a283cb049e0b0c8548e09035230bc88f803526aa46ba32ec37706d20bf2062c345017a4e6a05cc345018a02e224ac3450cba2c82021c34502c6010a247c48f092a3ebc2468f9e892b124424a902c891f418c7da848f2071109e8bb8b58868b109c1a289c69c070e1c1a0942a9bfb39e484991489be30d2c947493f867e464a213c427127d37ae16081b0893b16a42a9849d1b7d1ff684a89190bf61ff49884de38dea4be26edd2e905224be26dfc38b092536c61e787c09b3b179c9754347878a0d1a6bcc3c721a135b60658278868f0d1c9524d69800e390471885251ca135961348f2e97931fb43d04a6f800e4eea498c37f1261290e2f784fc940718fc02590d6933f038c4ccc0a9022924c6003827a924b0e5413581b4921b001c1bf836d04f522461e9889091fb038c26f930e91eb12741ed48f389c617da478c47b24d923b61cd83531dc922f6382934691731aa412148b587521b7c3d448b387524b92458c14b1ba122962e0889b8fa21b7c99248918e0a0aa2436c7d11151211e1d581be903b170429d43218642217a409d0b7036520361db847e8ffb057492947fb8d86250a3eec8c3213222ea3e9c15d0bf50ff641683fc8f8f16ec2f287c70c091e362f185668e5b0f1c8b146ab91da204c078449b8c8e126a220c5bb07e3178c30243ef84ce3ed21a2c3ef07e2110433b83450e3e506233bd3c1089a118c22c902688830d14355871f0cee1102355c3ef07e2506234cc5e70b3d19de1f883ef0cee18ae21f844b1eb50d161a2862a88830fc41f784408cf706442b346779eaa19ce22b8f668c570fc41f7862b1eb23d9421e8f6c8c570fc41f7862b07e20fbc8168443209119262ea83bb27c50d161a283f107de18f47aa84451ead18f6228843f1ec518ae22a844920490d1622c83448807100c78c460785860e84985457ba12221722b7c34b2771131e0f481eb0fdd109e27c842689270edc1ed442787de0fc44c444198bd24da2201d0cb182510063a081311c010e060548e3c868b0fc41f7845f089a408a195c5951e710c8e323941a861f1c6c13e42f18c96012c47a864885df019401e88b284df1d5c95442278cb21e8c8d9421b8a764bf429e42198096100210bc68b116d079e2a68e28837b0e6485c8c12835f) (q (ReplayFast.packedGroup 6 0x24ea07dc0fb054500b61ce802303e207b4018802d2785200e1a08a9322e91fb643d8dbe8fd30ed41db895a8fb70ae448847638ec61f6c7ed84551fad1f6e22184491fb11d8e7a38f45087a3d223a5c5bb0c2613cc36e93068e8b442c2b546fb8baa17842ef8d3c8d970d9419946ab8d961aac3e085830b1e439c1b486ba8d570d941b890e70d3b161c35d469785de44c2344c77b0be50b9e1a082e68cdf081411c43e58e0a1f0a1bcc7572509058e10f9126809f058c1cd8379009e4c2a0b1c66f078e3824127839b218a36cc3448163211e084402881e705a5058e1e3839b07ca013c34482750606093c6d98659043a1c3c0b181d310050876154821d05451a2612790b485d728742718a1a82c7467403b8d78809f093c337839b078e013c6f48c2f0705013e33783c71c12093c1cd83e5009e0b4c38983c7049e1a24847839b0cde0bac1c181630d3a013c70482d307ca1c5c34b469d80f201fc1514697849e1a24847839b078e19bc17583830b161a5c2ce84b50422013c23a8151244d1a5e1e3824f0d12423c1cd866f05d60e0c0d481b903ba4ae231ec67727f218f434ac62b1ea91a261e3866f049e0e6c0278e0905a61c3c1f2467585524204192466f87360dec00382fd05fe1e5c3c981510eb64ecc524466d804e007406c466b9802071a334c2c3262d199e161834b060119963c785ad10c116462c888228c9b095c95346478ca643aa322c5cf091919063bd8775010918fe2d485528c771ba462646378ba6168c3f688ba892b093c87c82a32186125413c46318d561bda305c38b102636fa2f9c5e70f75166e41290991e3242b43cf4591a12a45222c4d3fd2291151e3ab909a8a4b1a1487386af010d07ee0fd86af0e9a1baa25fc07908650b0635786870109020e02f80390105047e08f830b0582206c0b5448d8b4617d2236cf19097e0ad2229c5e3240d10d62ea882f0be510c60298da70836197c3d7409f8d62027c2434345868a36ba214c345274d0fee1a28e4c87eb0d146ec433d868a4a420c0c34503010cd61a28e1e82af0d140ab4325868a377a191c3451d310c461a28dd485e70d146e342f1868a3792177c3451afd0b761a2931485a70d141694283868a151a0b1c34502c508761a28b2083f70d140fd4219868a4c4a0f3c34512e9060e1a28182829f0d140a741e5868a4d720d7c34508d9059e1a2931882470d149ad4109868a4c2207ac345231902361a2917a81130d148a34087868a450a042c3450c6d00d61a2803480f7442c3138486802b00543a5406f8b4e174c5e4406b8fea018e1a0916a809716443ca85970d2a059a024c7970b121e4c2cb875d0ebe197c29d40458ebe46c429d401397ba2bcc0598c86800300040094025868a4e2c951400180021a941a287990f2e4e2c7864013804a0006000801307c6180c8d1403ba64221ea01bc5b51e55000601b806f0026001c024804b007600040028e451c9635c471a84610c7624b439288d3047a4574035807b1bad00060038063008a190411e869d11aa234c889915d1156000401e8d851b021bec84380f51b29018e7718f0b1b1a3b0c323844905dd00ee025803b0f321e4c32d91730dd61c3c0318ee31b1a370c76188491e1d018e1a28063000e1e5c3ca804512ca301c5fe9319047a199c1119213178e235437a9113259a3722031c0070109012e003804b22e61c3c0318085800a35c471a8dad1092393a031c2671b8635848798db88097001c0258063010a392c78590f31d8d0216031800704d2391471a84610c764274496407b8f321e5434482a10e15018e0038d7104d23642024c06f0091012e5378ee68093001c01fd1e3047900ee003837f06da09e48b98930806f01bc00380371c8a3b8c753864d007609746c68455120e0bbc0318ec323c639b201dc06f006e3a9c771803b00de00dc75383e7000e3914326804b1dc6012400987990f2e16243c985971df21c3c787803f0dd6122445f88851112223445187e904020b443ae8f130a7214941a282d1000e39140f287990f2e1e4c3ca89bf0ec6343c68886371e261d1433387db0dde13a201fc06f1df216242cb865926de3c4c2928d0c806f012400980070f321e4c01b80051d3e012c3878eeb0cd200fc53f8a0309121bac32c8eef010a3b7a01fc007000a3a7c025825d1156444c46a8a7f1f3100de009804900f6114c01f80370e1e365201bc0071ae2012c3cc87930cd23e6450188d50912444c01b825d0dd619646cc80851b1100fe009806f009201ec04481ef08a618fc003859b0b2216242cb803f011a1c3c7278f990c6223548b890e5010e481432c8d68811b004c037808921e6114c387843123c63b2a044c007047901ee0038e310c8235f4230803d024643cc0448e5c809301bc003837f06da09ec0248e311d5609a46018a7f1d4d01262c4859b096a01bc00381090c8a0124332807b03ce02340028a6f00964854455408d83ce001c22981af1ca2023472041e7868a001c1bf836d04f61e643cb8e451dc609a42468bfb12d210f43928a810c6d01ee1a285890b3612d4003837f06da09ec3cc87970cce18dc03d8e451dc609a4246896880f707bc3378a7f1cca12344db404980de04242c4859b096a001c1bf836d04f6079c024866b0cde29fc10c848d17f609a4729807b1c590866779807b1cc9079e003837f06da) (ReplayFast.packedGroup 6 0x137626e9103039136e61f683eb033e1754936494987aa44fa1afc94903ae24f21adc3ed07d617d41af88c106ba0d6c43a45378dd242f429b928686bf0fb41f580fb06be0d8493644318e0a49ca0cdc3ab0b9210c442180570336106c32d89549b5f0f6c4d64dada63e13242a04da5862e47126d1c4810109366678c85b524ad221684c88251e32221484f4d958f9e22a26c6d3e5086536262f191e09b0b053c01a840f0a7536066a18d7f8a9e20f26bed1c70866187c00e84169aeb105c49d4d738d1646e26b8c415082600749454d6f8c42121a6b6c7cf0c0935ae20593609ad30b0c1a588e293df10144f787411ba6505435e8381229935963a087a10d7a374a6b0c5f90111350e0cf83ed07d6160441c81c69a230e344b64d0f876a1864308891d106221ec41e81c7243e25b2686c77f0ad5341e241814e9957077c49e4c4d8bd24baa600c39b22f92f7610386a504852f263a88084978f0c940e64b21951e138c54b4af3849e0d9c164827b2186014401a4a818796087c15288d906ee0cfc43e4947928e2aba420d0951232210253fc3eb07da2182537c3cb265d286e202814b266226cc287816714071a7c23b49ef8b7e380484f8131122a3bc491446d18da202124f5cd150aea350a4ebd3cf1e21273e64b8d450e9235524e5c5f7138f174c2ea8bbe93871b8486e49c181c64c3a156c36f05590b861e990d084030b8410049bf8e5e498a100cec50401125632c86b10109008e0118494928b008c4a2428f80460a3a34bc0230d2d0b0601182c08c83008c3204525804614924ddc023138d02e601180b8818b008c06242178046085a4cdc023133510a601184288e73008c39c433d80460cf20c0c02303010cd6011833482af008c0ab432580460c92177c02305dd0b7601182dc9257008c495428380460a0a10cc0230431079e01181e68307008c0c1414f8046053a0f2c02303c906be01181ae82cf008c0b341238046048a084c023021122de01188b68113008c04440878046021a042c023010900d60118034936f01b48f549b3905e165484549af8b8a48c24d5c5e321e9201e1d28760823b0474403459386e6164c3e049978b6e13dc302498f923242542f081c7260620f24c2c20712fd0cb639486af0e550c9e1968327070525ee08c80670fb11f86033808f0fc125d623291b892d316c423d858092b3068c2f3850d096223824aac3ab2799194632986510f4d254608c831302d5251e56188bb157525160d38109185d25061db85d324c123d61e5879721f21e6412782a3011a1b6c48644958796093c151822b0f260ea424a8109034e46aa24ac3a90f260f2c1278c2f22561252423c5e7108d0c6e1c3831a9093212447a482f8b7e20ba3a5c7cf0e95151e2e085468c571134315484782fe49fa353c6a7108d0fc62db83f08d571f1435543e587a60f9249dc5b71c1909be1d2826e926b17149ff44a78ca646ca178c37105e1027e253809e92631b546b9492b8f263a42141c9b505050c761e5831c924f15148ef431b86820c6a487c391214923d60d28f2285db05341764281a7060a02445c38724bd211e1aa8a4890270ea494a47e986aa39f2178c37f05e10a3e2f386410f7d0a36165873e83e7052c42141f1875607be3e287ac83db093c68340fb91ea17d2019c3a90dd24b82016c0cd1d25008e423802d004500ae1478fd1051a407a011c0fb108e07b401193c304fa0e9c4d580a9128e243c4c283b3127603344ac8974804703ec42389ab00560d941d781f103da09e405486bd0dbe1b8449d81f103da25a4011894712b22592018c793255900ae35e86df0dc207bc4c286df03da07c44b4894707664e2c19f81d11261008e4878023005600cc01889d712f6273c1d98959129507be49a800303de07c40f981ed0fd20e0c1d38947124e0ecc4a081bd067e08e23f4c795000225544a0838d0b621aa43d0923b122e09de19f8d6a81f7211c3f48813125603ec4a881ef03e207b413b888b04f109de0f681f112d225144c786bd015209dc71e8f2d135d263e07d895103de4f0c445c3651dda222c4d9402d83ba076401647e9908e07b449d80fb131e258444587e91262256619f938a92630e2c0f683db10f62a4c498889312b1263e0f681f112d2251a4c5c3d3070525de086827892eb008c015803300623cac4b285a9139d200e1c5880292d30e9c6b648d991b225b2420c8410a8125962d98f2a911707bc0f8888a92c30ea4796495d8f8a1b7c98d495b832e14ea4aac3b70766262a4a7c711054d24ce1c585b3036524c648789ee91170f4c445492d8ae6149a442c7411109246e9918604922316bc305490f83be24ea0b1c34902c5241e0989150917f179445f48db8bca4cda46cc879212a246443848d58682234e1c68d6f0f3d22fe3e58612915b169c76048ab9f0e0f6a424c1a5109122361c5889290e31504851931e908f211c0e8893a908f211c9c5833f069e0d54438888d127625540ef81d713d6224c4a348a38b8a501a449c5d50b520f6c795887910fe02a484a8877039217dc07184df022922361da83b1129d222e38282a49113169c2fa48858262503207dc1ef03e20f4407d4871870e0e244b048698ba61ed2424c79507aa4312423c8131355210e2e4884690773fec6df4291923206c414587b4851f0a441478fc2905f13bc6d2481383ba))) (q (ReplayFast.packedGroup 6 0x25524f8c24f04f1234e1a0874911a5272612785e707a61c141f287750ef627224f4c17300690f764f4878486a30f741a892d4905f0bbc1494737843e0d3c93c452b9bea20bc4d993e51a0d00c685e89610cc2093c0d283d1006214ac39b81e7126202124f6c0cf006927a633f847293cf05ac4f2d1c30035278e37286d3010901ae1c3806a93c30e348a2896c93bf086439149dda28a36fa4edc39103692766336918e93a7103c29f449787f2125a4e6c0a91c65272610c91a8938b1a949bd49b1881212e24d6c7cd266926762ea899c934f1f9430e49a58e0a0f4c127905b251126862d385f721c615fa408c825102126762e88ba89327177484149918f2e44aa4bdc12f00690026004897a8fc300243f0446d801211b200dc00900351f9e00487e68fb300243ec40178012005a30ec0090c39261e004920c8fcb00243f247df80121f7a4c0cc5f229234da486c3d1034a1b841d0824f136a4a246d9890d01a6079c704867492af1b8406a8e3292a7180c81e493d8dc237d249bc24f07a206943ca85eb07ca1c146f3838321a21cec3fb878890e7137c4f748678b522d0a419cd650f3d208686488c28c37177c69a409d813a0e0a30cc21915e5185e2e4889a850f20c441987ef10ce0a1a26cc5d309c611ec8a480ed0dea13622c9c5a70b2518460f382a88c1b138c37a93ca8b2715fc2bcd0e311e50c561e18791033e425448c831503611496161834910f90fb612783cb21523bb46d9890d045a08621f5c39f06bd0d862da882312162494609435f8fa20d4c86d404f86a2013a1aec5b3078625942bc93c486b30dc46f942df8f8a22ca00cc5bf018a103c91440158d163832004ce1d0011003e41188c112160ad476685f68013255c1af89ed0b52002416f8db8801300644f685d506be16a40ce83ed07d60054007878f073216044398a7f107220b448a88c3036a427c3d085f701523b3447586bd0012137c4e689a71c661f344ee93352292260200ac01505bf1e3c007c00f13e10056007835f033a0fac1f689ed0b521754439891505be00543a0909f13e10b7e1af819d13da17542d483eb07da1604416800f026236649fd8151132500561af89ed0b521754007801506b20e2c1c883991a8626c44c9815d06a6066200ac53f06be06741f583ed13da16a42ea8873122a003c00a86bd18260b7c4ec840524662724286857313d10b7e1af819d07d60fb44f685a90baa21cc48a86bd182629fc461800f05bd00561af89ed0b5217541f583ed033a160441681b501524f6453f88c30bee137c43989150a36003c89480151826276416fc8f313c100561af89ed0b5217541f583ed033a160441681b514fe230c2fb800f0922276400489a103ba24da004c35f033a0fac1f689ed0b5217544398915213e29fc46185f70b0220b40da849103661fd430d8619001218443068617076a00541ed4019801e27b42ea801906be16a40ce83ed07d627d43c783991b3216044398a7f026220b448a88c3036a427c3d085f701523b343a088eb0d7a137c4ed8ec913c9003e16f800f0a1a17041b0835d0bce0fa49b787c90f561d3429285f30d12164a292c525058215923e4c5e706ca0dac3e09367051d0fa62f3850d0b821e4c3d390e70ea60d941b5828f26ca1f02007c00f06c31f141ae400f93da0d7c2d4800f1e0a36e2007c9ed0baa0d7c2d4819d001e0fac1f68581105a1fd441c8361135a0e2c1da83db0bf6422419f83e782ba3bd21b0c1dd12790d6e32f8412801f0fa476b83e71d6a27b400780090c2218344f1857506b627121aec01913e50d6e2338da11e4e3c6a16fc2df13da37244f685d506be16a40ce83ed07d6279c3e4835b026206cc4118825212a21d443d8be506c226740e381c906ba057407191d7130e45244ef47c9803227cc2e0835f07160e444d689910eae382a1adc9ed13ce17541af85a9033a0fb41f5835b015206d44118825212a21d443d8be506c21f244ce435b93da0b7c4f38573138a175441088c906b520864f682df13ce15cc4e285d506be16a40ce83ed07d620e43fa8be5133a0d6c460887506c21f260e3815d03320d7619f834d1b5d0d6e1af89ed0b5217dc26f91871c22274a16fc35f13da16a46dc835d0baa17d44618825036604c41b0934902ba00644f982df135a4ef41ad42df8f923c1200cc01913da174c1af85a907da0fac9b188c30bee20c448e81d312ae4c7c2a084c913bd005616f89250029006670e895312ae27b41f683eb06be4d8c48e93d10b521e440ce85d324da0e2c6c080191042343a4a9c9ed0ba60d7c2d483ed07d64d8c46185f7106224744a9931f0a8213244d24e1d83a224f270dc741255138662e080890f4d384627189de9c1b43d421c807904d936661af819d07da0fac6cc4e0b873e1f243d54df9871605942ed866a9bd3144c6ee45938f2a1f042c983651256167c6f2c6b121cd1aae37e86aa9bbf14342f58568839b13c48c341838bd2060c0e64dd984a609448214dd782fa03440c8884281a3030406880349bab169448f887711e50c4e1368c4d00f2028c19281048033006400783ed07d6067c1da88751a8621e40b5831307b537264f3857113c5286e2778a1a9b030fb41f5819f22ce0f0c6c04d0f87da0fac0cf88611a1d371e380868883e71e4c4ac81f299571f148a549ed995627b26e1c77f07c9) (q (ReplayFast.packedGroup 6 0x23cc2fb8a8d14420a541da8a9b22ee208c84a89190f8a07248708aa69c77005c54a8a5b1416379471685d1281223cc5468295153645dc411891900621f145258e79154d379650589d1153513560bc86df006213543d7492b9bca24aa409c5c10f8a204a71ac1870802425a50eca77143a38c654a84e51505387e52a84e514b1287600b85ef2016288452d80171416287470f933f0afa38b6461882522ee2a6a50ed409152a17442fb88c3119228743fa850d00c635cc6e1c18b14d12e3e2f38dc296df2e3c5b79177156538ae41585f69c53169c2d48b189c4f16a42d18b129c4745dc63a4e218ad215940be920e9c3f069436f85c1075222cc3d787c502f200c426a4c7d99e231f48bb8b1a9c3b16a42d18b3a80630ea41e8803112c22d0c6dc913e993f327c6a691771695341e64e8d071a953846957827c9c1b1bb43914e0ba28a230a6b9c1790bd246fc6b985669c07489c2fc4dd58b5216945964dd18d4a1c926dcc0512329359654d8d0fa2ee282a683d1771691336e7608a6a98af230c46487f513c12ffe5298a751402494453c4af39062425443c89e092af255c54f4a9d881611ca373c6e71535287641290991096283454e917714b927469288aa4939328048bb8a5292af283c52f92511551234e1b2913291a3069c4e841558a261b52067c3410fb502de6b280c30069005e0d183a7002e1e542f380cf0a1a170c0aa88b111c2052c2cf80b7037e02fc4f491e10ace119404f8966819f005c0e785e7074e234c75e877f229605fc6b48a1d12ba1c3c6e488d10bea4cfc0dc85691cde145457980ce91a7005c0e783a711a638ac54589c912ae4cfc520c35517fd28762ea85d1143927b6520914914e5234e00b895d1b92234a4c5c795049e262a468c8d11185051e1d3803513da051a579c3a713da03d40a3c147037d234e5348a771536296c4698aa492cf1aa439587b90e49255e53b8a951442292c07692e88da7175498046c98ad6364c836826c8d6b1b4c95e89548c5b1ad494f418d8e2e452a0c2c18d030a00d22bcc203211d03561ea86cf0db61904147870f1b2500e637e86ba802f2a9c01c801714ee03544f9874d02aa0edc2e9814b016e210c05f89e9151a15e49e887b50ece1bb49a6856b085602244f18c308af3174c6ea8a9481ab005c01c8a8b14ee27cc2bc933f01aa073c5108a8d0c5a336c1eec3dd152918b653485d3152a296c36488f281ab17243a781490c5a00740be8e6f085a066406a834b0f0915e601c8a8b14ee005c0e7857912ae29a466d8a4b1516154c46089191cf22a524abc5530612343c52d86c9870e0a5a2bcc6c9002d0f766fe8a4a852f0edc4608e231191033e4f6827e80e329346fe8a96802f00e403883dd002d02de14b88e0802f01c401c93930a8a4cfc0e793eb019e17d446088c31192425484c87f514422a9c883806712324c7c53b8017154901c605b83a70af2170c0aa88e10296385432f81bf017e27a403891b1250239bc99389ec80e305541d385c3029606fc05f89e91c2a18b43a8842d1cde020403881988af300e49c981cf27d62a9c4ab8aa5151a2a542bc884a92af00e40e78a212726259c216862d0b0a160c43788c112ad259e01c81cf12ce1d9c73791e90c59259e5109393107a247c43b895793962a3433dc4e3152918b61d381492506341a0dcc585251902de1d380b700f206e42e181cf02964b620dcc0e300724e4c33d81cf144218b40dc854091a34264552884b94b622ec54d46e7954a1d2452d467ba506073c57981068c5b29ec5488a9903db138c98740b781c600e49c980b703da0f764708155052f4bf470a41eda67e073c067d3eb0bea230484a8a2125d2150453d40b781c60e9c05b80cf11c2170c0a581551c2a06fc8d880bf13d215aa067c1cf27d6288406787670ad605740e281b9953620c484c8aa51176296a067c8cf154d02de01c83a7016e02fc06781b9027b27a49ba40d58c3e19fc20d8472816f363c0a481bf0b0a160c2b3856502fe065473192e706060b1c96583dc807300e405b90bd0dd20a5406a83a7027a478c4b3871f18ae090209ec0b7217a1ba406a85c7085a10ac27784bb0972120c2408409116e00d40b9934c816f42f43748dd101aa02dc37c88d11cbe163c33d40b78dd2374406a85c709de255c25d85950cf500e60f68dd101aa12240d5825d039e22c40a38191027a3594425842d0bde1f5c99f8db91efa3fbc7db80390c5a023c14b80b68dab1b9c36a80849acb359401a484b9ba2064409e814703da212c869803504420202425c1cf1c5629dc4588a9b154a2a9c52d8a211496212c45d4dc98b4e168c54e41ed839e07b250cca87119e28620f6c1ed020d36e699f8a77154a28842d392e89b5f001c77d43bd876e0f041de4bc787a22f1a26ac7930bd214349598c4d0e9a167c34587850112062c24284d49b4301ec2cf4d9989be11da6c0d3671261359607a91ce8d23478c83690d0845310bc11486908e7f144c39f4af3849e42d46a18ed115e5350e1aa8203267934d62d285a31a49018e1c380629a1f2ddc7018b8293d305f44f44d07837e27b605f89ec99b70e9c0d1824f0796264436f896112aa19843b04b438dbe430a579c0bf0069005e48c883d212a17ec45692b11a221cbc3218d9b002d29fe66d8cd5117631ca4fac4870c5e189c3c249f38dbe) (ReplayFast.packedGroup 6 0x44c39543318662159274bc69f0e5137760918ddc8ff31fe400d4e95a39a27ea35fcc690d7e2efa6b5c5c11ad53a4e4608df98ba223ca306c5a50c1937461dd8df892d31e3c4b449598f2a2562479c5a511e536be36d8dd088d31f1423442f585ea36ba39bc3cb0e6d3a461aa8f308c8b15c43224dd782e6375a600c3c5180128761da8a1c96870ea45a14e8f802e2a82745c24f0849058e1e5816291570e2c455466b876a19aa3fec5d30ff93a1e1cc94268ceb0f4433a41fb8cb207ea275c04709d526ee1d089ba9d07381c5774e7f87521b7c3d74e7787660ed45b44b6b87660edc1da8b6a9ca7169c72947a98f8a1aac3d44e53871a03ea3d4c3a50d82048c2c287a90dae07943208ddc9ca339dc1204ccd871a0e2c5974ccb8b520e2c07d4bf997f2334c2728cca97f3139c2718ccc934f21745f646c1874a048c3d546bfa2923502058c85d17f102b615a8c13016202b435f86c1134d393e19e80890e1e255240bc817003531ee2e885d517190f761df83dc95bb0cfc4084adb95ba018c56d4a1f874a1d543d449c3821242d2242ca890d8628ca20cca7109c629ca175c48527b90156109805500a2210a069d37d083231ea018cbf70369005e00b839d0062480c00b803101a60baa396c24f1ca1034e0e989c3049e0f1c82d871301a60a8472940d39386034c1ce83c71c9e1cb2175c0170fa24e4c01887cd03a64fac1e3824f03b22a9c17585f7118205a451042eb96420bac8c88a0a942b285450f45638006158c6174e7d93f637f45034e7b9bfa2a5273bd0f108e939d64618811a1322042018c01703a600c400b839d23f939c652580ed152939b652591491529204697988109cd31de493c4a15942a45dc4fb4851a22a214413d4e658dfa0212731c5bf081a14ea730c6e1242d39768d893609c1b38342b54e598d4a021272bd0e70f5217049ac4e5386ae0902728c22b0c32010c1c14e4f849e433c11081e724ba02da726c22d1c592536127839d1299158e35e85628c330b2c11686189a1b05fc6864347a5ce0d1a34cc7950d31392e1dd86d2903b143440e442b885619fc2b5412f86ee04bc07a4e458bce3af2720c67f244538ee28981fe8c47188c8664a2f84fe1c941298a2e9c5b1e0419c4e0d8a261e12701c2031beb197485a4de58d1648226f0c5a70b522d1a6e1c5c113c61ebc35d80889b731de4042428d8a260a32198c3310acd36062168c33844a0202146c77905192f0e022853c9487081c11e494da1ba36e413d4183805e008494b81828d3b094c34e48c7a56a1592247c599091d207e4189095104a426446094228f73080c6f090b48d9343c48d0856a8c731ca4196870a8b2f497436a448f8b2e49ec1c144698d56190404287010be510661c983911631102623184571ead0bee1cc82fa87bb03b436943798bd205e45e34017802e29da17dc91d284a247a14ac5c106f10a06204937e842f179c99a420f854e07f6119872481ab16145e1406d82a2425a018ca2107ba2a9a00bc0170bde078c0368295049e0e840bc92830bd22f1c107927d006101b6018806d0bde005c14a821701aa29043b39409267e0bea06ac03100da17bc00b8295042e078c0bc81c10a8a46fc0dc934d0ad6144c0fe933f23c6035480c907b1fde0c5c006881f109e26da06ac0d50fad07f60bc81b9269a1b842778e6f09760a040fe40d5a17a1d5437080d5085e07f48f98105244e030c86f41fda5060e8489f80b706e242ba06ac6e1010a442c498801d0e2e380a036c5ef002e0a54018821703c625246b488c7080e035403681fd0c81101e1298eb883fb13bc20386a308ed01b606a817905a2097499f841901c240647f786fd00da190431c821120223df40fe803d1815106606a841906aa2f7206ac0d502f21b240dc934d1cde13bc25d828181860412018c5ef002e078c0bc803126ee0a52018c5ef002e078c0bc8295250617a44a683a10502093c4da83d1178e00c46d9875b1d110d161d08c328503005c2f781e328120a5414084df0f72123c234876726962a9c0f1879501aa0d12234c4df02f20ffc8df856b0a2611a4215821928122a9c70693ca891f005c2f782950f720a0426f81e302f250248d1871d0e2e290c3b3848f068b25340f183a112920f543ba877b23e637ec8cc837704220d12521cd9303724d342b587d727aa10ac61881228f73290c140c29514820a02247d34b154d0a06140933f274241a2140c29514820a021fcca9109c62a6217dc80d154d0a062f7801703c6502414a933f091e1f5c17d8767101a2a1c54f8a9109ce0fe481684130cbe0a0217dc6df0bde005c0f18179052a06e49ea835503320e840a682fb2331123e99f8017129203548f98415232a123c54644198f7210625c3c50d0aca01f48f042178b7e14340f181a50bd23604286815102f246fc87b9233042e313250ec3b707622e1a409c5c5085113565918575167510664988640852b29dc00b85ef03c60a5400b8419102617041d481a509a910666f28a5b152a0a542868017281228746fa88c11186232444e88250fea42240318dc30262038c84b8419083a38d47168a8e9c6b174423d84e309ad37d62e8850d11e638b454786e10b7e425c6fa8141018610642168d849c5b38d45464de5802e282a409c813052b005c52d8a0b1c5a38ec00b8a950ba2296c5058de52812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x310a0d7cc210f7a501467a87a9035e0e943de90010e9e1d5436e84f503ce193439286a11025205e84a82d3131e150411280e3018a473c01a47bd83ba3cca3a2c0870d1a0a9a2d7cf2719f106be6108c9703ba074467a8817245a0e3c2d781d7138613d439087a9168a2ee46ab8dbf10f2246484a85e1107621c433587672232088c110815d035e1d12390c6dd0f8a1aac0f78e1906ca1c043de867f0e41371e2e08eac902f16bc38485c11e5e31846ab8dc71a521b7440b491181ee4d7a40bc4f5069e087c8e8937b04723cb4352801d04251b2e1b386ca85930b240a092f68b5f077464b81d119ea39a42d7922d03ae2d146a28d57102e2442734cf2f0f8a16bc68e8cc117723514630821725be353a2d7c5af192d351e1e5834f043e4dec5408e690d4a079a2d7c1d11e5e075c79a8d57168a2ee46a28c61102e17842d793fb1a8e208a79ac65118c13cce67a89c3938634a2798c6a908ee22041214f2f855e33d23dfce33097222dc3df4ead8dba13d479646858f8a1aac1ff80e10d0a3862384c7c50d561a5c3844d478786425448c8541220e038c0ae93471d5a351a796c0c51d353c9e6fe8ce29ba713c46e94f2589e20452791c261036112de20784b69e0b13c420293569d771d047444e9b897212ec2078483006937a63a78de893cf04d44f34df5933206d230dc5db0c3536d637188129a8f0f2c75d40558756172498e8054943f1b7c50f834b0af2080c1a28b67855609446a143e993860b9c68e8c6116ce1b7c3e286ab116622d42c18c9702461c041f44b6796ce3c1469e9149106220944998f13026202a46fa4b67993237f464647659372094c3a7802485cf270c3b28b6705ce3472691ce9b17710b9e45a87411166170466082e71a892d9e1688765245a270c0eb8b6708d11ebe43187ef048a1eba5b3c7c51b6a0e1c1d486df03822d144b28b67015221e443d827d04fe209443181f5048a45dc69183151981348e6618d4705ca17043a08e7e8ecb270c69181d1177222cc2e088b51e460b441a78bdd0ec21ccc3b28d569a4711a46918f2398c23c166fe8d3a9a471f146ab4d1386de0ddc163821c938730844e18d2308d234740598d1306ba330274cc35d18dd344e68e885d104642546898be51aae3adc6a74d1390ba208c84a83b519861f1499a85cd0392038c381889106d2021a656ccad02ca344a043c6ab05264cd42c180869a47270c6918dc7984234740e88bb910ba208c84a834f23b5348e3288d569a3b075c5a24a1f83a22dd2234c1d117710a3e35587c5051d0fa674c87ba851f0fa4234828f0c821d349ca49c398421ea61578c608e131aac3e28e1901121b5c78281e48e0f1f146e387a88d831aac3e286c10eca1df450f458b991245dc6914359a2923472191d28313850b4e1bb835884230ea4127827b21860f4c3ca8e0904220b4c38487070646162c2144f2186820b92337c21f23a23a2c1a780f901ee19bc01a47af87521eba4e1c24f1385350e09f814d0069270e6a189c287d314341f44f1d869e475a6fac20306aa37d278dc13f00692d9e4b683db07662d9a782c2ef24d1205e64b81391a891fae40b813a8baf07a40f581b080371fac00d45ab8bae4cea24bc5ab08f6138424b4e998cfe1c8a1fec50107f925362db853c8c4b20c42a4886087db0e841f6459b8732166a16ec3cf0c4a1f0416e87770efa1bf472c872a8f731af40de4401840642d43dc84010cb924fe420882291373c148e34617a70644dc395435190ba208c1db893f10a90c760f290e682db093c1ce87930c2e1f4444d86df16863a6445a90db0b1625340b6831d06a119463e286509e2f1f1474d45918b2221726e8c3411ba13c4e2d993c49e1f0f2c4c84f0d882e007c00e807a9e0f40bc83084591edd3c1625f8f048d2b4f6c33b86949e0b1a1c781d1e3054d11b608c846c9e030cfc688498b83460e9c4c5464b82ba3622100c64b04013bee2d392b08d831f1435586c10d2f187c34b4a1f8eee0bbc0f28a1e8d2f1c0434b4acf95c20abc5674e9b81c21c0437e83ff0dbe22d44a28e190e663a6c3b049a7934e2c42328c6ab0e0a4cd441785830dae19443914ef9a3fe4e3a779c3491e211ebe13d918b0f5d3afe02882d29d3719843298e9a934b141c4d24e4f97ca2f9a4a2c7c5116a1aac1ff80e10d0a048a283c79507a6382412783a111224bec07b8945021220fc1fa43dd89c60f72211c2551d7d108610f83ab084a0a9c38182571c9d02b621184210a0e02b2778c74111593bbe1bb836906013bae516885d14013b9e9af80349dc74eb46534edf89c62b8a76cc7290e4a1b7c3eb4ed78c6a2ac2769cc4519fa39e46724ed18c6a2e0a69cc5cf0ba234e2767cb690dea2eaa766c361071a389418a826318250fa62e0936f07d13b2e27e87289d8f13fc43a4a2987120e1c5144ec58412090a761c38b052d1c0e38190209d7f0f2c8be4e9789f21c0c74b4ebd81ee03e401a4ebb843e45bc212472d800e1cb275ccacb0afe2c2a75bc7c5042d2eb655c8bad0af62d5a75ac5e70c820f92058c0b116353ac6440823c9d330e7c86d896116861b7c11b8e988047008c0868b42801f0e642d2800e935b179c4d64eaf89ce138c58f4d0b89ce138c6854ea78dea139444a4ea393fe15ec5154e9f8ba2227c4794baf8ba2174c5d74da98db636a274dc27d1d33) (ReplayFast.packedGroup 6 0x258c2fa934901da230c5888ce7134620945fb846c9cd325646c74e518e0e39441d08e8f0dc24b8c066840705c613d46d48e0f0c824a0c73780f49ca317546729149106242544129099118229dc0eb8b1717ee33ec84f88eb06c22fba70cc37106ca4b8c7474deb8f7a37ac3e94e0f91663a3a6f5cb9510d6270c7474dc38b4e16a45614d818e1619f43954c2d855e2d5a56ec5a90b462aea4f2c1d71541219e2d38866823f047c0d843e79216245484a87f3038e0f9c78c498382ba4dda435c2af16b91fae03389e68fa70254616476d874239d44444343876a0e342ea819f0b4e1e3c2b886451ca64d2446088c302ca058484c8343115a3bec435874304c637aa09ac5a9076a175446088c3212a20942fd81c921124f1409b81350fc102563f580950f7a2da462283b5071a370c5738a4b0eda2f441d0898318ba0544449833f1022066441887d293072b742ba8a41189d1db604a8dc315ce292c1c683b5130617542d383610af6425462a85fb039213d43b68c5d08da27bc4128c4f118617dc2728c5a8edb17541da8dc315ce0d8484a81c901c617ec0ae8a4b0af6315427a8add0ae215d474389e518be313c05e80c925061db46c080349b87075c5254add871a0ed42ea819f0b4e1e3c2fa8e53118621dc4129099115a3bec3a08add15ce25444928bd095bb0cfc46682b706c6098c7488bd093cb15d47928c4e92a30e841da85d50b4e17d46658add118511b6033846d0365025604a87eb83ba292a04ac7bd012a2da463387eb18be15c462e8d1d04de31a477f8c368fd731143838b6b052a175462e8c690b4615d46278a4b03ae2b9c3f58c37069605fc0cc81312112208c41290951232230c0e4931f18b613244e547eb83ae2b9c1c584f918ba168c634898316d60c2414b89cb02be21e43b6415f8baa425448c8d9b0bf6072498f8f2b0c16057c2648dc28edb458419f86a91ca102563de895116d20254633450180821faa04acc4518be02542d285a318aa051462e4095876a17540cf92e92692019c0b28c370d8209bc6348c5d0f2211fc97c85010eda49b404a86ad099e18c24a8c7bd16d2319c2ea8545052a1c1c4c18c4518ba31a41da85a308fe17d497493491186019c4128a4b03ae2b9c6659089278a04644a88137011e27926f1c5a90b462b924f3c39527e202ac0d9804113cd370e02087e0902f0f0c40b45ab899e16aa6cfc3a50f591cf6314915a859f1cf41674d85883e412200ac01524b2364a691c8c30c8934763e288a899f3082c9cc47bd83a21ef2675ccf30ae6333a587cb1109ca2c3a3dec7bd1913074c53b4c7793de33ea5c0c57116752dd60e5924e960f1dc45344af589de27ba3dec1d10f7922ce06686e1277e00b20a2c3a5116504ae9278145025648ca55fc4e527cd287e1578ad09387080c01649b1855e2b5a129c72b04a619f438549658ba6174459c495b89e227ba4aac0c5136125162738b1e91671d5c80047bd8f7a292a431c8252132249477d47bd94b61ef43f68017039e50241d989451c0e17bc54a8aa724ee378a41dcc1d0aea300a3dec1cf154a1ef43f6c2af14711ef61d08e8f14160d5452088111506230c49644ad8f9a1c1425647b78efa1ddc3d7c1670b1509962da878f06c206f41328f2a8f5316fc6c247658dde1bc44c346c782e248d2343c6bd1c1d162e25c9129081a368a190c3e906410086010801d031d10261d6838287d30fa42048f0687d3114422e845f1eb50d667b7938508963d8a190d3f71ed90b9e02b841685cb065c949895a85c7031c6cf41af8dca1d4c4aa412f835e0ea436f812f217a00b497184f504a64a1c1718e0702464abc34f8dff0d0e11d2171c1af025e00b436f84f5019a0ea49718251217a07d43a090c3280a20ec0eb811503a2038c6cb810b00ea0b4c9168cf5168a36fc1c5887910f64254431854116ea0b945c042d386e20ddc1a78332825f077409781af04531b7c2bc83550eca0c82097c1af025e2d0c0548023245a074411485c119ea075c55f8bb910760edc0eb82e305a620ec1db81af0dbe1e441c382b90f5e1fb468e42e3960e25946584229835e04bc0e88023245a2d0c054896103ea33d45dc81d7107608a4169caf51d323222114c3871a3a351466082b905c505ee3c392090d163132097c12f03a2044c11481af025e031c05d817b0dbe20ec1d48359106220dc412891f0b1617044c78e7f07d24c7c3b391190dda27a48f087250b1e15ac340808904a6370a097c1d1025e08a65c982e7174504be0d786df075209fc128825304fa0814103817b10760d644188837104a247c2c5898f010a1a841f4931f0ece446437689e9045214340a7812e82f706bc169817b107607443de8359106220dc412891f0b161b1c3db4359907615041ac87a882f705ec4e147b7869e0ce416488b287d320ec41e891f106e0d6467187b718850d661f4835918a50b4e0d786df075209fc0d7834f17ba094c3c5898f107607443de858b05a6208a3c5c085004a4b222c5c1d70f160fa42c58b2a938705c408442e785ce2dd24c7c5c10e9a39fa459c22502111ef63de8b928f1733ac63b91771629198613e827f0cc20dc43c5483b9076077467a483b835e0ea441d81ef1aad20ee6ab83d7035e1f144598583266a20ec1f48d28907706bc3e28d228f7b0f5c0d78ba305ce287a3d4cce301da)) (q (ReplayFast.packedGroup 6 0x7ac18589e69dd30d4c53b92f125da33643a1c4f50bce0f943ba877b02ce359a1a9c39b06a63ba208fc78f072a427c609874304c6047a797c21f0add3c967928c1e86bf0e940a6835f225d3c9e4f78a8295af169c2d48ad69e4b15c460e4e8183b229da734c14d144139560a68b5c9bcf0534897466b82ca19aa47ec2a711fa1ca26cfcd53275215c477f8cba9a9b3bfc5344d3985863ca42118d4297db01d484244238352108a5bac3cb058637c479491ad045a199c9358c4b0e66001c021c04305e505360e8814c82af230c84c879f154905361aa815706f22dd40a68bed04da0644381889122223bba5f6c0fd01fe350c72d4b75858605dc1a58f2904da396c07e8d42946f379c3c443798bd60f920abc1cf1d02055a10eccbd0c6a35320abc355043a0f445f68e8906f21e1c51b8e5523023acc5ba820b02ae367c734803482af08cc0ab4379a5060de25f6c3d117da1d643a88d3916ea367c19a93769b3f09543084d3982a20d541e882091cb619743084bed843a3cbc51b428184120a0251bcd3915422cf46cf48138ae62a0a10ec793074a0874161817706963ca451b91ad04aa08b46a18bec843b3cbc55087870b9e204c10e8f269b3f3bac792421d86aa0f448828757060e46043ff86d716ea0ddc10e4813874a367c80086950dba1d543a781e709de1c7c326889b26d6204a797c355029b0f442f48179227e4a0c5e3814d1cb53c9e77593ab1e4b3c942fa40b181623372792c8c112322a9c77dc63514d13bae2f792769d733bac5384ead9d722bfa748c7050b7e179c89c87750ef6059c62c86410eb210348774ddd961214946dacb0916922e3c5a04be7870a4df41c481ef15b12df62e883fb171e2df24cecafd19c22f9a28bc25501ee120c05e80a682b3031401a840f02b24e7a1fdc5cf13390fd612082430442010c7628241006a0fec1fa822320260bc428b8ddc8d2b187c3108db48cef032408a4673911e11d225ac5bf281e505425a850f02cd18ae9ed86950cee18ac3394d398ba634e25bacb75064939a611082409c1b44247e04deb8892414a33ec58525fd055e15382a30cfa0bc2046c7030746339c15182a90dfe02343ac815699f3155493645579fd2155c8244ce786ee33e41784755874a1b7480085c50eaa1d3c0f3864d0e4a1a842144ce1872a16a40d94ccd8692475a5f6c3d1034a404c0918300979308b47ea4ac5958a2a5a5d4ce0d0acd2e4627a83a50dba40043aa874f03ce193415387250d06048a41fc24f074220fa03ec07d00292d6e12a91ce927b033449e49c39186209442e8b5c80db01b40ee87d3138601b44768e7b154d2b162728a84938701b43de82e290cf15d45d842e383ba2882036c2e30fa61ef40368867138616941ee8d3693870ecc55089c3176e0abc5ad81d7157a09dc6fc8ba893870abc1148b5a90cf0b8c3e9806d0f7a2e442d283dd19c101b6171806d1a4d207e562860d157120465f68ce68e0f2c946fe8b3085c7207c43387d31022270c1718bc90b4a0f741df85d50b4a34fc59a82770bee139c5208d0885c71c1c5e48e8f0dbe0b8c1d285a507ba0efc59a8d41071624fc7898933015204c413f825113d24ef44494bc98b4a0f7473a48418baa17d446088411479270e4e181d70fd9204640f88670fa601b46f58e6910223a441df8ccd179242547564bc982a221e41ed833f04060d144dc8bdd1d661b3c3508bc89d5b452468f4331a1e20cc2748c7d3055e303a690c2af181120463e98e911022290469285751a0520461d09397199a0efc2ea89630bea03ec07688c3067e34844088b249d233ab43e94e698e0e383e6988dfd1a3d37ae0eb8a8c90cf01b44338295269e207c66c87d307ba33925f6cb110af62fb25aac017140229e42bd8a2c913f0e642ea8963269217d444f846c90cf01b43e9881f0baa219c5aa8ced162e094c6d4d14919c92d5667d8cd90e0e33f426c8ce49387075c747486783ae29da40fc7bd0fa601b440f89c30766219c5aa886b158209dc679cdf9175509de1d0838d1186232413b881096ab01b43de8ba48edb332c19f876c961f0abc5aa49c3977a1c1c475cba5177e18345d5486783ae005c9b8481f8f7a2e52129c399103d01b60368deb0fa6094c5508b0f03ae23ac0eb886709ea17546a8838d130220c484a9099118220cc2fb8d3709ca3452475caa11a6e45244e188ea961f0e940f782291cd234da129c06d19e504f61578a32818306fc06089e9033103d66a585751a3501b65878deb0fa617bc74880f50fae04f403681d704a530160768a9684a739a454a413d87423a3c27a86e125c6094ca1440f58fa637ac5878e910bce4a0c09e806d07423a3c37092e3019a101c1718da901ea13d4320817d1cde4784707406d93623ab428685bf02a201b429e87411cea03b48a4930f1062139484c8ec1055e3012756c8eb229239d2475d37d0baa20c484a8825213223041578c27115a2b544758c1c9363169c2d489b09d332cf497482af01da305a09ec3a30b8e38140a481bf018204f2748c2290e0e39a473ac2af182d39a66fe82af185139462d485a3167e37f45994c19855e4ba407683bf1bb63062587cdeb0fa62c3c678cce51bfa33f266fccdf1bfa33c2587cdeb0fa61c1c7288e691c5216fc286806d19f633941df80ed22921b4c418859b161d268e71483bf0baa) (q (ReplayFast.packedGroup 6 0xa5c55346658b4628d22d5c1d919dd03060a483a31c0a171c06044d586aa082c9a043fb9d02010a1f5c123029a2a842928d9e826b375c0cc41238086075c553411f8086075c51c4043826a39541fd8135023e3c9475b813507f62b5479292830baa047c1f5804317ea2fac51c82fb0246303c4798c1687f704d408f8ad507d617541d285a90bea230484a83fb0e0a1f1475b86c1010e0a4c33f868d11fa19921fdc5d50b5217d446487f511862094460909507d60e941fd8bf50bf642248b082fb02ba04c419f883b17d50fee2ea85a90bea230c41288c1212a0fac2a28bf525d217ec84493c505f6019c08c8041011e05ac40d89710fbd0bee1c58297185104d609a82fb029a2b0217dc14d026a2b7408f82fb029a4ea49418eb71442048c5d28bbf10ba174c41288c311e62eaa091c3a50dba1a542e2900109ea2e443a780f903ce031432687250976048c3408e4085f705341fd84d505f5010e1d2834b0f2634e4333874f0586312c9358f29079605fc726804285f72efc17d863e89ab05343aa84f514410fee1d281ef1d6e0fec2fa82fb9186209442e8ba485c70b8c5ca4135826a0bec1c485ab1702377408f82811d6e2d2417d85d5052e282c140928309aa1cd459688f3166916ae09a8b3b026a0bec1da83890baa047c1d285a3091a4ba407d88c101c60cfc3628b49052e464c58442fb823e0fac58b4135826a0bec2d4811f074a1d146a585ab0a4a32ea2d5c2fb026a047c1d285a90e8a16ac6a547458e0a1f14a0180870d1a19fc47e413585f6047c1428745026a15c42ba85ab11ba149465f48dd91ba0e546a392830baa32bc39a8cb310ba209446188f3197123762928a688b571e441da83950b520fac2ea819f050a0a5c0f485f7104621e426f93f112da02a41308de7022a038c4678541061a400a09ac791076a0e542d485d5033e17d497492f926922304461829700ce209426389e70b5604d23a2c3b5072a0e943a2857111ba354c07a8aa7250613e439a8893067e1aa46f6847691bb1f1475b80871dd63a5c4f547458b5217541d285f525d2230c071882510ba1b143a2483b85860f2c3338df117920cca3a2caa7172234c2362c7050f8a1d14a0142fb85f6047c1f5814d0bde1b1497892ed03c64a0c1f585d50e6a33649c78825118623cc672473589f21b745c8851701f2255401a46c5878616a41f585d50bea258c46180e3104a29dc5c8938e85f7047c17d83eb19f90bee2d485d5074a07bc75b835325da17d4461882510ba33620f4c5d50b520a5c2fb83b502be07a418a425387963cba08fc14d023e2d7408f8ad5023e30741688285167a047c39a86c5107611f41da85d505f6094c29481c9118617dc614931f0992305a41dca3903ba2fd2362c735023e2cf456a82d106a60a145fa847d14720d4c5fa83b50732175441d84f911260cfc1f387a10d7a359a332ce4f17e114a61cc8825213214a40d9447d876a0e643c785d5033e17d497493491186209484c84c7036606d4236879f0f4204d409b808f0c86148c004866511ba11f423d86c48e6b309c08fc14d0e6a2b04666811f167a05341ca882b1c79333639a814d17791cd608f8b3d0e6a2d1c73781dd162e17542fa88c321320e5c3d0878f118242540cf83b525d2394c2fd826301c605740d88ccd06162c22737ca0b0e6b047c59e85d50bea230c84c8825072a350c39a401b8baa17d446188c1033e4d244b184c70362019c00d4e3d8bea37de46188252132350e49287a092f71c1466c84f518b238cc39284b907ca1954177864127191cd659e811f154a350c2ea85f5118620949eb8131072a230484a83b525d2332c2fd80e3067e057439a897b199a33124bdc2971ab51cd61e9870511222444153837706d23bbc32e82211bee1cd4104897a9a87077467d474386960b0c9a4896302ba038c947889106d24b9a08fc14d023e2b0408f814d177a047c0a68bb10af615d451081dd0e8615d42bd85ef174a2e545df8b9d0fae13d42e983b705f61ed437686a90e511d0e9d48ba50e862e7208fcd43023e2cf42f784d51702282c5a381dd0fae13e458b83971692377471287a10d7a482a6a1c11f0baa13545058b3505022d1c2c9874316590a065c08b4083d7478c3fe411f83d6047c55281dd19f635241da83950ae215d46ad8d511a32224c1408d2f01660d441ae8cc485030cfc94185171a8606640be89e9018a0a026a1c1311a86422421687fd1045047e0f585d50bde047c73787d71bce33b41da8361212a24640e480e31c7a03d47668cbb0696464a71ec4f9022a02a471e86bd0e4e3c7c6a54e6f83ba2a6a08fc57b03d60e542ea819f05a215c417d82531d0e3b9c6f38e6f076a0d842fd83db0392019c19f83e7023d39be67e92f125da336441e854109f24a0c3b380e31cde031408a4ee783ba0f1c99f8eeb154e2a3443886a925064c7c2a0818904421bb40718ee683d70e540f583530e0a0f4c5528cfb122235241da85710aea354468c928309f2224c19f86a908ea11dc121842d224107ae59e8ee90af61e3c16883950baa067c79a83b506c242540e381c902ba038c4488245036207ac236882510f60f6c1858f1d19753cd61a98cd514ea4bc43a192ec9dd315ec16885711dd23cce2ea8e8704a61e3c1ca819f076a0d842fd83db0392019c08f80e3122a22443f982450362) (ReplayFast.packedGroup 6 0x234510414d85a202ae02187bd16b9023604685a905a2010c0368545012a0efc05582c3069628e477585272692230c0ae882527ae0abc0988a7707360d1a046c2d100861ef4510814d0d8216a4168804300da151404a808d1dd62102046c2d1008601b40a686c106960b0c1e2808c829b0e940d582d1008601b42a287bd029a4ea429388c1118624644128ed1144a07bc508414d85a2010c04a806d015716a42a285ef24ee0efc4b1934901da0594533408d8a8a17bc93b8527118237cc5534043811a053411181d7158202ac1298153071616a4021808d029a0b8c5de8bb50af62e940ac8df70a4d0b8e05582530b5202340218151029a14345de857b174a16fc74890970b362ebc5ce8abf1755094e1298222852b07645604223811a39a20acc573177a2bd45ce4153811a053417140ab9caa023604680c1052a054c111838901560ed4021808d03ae05645a385a716822c240b28be50c924d2441884df0ae64264591857f10662cb20acc1d725064ddc0ae817d0bf620c484c8b470afe2cb428b8158852b0234129c043052a094a111c0ab011a075c56a40ab8666088c0a9808d0086094c0558361212a0cb2055c2d10b5217540a8851b01564ddc0ae85fb1062425441288c1278a21742fb80a909be34bc8c38d510ae63462055c5a9076a17542fa92e92692230c0718067104a42249e2885d0232010405480ab0276045440a84f513aa1f62199c08d0182088c0a9838b0b520ed404685d50086146c14282d104a6309c23e811f0f421af49bb8beb183e05743248eff0ae6137c6148d671805088e0a9808d0086088c14a92830b5217549bb815d02fa17ec4189095104a23041b093c510ba17dc05484df022a03dc0ac8d2e8447010c14a850d02a61754111832d930617ea111c5a910624254613859b001e16fc607411f9216245484a87f3023d054e04681d703ba2c5c021808d03ba03045fa85d50b52088c1298cfb0af60cb42fb85f509be054c675432d8af60e540ee81510a360b4446088c3212a209484c81b503661e7c3d080a9015e02ac3a086bd028a0eec65084f51d91094e06083550f260e9445491051a3a1ffc38787190dae1e1c1b7891107e9088e021808d03ba0d540608bf50baa054414a819902ba33ec2bd822307860eec6548e911941088e0e381c5a12a0d820b1c97108d9054e4f78cd8828b07240e38067023204ec40a87d9132a05944d4411f838e036e84a878f033e07242eb846c81830d54161821f23a23ca495f803501ee0954212408d828a010c0a8835501822a8406d808d023e169c552411f876a17542fa857314722a9408f81c710624264456857f0e822a3451f8a82823f05740cc408d81b60ed40b180c11542010c0a8811f07460d540a285d51182230c84a909917ca0724071870302a622443c39181011a0dbc4668741115a29aa06dce8102c5030602181631b1e02a40a881d90b860d540a285d50bde14344708e1501824ddc1fb80530e821d643a880db234e4f7c0ae81e704aa1c0c04688910d5202141d787d70e460cb40e386bd09be20c444b909909321e746974163829a17bc477814d0bde078c0a2822315420d4c0b185a70b522d2c2928eff1615058e1a983c7073605141118aa1038a28e41aa85d5008605442fb84df02c6242c55293f3072e1d043d08eb306023bbc35e820b058e079c392819b84660a920b1c35502a242540cd816317ca331a111c14d0bde078c0a28de10736010c28681c514720d542ea81510bee137c111839704a6242c9f987a10e821af475983010a7e48cc10582c7222a079c6b1425386a60d54021815103362a9a111c1451549071651c85d51182230c84a9099038a2a845f28163194e0d540a2804302a20d4c0cd822304a5058e1aa816284a70d540a2804302a20e6c1a9819b15524fcc3a092a914d907164608a3906aa05140218151029a17bc0f1835303360714111c5a715510716021850d118642644608355028a05441a9819b155215fc9f9874124662a420cdc3c70736246484a816910e2088c0a9416385860f2c10f91d11e520ccc95f803502ba09548e481c4823f0e8c1aa811f000e49aa0a9cce70ea23bba0a2c04306be363c3ab815106aa13543ff8eef06de0b1c0a290090c2105262b98b2282472e145e08635176d047e1aa83a3058647442118f2902a600d2021c04303ae39a402181d70086048c0a483a3029a17bc0ec811f0b4206fc69a8dc9074607bc36e87ad20021d543a78717094217b432693a5085214648968702823f010c1aa8123154205241d1814d07f6094c08f85c707d606fc1e9870503de416c1bb8eef25ce1d040b1819b0ae232ea0cdc5d50bea230c84c8cda823f048c775819b07d6047c091804315420fec12983b50baa05242fa8743118629949908a6a8337010c0a483a3029a066c1f5c12300862a841fd8253076a0d542ea814907460fac2fa93491182057448c8b751df629b2129c3b502ca3bac9a4419b90861b14887918e8247048c2d18a9a82470d5408f85d500861a540608123267e2a9454686a90d4e2684762841b1b31048e02183550d2a0304129811f07f60e240a68eb70336048c534933f052e1aa46cc89ca8d2b094c08f83fb07120ed42ea85f525d24d2407d80e30d2a29a446083b5033e0c2c3338aa511221e3c89d469584a60e2475b8a690ccf)))) (q (q (ReplayFast.packedGroup 6 0x2a5436e84e50a562a0a1a9ca79029a29aa19bc1d1012e006c4fe8e1f0a561b7419b42238666074c0e894090b9e006c2fb88c11186232448c88250fea18d41118247033a33849f88a77068f0e3c3c883b71212124a111d4090f7a27f45298a511b7e088c9a5433383a60744a0480970036283c52f833309be0d1c54389ef0a561b74554434789ca2a62199ca7b0b9e17dc4608333113a29b41578177079a293c6bb834f07b2087c54c91d7150e0ddc071841f09b60a921a1ca6709ca298a19bc4df14ba27bc70f43339182232448c87f50c6a018c53d432d829e422a174cfeb20ce153482742b799662c245f58cb90ff6331214acb2d0afe2b5212fc34104c9025e0e78096849b0abc5724097849a07440e98a7703a2025c129c7ed1495025e123825f03a2025c0bc830d22ee209443d806314d21dfc129425f83a2006c55086451186209412f81d31391097e0e88aa10c8a230c412825f0f7a45dc137425f83a22a8432288c32132209404b801b04be45dc52d425f93fa22ec88d8a0c812f025c126c1d11535025e0e88c89048e06742d181d107160a543de91770272208c41388251232219443d88c300c619145508179065a1e442e983b70c164f442fb8869067e1d9c33891bf09fe21d435684c114ce0f3419b82b70362025c14586f711ce23a412688a704be1dcc39782e8865b0f5c51e4295848e074414a8177154e0cb48bb882312324f443b38252865b168c00d832d0aea35dc52a432d893a203419f876726710a562d18295061a04e4305834114d10c3600d8a5a85c70edc3c8838b033a230446188c9123220943fa93d1036a36fc1868f22852b006c14a882510f60b8c184c06314d90b8e00d8a5e852b45dc52f426f93f20abc4fd4253869e4ce2123c1d11415088e3b3833f2379058658d863515f9053631a908d00c505161a08b0881cb3b7c57040ab80424fb487d80de811b0bc435d404391862094157939c8037006c16880430f7a02540468a2103ba0abc5ca408d85a202ac00dc145011a378400d408d85a2010c046809503ae091a00dc2d1008601b40728573011a051404a801b02a215140b08253029a0abc1118b1684a70abc67d422399d615ec4ad8cd882c30b44021806d01ca15cc0a28095077e006c0a8851b0b9e094c6018741147e303c074c3dd182d0396046814505a2010c04a80e50b4e03a40eb8a3b055e29e2074c0e5011a05141688043012a26c471440e5811a05141688043012a0efc00d806d0b9e17d49a488c302ca426407283a303ae03a41578a7914c2386c9f940e9945628b451d8ef125510396168804300da173c2fa88c3104a02541df934902c223044b180e901ca03b404681450036146c11183bf05a22b445fb80db036606d44b9850084470abc4d1408d83ba051400d82d1008601b4046809502a2088a129cc2715aa0e6408f909e844707646f085731472053650583bf0a36173c1ca8aa51506047c3d0857b0d7a26cc546408d83b202340ee9408811b0774168804300da173c2fa88c3213202541df896301da0e6c00d81d9028a146c04692a90e8205349f98a96829b28ec4fc8923113d02361df934902ca29ac0468929113d05161688043012a006c036814d0446075c1298145052a0abc137854519d6329c7428ef917c90a56168804300da006c1378beb1dfe3474614425385a2088c0eb814d008602542d48b1702a70abc56a414585a2006c11181d7029a09bc0218095077e146c03685cf0a8a258c2fa934901ca23044618165212a20940a982af15fa26749f880af0289054e00d822303ae09bc0a98aca844705341688043048e02520a6c86d00370b4402187bd003605345608223172a075c509422385a2010c3de801b052a0536129814d05a2010c111801b00da075c59d8b4715aa0d0c58b425385a2010c04a814d048f1fb453b414d83ba0b4411183d7029a16ac59e422380360b4402187bd012a088c123825303ae2acc1578aaa84a7091c11182d100861ef49b8424785a2010c3de822300360a52111c01b05a2010c04a8223048e075c12985a31c4e0abc569425385a2010c03685450036091c0eb8281044602541df896301da094c1578b1084a70b44021806d0a8a006c12381d7050202541df896301da2b42123c2d1008601b42a28eeb04460b440218095048e168c12982af14e9094e332824785a2010c04a8223077e258c0768a33055e29ca111c1dd03b2088ca0293aa84470b440a6c043012a01b400d81d90a8a0a041df896301da281a046c3bf269205944ff401b85a2010c3de801b012a053415782471729006e04682d1008601b42a280950036088c15781dd25d9088e00d82d1008602541df808d0b52258c07682af03ba339200dc01b05a2010c04a83bf0b5206ac03685451e4a258c07682471d32339200dc2d10086025403685450446006c12382af25d9091e0ee808c8037094c1848223072a0b440218095048e0efc04685a900da258c293934901da03944618161104a4fc415780af03ba1b04674879108fe1da400d425384460234168804300da0254129857103ba0abc676425384460b440218095077e02342d4806d12c64d240768165055e0774651422385a2010c04a808d0b5201b42a28f2502a61b040ee8c1917e9054e168804300da02541df85a9269205944b180ed17d1023616880430f7a) (ReplayFast.packedGroup 6 0x179c5db400d80d6025c00a8add00fa2efc0068bb0809b26649f8400d876e1e440ce8015175e0e1c8bb81390ae215d44118827104a20b430589190bae230c1a093d10f6a17dc76786ed050a0a9c10a8bab0ce21e4426484c5098221d428285030a3e14743b988f911f6240c48088a70eca216c402881911ae0ac4045800d226a07e4039864f04d6098c04c804d0fc9025e00a801b16ed01ae00a8add00d6025c07080ff0bea17445d5406b802a2b7400d8b4f155e01ac5b983890ba217d415788c30fa6209484c81571a862de20bac17517de45dc5ea417590ba338466a813918e505be0b78ae7055e4524568416f82ae3c74756415ba66a1f145de40ff918603fc412842682af22441b486c4824f1b743e287050e4d045e46188c921321fd403182af0202041645d8b3a82032c245738651168d03fe46188c9104a1fd48bb8063055e2dfc45e8b6481c313d456e801b15562ae42e885f51186232484c87f5128e018c15786dd0d561f144518ab1155a1cac329882e812f005456e807d177e154c461882522ee2ec203ec015158101ae00d8aaf15ba2d3c5bd8553076e0abc17192f90fa62db4376934680c326649e2404582b6069c093401583a6073c00a806b07aa17ac3ca81d1012e069400d8045129205e4423850d0ace060c8f98ddf00f20c4c95d81050d3202842e08408808b005402281d100c2094c20c406183a22a840228061002a173c9cb85f7118620945058a8d1d721fb474a803080c3011403585eb0f2a025c0d285c10d561f1434280e107fe21243d286d70e021ce431693d9032209b200ac1cf008a01ac0e8809702de01f407e80ff029e018400a88470a1a35cc72d841909be0cfc6b386bd1642252c1d88ea314c9005602281d100c201ac03e8097002a4e82030c10100fa025c2868d73087601ac2f581790ace0f943bd884701fe03f40a7816f008a074406e851b00361aa40ab87410a7e22044ba840b000a00d408b84eb1e923e4c7e98fdd00c23fca0abd3970036055c2fb85d114ee299c54b88d514b1055e9cb801b01a6055a080c06b00fa025c080801581fe005407e91e51c8e17ac1f2871f153a0cd401a8e1705920b341bb8a36820317bc0e8804509fa01ac55085eb07ca01f407f809701fa053c0b7801b075a03741ea8795034a396c0e5810105921df43bb831f064a0bcc208853f258e016a080c5cf272e17dc46487f5067e006c06980dd21420c1437591b30a7e220400293b7145a45ac15b407d808a05bc00d83ad00d60f542f5879503a2025c4a4826d154205dc0c8807d07ca040418291b304aa14fc19a888108164e842f784fd0b9e4e5c00d85f7000a230c464882521321fd40ba8a8514aa243c14a41758ae6412420f826482df446c0354129934e334a04ec2af180501160e9809703a201ac0e7804506de2522022c06b07aa1e540e88097034a006c13783ad05b2137c04e804502de09b494b91f3025105be04b806b07aa17ac3ca81a502ee05d40b78dab0446143c0ca87891e120902094c25b236a1eda022c01b012e01ac13782d9013a137c1d685bf07aa17ac3ca8e47025209b407e80ff029e0ccc8d882270656011204ec2d909be006c13783ad03a201ac04b85bf07aa17ac3ca83ff1b260de437e870f0e260274136929723e646d474d84b900ee3ac204ec5bf034a05dc0ba816f04463a6c8e5809c85b30b640e8824684b7428495d825a85b301ac16c801b04de0eb40e894091542173c04b85bf07aa17ac3ca8e47141604a413680fd01fe053c2fb88c3104a00c40548333008a46c41138e5e866716fc29e853f0a220cb62078bc6825306940bb817502520c141c191b304aa053c4e9833485b30744a04806b1542173c04b85bf0bd61e540d283ff1b261c0437e870f0e2e282c295819d1026471c76e85f12092419c461855110c211e42cf8f390a1e1034042426f80d6025c36e868484cb29cc52c806314cd091e1298a76844716fc2cf84830f5101ae0e9806a82f720949c7406b80d6025c11181d11542073c0bd93970036034c2f4817923c21d9c123826f164210641db93d1123a246484c87a1090a138c5188a57140a06748a282d904c909be03580970446074455081cf02f617a40bc91e10ece091c9cb934b16aa29c20bdc0970b82088c0e88aa10a1a17a40bc856723c21a2c3b381cf00d6091c2e9801b281205ec7dd818b06660ebc1e8920908321ecc29e8a2904de061e483891c82f717a40bc91e1034a14342b385c10f2615b43458d7300f2028c243814f0c5e35ac3c282c9006901ae0e9809703a2088c550832d0f7a17a40bc91e10ece073c12385d328120dbc7dd818b06660ebc0bd87b3030e248453b806b06850dbe196850d0bd205e42b385bf1ae601e4082840509de3732199c1791f760ebc235432d8a1a17a40bc856707a244fc6b9807901fa0cb2123c1d1154d088e0e78223048e0ccc0e88a3109c628ca199c1d30666091c0e882230cf6074400d8a5714e22a240a68a6509ca0abc53e8d7714890cce12381d104460fe2123c33303a6173c12385a9033a088c0e8801b06de17dc46188c9104a1fd475c885d19c24fc41a38a9086df16a452b8a5301664d4c789435f962e0cde0a68b088447088c199c1d11471088e0e8809703a60ccc11184df066e091c1af8a7713de204c31f8e0b09390d7e0e88097154a)) (q (ReplayFast.packedGroup 6 0x425443d88c30bf625b42fa85f7057a0b8c03182f309ca3454423865685e734dc4238cb885c7323c2728c82857b4d1c493425f880a097c447846e850322441bb8705054e08543d8801b23c60a0457b8b411b6a179c903876706350a060a482811bc20ed42ea80fb26920cfc0a2815d0d350a0600d8af105022bb20acc4f50e42370c5608061104a21ec4618159052a17dc137895b04be2eda14ac5d116fa018c5b9415982b2149a078c00d01e20af4171829509ea0c141798dfd1ce90bce2d482f3062705bc6a043058b5200545b58c69060a313c3e981f70b52175462f8c5b186e13940bf85f7059223041a78677102d0c163c885d5033e316c62784e50ae64f2c98784352696133c67c42f3855e301a171c2bd01e20b3657382cd15b20abc57542d9959a0abc56f42cd9bfa287a15ec0f1002a026214ac4f501dd09362728b5f055e2d4a092caab055e2ab2078c4f5001a093414a80ef0b52175427a8061104a230c2fb85f50716208c84a85fb12320ed41428489057a03c40928d1a81e3175484a81c9003613946478d4101e2305a15ec92d0a9e4f4468d4295801a13d4077829485771aa423b4295801a13d415d824d02f20e1c5a48b411a8e0e1c5848145052a018a15dc54511360524591828116690a5643c81eb11b10a062728d84849b145c27a8015175e01f42d4838b00c2209441688c3122e17d42fb826f10661014126846f1406223c25a82a70dfe02240ac8bb684df2eac136c4e5173901862d4806084cb3a7c42e425f89e2101423787950a1a179c84b824d085a0504111c1a90445096e5f1895b17ad093620284f1212e11bc216814e8497209403041398b52169455b400d801a04e4676416f877e03b427286d2827300340498e2702de04e2124d1491bf230f2113cc731bf231d20b7c01b02de31e48bb8823212a36a4622416f8baa31e48bb92511046209484a8919118617dc67d815719fa36b46724139801a2c5a049c0151729004e84a89191afe441a006c00d0126004c07a816f183a019e1c585a9076a17548bb8823104a24fc84a891903d2230c2fd81c90f6a17dc32282b100ce132409c885682df05bc60e41ad95e645220b7d17724a2209443d88c300c619146148beb183e32ac61340f580362f82009c093002603d40b781ad055e31741248d2506a232ea0d6c1ad1a96055c6a4857b1a4905be07a816f044e06b2124c2af03ed089e27a838b0b52092414281f7076a175448c87b50dda4d1c65d41f78716018c0f4887882df03d40b781ad855e31720b7cd4b0e0a055c153816f043e32ea0b7c3b5033e35240afc38b0572097a07ac38b0b520ed42ea917724a2208c412909510f6230c15785fb0392018c2fa85f70c8a03c407a41179e3a32d207ac0f518d230dc4c08cab18cd03d607a81571aa22e3c66240f581ea35dc6634013812616a41da85d5003606b408b898d0026321c789857b055e208c4128c930fa6230c0ab85f7192a057c1a88c6c822f006c0b785750ae2045c11382af0b5217542fb87d303ee02cc1a88df906ba31aa0fbc4df071616a41254117822e006c0fb8c9c835b024c00d8c91055e006c0b785710aea13d4244838b0b5217543e981f7035a089c2fb824b824a09264118df4824b0e2c1da85d5212a24640f481c90f6a132409242278f220e2c2d483b50baa067c46088c305c642542eb88250bf61fac0e441f78b523ccc0ab8c9a835b006c64e416f871616a41da85d519964d242fa833f02ba230c4128ef50365024e56a809302f205bc59381ad02b609320d6cdf91665056e0ad88c083070d04335415ba12a056a0b7c2af02f205bc84a88791182018c3228ae701260e240fb8db482df05e41c480930bf605740d688791182242c031816f03062b9c0fbd3ab0baa17d40fb81f99bf22cd20fbcb291a8e2bfa0d6cae70bf617541da81c902f20e2404993ab033e056c2fb864501e2060c4488157048a2cb46fc8db5057206c43c78b3681e32464033819f0f221ed43d984c90ce206b40d880f1062a0af48dd41ad8492092c3184183966237e459c415b8bf605741c488c90fea25b478e8144822f0abc3e9409395aa387459d85d5022e17dc2fa817909120ed40c186450aea13a445088e511ee024c43c890b055e018c45d81011692049441b891f0f6a1ecc3388614824b0ed42ea85fb02b60722049c1830baa045c2fa85750bee19140bc83b5212a17ec0e482af012503c60cf8791062a06c415d816a8127019c24484e911422394407838902b603c40928093062a183a08bc8c1212a17ec157815d022d060e0bc83890baa060c4189095213221e446088bb055e018c2fa810116922b9c1408d471611060e0bc838909ea0ed42ea819f0bf607248a4815d00ce039c08b85f50bee19142ba84c90986049443c890b00c622ec0808b490f221ed448e84c710c21414290851d02d6206c8e187df100207dc04589990fc5049648c931f15ce2d240ab8b470e9223546da411782f20e2427a801b1192045c3fa896d00c60cfc5a48115033202f406492db006a0494573887d161105e600d8af682b7019c27488a10273203c91081ac801b003403e801502722d645d080ff10b904e604b801522ee03fe41288c301c333cc5d24073985a2d8a035cdf9157100360358015012e00345608bb124a215c4039809990d62da2039c15b02ae) (q (ReplayFast.packedGroup 6 0x47bc09d401980fa00640bc801501fe02cc5d2404389ea1b743e286ab03de228c1b29359021a1efa00cc015013201f4006801501ee03e40218b5d09ea1c1412f85a9033a005404b801910f620948bb8bb104da0ec40af8bbc803313d4382825f012e005400d829500c600640e6426d8b7e20949e280a917061edc0b883e5006a163c25b41cd80c616a40e688c30bea4ea45de8b8f24a22dfa0e6c82522ee05245d94043808605e600a8b5c808700545d785a9012e010c43d887f104a21dc84493c50bee04c40548179039a09ba0bcc82522ee00545d84019829e2e0c0b88019006905c60b882c88087018c00a8baf177e010c5c18bab1aee09b20a4c5a910c501f60a4800d00fa175407183b503924254460817882930034071801b00fa17541da81c9212a21e416687b117ce25b4080815315cd040643c87b111820a1457b8063028a04046da88891aee0522166c2cd01c62b542ea83b5039220dc48f909510f2006c1c48af700c62d241328b08862b2c2c45d8b0284cb4c7c3768a8084bf1b743e28726801b00542f7800d03c503a662b8df880d70f0c3c885a9033a22542fb86d31182230c2678ec70b3501364118825049a4f9a021c5a9033a17dc46188c9104a1fd4844834727890036035804301d20034026806197ea339403088c111864254412914910ba30f20abcc7307ba1f4a026c00d009a010c0ab817b863e01840bd88c280c337e466c400d81d201ac0268043001a13d4390806104b7339463b8ccf0b5205bc622406180862fd4006804d09ea1c14153825f01d201ac2ea804304b60182057c01b18f10136074831504ca00540218b97001a146c05880af009a2fd2057c04319c901361ca83c30f2216a40cf804d0bee1b4c23588951182230c07580e7099e42542eb882526c6441c9f887310aaa048405787f8863f2044669404d8b52137c1268823009902c60588cdd1d3e33a218ac265002a010c55982fb96a22e2c42e8825118637e45c642f399d617d446089191da50ade6238cd102de33a2140c3c11d4d0996021800d01d22fd427a8015172e01841328c7704b50996039825b99ca1394667424da12a24646d6424b99a2139467440618b520182074c043162d01ce27a8405140616fc36e8d611ba501ae00a8043172901862fb88c3104a0132021c00d00e60184126804300d6092c12d82af0b5203a212dc7d304b609946fc8bca84cb232462b87f517a6018c3848bc484b7217441288c31bf2316a125cc550b520394604816f22922fec41884f9049503961578c5480d7010c126806100e6003456785a50baa01ac1ee8a1e80d7169400d80e5158e17dc4d088c915d21fd43848ada808701840398015008601ac00a886b169a09945b1406b802a01cc03082b680872aac55b8aad008601aa126c06100e6005414082f3049a096c6fc8e7518b509361268c55055e37f460842f382b60af450f8ae2857b16941ee8ae685030a0415b80ff04b602cc6fc8b56856f2c3c5b04281956e207c556425b9186209442e8c17185218345e8424d9a4231420fccc491a0a37f4680416389ca347a0adc70715c105663e98dfd15e102762d283dc80c301cc006801b013a055c069870507a64d7c03084f9022a037c3548dca80c3055c9cb851b002a05640ad85d502c601840fc85f71bf2139c685857b17f907e64618c57104a217461340618a36055c9cb889102b200540ad81630baa0ddc38281f90bee17d426f80611046209484a887b0bf625b403182bd067e0adc4718d2683f3315c69741638baa006c64581630bee37e42738c8082c70ed42ea801b1182230c84a88250bf6072442e816317c5056e5d28bad138637e20acc157272e005456085d50502093426f815b0bed027604e807309f20454054801501fe0ed40ac838703f216a444993c5067e0d0441188251186096c6fc8c171a820d4465c425b9a62464c65941f9802a02a407f815b02f307e4596415b82b62b520acc01b02f216a49e288251186045e6458df9191d03fe09c8ac101fe4f1204ec073013a05642d4801b04b6045c1798c030ae6307c6078c29182e139c6fc93cb11821bb478187fc85e716a41da85d50bea4d2417d815d1e3a2faa08bc3b5022e0bcc681885526660d4468d42f38b5217542b982f310ba139c9a942f387160a146938d3103ee351c6594117871616a41da85d5033e17d4665934911860d040ae882521124f1442e82d504c24fa408b425b80362f846458c9d01660d441ae8c7082b301cc0ac809c849b006c5648aef15e2164c57c41599baa2b540bc85d5165a056c2fb8df91289027600a8139013a01f2078c4e702b102765d7801b013a17dc5d584e309ca2e6204ec8c3119220943fa809d01e22d720acc4e5173d03c641293c52112067442e8347174d02765a7885d16e101ce00684f501e20564077807309ea1c84126825b060a0c5404e85a9076a067c2b9816f1a7e305c0af82f2862b0ed40cf8c4f0ae6317c5e88c67108e057c61b43058b5217542fa88c118ae425463391491a7d096e2d484f50e42006c3e9825b05b305bc647425b855e096a126c2d9024a169c56b82af15d10496573816f166901ce27a872101de00546e18125060a01cc2fb824d175501ce2e88072860b092c46141598036003427a80f10e42034c00a8705054e05642ea825f050216a40308823104a) (ReplayFast.packedGroup 6 0x436476b8abc8127024c13583f281270fbc807409183ba003203ec16924dd010e5df8ed1176900360068090803319643ae400d803228e403e80b10b4a010c00680190036296c049887f10ee02666fc8a9481270e244b6806304a60cfc534817f1aee02bc9d089c080c3174c030400d801a279405885a50712003400d85cf00fa075c52d81830132204c3f680928163010c00c8a8c81330ed42ea838925d24d242fa80fb01c60574464833f0fea02ba049ca691aee292a021c0430123006453b40438086006451c4055991e22ec6994043808600342e3801b0126052c02a85e703e6256470a90970a1a23840df91b106ca38843e140558126010c03e85d500320034550809100aa2a8404c857d09be1c8450d8ac48127010c03e8019001a006c048809303e237245528a5b1536212c3a4890b11aa42545348b8f1cd9024e77585d50bea07c46e44091876a17541c488c1119242543fa85fb039225b40ae80e3067e02ba021c07d0032003400d80430b4e175404880930296425c0588e310bed024e2d385d51096242c48a88770bee2a9c1268a948123175455080930122015604c8888808701f41c48019001a010c0a58055016621e44b6833f026a2a92057c01b14b6018c05740b382962a9c2868e15076a175484a89190ffa21bc0e488690ac2038c376909723c62a9473688430c9a0ab40449327085e0342058c3891182232484a87f50bf625b40ae93bc815f29a48eb825280ab006403e8aa1001a0154021409187120244460405587122a9c02a8837123e3bec13282528133286c40940558baa0ed40e480e31dfe2a94736842114d1010e03e8019001a024c2a28a9501320154021887880ab17541c4896d067e2a6c00d848d154a4cfc02a88b88087005454d8043049a2a9a04cc3891182199c5538a9b0baa0ed484a81c9123221a426793d10ce2067c3c880eb0bf6168c43a85050a0646ec0b5409387122a840498a9b0c8a024646482af0fea0242049c8c10c8a2a6a048c91912da0cfc5538efb2326292a045c7dd0c8901f600a8019144101861db80fa8087168c715403186ca489200cc1d7001b01f42d48019002a31ec018800d083217dc46188251d710036018801902f6022c00a801900fa00c417d804318f6003407185c10d561f14147870900c22fd407b80f9266a053c2c6809119d614f474b8088812316a44b185f50776230c9c38ca08117005400c807d00620bec021851b18f616a40ce800d01c6006c05887910786150446786d312c620c484a883710722fe441288c1123e10ec0948227263e4fec26081330b0215243988853115e15da021c0310032005463d807d0b520034071801b012605d44118825105a425446189170a8207242fb80b107760efc0458043063e138c53f408b849230fa021c651194d00c600a85ef03c6026400c801518f601f4006801b09ea010c057825b0122006c006801900fa005463d8099008602bc06984890b5203dc07c814f011602cc01885f519d6179c28683e51cc646cc91940318b5223044619095104a426401887a101521af44bd40b38036003400c807d002a31ec04c8043015e33ea048c00d0032005463d809901c6024404b81c9106e247c76940918036003400c807d002a31ec04c8043015e034c2df84f50b52038c07b80f9029e02442a08831104a00c40549237081e00d4288859b19f502462df85a919fe27bc12580910bee05c44618e3f1e5902be27a85a901c61b740398721015e371c07c807500f20adc1799253119d02be2d4817118f20e440488541119e20c43b38ee3104a05cc0da89cd23c102461258e4b1951010e04c8019002a31ec03e800d0086006403e809119f649446764091803202ba021c0e3003602cc0218097039220c44128c7d012237f47118cde816713d4059812719f902ce2e286dd0b520f0c2a088cf12c620c441b876725e24bb45fa8825123e4fc498f80a90dda12ec25c872508ce488a04cc0190125025e1e183bf188d02463e991771881022e84b8f04808713d4390804280fb2c5c00cc0150bde078c03e838b0b52067400680e3003600642ea83b5261e07244189095106e209443c891f2112458404580910132025c4f0917700c60b545e88c27183a2fac3848c290f224c7c14587ee8133209442e80e48123175407183b50392425443c8837106216a49878091181e138c60b409797b2138c5ed4091876a0e2c8b0833f0b5220949e29089033a006c0a4885d04c2024403182d506c61e446978d310ca232ca048c4df190a13947988c7e8117175407183b5039220c44129089026216a484a887922c20cfc9958837261e137c045809101ea27848bb8063184e30745f581711b8d02462d48825278a02a41da838b22c242240ce801b02920abc130892504ce1f4c16a8363012e1b74633408b8912175407183b5039220c441290890b52425443c9161278a0104054838b106e4c3c26f819d00360a1404580f513c20b6c16a82b110b2237c4058609016a02441b180970dba309a045c3b50716175407181c9212a21e48b0833f1062209484485a9278a01040548837261e137c974819d00360524130892504ce022c03182d506c61e4404b86dd0db21b346ad8cc505de1c14537409789722204724408b8036326c26f85c50dba12ec25c8479110239243f788611ea2046c290845f0116))))) (q (q (q (ReplayFast.packedGroup 6 0x38cc0198537131e09442c581150d42042c6cb805d1db203449958b8705a61bb419f92f902020e2c6754089811207e462784d91a1102265c48b9b16be18345cc402583ba0054012824f0bde022406684f500660acc08a87d70d225072044c015004a07444e380130b52022446088c3104a225c09281330272051464e8cfd1ab60ed413b4145802a093c142801302d2390c1b290c919f633141c581e882732ef471c8b76826723243fa88c3118207444e3801302662efc67e8c571ab504ce00985a9104a4fec09989db008245dc1c88919212a00540e8824f033a1e4409c81690786150498f9107107a0d942eb90c91a7e133c07580e710ea1f9c2aa8731034104e65ca89dd177904962d486df168602a44ed93c518f233948828cd9092e33b2044c15f0bed00960ee8015004a13d406686e1024e44a424081050bde02243eb410589ea1b840824025804a00540e88013011207744e387d30b5204942d482810782347c6728d3f191e139c13b85f6811300943e981d1002616a4044812586262efa044c015002616a41408229191d009600a85ef004a1b8406684f5024e0774894848101121f5c082cd812851022600a8025019a13d408a81d10dc2049c8948483021601e402e8d97090216544e381dd1c66004c1c885a90bde0ea401990010a6e0b4c04486a10332159c76c833f0dda0414080c3bd210633ac97c40258026074401281dd020104165df8d4102de31a2080c101138e0e442d484e70bee230446188c912321fd47698b6b07b645145de8d5b18ce136469f402583a2005400986df03ba0094080cba51c1e3152012c0150752271c1c885a9033a139c2fb88c11186232484a8919104a1fd40da81b3015209fc1228ed316d60f6c16a81b10f221afa009c1d703ba2c5c00981dd03a2005401284f9016a0414080824f0e0a22440718ac10baa0ed40e4883121321aa46b38dff0d7a4ac40bc410183de0054012801309f202d45738a410201041659e893d272d040659a8b4715ee02748a48b2d106224f484c8104816b1b7c3e2920a804b07440098015004a141c1278891021a2d0c56083b50baa038c0e4909510f22d1c0808d10804b004c00a80250b420b7c6f0402583de009459a816f164500960928ade8027077458b81d1002a004c0128139016a093c6ea8033127a2cf205ac5a502b624f47288de2804b2d2400984f9002a07bc0128145002a00940f7801309f22cd459680b509c60e3498793cb168e038c37686df041e25820a2c0cd022a0acc3548d771dda4a6c92040b5966a2cb46fc88c1052e0732012c1ef002613e400a802502b6033408a86a901c649042a086ed1da900960f782bd1669004e5a4801303de169c2d28015004a079406680b5049e2d0c0ba4025876e004c0f785a712ca00541c38025049e375406684f5006604543378b0b01c60d049774025870e0edc00981ef0b4a25940e8801502b61b8406684f5024e44a408a848301c6365c02e92ef119e0cfc3b383390289004e5a480250026056400a8b4106462bda0acc06d02b102d63e98dfd166900960f783b512ca00541c38013016a1b8401680cd09ea049c8948e19022a1204071854125de233c41b833f0ece247c43486ed248208cc0129279028902d6009838703de259400a80b502b62c7459284e502f502d6009838703de259400a80b51d5e05ee2fb930f2796230414b80e30dda390c15381eb160902d60e881be80271e440f7819f12ca074400a80130dc2033427a81272252045423c80e30a824ba431288ce80272594009815b163a15cc0bd4013816a05ec2b980131d262c7a0bdceff0f220ed40cf880d12c64d242fa92f90aaa23049368e43099e2c0205ac791076a067c0bd8573101a4d2405a855511e22b8a0f7c1d1158107962d293971d064eaa09cc139127a2b720ecc3c10f220a420dfcae7037e2cd20e6ce43161106fe26c8ac082f72b7c58f8ab5013a2c720bcd39716322cbc56181ed166d05d657c8b2f07424b8a0acc1d1155e056457d416d8b4e1e3c1da85d5033e0e1c98785f70512230c46487ef21321fd476082d712d9031e3ca83d3018e38241088ebd0d7a1b946898003214d058e11187a882bf139c0b1414b8b6a14a20a4c5bf1e5904ee1e5932c826b177c2c440918b1e0242096c22b0c3104a61c38f20824f13d445940878f8a021a04bc3b5012d031e063883e812b0b4404a411b8baa186a07dc6270d2d03d6a02816c81cb1f4c615400d84ba0032036c2d100d9034e09682ce81a3430c51740b58766376a059c3b9050d02462c3892a80d710e49bb4047808e080200ac0911472003605a8091002a0034552857b1519003605985c1001a024400a80b50fa24c9435e8a8d12862a5200ac0b5016600540069405012213bc4f78aa4802b02445418015016a16a404885d501660034068806b152a13940b783570bee292c25688c1135a087c84a8aa117ca29a2035c57b0baa2a3455385bf00d62a52068c091154a00341ab8091016617bc1cf87d1280a17043d593250e9a0794350824103f63b2a05ac091001a07645054005a76e0012035c4e500d500560488015144102ce0598091147102ce0488a9b001a0764059801b012202d452d88bb122a1fcc68740b594ba274450640b3801a0764048830d001a50145468a0b20fe209446180988163436431b8ac2815f) (ReplayFast.packedGroup 6 0x73c078800d020a03845468a0b14960ecc0448098820b03c4070800d002a005c550808b0b9e169c5058a4b15360ecc04481018bea17dc4398812812f03840068015002e2a840458101153622c40068096820303c4070800d002a005c5508101012d027604e8a948203022c5108a0b1272292c54d816d008603fe26f8f2681e302cc074c00d14ed03860068aa4818f04b486840b59d1e0052059c7cd0792480400a409794422a54525809d151902566028a4c810f170c967407d9f963f242a58fc480e712cc8e7405d8f221e3c6ad405586ce4fba026cbe502ca067c1c38341057202ca021c3b50b5215cc4968c57113d00ce1de8c47077232a2011c8c31192022441287f522ee018c65e401385aa0762006c1dd004613e400a800d00ba00cc01180150bde1f5c73080230066010c009801500aa041403e80731482013408b407d8066010c2ea8013001a336467d8ce519fa003c6fc8145118501ce4468341197232cc0748cc480ab0054337800c80670774019404d98f231c47618c9c80670054006824f0066008c2f784f912c201cc03e92cb0575010e0ee8015001a010c2838015001a07440268bbd00862eac0098b95049e008c08092511762256c5d28df9011222441d880551705010e0098015001a07440268095020204e4043891d0646010a04ac1d1009a2ef45ca8bbf076e004c011808924a22ec44ad80e0809b07440268b94810f0e84127834b1376001c4bb88f480fb13e44b0898f040e1aa40f38ed880bb093c448870507a61aa46b38daf08ea1b3c75a8e0c80ab13e45d880f901ee053c0b88ebd08164d5c29f847702fe4d8425381b8809b0054006824f0066004c0e881ab168602a407f400d83ba00340118a4100290036009807d004616a400a800d009a1f4c63c8c8f01da452404e92e91062322c27c80b5127a326c0a58c90809b0034026801300fa008c00a84f9016a01546728cfb013a494466c893d19d9015600985a9004601f41df85d509f2005403680b5111a0cfc1a0805d1a7e32e402a86a9108e019e339824080bb004c03e8023002a042c8a4809d106234bc412893d22ee3522026cc5b188a004c03e8023002a13e405a8c6718ae49446fc8c5d127a3152006c07d001a1f4c6478dfd19390036006801300fa008c00a85ef009a350467e8067021601746ad404d801a01f46fe804d19c9019e6a0809d1a610136009802300fa005404b888d06820cfc27c800d0b5217bc49f8dfd278a422465c80a902621aa408a819926563b6423a817f24b1003603e85d50026008c2d48015001a31a462d8c45009a019c9e28c5d09f202a449e811518aa038c0f6407d83ba008c00a8a410202021c078810100fa0ecc0098023002a13e405a81d117562ef404492511bf22ec449e8ba481130e44461923d1191021e03e801301e2008c00a85ef03a22efc4758ecf00ba25045de407389f202d2036c90b122a42543f981c9133e276a02ec3a909f201cc80092bd26b21aa43858ed88047004c02e80871a320e6400a806d03a2008c4158b9d049e07742838891199e320c07183b525de460c0e44087802a01b401180c7010d01b604485d50026017401185a9002a07746278ccf077e0e2c04a8d19024a320c03689510ae2047c958909f024f1af43a082be824b017400a80230026025468c81dd199e3424085c38b077e17548a480ed10624514977409587521f143d68d09013a340a044c05d03a22e7202ec1dd0026022400a805d03a2008c415824f0b52141c448808701c6025408281c90da620c484a84e510f2339469f89e105c504161dd83b5194d0256218801481130774011805d002600540e88b950b5220ac5d584e50bee23243fa850716ee018c2188b82810f0ea436f87c51cae021a02ec1dd00b901f60e88b9480bb004c2d4801500ba01b404a81d10b9e15cc49688c111864254114807d02de2f9469f89511c5e0d2c653407d972a01f45de405d802616a402e8c4503a22e540b78ce480bb004c2d4808900ba0b643e940d197ba1e2a02ec023011201741da80130b5204142ba810b01a2049c0b781251971049e1da8013186e04961a0888c81a3211c068410b820a15cc00985a918be05bc69b4105860a004a02ec1c1002616a400a83a90dbe1aac3e2805d1cae0cf42ba80d198ba05bc699408980460224068810183a22dda068c0150046004c2d480d10ae615d4080810503a22ef45c18bb111aa200c031850d0e8221ec412859b27f616fc09893c8820b07445da410183a22ed44238bb081a3008c00980d101e20ecc0e88b83068220ac66540f183a22da2068c01303a239dc5de92511762211c5da85cf125a382c7294089802a0ea436f86ab1e2e1f1472b833d10ce017203ec3b30ed9017600a80130b520ea436f87c505be22d43d685830b821984054805d0baa17d44618825278a276c0ab8c7480bb16a40d580f10afa230c41293c516dd00962e985a900f9008e0ee802500ba008c68d801503a2093c14280130ba62e746678d190716022465781f703d2320c00783a125c6340a044c66f0029008e012801500ba074412780131686008c01980a91a362e746678caf06ba340a02ec1dd004a346c0e885ef00ba1f5c012801501121b8406684f5024e0414240912880bb009468d80251876174c0e880150dbe0ea400985a90bde022406684f5024e)) (q (ReplayFast.packedGroup 6 0x18404c4023954a018407f400f801e49d405940178216003400b811f14ee02cc0a68a68802f003400780b3002a004c93a85c11cfe263c939875303cd003e0068023004a004c00780150166005c12780890a4e230448c80ad015e0f1c0378169024502be05980890a4e230448c80ad0c6a230c0579145093a2982057c0b306a602b604480b30a4e230448c9095002a005c00780ad00de33245f28122815b0224059852711921fd4007830914f5022605985cf00260054127808b011202bc1e380ad0b4e17d4460891902d218d40e98ab0815f022405985cf011602bc2d385f51182246431a89fe815f2c640a68b0a811302cc2e7808b001e2c345a585a70bea230446490950fea2f9403190d880df004c747839d1042149a012c06f00260f2c01180150166093c1ce81d30112149c46190c9015e009451140af801e2aa2044c01303a602cc2e7834d0116022405685a70bea23048c98ac0815b022c50640898116003c5a4406f813a008c02180b30a4e018653b83b701122a92021c08b1415008e0118101008601bc009801501660184059808b06bd01862d4806080df00541d48023002601bc85e89350e9a079c939406f802a010c07a83b70116004c6ea80ac8087010c00980150b5202cc030c527118620944ed80a91685010e045800f141d008e0458013001e008c59e80610086174c2fa88c11186232448c88250fea02bc1c880b313b645dc31a80a9043a005403791450d7a36fc86e8ca4815f022c0118b3d0086174c2fa88c32132230448c8061062a18d405940618116008c59e80430ba617d4461882500c245dc0098015016202d405740b180260054127808b167a174c2fa88c307960e7401290c903a62eca057c08b01c10186021802301162cf40098015016a022c59e85d30bea2304009806116260d348c981d3157501860458013001e18dc58c834d2326074c05840438046022c00789568047008c03080430166022c00980af01e216a4063863e81e3053404580131606168c32280c79186209409c40af802602bc2d480c70a4e23044618919104a18d44ed8ca50152041400a40af81e202bc46040f181161914a028b12815f004c00a824f0a8a022c007891902c20f1c0b481d3015d010e0598061008600540458e1d002602d61db80ad81e24be2021c08b0026008c2a280430259025e045912e80c302d404580ad0b9e17d44618825001e341a021c39f001e005485e86e926b226147ea87370ec1008e0458013012e4eac0308aa10b9e17d446088c31232209484c81170c6a005402183b725f21bb493980230629010e009806101164eac04b8aa10b9e17d44618825022e005412788c1123218d484c800f00860f1c092839d062a05a4864812383a6048a021c08b0085049641281170116004c1a6919303a6285208bc08b001e049464f406181164eac00981170ba617d44618825016603d41c383b7101a018497c87670dda04cc09cc015168602a44ed833682670cfc009813b045a0f2c00a86c70752093c2b1899113c609fc75f827a81eb005400980f514ed045e04581170165042e00a80f50025041637490dc81e31bb493940e9849e0f2c4c881e7049e0f2c4c890d1045a1cb410c827a817f3bfc530408b801a022c0598013002a073c0d1809d1442296c77f83ed14d1022e0748013002a073c0598a21074e027477f8a690796022c2e1808702e202fc0a3822b1dd9022e54d808b154903a600680e90f26068c0098015016618ec04e80f1118204147038a5a820b49d4545855281e3004c48c8efb2152296a074c00d016603a404e8013002a073c0d789f30e9a079c9398d4d144103a6059809d05a22a6c32288c112320eac2e481a30026005473f86b5049e25849ac8efb040e3c3c04240b3802a00347474013801a292c085810501d202cc3de811f0266003400a8e8f2812174c1c386e101e2282c0098553152a204c73c8187136503c60788e8e82670034546860d1529004e0ce83870782230446188c9104a1fd49fd801307b504b600680e0824b003c006879b12ad047e006809c822f003c54f8a0f018f031c8bb410b83a602ca082c1cf0167003451080b3149504064528014816739ec04e40ad801e16a42d18b3e813b2a9c007c00f015a006c1d0800d002e027449b87bc813b02b400d80b3001a0e843ca85ef013a0f4c38289a5136a093c86886e10d9e416c2b1831113e21a3417a83e50b06475204ec0ad003602cc2f7800d1e2a0034510800f0fa6003404e8a8c815b003452d800f801a003c0568097154203c654d80c71ac9038658b8ced002a45dc74780c7904a348a056c1cf0159003e00a800f0b820b7a056c015001e2574059912e812f005c00a4043939229d2007c01501c20e4c00680171542022c04b800f00860e9c0e7898b07a6173c54d8a21010e060c05f8a690e0a031a021c3a7039e093c1e980b3001a005c550808b19da021c382905a801f025c0068043002a093c07080171542173c2d3878f151a282c49c800f033a227444880e3152a37e423d8e35118621d441290990a1202b2021c0f1012e03840068015002e2a8404583930b4e282c54d8043144217ac07f88c30112209484c83b127f606d43d0879f14d204c405486bd0e8205dc0b8832d097903fe2e785a70201010e0458a9b1272173c2d38c57008603fc2fb4097812e) (q (ReplayFast.packedGroup 6 0x288204ec09d08ee025a111c2230b76005a145c41f012d09ae00a8aa084d31b640b380ff0631099e1338f9704d23eaa133c26704d63ff2144ce3b02cd0a1e1d287cf0f59070623a81c1012d0a0e0729226850311c431e809684ef18ac04b426f87be0f841c1426d8432234a132c5bf0b6a0e6441290990b3606d460985950d0d098e2f1850d07e212a440e42618f96179416e425f832e14fa04bca8303be025a12dc5852821094e2f1891a84a34abc9fa413588f604d2126c957152a264c116424b9b4e027c296940c80770edc01d424988364604082423b882e24bc20a422d94c229d453c8a010fb6294a115c8cb0cbe22dc2968481082d010e1e58042820b1c0c08242298152234a113c1dd002d04a63e7844080f301e492c411f82fe1de416591e1023d046e08d817880c704a4859806281df13bc077402583e200920f9c24f0222044c4a788d3054507c60978016839f02941c141c1838207c40e781f31ec9088e2dd812e843b1a049a24211a26e4ed2107cd75040f24ec02b940c840b1a8472c42018fae07ac83c41398f221e3c09c403b871200ec1ed41fb8dc61b420fcd141033107de5ca8cf1188907ce0f884471eed07c60e081cf08ba11147b341cf88c2117c6f541c186b24e14231844d2095052e0e9814b077e06020d7c34b22d905b61be8dd882c30edc739410380a6491207ac55d13ea167a032d3831c21017e02f80651f8d03c603b810280070df41b580030d7a09ec37940bb86f6001c17e406d81ea080c078860701760aac78d404f802e04bc0e8817b02c219bc02780610fae04cc37d806d02cb04fc0ad41618182005a09fc1d7002d046e0bb81650af60582072c6550cb61caa059cf19016502f60e981d907b500360f8800d03e600a40eb815b1c023c64411882510f6458405e84030d7a1d040df857b057e0182064d1c7086e25e205ec74103ae07741fb812f016a07ac286853f0a7206442c181b910de07643bf8132816724cc0e0402983ba004a006c1f103ba004c1fb81f303ae056c0f784f5025e3c647008403105a1d0435e891701aa00a4006940f0165003601481ef1e3202f400681ce817b208c84a914902d900a67008f19104a21ec8b0878f033e0ed4411838d0806098c0d882d7055e13d435e84b9019202f408681d703ba00a405a80e513d2051c78e85df035e0c2ca054029801a0abc037400d89ea100c35e84b9021a3c644118919212a1c0c060800d018a088415388710e0a04ca006c3b500524a0c09f90f502361d8ca058989001907ce0978024839b0abc0e641f183a205ea0f7c0cd0dc213d425c41ed8be6471a006c00d195904be006812e83d700344e741e9801a2eea0f2c00d23e10766006922c83a700346e241cf801a2f3a0e6c00d18c507060068d2a837f003469441b3801a30d20d7c00d18dd06960068cb08347003466041a1801a330a0c3c00d1a89060e0068ba2830300345c9417b801a2ee20bcc00d19ed05de0068cd682eb003464c416f801a308a0b6c00d182905a60068c0c82cb00345f94161801a2c520afc00d1655056e0068b4482b3003465b4157801a338a0a6c00d18a5052e0068c42828f00346464145801a34ea09dc00d1a5904e60068d58826700346ab412d801a3192092c00d1849048e1e185e1110a2474418883d038e1d9c32540fd8c0611da028c3cb00a230bc127927301b2079c4c880fd04e61c3410f834f0475047e3af873e81fb3a2c9398051086203640f3827d023e03f407b937b01c6087c1e582370e261c54354927920da1d9ca0e8a18823f014413e820524e603640f382cb1d16087c9bd8237235a19bc0c090ba81b31b6c955405180a2032c00d405180a20d9c74580d907b2276206cc10d1d1500de1db803680a33a2c04d9273049e0f2c08f827b130a01440f380d924ba3af208fc6bd0db6000c07441178ace48bc2b4410b8ef63a72082c1e705e20aa2080c00d03be33da07fc7970f32021207ac203074242d45b3926a81e30e841aa924705da1fa435082c70431038600680b519e9031e05a81d1011102d600680b503be2d140068469001a353c06382af18c2003464b8d4f1ba2013c66040c7801a355c2ec812f0fae11a4036c00d076e04bc6aa8c970af6490c694931f09ea1bb403640b5801a03c400680e1018e02d40ef8b451842355c0068469001a35541da80f518c21c1498680e315e6357a07ac00d1aaa06b469d40e1801a0382078c1df1a9d03860ef8c96818f00343d880b503be1f5c0118b451aaa3084234800d1a9e17641db8dd11982490c98f86ed00da044469d8dfd18c20f2c87c406d8b6a1c9c35e806d182502d600681df025d02ce0068bdf184622ec60d40b18df63572057c5e707a60f9415282570c8102b625592d0813b0c841f4809d1e0e115481b409d88c24f1a04cd1b91e05025e0068d16811730c40424089801a310c2d78b9280df00346304061801a3082027c70507a6087c1a78a6f27020a943be89c505e1010e10f91d8804b00346aa4023801a325a00dc1db002f00345514015960e2a9a009c00d19e9003e69e800d802a069400983d1001e006c127890d011600341d08db3136a079c1548dfb0d9e0a0a00ac00f001a006c009804f012d003e0068a5b001a003c00b8013002a010c04e8aa52322074c510400f8086003c00b809d004a008c0594025951a) (ReplayFast.packedGroup 6 0x14b49b942a58b6e3974a0642a185423f22151c2e90aae153c2a58fe685433f142a68fbe853f3d840b68f6a853b3e0410f8f60853727c41b290f884ab3df47c081bb1ed5055e12a824f01ad051e0a381590682055a14cc115002d0a5e2f18e8c850f096c3c6427583e243aa138c9b7062e150a125c7d70055092641890951c5e21e47804239951a28e43618aa4843741340b69030812716dc10d4005800a024c0c28266813f178c04f92ea812f116404b423188b6025a10fc457012d085627080968427115404b41fb88be025a0fbc44f012d07d622680968377112c04b41b98892025a0c2c445012d05ce221809682db10fc04b4143887a025a0a0c463012d042e23080968213117404b410186fe05b2036c34f00d902be38280ae80cb4b4403240b587ae02d2048c59d012100ce61c803281a7040453c40c5850e07c205dcd9503e102e61b680ba816f179c08540ab8b6a166a053ca1b0a550296a00809c81431954173409f8b6e178c6c4850d281a1a2c29d910b003a08aa03fc451012d01ce8f0850d118d01ae8f1823880c7439c40387a680b314345c391e102e6058a003c0590cc601fc8f184650142018c878806b022a001c20d807302e20422039c06321e222043318059000e106c347807f22464dda003c00700b2220c8f1846501421a3c035811500fe08cc06680c50966220439280730a2a43d2039c4b1110e4db2035c68f0cc601641198883000e478c232806b0e4a01fc050801723360a5c03190f100e6106c04f86b1010a43d4243828d0ef202943a8934d0552084a04fc09f0b3d01ce8cd90f5014e021424088d1006a096403982ea814f0a343bc9155269a120c0c2406b8d1e198c0538017052e01648cd91e308ca1814031806a814f029c00b82970cc601648cd80071106018c87880a104621a3c03f84810d6e4d9c87a8515031615b42ad80b71102300495283cf14961fb40fb40a7802e0a5c33180592336220c8f184650c0a018c347807f083601ac9b3809f8a1a43d2035c7cb0e15018e050800700b2478c2328663043e018c0a0806b0d5e027c00b919b052e499204fc66300b2106c0e88115045e09d4051937702a21bac2a380aa80d7198c02c800723c6119405080630282106c118806b022a08bc13a8d13013e028c232811503a2106c10f80ab26ed027e2328115110601fc04f80a701be24441b280b9200a14b418040b98ac24dda053c0b90376493c2b088d080d7001c02c888323c61194050806302821a3c03f8017052e01ac13a80dd0286092c87a406b802e0a5c33180592336001c8f184650c0a028403181410836087c118868f00fe08540fa8255014e1ac487a808501a601ac8c040d384aa029c2ca935f07a6449402c802f0cea198c00b919b0836028c06981911b121d9c3e78a2103f606e2069c53d03321e8c0ae8a210372034c53b41f5802e0a5c33180592336001c44191e308ca02840318141083601fc01a851102ab4d0c2cf41418d1e01fc25984a3095e04545ad801702aa00d2069c88b14d1018e03180a383ae006a031c063000e198c02c82331106478c11880a3053e0a6c232868f00fe034c17a819903ea05042ad90f483eb005c09781dd0e561c143eb40d3853e0a6c10f80a1000e0164441807f0cc6084c138838301a6050400b810924ba18420a0c88323360a5c0ef84b1247e167a031c0070cc60164119888323c608c4050821f01460a7c14d86ed08ca1a3c03f821503ea045400b919b052e18140ea81db03c2236c3e7861121ea144c2cf829902ba06440a08439083609249ec8a210e82399c0dc8a7b00c629b214cc513033215a417a876714b607ee53b831b14d106e600b8a5d14be048c4fe414180b2478c202866304660284051829f0536119403f8115239e005c01a874b0c2210e492e926705ee1d7a051c4650e4902868f184650466028415087250d1e3f040a092cb095e028414c829d000e016444182310cc61a3c0e581b90b1a028c0fd821304e6165a0fdc2c505ea4c9a0dcc4af0946001c2cf85130daa220417a819882ab43d414b88d0814305049658231000e016444191e30d1e08cc33190f1054606e415284a3055a15b405085e9137a167c0aa82128143001c02c888323c60ab40a092cb054a198c11982a30372365c05086e1000e016444191e32596128c2b690f108ca08c434782331102300495283cf03f61a3c1348639052e1f5a0fdcde903f50ab63478fc0854b001c33180590466220c8f1814125960a8c0dc84650d1e3f04878868f00fe4924137c67d1c6612ec2b484811b7106e687884650d1e01fc2dc84af0b8a005c7e081b90efe1de41948085054a1adc395826f0fad0a961758e36854743c4347807f2245072e2ad856103fd05060e5852f0562001c02c82a30282028e441807f006a3af40518017052e167a151c07f000e016444182b1039614bc8f18405200e1a3c03f90f501c6107405186990b3e173414b85e9037e05ec0a2813300de11ec37a83c309b9072e1188199000e0164441868f056201fc0e582ad054a0a8a156c23100b21a3c03f82ad21e23af40b990f485630164118868f00fe16dc299801705623af487a817303310ac6118868f0a6643c4156c19902fe3f02154c273064d0a8e29e92d305450a962868fc08547443429642978d1e01fc4d542958a1a488c2cf42919ce2)))) (q (q (ReplayFast.packedGroup 6 0x31c97a80c901a227b45398a0101a620c441a85b3073220943f881b5019602a455086890eea09b2068c0c9010e17943e5808b0dda36c40118a69010e17943e587bb1b621f041b2802309e602241b8804d018e0ab426f80d115421a243ba8219152a45244188825141608a478940d197ca20d43f88a950197176c076847b057d03260118a4a818f022404384f30f96008c26f80c9018e27ec5238e95144e16cc23d93c5056220a452688990b764b5a064c9ed23fe3ae2063c153004604f42c88a38809b2a245388a45140a29948a48831104a4d4453892f5151e1e3c15a80a901b209fc85a86cf14ae19040268aa08117008c525808709be008c2798a8d026a2a52044c1e1010f005c011c08703ba13ec09784f50046031c04584fb011215ec0d14089804613ec030408783ba13ec27a802303a2021c04480250192075c0e2815a819305a40bb81830276069476681d702bd031e0b781cd02f1022e0a68169055e05da044d37b02221c549a340878e0a13ec011812f09ea0ab40888891054e095c8f180870dd61c6c32d8276810f13ec27a812f0046044415688910e0a0a9c04381d70236088406783d31222053c8f1808906d20ddc0cc808b016a0bd417e82330191022e12b870525823ad44f4871f041a090a044c0cf025e075c0ca811b1b3a0b6a043c89106d21c141538ee50f9a08d4391405f8e0a0b8201ec1e503d20602011c05f09f60ab4011811301b21c44754822703ae00f427a827d222a1c5c09781ab23c607cc73592c703d60bb4100405f89f60ab4011811301b21c44754822703ae00f427a827d222a1c5409781ab23c607cc1208e6b258e097a01ec03d019d01460d981591bfa068201ec6fd01c2179c28686411c41008e0e4802309f604bc02887d7007a044c06c811103ae072427d812f00a21f5c27a82ad00ca445420b808701120a6c00e8195069e017c36480c6810f2f74156911509a20c3c121403d855a0a7c81e8277007a3df202fc11109f607cc02f405189f6033c02880cb074e021a044c35502a226e438d834480a313ec06781c90046044c06c805106aa05447014051819e04bc07085e7240e4bac3bd8775236606449ec808a804713ec15691e302e6008c1209299021d008e0e4833f02e60ab48f184fb09ea06fc01183a11b76080c1a4871b2532500495a827d12fe00942668fbb0152032c2d890b10296056c7958088804707240b982ad23c613ec09784f50046014403780d101f60872068c2ad23c6471c8dc80d10495008e0e48173055a478c27d84f5004601bc12280f7238e07b485887750432277c11b84cc81ef033c34086890e4608f40708273045e021a011c02523c604bc051824f21a20a9c07b80f900460d948dc814f10a21cf429f424589f60ab48f1812f043b044412541c989f6089a0b9c2ad23c61c7c6dd8241047a05cc27a911514861c7427d812f022607248e386290eba13ec09787d704be033a0e4c8d3148609046dd812f0fae033c2f3850d0f86190434e82e482e70ab48f184fb1af201bc08883e3005500f61568231012e072427d871f007a4a648f1810f854e017e015806e807b1c7c38d825d055a05cc118809703920bbc82e895f202a08cc13e8fff021e017c01e41c98e2e1c5483941c58af60182064c0c904ed06c614f903d05c63df2033c6a900cd01e603c821d1f8106ae38a8276819f009400b80cf0347075c0ad40cf85ee033c15c817b002606ac03681d30356005c03681a3028a06c4030850700de09248a441b18bbe16d41cc819d0f1e07148a481c9038e01bc0718891048a15ec1b081b1037e0c2c27a8f2b01520a6217bc8ed019f089c0678187814601b2067c0a30047056c0118013030e033c0d142f5a22a4fd2179c5b923b9086e179821b00fe061481442f3a0c640e40a1905485df417c0b98f8a85bb0b7481942b7856e40d2174c29f05d10bb67c68097208d0a7e14f81f5012e40aa174cf7d12a60b8e0b9905684e319e4138403d807a302c24d416d82da40b47ab81f5204505b60b6809702e641220b6cf6302da3db216fc56d25b90b767b9809720c90b6e1aa80b485b301fc1098f7885af0b9c80282d58c3e0634013910a85a33b6c0858ef6859f180c04e42cd9ef206e482a42cb8596050c0dc8f6085973dac109902a859345e40414223844640e40a0903e844708c404b9070839f073c2cf41f9842607ec81c418d8c421034243418b831616142db85c3023e078a0c5d137027f04fc81e906904263df209fc13f206a07ec7b0413f80fe025c7ba411f9ae6062a006c00d03be16140bf85830ace478c00685b70b0a05fc2c18569044617fc2dc834b03f202743238199026207846b481d5023e0b0c8d6885f26e228f443793b110463ae44998e7c801b005c6b4817f0696077408f822305861f5c16491e30ade0d940c681990262054400685cb027e3d8427a81fb20690b260bf85830b0a159a0c6d3f504a216fc88a413f8fae40f208fc5bd027d03460c68e4480db004c16482c7002e01b41a78017025e004c05a8e450bce047c37e80d08593005c5c78013018202d2163c06f055e0182162c6a514910afe14584d6857b37bc8b042b983a2005a158c5b3122509561c0840083ef07043018255056207d40fb9072856f3dd40b9905085633dac82c814120ad022e10c808a855b13e427b80168553) (q (ReplayFast.packedGroup 6 0x74c488802507ae0cfc0bd81d903ae05449bb82c502b605744f4810504123a24071810d00b614c40e180ab1061004e01e801703ae0b1c020804f057200f41eb80170046033c0eb806d03a600940ec8012809f005c01180cf01de0544748889b009e1d440e0871918b20812027c355002e033c0a88517060e3bbc97d812b006901061eb806d0e0a0f4c00b8023019e085c1498729016a0b6c33f878902a21ccc7598eef033500f616383d7002e00240608d77001a028c05a401382b60e341ed826510f5003e15c817b07ae1ec4004804f028a37f40374009804a028c0ad801300a2010405888312132304c35e8017001e032c01e838d00124254064810d06c20ae405e928900c10106009803d004a014406580a302b61bec07180c9008204cc6cd81588193005c01188230191010607380eb0146056c2da819f071a07c409c90951232175c0e381331b3620f498f86f10dde133c43a85550e6204840b5881b0fbe142c4c381370e8e3802004c0a302b616d437d819f050a0e340f8813910f221ec3fa90950bae209484c91450162071c15a8f191826427c06d8041011e046400485230fc220244b494168197004c028803d004a0e341ed8879212a02c4071887b104a005c01180a302b603264cc82b4812b17741c683db02c2420c45581bd0c1621e43b7876b0ee21bbc32188750c3a148c08e400f801e014615c817a801f00940098051002e003c09682af024a075c0ad81ad229209240ba4051802e0094009838d012a03240eb815b0b6a0144712879f024e4ac2064c013004a028c0ad80511d9a018204ac01300de025473c8144812b059449087f5123e20dc8a4814722c1022e11e90f10381022600e9244807b0ae401e40638b7635b202ac6a90019001e0038242808b025416e400d80aa003403180c9008a211c70a80890115011604480448193018c301800c80c700340118063002e003402a817f1b12504c103893b0f02478c069910b2842009c064849f00020a5a064c93b281a081c2f1800101a1018e00b800d02fe018c1a780c903ee0ba48fc93ae8193478c716910a80c700340ea80a300aa05fc00e80e1032e4b6c3348063008607dc27691e313ad018e08393af05d2478c38a802b8056292a021c04300c6254c118907280c7050404b904080870a747be400d82fe010c07680630bc6076c1f88253050e18143c081df0b720034885818b003a4b6c11d809c80c7018c021914b01da01540bf80c9027e47e414140c98572028c0f1812f069608040f5906f03f63e32031c34f02e2010c07682b90146078c0008055051a05fc09f81990a6647e4072841700c6478ca1083390ada1e046d14063a5d615ac3c081671c6605240868c32808b005c09780cf0fad010e021817f00c63434a098c4d0195010e0bf80630ad6070438c87131a1a000402a828d01c2065c0518205008603b404585e30f1a1f3c0ef86010b2a30c435d8369019201148fc821b0bf208e2076c1e1044d03860bf834f033101fe0fd818500fe3d52045c2b90115018e0bf91e300c60d3c19c4063a3c6018c9bc40d1a282105c0c6900480c7156408f8781221646e42af877f0ece478c03180cb8146089c045c7d7025e078a031c60103b61c4c08f800100aa0a3438c82a700c61a94042808b118902560fd807f1ebd022e00e93af0f9e078402a828d02fe021435c834f0556066404a92da80c705fc29e893b032e028432a9421096209ba02ac17f00aa000403185e30c06022c6c480cb25d61de43c0910b003a03443e7913c81a3027411580918122034477081411b0503460fd81091b1502461688d868117015403187cf0ebe0d2c02a80630c06076c0bf81990df2027406886470ad5018e02a8017025e022c3af8d6900c5022e097884700c707743eb4055869e022c0318017025e1d7c161817f0046024419c805523c6094416582b6812309d432386590e55022e031808b23c6005c0bf856b0ef24ddc09791b1227a09da045c06302fe1b2c19c87790f02022c9758583063a005c0119377227a0064395408b82fe0ce43c0877928421b2c0cc81510a6a022c3c980910ad9022e89e92c7047d018e0bf85e300c616dc1f891e125d61de43c091e32216009c00e80d303320544365808b0eba1884a1080010ada13cc24340d38a1a178c0bf91e10b6e0d2c172819704c6024a031c34f0bc605fc0cc81db0df2018c13b809d23c617fc19c87812216009c96d82f91e220dcc1ba856d012243ac3108613090d018e03180d10e360a1a068d1e3108a1a0419c92db0ef2034432340638bc6018c8f1884506724b6c874864680c7194c2b585670ef2191c2c2806281a30e9404540cb82a206ba064c1e103aa1e043bc8d6906960b0c0bf80c91de60b4c1b98375019603440a8809e81a3022c3b392e704a202549e78647059d025609881db0bc6082c101808503be0b3c38987190d764dc451e859510de233c41180951e3239f2065c34b1fe903263bc878101160d2c161817f01920ab40cc86a902a203f40e0800726e60bfa064d28305861fa4112803503520cbc3bc85e30696000400687f7039e09642868559040a094413b408b8f9e022a063c27d1471021e97a8a08809b008c02688db002d013604381db0099022e2dd831c809b022401180870bca13cc3e582ad09be022c37687c10f7636c41b28371009a) (ReplayFast.packedGroup 6 0xa424f807f23c600447a980830a8a01b42cf855b1b4a3d32031c65f06b6105c00f801d1afa01ec03140479ef204247b88d910016011c008941f00fe02b634592dd00ae442c00e80d080ff00a424f82de808f3de40848f7100c23644005872f008e00a424f91e31ea6020c2a2806d0b3e156c03f8f4c81072a847e7854f1e99011e6c8800b222a3d446b8851b008e3d2c6be806d00ad008601080b080af0b5c8a04021821605048318021086e405c7e792dd1afa12fc7f6801109563f344db82c91f6900860a0810b20c63bf4005806d0042019c286859f093e0b5478640219ae2478c80b80ad1f6a01b42a28efd001600a424f859f0ada156c0088fed062e26dc426884f23860cec4be80831fbe3f3402b8021237102c63498222811b02348348f7d0372415a048c1a70a2212c2046c08d03f607d4828408d9ed606147ba408980ce00a4968407f8e5e09c2035c06b0e32003a035c03d00fe01ac04e407f807a0064a00406b80d60224422406b80d635f4000850d00da019c048859f05aa105c173801d020901ae89b8413082a187c07981c080ab05b403f816d00aa3d640a18f6480ab05b40dc8213204900e604281e7011900d601a8681013200e407993ae807300d40068019007215e44b5824f21e100e603080350d4a266c00c80a300da00e4104805501ba035c06a80c880ab028c00c8061019e12e4546823914122a5410a8fb080730d54035403580da015405a80350c3e42fc0ca80b101d500d605a8099003201b4067803500b6010406980eb0b0e15940ca86470c823bbc01c4035819e018405a80552506026400c806d01ce03bc33f8e130c8e1e145d48513032a05f47448bcd019600d410d80c9047103be06780b501320064036856b0aca488c0ca80d30a261c4c3ad8eef0d760812073c0cf25060064036869f175203fc0ca817d08de032c2b292230b32034c28982a90e26021477786ba819701b42ae864706064b2c0649120816b0154036819101d615ac33f80b180b62ea204cc0b7019e016c07380b10196026408680b501de19fc0bf9208821b01b43408467001a482403940cb81ce033c05880b70e26016c0278061014606440778467004628840388aa7019639f2038c071155102c6036803b016206440a884a723c1039e04e80e7038202dc02d80cf01c201b40ca91e10d1648241a591b0820b019c0498091003e3682073c0990382065c00380b0819300a40d490c0807714340734019803201b401d8105021a0704048810f00ce143400081ff019223fa087d383260a47e400081ca821b01b438c80b700f2185a082c6a900760064070c1c1000f001c12040c980da007c8fc855b02a900ee04e87190d5204fa00cc0c90d52065406480fb00da02740e0865b085a03fc00c818902ce18cc144401986aa027432d80c9032a03ec0678197067e013c0768061014601b41a780190432144c07e856901c2369c965841b01164b0c4f8829b070a1bb41264019813a196c0e080cf22021bac16080190d66026401d805b0e5100ee06783ad220201b43c28569091e0ebc5468957147208b442a803b141903260ca8197001a041404881c1013a033c036810d00ce0324286809900962f0c3458751092a14b2086c09d0122070403692af2706447425182690d1e08f2082c06d0e321c3405b8079042204fa022c2dd008a3dec109903a81fb01b49c840fb885643fa031c06d0a5900260318008810f021c00440f985e6002207bd25b001103bea09800881d70a1c004409381260022073d2550011039614b800881c30a94004409f813e002206fc94d0011036e130800881a7096c00440d184760022067c1290011033610780088197048c00440c99b120022060c997001102fe46d8008817b22fc00440b787e2002205ac453001102ce3a58008816324ec00440af8f8e0022055c1b700110266a06800880f3184c004406fa5ea0022036c5e30011019e2db800880c3077c004405f8f9e002202dc7cb001101662f2800880a31f54004404f83aa0022021c4f3001101063028008807b180c004402d8bfa0022014c5b90011009600486030085008e34080988043187c9134017817e29ea009c47304ed003e0fb8009801200a400b400987ae003c051800900da04ca004c0170046004c05183d70012033c01086e1019a00b420381ef1c6610340128203016900963ca864100b100860128013002e008c1eb8009019e0ae40e980a302b60e3401e81d9017a00840de887b00be1c1435e81fd152500f60a88355068a1af412a4021804a004c1eb81bf002e008c00480cf0572074c051815b0b6a0e340f881d9016a02f479581bd1156179c286833110f6124424586bd0e82209444b80b3026214fc8cf8967256e3fd2009c00f02660f5c0c38017058e1c1401180cf002600f405180b505b6013c01080670081008615c802126ed013e00b80cf02a2013c104939f0cba0434448404f802e008c06781510e0a0f4c48881f101be045403c8ebd0502144435486a1274614fc2c1911107c9010647f92450e4900f615c81d3058e00f40b282c707a61c1483a8775016e005c01180cf12220094020804f00a202bc75a810505e201dc0a793d90f721aea028c01700461a94392865b0139013e0f891b3094e19643924041a6ee27a475d88aa807b0f4c38290750eea005c067850d0572))) (q (ReplayFast.packedGroup 6 0x1600082ad23c9000e00082ad00de003400180bb000a22040048475111e08f2004c6a90001001600082ad0575000e00080ed055a002453b85cd015e006c546808714162a545538a9b1e2606743c883fc800301840068aa10002000c021800500c21c6c88a84cb001a5004020828b1529001600680010006500438f81b0800700340008043001e35f40124001801a0014a0080110006003400080052802027400580131b7a10dc11e4013a8021b848e087248017017c035800b013a44540308056800b023400181c100021c6411b8004800703b40098003001a5004003400383821a840098001001a00749579115017a1ebc00a825d110205440019180802b00043508013003a4abc88a87af016602f4027823300c2003400a80f91c6601e43898a390566434408380191542006c505850f000648cc93c8741144200cc2ed8071002e16d41f38ec0803b000400280158e320232002c061000a031a009c00d014a0152000c00100c20034009805522e62a8400e80bd00a607049d7804f0caa129400a801f00420664001807d0046009c3cb873700521c4c04640298e4e2fb40168091031d009e0f380390d060a9a011c0610521008600a806103220a8415187870cfe1e0c39d869b0521007e05e804f0caa003400d809b1fc6463c03a82a30f0e01dca1086cb01d2041a00ac197032a0a8c001c04703250006030800d00260154550801d017a014c0e093af009e129400d80a9003e017c028871300020084061800301c6041c8c780f102ae416c9388373005a4014995833f006e00542ed8017119e0af450740038026070435080610036004c02a805303824ebc027808922e6007c389801d0caa0084011893100021294042850f000600b42cf890512de291a001c1c10466000c01684b080470a9c0188157046609ea010c0130382007400f87130002018402a917300a64ebc32a801b27ca035c01782eb0d420214287802d02c5007e009808c803b015408181c080330644040814e80270034030801b002601846c64013801a018400d801300c219b421940138dc200348e094010e49003602e8013003e010c04c92af001a014c9d7803f001d0036006801300ba007c0218099255e006413e400d8026017400f804301324abc0148019014602f401091dd0cfa003400e8023032a009c4228242804f0174030801f0086006400980a30132008495780051471008e0368116801b0034036922713d2188c2b4402180c2014c9f293af244e4a2c007401f8146004c02e80610042007c01e809880430d6c96884132706002c01080f701b208e2010d3830016017c0328238803f0184010801f1412008a00fc0670a1a004c02e9115001a01840368101003e037c06681910c3e159c8f0804b221602b4336836b04f1007e036850d00ce040405b91150df2197c04984d1003e09e41b5836d0f92018c14a80f5013d008e01080ed016e013c03080dd0156008c013802b017e01349b8402b8026017437c850d001a01b401a802b0096065405c40358a1a017400986f90126007400f806d23c2481c0ca807b0172373c29640278026017437c850d001a01b402480270056481c6e7806280571be4049801f00ce4824313868b0cfe121c29684d31b6e06ec6e0402780260a3c8d885f280471434033801300ba037c80e80a10e45008602e80130826187c20a801d221601740099137001d004e02e8021004a004a010c01300ba1c7c0d8805d0026018438a80232532478c38f802a8027004c02e8061019e027401a875f0dce0112009c03b02a2019c286853900ba0034036801300e6129c399867f051e1e12009c0670a1a14e401d805d001a01b400980270f260a3c010859f032237949a6402780760544033850d0a721cf402e800d00da442c010809d004e05f45c38043009646cc6b7856c80bb0ab4034819501f6006402e80fd00b60ab439587270d46399202ec0ed055a01a404c833f009e018406780a300ba0d2c4ab8bff14420f0c3738aa51156282a02ec0ed055a028c0678061009e01a419f8a7700ba288201bca2313ee285c01b8a2480d31aa4034405d943a067c534893915362a945058aa7152a01742d6838d0bc2264c04a84cf057901a615680e10139015e13e8238808f143c39980de804300840238ef7012e3a92023c14104623a82010cd8b1b0e087c6bd4011a3821ca2005c00b002200840dc81f520c5002e0058011004241340fd82cc808309f41338a388043002c0088f691ee2061416640118016004401e905d03ea41da008c03d1f11002e005801105b23dc404b9062802300f40058f89012e41da005c0570042011c02080690106478c80d80290016018483881fb20d6127c03f8011011e3f3c550854f1fe1023e33c800b0a8a01b42cf855b1fe20c5c4db884d2386229c4be89bf1fc21be483e408380d2015c010804700165004422801d275e039424f809880d3015c02180830081015e01080470082002c02b903f00d2020e0fc903080d31c7c82240579afa01b402b80d1003e0074885807b0c3e104c29680cc808f3c2c7558655133501060108f5d1efe1954340804101e6105a020c0290d0219546c8800b280221148f191b900da00747a98f43244e039424f84a51ee2010479f8713011e01a47c14021801600847ae8d9100c23de40848f71008e3e1437c8f4b00c6) (q (ReplayFast.packedGroup 2 0x60308001055a03b4354809d000a000c02c805b017e03049658247017e000435482ad01b6022a001c003154d001600180bd154d000e00d8a0b01da17640018a7707321ec400086a9055a0274002800d000e0cfc1a7826b02c1000e552800d0036000402f806f000602cc36e89af018a4f94053935921ea) (ReplayFast.packedGroup 0 0x400680611541)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37336 : (runProg 6 (evenMask 217) (s37336,get4 s37336 0) p37336).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h60 h64 h68 h76 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37336 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R Z7539 u108 108),(R u1 Z3 1)⟩,⟨(R Z907 u20 20),(R Z4757 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1736,Z5467,Z1736,Z1736⟩,⟨(R u80 Z2477 80),Z6210,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨(R Z139 u68 68),Z3619,Z7844,(R Z139 u68 68)⟩,⟨Z1146,(R Z4861 u8 8),Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R Z5609 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),Z6494,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,Z3856,Z347,Z347⟩,⟨Z1356,(R Z5130 u103 103),Z1356,Z1356⟩,⟨(R u45 Z2084 45),(R Z5753 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2818 120),(R Z6640 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z550,Z4395,Z550,Z550⟩,⟨(R u93 Z1498 93),Z5253,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),(R Z5996 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3045,(R (R Z6873 u64 64) u68 68),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3430,Z7725,(R u65 Z21 65)⟩,⟨(R u84 Z968 84),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1782,(R (R Z5500 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2507 113),Z6272,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1193,Z1193⟩,⟨Z1954,Z5654,Z1954,Z1954⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6542 u108 108),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u1 Z421 1),Z3886,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨Z2140,(R Z5794 u103 103),Z2140,Z2140⟩,⟨(R u120 Z2887 120),Z6676,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4519,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1531 93),Z5278,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R (R Z6027 u64 64) u68 68),Z2329,Z2329⟩,⟨(R Z3182 u64 64),Z6995,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R Z7758 u64 64),(R u1 Z40 1)⟩,⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z4815 u8 8),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1821,Z5535,Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z6376 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z282,Z3758,Z282,Z282⟩,⟨Z1278,(R (R Z5070 u60 60) u124 124),Z1278,Z1278⟩,⟨Z1980,(R (R Z5699 u60 60) u124 124),Z1980,Z1980⟩,⟨Z2751,Z6578,Z2751,Z2751⟩⟩,⟨⟨(R u76 Z489 76),(R Z4042 u8 8),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1414,(R (R Z5180 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2187,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2187,Z2187⟩,⟨Z2946,(R (R Z6730 u64 64) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z724,Z4566,Z724,Z724⟩,⟨(R u29 Z1568 29),Z5312,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2361 109),Z6078,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3261,Z7087,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,(R Z7797 u108 108),(R u1 Z90 1)⟩,⟨(R u24 Z1098 24),(R Z4838 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1837,(R (R Z5578 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z299,Z3813,Z299,Z299⟩,⟨Z1327,Z5106,Z1327,Z1327⟩,⟨Z2031,(R Z5726 u103 103),Z2031,Z2031⟩,⟨(R u120 Z2776 120),Z6606,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z525,Z4318,Z525,Z525⟩,⟨(R u29 Z1476 29),Z5226,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2233,(R Z5956 u68 68),Z2233,Z2233⟩,⟨(R Z2996 u124 124),(R (R Z6847 u64 64) u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4643 u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u80 Z1648 80),(R (R Z5440 u60 60) u124 124),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u45 Z2398 45),Z6134,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z7543,(R u1 Z7 1)⟩,⟨(R u84 Z923 84),(R Z4761 u8 8),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1751,(R Z5473 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2491 49),(R Z6230 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3635,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1151 24),(R (R Z4868 u8 8) u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1924,Z5620,Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z6502,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3868,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1360,(R (R Z5135 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2096 45),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2831,Z6654,Z2831,Z2831⟩⟩,⟨⟨Z556,Z4416,Z556,Z556⟩,⟨(R u29 Z1502 29),Z5258,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),(R (R Z6004 u68 68) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),(R (R Z6877 u64 64) u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3455,Z7736,(R u65 Z25 65)⟩,⟨(R u84 Z972 84),(R Z4800 u8 8),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1789,(R (R Z5507 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R Z6292 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3703,Z247,Z247⟩,⟨(R Z1198 u88 88),(R Z4903 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1962,Z5662,Z1962,Z1962⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6550,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4001 u8 8),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5159,Z1401,Z1401⟩,⟨Z2152,(R (R Z5808 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6682,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4529,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5286 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z6038,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3206,Z7003,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z7769 u108 108),(R u1 Z44 1)⟩,⟨(R u29 Z1050 29),(R Z4820 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,Z5542,Z1825,Z1825⟩,⟨(R u49 Z2530 49),Z6383,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z3764,Z286,Z286⟩,⟨(R u93 Z1292 93),Z5089,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,Z5707,Z1987,Z1987⟩,⟨(R Z2760 u56 56),Z6586,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4179 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u84 Z1441 84),(R (R Z5191 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2192,(R (R Z5850 u60 60) u124 124),Z2192,Z2192⟩,⟨Z2965,(R Z6756 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z748 u16 16),Z4583,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),Z5422,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2365 109),Z6088,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3294,(R Z7145 u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R (R Z7802 u64 64) u108 108),(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1850,(R (R Z5585 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u49 Z2576 49),(R Z6424 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z317,Z3822,Z317,Z317⟩,⟨Z1332,Z5113,Z1332,Z1332⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5731 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2780,Z6614,Z2780,Z2780⟩⟩,⟨⟨(R Z535 u12 12),Z4334,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2238 u108 108),(R Z5964 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3011,(R Z6851 u68 68),Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4687,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5446 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6146,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3328,(R Z7370 u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3385,(R (R Z7551 u64 64) u108 108),(R u1 Z12 1)⟩,⟨Z927,(R Z4769 u8 8),Z927,Z927⟩,⟨Z1758,Z5480,Z1758,Z1758⟩,⟨(R u49 Z2497 49),Z6244,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3645,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1158 24),(R Z4875 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,(R (R Z5635 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2626,Z6514,Z2626,Z2626⟩⟩,⟨⟨(R u80 Z388 80),Z3876,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1369,(R Z5140 u103 103),Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z5773,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2869 120),Z6662,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4459 u60 60) u124 124),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1506 29),Z5262,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),(R Z6012 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6908,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,Z7743,(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),(R Z4804 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1812 u103 103),Z5522,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),Z6364,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z265,Z3729,Z265,Z265⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5061,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨Z1968,Z5675,Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z6564,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,(R Z4012 u8 8),Z459,Z459⟩,⟨Z1406,Z5164,Z1406,Z1406⟩,⟨Z2179,(R (R Z5815 u60 60) u124 124),Z2179,Z2179⟩,⟨(R u49 Z2907 49),Z6694,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z693 u16 16),Z4547,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2337 45),Z6052,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z7011,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R Z7775 u64 64),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),(R Z4826 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,(R Z5551 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2549 113),Z6392,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z3783,Z291,Z291⟩,⟨Z1307,(R Z5094 u103 103),Z1307,Z1307⟩,⟨Z1994,Z5716,Z1994,Z1994⟩,⟨Z2768,Z6594,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z501 76),Z4210,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u84 Z1450 84),Z5211,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2203,(R (R Z5860 u60 60) u124 124),Z2203,Z2203⟩,⟨Z2982,(R Z6801 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4604,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2384 45),Z6102,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u120 Z3305 120),(R Z7169 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R Z7818 u108 108),(R u1 Z104 1)⟩,⟨Z1138,(R Z4850 u8 8),Z1138,Z1138⟩,⟨(R Z1867 u68 68),(R (R Z5595 u60 60) u124 124),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2586 49),Z6432,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3842,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1348,(R Z5119 u103 103),Z1348,Z1348⟩,⟨Z2069,Z5737,Z2069,Z2069⟩,⟨Z2804,Z6622,Z2804,Z2804⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4357 u60 60) u124 124),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),Z5238,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,(R Z5976 u68 68),Z2243,Z2243⟩,⟨Z3018,(R Z6858 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4723 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5458,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2456 u64 64),Z6156,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3335,Z7383,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R (R Z7617 u64 64) u108 108),(R u1 Z16 1)⟩,⟨(R Z958 u20 20),(R Z4774 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1762,(R Z5487 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2502 49),Z6260,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z218,Z3675,Z218,Z218⟩,⟨Z1186,(R (R Z4882 u8 8) u103 103),Z1186,Z1186⟩,⟨Z1947,Z5646,Z1947,Z1947⟩,⟨(R (R Z2652 u20 20) u60 60),Z6534,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z5146,Z1381,Z1381⟩,⟨Z2133,(R (R Z5786 u60 60) u124 124),Z2133,Z2133⟩,⟨(R u120 Z2877 120),(R Z6670 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4476,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u29 Z1510 29),Z5268,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),(R Z6020 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6951,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R Z7749 u108 108),(R u1 Z36 1)⟩,⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R (R Z4810 u8 8) u60 60) u124 124),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R Z1817 u103 103),Z5531,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,Z6370,Z2522,Z2522⟩⟩,⟨⟨Z275,Z3738,Z275,Z275⟩,⟨(R u29 Z1255 29),(R Z5065 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1973,Z1973⟩,⟨(R u113 Z2726 113),Z6570,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z478,(R (R (R Z4037 u8 8) u60 60) u124 124),Z478,Z478⟩,⟨Z1410,(R Z5171 u103 103),Z1410,Z1410⟩,⟨(R Z2183 u108 108),(R Z5827 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2933 113),(R Z6706 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z708 80),Z4556,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1564 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z6068,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3242,(R Z7026 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R Z7786 u64 64),(R u65 Z71 65)⟩,⟨(R u93 Z1088 93),(R (R Z4830 u8 8) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1833,(R Z5560 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6408,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z295,Z3799,Z295,Z295⟩,⟨Z1317,Z5101,Z1317,Z1317⟩,⟨Z2001,(R (R Z5722 u60 60) u124 124),Z2001,Z2001⟩,⟨(R u120 Z2772 120),(R Z6600 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z505,Z4246,Z505,Z505⟩,⟨(R u29 Z1468 29),Z5215,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,Z5868,Z2229,Z2229⟩,⟨Z2992,(R (R Z6841 u68 68) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4615,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u24 Z1611 24),Z5434,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u45 Z2394 45),Z6118,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3317,Z7249,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R (R Z7831 u64 64) u108 108),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),(R Z4857 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,(R (R Z5605 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2590 49),Z6442,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z332,Z3852,Z332,Z332⟩,⟨Z1352,Z5125,Z1352,Z1352⟩,⟨(R u120 Z2075 120),Z5746,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z2811 u56 56),(R Z6632 u108 108),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u76 Z545 76),Z4384,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1494 93),Z5245,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5988 u68 68),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3041,(R (R Z6864 u68 68) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z901,(R Z4753 u8 8),Z901,Z901⟩,⟨Z1723,Z5463,Z1723,Z1723⟩,⟨(R (R Z2460 u16 16) u64 64),Z6180,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3342,Z7523,Z3342,Z3342⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,Z7540,(R u1 Z4 1)⟩,⟨(R u84 Z920 84),(R Z4758 u8 8),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1737,(R (R Z5470 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u80 Z2481 80),Z6212,(R u80 Z2481 80),(R u80 Z2481 80)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3620,Z7846,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1147 u88 88),(R (R (R Z4865 u8 8) u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5614 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),Z6496,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z348 u103 103),Z3857,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1357,Z5131,Z1357,Z1357⟩,⟨(R u45 Z2089 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2820 120),(R (R Z6650 u64 64) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z551,(R (R Z4409 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1499 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),(R Z5998 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3046 u124 124),(R Z6874 u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3451,Z7733,(R u65 Z22 65)⟩,⟨(R u84 Z969 84),(R Z4782 u8 8),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1783,Z5501,Z1783,Z1783⟩,⟨(R u113 Z2508 113),Z6274,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z4895 u8 8) u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1956,(R Z5655 u103 103),Z1956,Z1956⟩,⟨(R u120 Z2666 120),(R Z6544 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3989 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R (R Z5154 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2146,Z5797,Z2146,Z2146⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6678,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4521 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z5280,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,Z6996,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,Z7761,(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z4816 u8 8),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1822,Z5537,Z1822,Z1822⟩,⟨(R u49 Z2527 49),Z6378,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3759,Z283,Z283⟩,⟨(R u93 Z1281 93),Z5071,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1981,Z5701,Z1981,Z1981⟩,⟨Z2754,Z6580,Z2754,Z2754⟩⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5181,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R Z2188 u108 108),(R (R Z5840 u60 60) u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2952,(R Z6743 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4578 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),Z5418,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2362 109),Z6080,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3263,(R Z7106 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,(R Z7798 u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z1099 24),(R Z4839 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1838,Z5579,Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6418,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1328,(R Z5107 u103 103),Z1328,Z1328⟩,⟨Z2032,(R Z5727 u103 103),Z2032,Z2032⟩,⟨Z2777,Z6608,Z2777,Z2777⟩⟩,⟨⟨Z528,Z4319,Z528,Z528⟩,⟨(R u29 Z1483 29),(R Z5227 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2235,(R Z5958 u68 68),Z2235,Z2235⟩,⟨Z2997,(R Z6848 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z827 80),(R (R Z4663 u60 60) u124 124),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u80 Z1651 80),Z5441,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2409 109),Z6136,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,Z7285,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7544,(R u1 Z8 1)⟩,⟨(R u84 Z924 84),(R (R (R Z4765 u8 8) u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1753,Z5474,Z1753,Z1753⟩,⟨(R u49 Z2492 49),(R Z6232 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3639,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1152 24),(R Z4869 u8 8),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1934,(R (R Z5622 u60 60) u124 124),Z1934,Z1934⟩,⟨(R u113 Z2615 113),(R Z6508 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3873,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1363,Z5136,Z1363,Z1363⟩,⟨Z2107,(R Z5766 u103 103),Z2107,Z2107⟩,⟨(R Z2839 u103 103),Z6656,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z557,Z4418,Z557,Z557⟩,⟨(R u29 Z1503 29),Z5259,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),(R Z6006 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3050 u124 124),(R (R Z6880 u64 64) u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3456,(R Z7740 u64 64),(R u65 Z26 65)⟩,⟨Z979,(R Z4801 u8 8),Z979,Z979⟩,⟨Z1799,Z5516,Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z255,Z3704,Z255,Z255⟩,⟨(R Z1199 u88 88),Z5058,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1963,Z5666,Z1963,Z1963⟩,⟨(R u49 Z2682 49),Z6552,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4006 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5160,Z1402,Z1402⟩,⟨Z2156,Z5809,Z2156,Z2156⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6683,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z671,(R (R Z4542 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),Z6046,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,Z7004,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,Z7770,(R u1 Z45 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1826,(R Z5543 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2531 49),Z6384,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z287,Z3765,Z287,Z287⟩,⟨(R u93 Z1293 93),Z5090,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1989,Z5708,Z1989,Z1989⟩,⟨(R u120 Z2762 120),Z6588,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u76 Z498 76),Z4194,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1442 76),Z5192,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2197,(R (R Z5851 u60 60) u124 124),Z2197,Z2197⟩,⟨(R Z2970 u60 60),(R Z6759 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4586,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),(R Z5423 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2381,Z6090,Z2381,Z2381⟩,⟨(R u120 Z3298 120),Z7150,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3582,Z7803,(R u1 Z101 1)⟩,⟨(R u24 Z1111 24),(R Z4847 u8 8),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1856,(R Z5590 u103 103),Z1856,Z1856⟩,⟨(R u49 Z2577 49),Z6426,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z318,Z3823,Z318,Z318⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨(R (R Z2056 u8 8) u56 56),Z5733,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2785,Z6616,Z2785,Z2785⟩⟩,⟨⟨(R Z536 u12 12),Z4336,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),Z5234,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2239 u108 108),(R Z5966 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3012,(R (R Z6855 u64 64) u68 68),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4698 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5451 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2424 109),Z6148,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3330,Z7375,Z3330,Z3330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3390,Z7559,(R u1 Z13 1)⟩,⟨Z934,(R Z4770 u8 8),Z934,Z934⟩,⟨Z1759,(R Z5482 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2498 49),Z6252,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3649,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1160,(R (R Z4877 u8 8) u103 103),Z1160,Z1160⟩,⟨Z1941,Z5636,Z1941,Z1941⟩,⟨Z2628,Z6518,Z2628,Z2628⟩⟩,⟨⟨(R u80 Z394 80),Z3877,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1370,Z5141,Z1370,Z1370⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2871 120),Z6664,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u76 Z594 76),Z4463,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1507 29),Z5263,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),(R Z6014 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6909,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3463,Z7745,(R u65 Z31 65)⟩,⟨(R u84 Z1019 84),(R (R Z4805 u8 8) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1813 u103 103),(R Z5524 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),Z6366,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z3732,Z267,Z267⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),Z5062,(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨Z1969,(R (R Z5677 u60 60) u124 124),Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R Z6566 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,(R Z4013 u8 8),Z465,Z465⟩,⟨Z1407,(R Z5165 u103 103),Z1407,Z1407⟩,⟨Z2180,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4550,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z5296,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),Z6058,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3234 u64 64),(R Z7016 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R Z7776 u108 108),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R Z4827 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5554,Z1830,Z1830⟩,⟨(R u113 Z2550 113),Z6396,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z3793,Z292,Z292⟩,⟨Z1309,Z5095,Z1309,Z1309⟩,⟨Z1995,(R Z5717 u103 103),Z1995,Z1995⟩,⟨Z2769,Z6596,Z2769,Z2769⟩⟩,⟨⟨Z502,Z4211,Z502,Z502⟩,⟨(R u76 Z1451 76),Z5212,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2204,(R (R Z5861 u60 60) u124 124),Z2204,Z2204⟩,⟨Z2989,(R Z6813 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4611 u60 60) u124 124),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1594 93),Z5429,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2385 45),Z6106,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3306,Z7180,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z113,Z3591,(R (R Z7822 u64 64) u108 108),Z113⟩,⟨Z1139,(R (R Z4851 u8 8) u103 103),Z1139,Z1139⟩,⟨(R (R Z1868 u68 68) u108 108),Z5599,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2587 49),Z6434,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z324 u8 8),Z3845,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1349,Z5120,Z1349,Z1349⟩,⟨(R u120 Z2070 120),(R (R Z5740 u60 60) u124 124),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2805,Z6624,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z542 76),Z4361,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),(R Z5239 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2247,(R Z5978 u68 68),Z2247,Z2247⟩,⟨(R Z3023 u60 60),(R Z6860 u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4727 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5459,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u16 16),Z6158,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3337,Z7390,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z7618,(R u1 Z18 1)⟩,⟨(R Z959 u20 20),(R Z4775 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1763,Z5489,Z1763,Z1763⟩,⟨(R u49 Z2504 49),Z6262,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3679,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1187,Z1187⟩,⟨Z1948,(R (R Z5650 u60 60) u124 124),Z1948,Z1948⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6536,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z5147,Z1382,Z1382⟩,⟨Z2136,(R (R Z5787 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u120 Z2878 120),(R Z6671 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z618,Z4492,Z618,Z618⟩,⟨(R u93 Z1527 93),(R Z5269 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),(R Z6022 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z6952 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R Z7751 u108 108),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4811 u8 8),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1818,Z5532,Z1818,Z1818⟩,⟨(R u49 Z2523 49),Z6371,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z276,Z3739,Z276,Z276⟩,⟨(R u29 Z1260 29),Z5066,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1974,(R (R Z5690 u60 60) u124 124),Z1974,Z1974⟩,⟨Z2731,Z6572,Z2731,Z2731⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1411,(R (R Z5175 u60 60) u124 124),Z1411,Z1411⟩,⟨(R Z2184 u108 108),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2934 113),(R Z6708 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4558 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1565 29),Z5306,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),Z6070,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3258,Z7029,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3547,Z7789,(R Z87 u68 68)⟩,⟨Z1091,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1091,Z1091⟩,⟨Z1834,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z3800,Z296,Z296⟩,⟨Z1321,Z5102,Z1321,Z1321⟩,⟨Z2002,Z5723,Z2002,Z2002⟩,⟨(R u120 Z2773 120),(R Z6602 u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z510,Z4250,Z510,Z510⟩,⟨(R u29 Z1471 29),Z5216,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,(R (R Z5872 u60 60) u124 124),Z2230,Z2230⟩,⟨(R Z2993 u124 124),(R Z6842 u68 68),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4619,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5435 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2395 45),Z6120,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3318,Z7257,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R (R Z7832 u64 64) u108 108),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R Z4858 u8 8),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),Z5606,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2591 49),Z6444,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z334,Z3853,Z334,Z334⟩,⟨Z1353,Z5126,Z1353,Z1353⟩,⟨(R u120 Z2076 120),(R (R Z5750 u60 60) u124 124),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2812 u56 56),(R Z6634 u108 108),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u76 Z546 76),Z4386,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),Z5246,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5990 u68 68),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3042,(R (R Z6866 u68 68) u108 108),Z3042,Z3042⟩⟩,⟨⟨(R Z904 u20 20),(R Z4754 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1733,Z5464,Z1733,Z1733⟩,⟨(R (R Z2461 u16 16) u64 64),Z6182,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3351,Z7531,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z7541,(R u1 Z5 1)⟩,⟨(R u84 Z921 84),(R Z4759 u8 8),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1749,Z5471,Z1749,Z1749⟩,⟨(R Z2482 u108 108),Z6214,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3632,(R Z7848 u64 64),(R (R Z163 u8 8) u12 12)⟩,⟨Z1148,(R Z4866 u8 8),Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R Z5617 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),Z6498,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3861,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1358,Z5132,Z1358,Z1358⟩,⟨(R u45 Z2090 45),Z5760,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2822 120),(R (R Z6651 u64 64) u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z554,(R (R Z4410 u60 60) u124 124),Z554,Z554⟩,⟨Z1500,Z5256,Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z6000 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),(R Z6875 u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3452,(R Z7734 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),(R Z4783 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1787,Z5502,Z1787,Z1787⟩,⟨(R u113 Z2510 113),Z6278,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z4901 u8 8) u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1957,Z5656,Z1957,Z1957⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6546,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3992 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,(R Z5157 u103 103),Z1396,Z1396⟩,⟨Z2150,(R (R Z5799 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6680,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4523 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6030,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3202,(R Z7000 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R Z7762 u64 64),(R u1 Z42 1)⟩,⟨Z1042,(R Z4817 u8 8),Z1042,Z1042⟩,⟨Z1823,(R (R Z5539 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2528 49),Z6380,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z284,Z3762,Z284,Z284⟩,⟨(R u93 Z1286 93),Z5072,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,(R (R Z5705 u60 60) u124 124),Z1983,Z1983⟩,⟨(R Z2757 u56 56),Z6582,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z495,Z4146,Z495,Z495⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5184 u60 60) u124 124),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2189,(R (R Z5844 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2953,(R Z6754 u68 68),Z2953,Z2953⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4579 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z5419,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6082,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u120 Z3292 120),Z7137,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R Z7800 u108 108),(R u1 Z92 1)⟩,⟨Z1105,(R Z4840 u8 8),Z1105,Z1105⟩,⟨Z1845,Z5580,Z1845,Z1845⟩,⟨Z2574,Z6420,Z2574,Z2574⟩⟩,⟨⟨Z314,Z3818,Z314,Z314⟩,⟨Z1329,Z5108,Z1329,Z1329⟩,⟨Z2035,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2035,Z2035⟩,⟨Z2778,Z6610,Z2778,Z2778⟩⟩,⟨⟨Z531,Z4330,Z531,Z531⟩,⟨(R u93 Z1484 93),Z5228,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2236 u108 108),(R Z5960 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2998 u124 124),(R (R Z6849 u68 68) u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4671,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z5442,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2411 109),Z6138,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,Z7312,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7545 u64 64),(R u1 Z9 1)⟩,⟨(R u84 Z925 84),(R Z4766 u8 8),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1755,Z5476,Z1755,Z1755⟩,⟨(R u49 Z2493 49),Z6238,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3641,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u24 Z1154 24),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1936,(R Z5627 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2616 113),Z6510,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3874,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1364,Z5137,Z1364,Z1364⟩,⟨(R u109 Z2110 109),(R (R Z5771 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2867 120),Z6658,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z558,Z4441,Z558,Z558⟩,⟨(R u29 Z1504 29),(R Z5260 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),(R Z6008 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3051,(R (R Z6882 u64 64) u68 68),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,(R Z7741 u108 108),(R u65 Z27 65)⟩,⟨Z980,(R Z4802 u8 8),Z980,Z980⟩,⟨Z1800,(R (R Z5518 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z256,Z3706,Z256,Z256⟩,⟨Z1200,Z5059,Z1200,Z1200⟩,⟨Z1966,Z5667,Z1966,Z1966⟩,⟨(R u49 Z2693 49),Z6554,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4009 u8 8),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,(R (R Z5162 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2170,Z5810,Z2170,Z2170⟩,⟨Z2893,(R Z6686 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z688,(R (R Z4543 u60 60) u124 124),Z688,Z688⟩,⟨Z1552,(R Z5290 u103 103),Z1552,Z1552⟩,⟨(R u45 Z2335 45),Z6048,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,(R Z7008 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z61,Z3503,Z7771,Z61⟩,⟨Z1065,(R Z4824 u8 8),Z1065,Z1065⟩,⟨Z1827,Z5545,Z1827,Z1827⟩,⟨(R u49 Z2532 49),Z6386,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z289,Z3767,Z289,Z289⟩,⟨(R u93 Z1299 93),Z5092,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1990,(R Z5709 u103 103),Z1990,Z1990⟩,⟨(R u120 Z2763 120),Z6590,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4196,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1445 76),Z5208,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,⟨Z2978,(R Z6774 u68 68),Z2978,Z2978⟩⟩,⟨⟨Z776,Z4595,Z776,Z776⟩,⟨(R u93 Z1591 93),Z5424,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2382,Z6094,Z2382,Z2382⟩,⟨(R u120 Z3299 120),(R Z7153 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,Z7810,(R u1 Z102 1)⟩,⟨Z1114,(R Z4848 u8 8),Z1114,Z1114⟩,⟨(R Z1865 u108 108),Z5591,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2578 49),Z6428,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z320,Z3825,Z320,Z320⟩,⟨Z1342,Z5117,Z1342,Z1342⟩,⟨Z2067,(R (R Z5735 u60 60) u124 124),Z2067,Z2067⟩,⟨Z2787,Z6618,Z2787,Z2787⟩⟩,⟨⟨(R Z537 u12 12),(R Z4338 u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1488 93),Z5235,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2240 u108 108),(R Z5968 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3016,(R (R Z6856 u68 68) u108 108),Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4699 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5456 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2433 u103 103),Z6150,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3331,(R Z7378 u108 108),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3412,(R Z7604 u64 64),(R u1 Z14 1)⟩,⟨Z936,(R Z4771 u8 8),Z936,Z936⟩,⟨Z1760,(R Z5483 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2499 49),Z6254,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3651,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1165,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z1165,Z1165⟩,⟨Z1943,Z5637,Z1943,Z1943⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6520,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3878,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1376,Z5143,Z1376,Z1376⟩,⟨(R u109 Z2122 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2872 120),Z6666,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4469,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R Z6016 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6949,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R Z7747 u64 64),(R u65 Z34 65)⟩,⟨(R u84 Z1024 84),(R Z4806 u8 8),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1814 u103 103),Z5527,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),Z6368,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3733,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5063,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨Z1971,Z5679,Z1971,Z1971⟩,⟨(R u113 Z2719 113),(R Z6567 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,(R Z4014 u8 8),Z466,Z466⟩,⟨Z1408,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1408,Z1408⟩,⟨Z2181,(R Z5823 u103 103),Z2181,Z2181⟩,⟨(R u113 Z2927 113),(R Z6698 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z695 u16 16),Z4553,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2339 45),Z6062,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3235 u64 64),(R Z7017 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,(R Z7777 u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z4828 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,(R (R Z5556 u60 60) u124 124),Z1831,Z1831⟩,⟨(R u113 Z2551 113),(R Z6398 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z3794,Z293,Z293⟩,⟨Z1310,(R (R Z5099 u60 60) u124 124),Z1310,Z1310⟩,⟨Z1996,Z5718,Z1996,Z1996⟩,⟨Z2770,(R Z6598 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z503,(R (R Z4242 u60 60) u124 124),Z503,Z503⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5213,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2205,(R (R Z5866 u60 60) u124 124),Z2205,Z2205⟩,⟨Z2990,(R Z6839 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4613,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1595 93),Z5432,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2386 45),Z6114,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3310 120),Z7207,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R Z7825 u108 108),(R u65 Z125 65)⟩,⟨Z1140,(R Z4852 u8 8),Z1140,Z1140⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5600 u103 103),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2588 49),Z6436,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3847,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1350,Z5122,Z1350,Z1350⟩,⟨(R u120 Z2072 120),(R (R Z5744 u60 60) u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2807,(R Z6626 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u76 Z543 76),Z4381,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1492 93),Z5242,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2253,(R Z5980 u68 68),Z2253,Z2253⟩,⟨Z3037,(R (R Z6862 u64 64) u68 68),Z3037,Z3037⟩⟩,⟨⟨Z883,Z4731,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5461 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6162,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3339,Z7493,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,Z7625,(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R (R Z4776 u8 8) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,(R (R Z5491 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2505 49),(R Z6268 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,(R Z4887 u8 8),Z1191,Z1191⟩,⟨Z1950,(R (R Z5651 u60 60) u124 124),Z1950,Z1950⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6538,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,Z5148,Z1388,Z1388⟩,⟨Z2138,(R Z5791 u103 103),Z2138,Z2138⟩,⟨(R u120 Z2880 120),(R Z6672 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4503 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R Z6024 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3179 u64 64),Z6954,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R (R Z7753 u64 64) u108 108),(R u1 Z38 1)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4812 u8 8),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z1819,Z5533,Z1819,Z1819⟩,⟨(R u49 Z2524 49),Z6372,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z277,Z3741,Z277,Z277⟩,⟨(R u29 Z1261 29),Z5067,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1975,Z5691,Z1975,Z1975⟩,⟨Z2734,(R Z6574 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4039 u8 8) u60 60) u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1412,Z5176,Z1412,Z1412⟩,⟨(R Z2185 u108 108),(R Z5831 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2939 113),(R Z6712 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z715,(R Z4560 u103 103),Z715,Z715⟩,⟨(R u29 Z1566 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2359 109),(R Z6074 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3259,(R Z7030 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z88,Z3550,(R Z7790 u64 64),Z88⟩,⟨Z1095,(R Z4836 u8 8),Z1095,Z1095⟩,⟨Z1835,(R (R Z5569 u60 60) u124 124),Z1835,Z1835⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z297,Z3810,Z297,Z297⟩,⟨Z1322,Z5103,Z1322,Z1322⟩,⟨Z2003,Z5724,Z2003,Z2003⟩,⟨(R u120 Z2774 120),(R Z6603 u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z512,Z4314,Z512,Z512⟩,⟨(R u29 Z1472 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2231,Z5935,Z2231,Z2231⟩,⟨(R Z2994 u124 124),(R Z6843 u68 68),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4623 u103 103),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u80 Z1638 80),Z5436,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2396 45),Z6126,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3319,Z7266,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7834,(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),(R Z4859 u8 8),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1885 45),Z5607,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2602 113),(R Z6446 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3854,Z340,Z340⟩,⟨Z1354,Z5127,Z1354,Z1354⟩,⟨(R Z2078 u103 103),(R (R Z5751 u60 60) u124 124),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2815 120),(R Z6636 u108 108),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u76 Z547 76),Z4388,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),(R Z5250 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R Z5992 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z905 u20 20),(R Z4755 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1734,(R Z5465 u103 103),Z1734,Z1734⟩,⟨(R u80 Z2471 80),Z6184,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3352,Z7534,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3361,Z7542,(R u1 Z6 1)⟩,⟨(R u84 Z922 84),(R (R Z4760 u8 8) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1750,Z5472,Z1750,Z1750⟩,⟨(R u49 Z2490 49),Z6218,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3633,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1149 24),(R Z4867 u8 8),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1920 u103 103),Z5618,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z6500,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3866,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1359,Z5133,Z1359,Z1359⟩,⟨(R u45 Z2095 45),(R Z5762 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2828,(R (R Z6652 u64 64) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z555,(R (R Z4411 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1501 29),Z5257,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R (R Z6002 u68 68) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),(R Z6876 u68 68),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3454,Z7735,(R u65 Z24 65)⟩,⟨(R u84 Z971 84),(R Z4799 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1788,(R (R Z5506 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2511 113),Z6288,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3699,Z244,Z244⟩,⟨(R Z1197 u88 88),(R (R (R Z4902 u8 8) u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,(R (R Z5660 u60 60) u124 124),Z1960,Z1960⟩,⟨(R u84 Z2670 84),Z6548,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3994 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5158,Z1400,Z1400⟩,⟨Z2151,(R (R Z5804 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6681,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4527,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z5284,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z6034,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R Z7002 u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R Z7767 u64 64),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R (R Z4818 u8 8) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5541,Z1824,Z1824⟩,⟨(R u49 Z2529 49),Z6382,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3763,Z285,Z285⟩,⟨(R u93 Z1287 93),Z5088,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,(R (R Z5706 u60 60) u124 124),Z1984,Z1984⟩,⟨(R Z2758 u56 56),Z6584,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4178 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1440,(R (R Z5190 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2191,Z5846,Z2191,Z2191⟩,⟨Z2963,(R Z6755 u68 68),Z2963,Z2963⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4580 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1581 93),Z5421,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6086,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3293,(R Z7144 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R Z7801 u108 108),(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),(R (R Z4841 u8 8) u103 103),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1847,(R (R Z5584 u60 60) u124 124),Z1847,Z1847⟩,⟨Z2575,(R Z6422 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z315,Z3820,Z315,Z315⟩,⟨Z1330,(R (R Z5112 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2041,(R Z5730 u103 103),Z2041,Z2041⟩,⟨Z2779,Z6612,Z2779,Z2779⟩⟩,⟨⟨(R Z534 u12 12),Z4332,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),Z5230,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2237 u108 108),(R Z5962 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2999,(R Z6850 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4683 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),(R Z6142 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3327,Z7362,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R Z7547 u108 108),(R u1 Z11 1)⟩,⟨Z926,(R Z4767 u8 8),Z926,Z926⟩,⟨Z1756,(R (R Z5478 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6242,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1155 24),(R Z4874 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1937,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1937,Z1937⟩,⟨(R u113 Z2617 113),Z6512,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z383,Z3875,Z383,Z383⟩,⟨Z1368,Z5138,Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z5772,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2868 120),Z6660,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z564,(R (R Z4458 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1505 29),Z5261,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R Z6010 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6903,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,Z7742,(R u65 Z28 65)⟩,⟨Z988,(R Z4803 u8 8),Z988,Z988⟩,⟨Z1811,Z5521,Z1811,Z1811⟩,⟨(R u113 Z2515 113),Z6362,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z264,Z3725,Z264,Z264⟩,⟨(R u24 Z1203 24),Z5060,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1967,(R (R Z5669 u60 60) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z6560,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z455,(R Z4010 u8 8),Z455,Z455⟩,⟨Z1404,Z5163,Z1404,Z1404⟩,⟨Z2171,(R (R Z5814 u60 60) u124 124),Z2171,Z2171⟩,⟨(R u49 Z2895 49),(R Z6688 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z689,Z4546,Z689,Z689⟩,⟨Z1553,(R Z5291 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z6050,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,(R Z7009 u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z7774,(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R Z4825 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R (R Z5548 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2548,Z6388,Z2548,Z2548⟩⟩,⟨⟨Z290,Z3773,Z290,Z290⟩,⟨Z1304,Z5093,Z1304,Z1304⟩,⟨Z1993,(R (R Z5714 u60 60) u124 124),Z1993,Z1993⟩,⟨(R u120 Z2764 120),Z6592,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4206,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u84 (R u76 Z1447 76) 84),Z5209,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2199,(R (R Z5854 u60 60) u124 124),Z2199,Z2199⟩,⟨Z2979,(R Z6798 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4602,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1592 93),Z5426,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2383 45),(R Z6098 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u120 Z3304 120),Z7165,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3586,(R Z7816 u64 64),(R u1 Z103 1)⟩,⟨Z1120,(R Z4849 u8 8),Z1120,Z1120⟩,⟨(R (R Z1866 u68 68) u108 108),Z5593,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2579 49),Z6430,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3830,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1347,Z5118,Z1347,Z1347⟩,⟨(R u120 Z2068 120),Z5736,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2801,Z6620,Z2801,Z2801⟩⟩,⟨⟨(R u76 Z539 76),(R Z4340 u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),Z5236,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,(R Z5974 u68 68),Z2241,Z2241⟩,⟨Z3017,(R Z6857 u68 68),Z3017,Z3017⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4702,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5457,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2435,Z6154,Z2435,Z2435⟩,⟨Z3332,(R (R Z7382 u64 64) u108 108),Z3332,Z3332⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R Z7613 u108 108),(R u1 Z15 1)⟩,⟨(R Z957 u20 20),(R Z4773 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1761,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2500 49),Z6258,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3672,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R (R Z4881 u8 8) u103 103),Z1167,Z1167⟩,⟨Z1946,(R (R Z5644 u60 60) u124 124),Z1946,Z1946⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6532 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨Z1380,(R (R Z5145 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2128 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2874 120),Z6668,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4474,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1509 29),Z5267,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),(R Z6018 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6950,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R Z7748 u108 108),Z35⟩,⟨(R u84 Z1030 84),(R Z4807 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1815,(R (R Z5529 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2521 113),Z6369,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3735,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1254,Z5064,Z1254,Z1254⟩,⟨Z1972,(R Z5682 u103 103),Z1972,Z1972⟩,⟨(R u113 Z2720 113),(R Z6568 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z477,(R Z4015 u8 8),Z477,Z477⟩,⟨Z1409,(R Z5170 u103 103),Z1409,Z1409⟩,⟨Z2182,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2182,Z2182⟩,⟨(R u113 Z2928 113),(R Z6700 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z696,Z4554,Z696,Z696⟩,⟨(R u29 Z1557 29),Z5301,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2356 109),Z6066,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,(R (R Z7021 u64 64) u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R (R Z7781 u64 64) u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R Z4829 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,(R Z5559 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z6400 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z294,Z3797,Z294,Z294⟩,⟨Z1311,Z5100,Z1311,Z1311⟩,⟨Z1999,Z5720,Z1999,Z1999⟩,⟨(R u120 Z2771 120),(R Z6599 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z504,(R (R Z4243 u60 60) u124 124),Z504,Z504⟩,⟨(R u84 (R u76 Z1456 76) 84),(R Z5214 u103 103),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨Z2209,(R (R Z5867 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2991,(R Z6840 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4614,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u45 Z2393 45),Z6116,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3313 u124 124),Z7248,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7826 u64 64) u108 108),(R u65 Z126 65)⟩,⟨Z1141,(R (R (R Z4856 u8 8) u60 60) u124 124),Z1141,Z1141⟩,⟨(R (R Z1870 u68 68) u108 108),Z5603,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z329,Z3850,Z329,Z329⟩,⟨Z1351,(R (R Z5124 u60 60) u124 124),Z1351,Z1351⟩,⟨(R u120 Z2073 120),Z5745,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2810 u56 56),(R Z6630 u108 108),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z544 76),Z4382,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1493 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5986 u68 68),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3038,(R (R Z6863 u68 68) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z900,(R Z4751 u8 8),Z900,Z900⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6166 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3341,Z7514,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,(R Z7629 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),(R Z4777 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1770,(R (R Z5496 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2506 113),Z6270,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,(R Z4888 u8 8),Z1192,Z1192⟩,⟨Z1951,Z5652,Z1951,Z1951⟩,⟨(R u120 Z2660 120),Z6540,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z420 1),Z3885,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,(R Z5149 u103 103),Z1390,Z1390⟩,⟨Z2139,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2139,Z2139⟩,⟨(R u120 Z2883 120),Z6674,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4504 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),(R Z5277 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2328 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),(R Z6994 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z7754,(R u1 Z39 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R Z4814 u8 8),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1820,(R Z5534 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R Z6374 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z3756,Z281,Z281⟩,⟨(R u29 Z1266 29),Z5068,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1976,(R (R Z5695 u60 60) u124 124),Z1976,Z1976⟩,⟨Z2742,(R Z6576 u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4040 u8 8) u60 60) u124 124),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1413,Z5177,Z1413,Z1413⟩,⟨(R Z2186 u108 108),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2942,(R Z6726 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z722,Z4562,Z722,Z722⟩,⟨(R u29 Z1567 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),(R Z6076 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,Z7060,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3555,(R Z7793 u64 64),(R u1 Z89 1)⟩,⟨(R u24 Z1096 24),(R Z4837 u8 8),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1836,(R (R Z5574 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u113 Z2556 113),Z6414,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z3811,Z298,Z298⟩,⟨Z1323,Z5105,Z1323,Z1323⟩,⟨Z2030,(R Z5725 u103 103),Z2030,Z2030⟩,⟨(R u120 Z2775 120),(R Z6604 u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z524,Z4316,Z524,Z524⟩,⟨(R u29 Z1475 29),Z5225,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2232,(R Z5954 u68 68),Z2232,Z2232⟩,⟨(R Z2995 u124 124),(R Z6845 u68 68),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u80 Z1642 80),Z5438,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u45 Z2397 45),Z6130,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3320,(R Z7273 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7835,(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R (R Z4860 u8 8) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1886 45),Z5608,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2603 113),(R Z6448 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z3855,Z343,Z343⟩,⟨Z1355,Z5129,Z1355,Z1355⟩,⟨Z2083,Z5752,Z2083,Z2083⟩,⟨(R u120 Z2817 120),(R Z6638 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4392 u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),Z5251,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),(R Z5994 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,(R Z6869 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R Z906 u20 20),(R Z4756 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1735,Z5466,Z1735,Z1735⟩,⟨(R u80 Z2476 80),Z6198,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3353,(R Z7538 u64 64),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37336 ok37336)
