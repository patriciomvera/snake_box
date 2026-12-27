import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s40126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664461493) (lf 9002983962463372509196) (lf 57349)) (node (lf 86441664234464075638292494) (lf 15033172003) (lf 1062968266563715140) (lf 86441664234464075638292494)) (node (lf 12953526455) (lf 7822284261949826400280) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 972862741193359374) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 10268778631) (lf 3162371) (lf 792714902841458708) (lf 10268778631)) (node (lf 15637815463) (lf 963877535526600768) (lf 15637815463) (lf 15637815463)) (node (lf 1581121) (lf 9297942726354516951070) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 1098969578946330662) (lf 15101321431) (lf 15101321431))) (node (node (lf 7748434236364146507923) (lf 3506479) (lf 972874282441244704) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 117658348077086) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 7527136368864564609070) (lf 1679437) (lf 1679437)) (node (lf 909415) (lf 9002677715489687502856) (lf 909415) (lf 909415))) (node (node (lf 7896026205551489900678) (lf 3440987) (lf 9002947946860493013028) (lf 7896026205551489900678)) (node (lf 93089501971846011145191444) (lf 123158993305676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 8855446071655795523656) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 8559928838321111941132) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335435) (lf 1112522164304265398) (lf 1044913185855111182) (lf 1335435)) (node (lf 35736342732825) (lf 954852741401444376) (lf 8781695132953935151192) (lf 35736342732825)) (node (lf 1548467) (lf 9298113859841822457880) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 1071941933398343700) (lf 761939) (lf 761939))) (node (node (lf 24740957888523) (lf 3293449) (lf 8560262109091584475156) (lf 24740957888523)) (node (lf 1044931881714614408) (lf 1135023665269669972) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 46734412161093) (lf 8855301933377975222302) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 1044936279022436408) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117108525670547) (lf 3277113) (lf 130849266237472) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 98967723868206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 7527136372163099492404) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 738665110243147784) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 31338296188937) (lf 3309929) (lf 1098969576328691750) (lf 31338296188937)) (node (lf 9002857884217955877012) (lf 138553498501216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771155) (lf 698136016694919176) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856946225) (lf 738667307118886924) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 9463472261) (lf 7047159865) (lf 7969786151448175050766) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 878301993499017246) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8389107765) (lf 783712102304301084) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 101165472088096) (lf 1728715) (lf 1728715))) (node (node (lf 918820095354028164) (lf 3375385) (lf 7674584207470803320854) (lf 918820095354028164)) (node (lf 33538393350181) (lf 105563317338136) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416069) (lf 7527082324569524437036) (lf 5436416069) (lf 5436416069)) (node (lf 1925351) (lf 1071975468972752984) (lf 1925351) (lf 1925351))) (node (node (lf 7822230220957885309060) (lf 3342661) (lf 1108015258624950304) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731087) (lf 864791189248278582) (lf 7449731087) (lf 7449731087)) (node (lf 68727060930605) (lf 8781442887394336833544) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119309428007049) (lf 3219847) (lf 1107982273275789360) (lf 119309428007049)) (node (lf 135802102669491) (lf 7526983234382605828120) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667543) (lf 698136016963354636) (lf 7986667543) (lf 7986667543)) (node (lf 132507192107217) (lf 7969732107153134878732) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 188423) (lf 16510730462) (lf 8559964871516177481748) (lf 188423)) (node (lf 10847144907794593103878) (lf 900827139535339566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592311) (lf 7527172387765978988572) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 90170355908644) (lf 15101305037) (lf 15101305037))) (node (node (lf 783713206178758790) (lf 3178789) (lf 9076861016248450646038) (lf 783713206178758790)) (node (lf 130304007577741) (lf 112160655638556) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668971721) (lf 9298077842039919706156) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693637) (lf 6493884492663606050824) (lf 7315693637) (lf 7315693637))) (node (node (lf 100615985504407) (lf 3211601) (lf 9002803831672416895012) (lf 100615985504407)) (node (lf 12148170899) (lf 12885540928) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 1080969471202017344) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104396091621) (lf 9002947931467330224136) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 51129505521677) (lf 11544059948) (lf 8707800052675719594040) (lf 51129505521677)) (node (lf 9076653868811560468630) (lf 8855220865286147522584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 1098963530625744908) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443662515) (lf 9002803818478277361676) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 155659) (lf 1135041812513980596) (lf 9076861010750892507148) (lf 155659)) (node (lf 105014031999119) (lf 16107462768) (lf 1099005860212703300) (lf 105014031999119)) (node (lf 106115288703129) (lf 9298023787849274884120) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509721) (lf 1098963530759962638) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13490135177) (lf 3227907) (lf 828743699860488212) (lf 13490135177)) (node (lf 12416589989) (lf 1080971125838446656) (lf 12416589989) (lf 12416589989)) (node (lf 4362543137) (lf 7822230222052832739358) (lf 4362543137) (lf 4362543137)) (node (lf 14967038111) (lf 936845489918836784) (lf 14967038111) (lf 14967038111))) (node (node (lf 46731190542357) (lf 3309873) (lf 1107982273275625504) (lf 46731190542357)) (node (lf 91276186993368266130636814) (lf 95669054717996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 8855301942174068244526) (lf 59928820162629) (lf 59928820162629)) (node (lf 843815) (lf 8707538817509052563464) (lf 843815) (lf 843815))) (node (node (lf 13745439023113) (lf 3318163) (lf 8781623046772594769956) (lf 13745439023113)) (node (lf 101716973740181) (lf 14362001486) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 9298239989218691383372) (lf 1744981) (lf 1744981)) (node (lf 110620845065368920025317422) (lf 6493920523659648335884) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 7158066364012550996100) (lf 974937) (lf 6125057700878335901710) (lf 7158066364012550996100)) (node (lf 10625612834976808796184) (lf 878288799225069596) (lf 9003074076237361938520) (lf 10625612834976808796184)) (node (lf 1564843) (lf 6420178592157042720796) (lf 1564843) (lf 1564843)) (node (lf 1007711) (lf 747682760361295894) (lf 1007711) (lf 1007711))) (node (node (lf 42334217805837) (lf 3490059) (lf 9076843000750429503508) (lf 42334217805837)) (node (lf 3154485291) (lf 1080987066810892384) (lf 3154485291) (lf 3154485291)) (node (lf 11953940565910847266820) (lf 8855355976573503766558) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123709958062288) (lf 118757658394692) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 99516071190661) (lf 3440955) (lf 1044949469739221024) (lf 99516071190661)) (node (lf 8781505959233624260750) (lf 112161863598126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697804) (lf 9298023803242437673012) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1080992019110461640) (lf 8781388844198808289288) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 84628054252200188107210772) (lf 3309933) (lf 8781623047872106397734) (lf 84628054252200188107210772)) (node (lf 34638441930791) (lf 6420169582758764707864) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771093) (lf 738675560167014408) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584210993) (lf 936825693675978764) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 11074117765) (lf 1007723) (lf 8560117990604973473806) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 963877533244899358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 7379508363183486566428) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 118757658394656) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707908) (lf 3391773) (lf 792716002353086486) (lf 918828892453707908)) (node (lf 33538124849165) (lf 116558433779736) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973352521) (lf 7084369473998944649260) (lf 5973352521) (lf 5973352521)) (node (lf 1990891) (lf 1099005862830047336) (lf 1990891) (lf 1990891))) (node (node (lf 47830836387863) (lf 3293511) (lf 6789149506826970382372) (lf 47830836387863)) (node (lf 132504104607919) (lf 138550545711156) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412365) (lf 963870381587415094) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630630988) (lf 8560117987306438590472) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 972878684850651272) (lf 3441021) (lf 8781623053369664536624) (lf 972878684850651272)) (node (lf 135802102669463) (lf 8855148807692109463576) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 738675560435449868) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 6494001588452941152268) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11208302727) (lf 135255903944894) (lf 972858889278324756) (lf 11208302727)) (node (lf 11745419399) (lf 1135014320159031342) (lf 11745419399) (lf 11745419399)) (node (lf 4228309023) (lf 7822338307344378200092) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 972867689868099620) (lf 16980353237) (lf 16980353237))) (node (node (lf 95668115988614) (lf 3309861) (lf 90164517175328) (lf 95668115988614)) (node (lf 8707709976289488486564) (lf 123155772080156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118761216090248) (lf 7084360467899201519662) (lf 118761216090248) (lf 118761216090248)) (node (lf 6778560549) (lf 8559919828922833928200) (lf 6778560549) (lf 6778560549))) (node (node (lf 118209782161559) (lf 3424597) (lf 7969822192339821985828) (lf 118209782161559)) (node (lf 8929043885775664726162) (lf 131954281152576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131955422757064) (lf 9298113881832055013440) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104396091565) (lf 8781623031379431981064) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 85837127663781805736280076) (lf 12080930868) (lf 9002983986652628320312) (lf 85837127663781805736280076)) (node (lf 3825655861) (lf 810731501045317656) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 85221680873486) (lf 5973401673) (lf 5973401673)) (node (lf 1108019665060905138) (lf 8560117989505461846028) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 1204357) (lf 1135041811574325428) (lf 6051207674188580175886) (lf 1204357)) (node (lf 999903581552459926) (lf 734172511369134104) (lf 1108015258624950340) (lf 999903581552459926)) (node (lf 516157) (lf 7896107267041817853976) (lf 516157) (lf 516157)) (node (lf 119311307448473) (lf 738675560972320788) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 80396297311661228071944203) (lf 3482023) (lf 972858889278619668) (lf 80396297311661228071944203)) (node (lf 15637880997) (lf 918844288233209928) (lf 15637880997) (lf 15637880997)) (node (lf 869299194305118384) (lf 7527091324072197799966) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332555735073) (lf 1071953478740197424) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 83418980732527781374738436) (lf 3473717) (lf 1044936275599491104) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 109962706092076) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 7822338317239982850094) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 74771354353672) (lf 16577847527) (lf 16577847527))) (node (node (lf 48930482233367) (lf 3490145) (lf 792724798446108710) (lf 48930482233367)) (node (lf 101716973625493) (lf 117661971955796) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 9298239994716249522262) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 8559955859918876213260) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 2483101701) (lf 958569) (lf 7674584203072756809742) (lf 2483101701)) (node (lf 303139) (lf 878307490923020316) (lf 9076870070726705397868) (lf 303139)) (node (lf 1400987) (lf 711654508266242076) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 972862741730230294) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95118293049483) (lf 3293453) (lf 82467935748118) (lf 95118293049483)) (node (lf 15772000427) (lf 1135039058432458864) (lf 15772000427) (lf 15772000427)) (node (lf 5839069191) (lf 9298113863140357341214) (lf 5839069191) (lf 5839069191)) (node (lf 827427) (lf 134150821412932) (lf 827427) (lf 827427))) (node (node (lf 117108525670533) (lf 3350935) (lf 1107999865461932064) (lf 117108525670533)) (node (lf 62126769446959) (lf 123156980039726) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465227) (lf 7822338320538517733428) (lf 5436465227) (lf 5436465227)) (node (lf 15906726091) (lf 7969741112153366380552) (lf 15906726091) (lf 15906726091))) (node (node (lf 101715094462613) (lf 3342703) (lf 828759093023277104) (lf 101715094462613)) (node (lf 34638307581975) (lf 7379400274593406222360) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109332) (lf 85221278515208) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129722695729) (lf 1071933684510359564) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 1006706695) (lf 139104664527037) (lf 1098956382189158414) (lf 1006706695)) (node (lf 12148056197) (lf 878307491996762156) (lf 12148056197) (lf 12148056197)) (node (lf 12685058221) (lf 9297978754052024352796) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 134148203479067) (lf 6510321693) (lf 6510321693))) (node (node (lf 43433863536651) (lf 3522845) (lf 8560117995003019984918) (lf 43433863536651)) (node (lf 97318390292645) (lf 138548666662936) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286921) (lf 864785691690139692) (lf 5973286921) (lf 5973286921)) (node (lf 1990819) (lf 1108015258624950299) (lf 1990819) (lf 1990819))) (node (node (lf 47832447049751) (lf 3457357) (lf 8560036937906308562980) (lf 47832447049751)) (node (lf 16174817457) (lf 12214452278) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192783) (lf 900825483825446976) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824868412175078228012) (lf 1044909887320522760) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 221203) (lf 3178881) (lf 936849882932084792) (lf 221203)) (node (lf 105015642742935) (lf 7527046284777389129752) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878962176150) (lf 792710508485935116) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1085498367919587536) (lf 8560036924712169029644) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 747680011046158471) (lf 8389533793) (lf 6125057704176870785044) (lf 747680011046158471)) (node (lf 100617059360903) (lf 1135006073083625524) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 8855401011470265925660) (lf 12953575583) (lf 12953575583)) (node (lf 16980353181) (lf 1098968479434702884) (lf 16980353181) (lf 16980353181))) (node (node (lf 3422724115) (lf 3227943) (lf 1107975676205760544) (lf 3422724115)) (node (lf 8707709976289488437388) (lf 95668115193886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 8855247898978539700270) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 6051198663690790535176) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615985488007) (lf 3408215) (lf 972867685371641892) (lf 100615985488007)) (node (lf 29140480991253) (lf 116561655005256) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 130307497500845) (lf 9076842994153359736840) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 846763051944411276) (lf 13423370312) (lf 9076861034940148318264) (lf 846763051944411276)) (node (lf 35737953542169) (lf 7379517368183718068248) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332377) (lf 738668412469018638) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566549) (lf 1044912086343778316) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1204359) (lf 16577880247) (lf 792711602964267022) (lf 1204359)) (node (lf 53328528793629) (lf 810737553325326360) (lf 9076843033735778336848) (lf 53328528793629)) (node (lf 1007679) (lf 918817892102406168) (lf 1007679) (lf 1007679)) (node (lf 977398781112287384) (lf 85222083821588) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 11476787339) (lf 3178761) (lf 1107966880113000468) (lf 11476787339)) (node (lf 15637815433) (lf 1135019269370642508) (lf 15637815433) (lf 15637815433)) (node (lf 106115624272048) (lf 7379562407478526738462) (lf 106115624272048) (lf 106115624272048)) (node (lf 6510223393) (lf 936849882931986459) (lf 6510223393) (lf 6510223393))) (node (node (lf 86321931657363) (lf 3408183) (lf 114354578554912) (lf 86321931657363)) (node (lf 131404458746023) (lf 117659287601196) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323595) (lf 8855392014166615818286) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584161865) (lf 1062924286098145288) (lf 7584161865) (lf 7584161865))) (node (node (lf 18143619751945) (lf 3309923) (lf 7969822193439333613606) (lf 18143619751945)) (node (lf 6936804533563976614036) (lf 123159664394326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 129752774959212) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913796782) (lf 6789077436038792790028) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 4630618117) (lf 7852597305) (lf 9002749776382260445198) (lf 4630618117)) (node (lf 1400995) (lf 954852741669879836) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 7527046286976412385308) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 1107970730551590934) (lf 1810587) (lf 1810587))) (node (node (lf 112710479093893) (lf 3195157) (lf 1107967979624333334) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 94568200896536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1468229558850879494) (lf 7527055302971760164908) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 1925349) (lf 1071971070926241872) (lf 1925349) (lf 1925349))) (node (node (lf 7822122132367603810436) (lf 3178821) (lf 1108004263508508704) (lf 7822122132367603810436)) (node (lf 1369155862660497452) (lf 105565196386356) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7449731147) (lf 1135006070466002996) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458493610) (lf 7674638242969750470664) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119309428007063) (lf 3252619) (lf 972874282441408560) (lf 119309428007063)) (node (lf 93696104703966975552176150) (lf 6346391613663047041048) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401683) (lf 1062934733338279944) (lf 5973401683) (lf 5973401683)) (node (lf 62129454063665) (lf 6493992581253686394892) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1543626759) (lf 139104060407996) (lf 8781623034677966864398) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 107213927071788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 7822284264148849655836) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 792723697592205339) (lf 8389369933) (lf 8389369933))) (node (node (lf 9961593105863866925062) (lf 3473695) (lf 1107967979624628246) (lf 9961593105863866925062)) (node (lf 130303739125901) (lf 98966515908636) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745221) (lf 918828887218683948) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 5460866824533992112136) (lf 7315726437) (lf 7315726437))) (node (node (lf 87421443301523) (lf 3440975) (lf 7969786163542802956324) (lf 87421443301523)) (node (lf 3557187603) (lf 131953610063926) (lf 3557187603) (lf 3557187603)) (node (lf 12396716465226540220488) (lf 8855355995265201438784) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057873069) (lf 7969930263337716285448) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269899) (lf 10940022812) (lf 1098979471933341752) (lf 1269899)) (node (lf 9076653869361651925158) (lf 7084333434206809341976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1044920335097200652) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 7674638245168773726220) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1188989884648439812) (lf 925761) (lf 7969732111551181389844) (lf 1188989884648439812)) (node (lf 11208532105) (lf 1135014320695902262) (lf 11208532105) (lf 11208532105)) (node (lf 1564855) (lf 7527046288075924013086) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 936839992360697894) (lf 6510338079) (lf 6510338079))) (node (node (lf 12013707411) (lf 3375405) (lf 1071947978161569824) (lf 12013707411)) (node (lf 34637904994343) (lf 109961766567966) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772262603) (lf 7822239238048180518958) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 7969660047360073564168) (lf 1892455) (lf 1892455))) (node (node (lf 6715326495144419672198) (lf 3211609) (lf 7969930278730879074340) (lf 6715326495144419672198)) (node (lf 31339638464533) (lf 138551887888456) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151123) (lf 9298113886230101524552) (lf 5839151123) (lf 5839151123)) (node (lf 8855504637150434525356) (lf 9003083039456151584776) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 8117414155484147122316) (lf 1335374) (lf 1071971067906097220) (lf 8117414155484147122316)) (node (lf 11511056563710617616408) (lf 9297978751853001097240) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510288969) (lf 828740405016592398) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 8707800028486463782924) (lf 139104664576213) (lf 139104664576213)))))) (node (node (node (node (node (lf 155653) (lf 139104664330421) (lf 8707908114877520871436) (lf 155653)) (node (lf 86441664369572614550798358) (lf 15033720928) (lf 1071975465952673860) (lf 86441664369572614550798358)) (node (lf 106115288719513) (lf 7896071238244798824472) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441764553) (lf 1044920335231418382) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 13490004103) (lf 3187075) (lf 7969786154746709934100) (lf 13490004103)) (node (lf 12416508041) (lf 1008911880586788928) (lf 12416508041) (lf 12416508041)) (node (lf 35738221944865) (lf 7084360459103108497438) (lf 35738221944865) (lf 35738221944865)) (node (lf 1843423) (lf 828759098861748272) (lf 1843423) (lf 1843423))) (node (node (lf 1220629) (lf 3178801) (lf 1044931877552914464) (lf 1220629)) (node (lf 25841409253391) (lf 123155906297886) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 864786791201767470) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927719) (lf 6124994647185017716744) (lf 7449927719) (lf 7449927719))) (node (node (lf 7896026205551422750854) (lf 3473755) (lf 9076734923155465437220) (lf 7896026205551422750854)) (node (lf 93091568025198314593337364) (lf 131955086458956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 9298167929425630068808) (lf 14430134419) (lf 14430134419)) (node (lf 62129856700463) (lf 8707502790911056789516) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 1597579) (lf 974965) (lf 1062927584633028622) (lf 1597579)) (node (lf 53328528777241) (lf 1008913529116033048) (lf 9003056061838852423768) (lf 53328528777241)) (node (lf 1548459) (lf 8855401009271242670104) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 1098963531162615828) (lf 1007709) (lf 1007709))) (node (node (lf 42333143932939) (lf 3326217) (lf 8707836061681529323540) (lf 42333143932939)) (node (lf 1044936279761125512) (lf 1135023667417153620) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 55531042086981) (lf 9298023791147809767454) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764496) (lf 1062950677531951160) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86321931657349) (lf 3309881) (lf 134148203773984) (lf 86321931657349)) (node (lf 8781442908838841073806) (lf 100067235512366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629901) (lf 864790089736650804) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145189) (lf 7674584199774221926408) (lf 16175145189) (lf 16175145189))) (node (node (lf 48930482233353) (lf 3342697) (lf 1107976775717650470) (lf 48930482233353)) (node (lf 9002857885867424645268) (lf 138554572243056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530389) (lf 698139315229851656) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584211049) (lf 747674506507845644) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 10000343173) (lf 13872483031964266987576) (lf 8560081961807954444302) (lf 10000343173)) (node (lf 10773348927599370608674) (lf 878307491057238046) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4094009373) (lf 8855220867485170778140) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 101163324604448) (lf 1728667) (lf 1728667))) (node (node (lf 918828891447050372) (lf 3408153) (lf 7969732112650693017622) (lf 918828891447050372)) (node (lf 26941055082509) (lf 109961363914776) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286981) (lf 7822230229749414133804) (lf 5973286981) (lf 5973286981)) (node (lf 1990887) (lf 1098997066737025112) (lf 1990887) (lf 1990887))) (node (node (lf 1237015) (lf 3162439) (lf 1108016358136594464) (lf 1237015)) (node (lf 132503030849709) (lf 117659824472116) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465358) (lf 8265006136212335362102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 9002803816279254106120) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 828746454143238280) (lf 3375485) (lf 7969930285327948841008) (lf 828746454143238280)) (node (lf 135802505339063) (lf 711652309242986520) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 698139315498287116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107185) (lf 8560027917512914272268) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 319495) (lf 16510730430) (lf 9002686729286012026900) (lf 319495)) (node (lf 10847144912192639614982) (lf 918829992434565166) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592303) (lf 7822320292945868685340) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 936838887815544859) (lf 16980386013) (lf 16980386013))) (node (node (lf 86871016292486) (lf 3195173) (lf 747687700647411744) (lf 86871016292486)) (node (lf 130304812884133) (lf 10469621788) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013001) (lf 8855392013067104190508) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693605) (lf 6789032397843495747592) (lf 7315693605) (lf 7315693605))) (node (node (lf 118208171548823) (lf 3244369) (lf 9076590807967389319204) (lf 118208171548823)) (node (lf 16308936883) (lf 116561118134336) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 1135012667535769664) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057823949) (lf 9076734907762302648328) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85835946946058649289785356) (lf 13087637548) (lf 8560262128882793775160) (lf 85835946946058649289785356)) (node (lf 1515577) (lf 6715425574329711493144) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1107970729880502284) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880275) (lf 828739301813977100) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 9518673074317735018500) (lf 1135041812513849524) (lf 6051198666989325418510) (lf 9518673074317735018500)) (node (lf 122606218043535) (lf 16107724912) (lf 1108013059601662020) (lf 122606218043535)) (node (lf 12416622745) (lf 7527172385566955733016) (lf 12416622745) (lf 12416622745)) (node (lf 119311441666201) (lf 1107970730014720014) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 900803497552822404) (lf 3293443) (lf 8560117993903508357140) (lf 900803497552822404)) (node (lf 11879620745) (lf 1135012670153392192) (lf 11879620745) (lf 11879620745)) (node (lf 4362477601) (lf 8855247890182446678046) (lf 4362477601) (lf 4362477601)) (node (lf 1826975) (lf 972874286937866288) (lf 1826975) (lf 1826975))) (node (node (lf 46732801155093) (lf 3375413) (lf 101159633616928) (lf 46732801155093)) (node (lf 91277957943850287122169870) (lf 98967589650476) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 9298023799943902789678) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 738665108095631368) (lf 16040927463) (lf 16040927463))) (node (node (lf 31337759301653) (lf 3375457) (lf 9002983975657512042532) (lf 31337759301653)) (node (lf 134702591025331) (lf 15033172046) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972369477) (lf 1135023662652096590) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194347) (lf 666609715228344332) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1089541) (lf 974905) (lf 6493992582353198022670) (lf 1089541)) (node (lf 10625756950164884652056) (lf 783715955829489692) (lf 9076861052532334362712) (lf 10625756950164884652056)) (node (lf 1564827) (lf 7084261378811794538524) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 792718756635082774) (lf 680011) (lf 680011))) (node (node (lf 9887652997285959254020) (lf 3522827) (lf 9003074038853966594068) (lf 9887652997285959254020)) (node (lf 3154468875) (lf 1080987068958376032) (lf 3154468875) (lf 3154468875)) (node (lf 11953940565911115702276) (lf 963857187447881758) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123709823844560) (lf 127553751547972) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 117108257235077) (lf 3473723) (lf 1062963868517138464) (lf 117108257235077)) (node (lf 1450033) (lf 11677581358) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 900818886755680308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1925227) (lf 9002749773083725561864) (lf 1925227) (lf 1925227))) (node (node (lf 84628054252200188107210760) (lf 3162479) (lf 9002983976757023670310) (lf 84628054252200188107210760)) (node (lf 31339772698647) (lf 6641530511643681980440) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206549) (lf 747682759421771784) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856716849) (lf 972854491231813644) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11074183301) (lf 2072701) (lf 9002839848374808018958) (lf 11074183301)) (node (lf 12148121765) (lf 1135014319085289502) (lf 12148121765) (lf 12148121765)) (node (lf 12953559213) (lf 810733700068573212) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 127553751547936) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3440925) (lf 8560081966206000955414) (lf 1171471)) (node (lf 59926403915789) (lf 117657945423896) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 7527091331768779194412) (lf 7047094345) (lf 7047094345)) (node (lf 1925315) (lf 1108013062084804712) (lf 1925315) (lf 1925315))) (node (node (lf 47832447000599) (lf 3342663) (lf 747687702660694052) (lf 47832447000599)) (node (lf 12953460909) (lf 105565330604086) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434573) (lf 1080963973643878454) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824881924623630630956) (lf 8707691939896383438856) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1269787) (lf 3506557) (lf 9002983982254581809200) (lf 1269787)) (node (lf 100617327796375) (lf 6420241640352802766872) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 747682759690207244) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856721) (lf 6789149493632830849036) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 10134610055) (lf 1024113) (lf 1044916484389994516) (lf 10134610055)) (node (lf 12282290311) (lf 918841538447507508) (lf 12282290311) (lf 12282290311)) (node (lf 4228243487) (lf 8855355975473992138780) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1044925283906158628) (lf 14832803997) (lf 14832803997))) (node (node (lf 783713206178758790) (lf 3326245) (lf 936838887815544864) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 131951865233436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127557309112456) (lf 7379508373079091216430) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906709733) (lf 8707493781512778776584) (lf 15906709733) (lf 15906709733))) (node (node (lf 100615985488019) (lf 3490133) (lf 8560118002699601379364) (lf 100615985488019)) (node (lf 1482805) (lf 138551351017536) (lf 1482805) (lf 1482805)) (node (lf 131956429430988) (lf 8855401031261475225664) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057627309) (lf 9002983960264349253640) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 85837127663780156267462668) (lf 12886237248) (lf 9003056044246666379320) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 7822230218754297856024) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106505241) (lf 78073580224526) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007157) (lf 8707691942095406694412) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335429) (lf 2023543) (lf 6789077437138304417806) (lf 1335429)) (node (lf 999903581552459918) (lf 878287699444989976) (lf 8560262142076933308496) (lf 999903581552459918)) (node (lf 499763) (lf 8265042148516679974936) (lf 499763) (lf 499763)) (node (lf 123709622395033) (lf 747682760227078164) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9597722763) (lf 3514795) (lf 1044916484390289428) (lf 9597722763)) (node (lf 15637717129) (lf 109962102161480) (lf 15637717129) (lf 15637717129)) (node (lf 869299194305118384) (lf 819741998834958366) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510288977) (lf 1098975076504469552) (lf 6510288977) (lf 6510288977))) (node (node (lf 83418980840616371656237074) (lf 3506485) (lf 1062950674377408544) (lf 83418980840616371656237074)) (node (lf 131403519221903) (lf 112161729380396) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947140) (lf 8855355985369596788782) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 936823494652723208) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759301641) (lf 3514795) (lf 7969786164642314584102) (lf 31337759301641)) (node (lf 134702591025317) (lf 123159530176596) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972254741) (lf 9298240000213807661152) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 8707529812508821061644) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630585349) (lf 958553) (lf 7969732108252646506510) (lf 4630585349)) (node (lf 319523) (lf 900809546141335580) (lf 9076897092324469669996) (lf 319523)) (node (lf 855787295240175770) (lf 8855148809891132719132) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 1044920335768289302) (lf 1827037) (lf 1827037))) (node (node (lf 112710479093899) (lf 3244303) (lf 936831191234117654) (lf 112710479093899)) (node (lf 11745452171) (lf 1135039060579942512) (lf 11745452171) (lf 11745452171)) (node (lf 6912925775) (lf 8855401012569777553438) (lf 6912925775) (lf 6912925775)) (node (lf 843811) (lf 135250333057092) (lf 843811) (lf 843811))) (node (node (lf 117110136348821) (lf 3375425) (lf 1044953867785797664) (lf 117110136348821)) (node (lf 62126769446957) (lf 131953073193006) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449747535) (lf 8855355988668131672116) (lf 7449747535) (lf 7449747535)) (node (lf 15906726059) (lf 8707610875103090622472) (lf 15906726059) (lf 15906726059))) (node (node (lf 119307280507029) (lf 3375473) (lf 7969822198936891752496) (lf 119307280507029)) (node (lf 65424633159703) (lf 7526974227183351070744) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 936833943771676680) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584194609) (lf 1098955282677235724) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 1543577607) (lf 139104597410012) (lf 1107963581578117134) (lf 1543577607)) (node (lf 15369412773) (lf 918828892922937388) (lf 15369412773) (lf 15369412773)) (node (lf 12685058205) (lf 7379562406379015110684) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 135247849324571) (lf 6241820749) (lf 6241820749))) (node (node (lf 43433863667727) (lf 3359007) (lf 972859988790247446) (lf 43433863667727)) (node (lf 97318390292621) (lf 86871887822876) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028745) (lf 8855301941074556616748) (lf 7047028745) (lf 7047028745)) (node (lf 1597603) (lf 1108015261108060268) (lf 1597603) (lf 1597603))) (node (node (lf 84022336846697872777953286) (lf 3539277) (lf 6789194542823244169252) (lf 84022336846697872777953286)) (node (lf 1080969475564880044) (lf 116560447045686) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750395977) (lf 918839882334961728) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623227781164) (lf 1062924286098440200) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1286299) (lf 138551552344099) (lf 972878680487919672) (lf 1286299)) (node (lf 135802505322663) (lf 7822194189957278826520) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068054) (lf 828747552983023628) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1085498367919587504) (lf 8707610877302113878028) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1122313) (lf 8389533761) (lf 6493992585651732906004) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1135014320561684532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581247) (lf 9298239962830412316700) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 792724804284579878) (lf 1826911) (lf 1826911))) (node (node (lf 5570207763) (lf 3260711) (lf 792724797103849504) (lf 5570207763)) (node (lf 1433647) (lf 98966650126366) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 9297969756748374245422) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 6124985639985762959368) (lf 15906676901) (lf 15906676901))) (node (node (lf 118208171532423) (lf 3424599) (lf 1044925280483311652) (lf 118208171532423)) (node (lf 64324987412517) (lf 117661166649416) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 9298239982621621616704) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 8781713103371979554824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 990878240020267148) (lf 13690830883) (lf 972891874627551300) (lf 990878240020267148)) (node (lf 4362543157) (lf 819738700300075032) (lf 4362543157) (lf 4362543157)) (node (lf 5973385289) (lf 747682759824424974) (lf 5973385289) (lf 5973385289)) (node (lf 8389566517) (lf 1062926485121695756) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1335431) (lf 16577781975) (lf 78069889237006) (lf 1335431)) (node (lf 35736342749209) (lf 878307490654584856) (lf 9003074071839315427408) (lf 35736342749209)) (node (lf 417835) (lf 8855355973274968883224) (lf 417835) (lf 417835)) (node (lf 1008925627905540248) (lf 936833944576983060) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624270987) (lf 3211529) (lf 8560226080294565445652) (lf 13624270987)) (node (lf 15637880969) (lf 123158389325902) (lf 15637880969) (lf 15637880969)) (node (lf 106115490054320) (lf 7527136360068471586846) (lf 106115490054320) (lf 106115490054320)) (node (lf 106389051217826615441096736) (lf 936849887965347896) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 99516071190675) (lf 3424567) (lf 118753161936928) (lf 99516071190675)) (node (lf 131403384938639) (lf 123156845821996) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 7084369478396991160372) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960349040712) (lf 1107960283042938888) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 31338296188949) (lf 3178857) (lf 936839987327434790) (lf 31338296188949)) (node (lf 9002857885867424759972) (lf 131955757547606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 130852286586990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 675616914483101708) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483200005) (lf 860249) (lf 9076536752677232869390) (lf 2483200005)) (node (lf 1466531) (lf 1008913529384468508) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 6715398554930970476572) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 90170355646496) (lf 1827027) (lf 1827027))) (node (node (lf 112711552835717) (lf 3277077) (lf 6125057705276382412822) (lf 112711552835717)) (node (lf 1417261) (lf 95667712540696) (lf 1417261) (lf 1417261)) (node (lf 1468229559387750406) (lf 783720898397323308) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 1990885) (lf 1107999867945271376) (lf 1990885) (lf 1990885))) (node (node (lf 7822230220957885309074) (lf 3195205) (lf 1099005860212703264) (lf 7822230220957885309074)) (node (lf 1369155863667154990) (lf 109963242962996) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5302214671) (lf 9298239976024551850036) (lf 5302214671) (lf 5302214671)) (node (lf 1941613) (lf 7969786148149640167432) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 3424633) (lf 1044931877553078320) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 6420178589958019465240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7986683991) (lf 1071941932593037320) (lf 7986683991) (lf 7986683991)) (node (lf 7583965233) (lf 6789140486433576091660) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 2617368583) (lf 1139544861982818492) (lf 9003056021156922195982) (lf 2617368583)) (node (lf 1368103) (lf 1080971124496269356) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 7896071240443822080028) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 792723704772952100) (lf 6241755165) (lf 6241755165))) (node (node (lf 9961593105864873598982) (lf 3490079) (lf 8560262110191096102934) (lf 9961593105864873598982)) (node (lf 103915728511141) (lf 100066027552796) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166948361) (lf 7822338316140471222316) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 630578716770140168) (lf 7852597349) (lf 7852597349))) (node (node (lf 100615582834835) (lf 3457359) (lf 8560081973902582349860) (lf 100615582834835)) (node (lf 7717953587) (lf 138550679928886) (lf 7717953587) (lf 7717953587)) (node (lf 12396716473473078771784) (lf 9298077853035035983936) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104127639757) (lf 8560226073697495678984) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1286173) (lf 13087506460) (lf 1107986671322300472) (lf 1286173)) (node (lf 9076653869361651925142) (lf 7379481339386699038744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1062926485121359884) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395719213236274) (lf 7969786150348663422988) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 9740205143286557491204) (lf 794689) (lf 8560027921910960783380) (lf 9740205143286557491204)) (node (lf 15637733541) (lf 900827140743299136) (lf 15637733541) (lf 15637733541)) (node (lf 12819226783) (lf 6641611579735509680158) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 1044926383417786406) (lf 6376054863) (lf 6376054863))) (node (node (lf 14161191059) (lf 3457325) (lf 1107976775717404704) (lf 14161191059)) (node (lf 26941189316623) (lf 112160789856286) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 7896026214343152943150) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 8559955857719852957704) (lf 7449944167) (lf 7449944167))) (node (node (lf 7895918115861830975622) (lf 3277145) (lf 8560226089090658467876) (lf 7895918115861830975622)) (node (lf 64325255864357) (lf 13690847308) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 8265105225299742343240) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 639588115048153100) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1302559) (lf 1597518) (lf 1098992666072973380) (lf 1302559)) (node (lf 106115288719541) (lf 7379562404179991855128) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288921) (lf 85221681168398) (lf 6510288921) (lf 6510288921)) (node (lf 139104664576181) (lf 8781587004781436207116) (lf 139104664576181) (lf 139104664576181)))))) (node (node (node (node (node (lf 90119) (lf 134705544077493) (lf 9076842996352382992396) (lf 90119)) (node (lf 86441664369572614550798350) (lf 15033983072) (lf 1098997064119550020) (lf 86441664369572614550798350)) (node (lf 12416639129) (lf 8265006119719660945432) (lf 12416639129) (lf 12416639129)) (node (lf 119311441764505) (lf 1062934733740933134) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 10268778629) (lf 3195139) (lf 8560081965106489327636) (lf 10268778629)) (node (lf 15637880999) (lf 1008913531800387648) (lf 15637880999) (lf 15637880999)) (node (lf 35737953509409) (lf 7527082316872943042590) (lf 35737953509409) (lf 35737953509409)) (node (lf 15101321375) (lf 828759096714264624) (lf 15101321375) (lf 15101321375))) (node (node (lf 46731190509587) (lf 3211569) (lf 1062946276330831904) (lf 46731190509587)) (node (lf 34637770711055) (lf 131951999451166) (lf 34637770711055) (lf 34637770711055)) (node (lf 42336231399437) (lf 7822284274044454305838) (lf 42336231399437) (lf 42336231399437)) (node (lf 974951) (lf 675614715459846152) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 3490139) (lf 8560262117887677497380) (lf 1253401)) (node (lf 93091568025198314593222676) (lf 138552156323916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 8855392030659290234956) (lf 16309182611) (lf 16309182611)) (node (lf 61030076637231) (lf 5534689831825006821388) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 1335443) (lf 7986913369) (lf 1071934784021987342) (lf 1335443)) (node (lf 53330676293661) (lf 1080971123154092056) (lf 9076843038133824847960) (lf 53330676293661)) (node (lf 1548443) (lf 8855446045267516456984) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 85222217744406) (lf 778323) (lf 778323))) (node (node (lf 24740957888517) (lf 3440907) (lf 9002983966861419020308) (lf 24740957888517)) (node (lf 1044936280432230536) (lf 1008923977362178134) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 11953868503918762827780) (lf 8855337962174994251806) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 123709958095064) (lf 1071957876786708536) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 99516339658901) (lf 3359035) (lf 135247849619488) (lf 99516339658901)) (node (lf 8781505959783715651726) (lf 105564793733166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1062970472298815690) (lf 7896071253637961613364) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15638241481) (lf 7969732104954111623176) (lf 15638241481) (lf 15638241481))) (node (node (lf 48932092911641) (lf 3178861) (lf 8560262118987189125158) (lf 48932092911641)) (node (lf 1499191) (lf 5829873772398985314328) (lf 1499191) (lf 1499191)) (node (lf 134705007239381) (lf 698140414741495816) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856913489) (lf 792710503452639244) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074084997) (lf 1024123) (lf 9002803819577788989454) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 918841536971112478) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8389107757) (lf 9297942725255005323292) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 10402431008) (lf 1663131) (lf 1663131))) (node (node (lf 918828892453707914) (lf 3424537) (lf 8560027923010472411158) (lf 918828892453707914)) (node (lf 59926672416805) (lf 112160387203096) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028805) (lf 8855247897879028072492) (lf 7047028805) (lf 7047028805)) (node (lf 1892547) (lf 1062977065811017832) (lf 1892547) (lf 1892547))) (node (node (lf 47830433718291) (lf 3211591) (lf 1108019656671526944) (lf 47830433718291)) (node (lf 12953460911) (lf 123157382692916) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 8855301946572114755638) (lf 1712209) (lf 1712209)) (node (lf 68726792429645) (lf 828737102790721544) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 972878684850667668) (lf 3391869) (lf 8560262124484747264048) (lf 972878684850667668)) (node (lf 101717107859607) (lf 7822131139562495524888) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 698140415009931276) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192074449) (lf 8707601870102859120652) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 9597689991) (lf 16510599358) (lf 828743699054985236) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 918841538044854318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592287) (lf 8265042150715703230492) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 936838892849070116) (lf 15101304989) (lf 15101304989))) (node (node (lf 95667109314694) (lf 3227941) (lf 792723697592205344) (lf 95667109314694)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 8855401020266358947884) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 630578719186059272) (lf 7852564549) (lf 7852564549))) (node (node (lf 100615582834823) (lf 3375445) (lf 828752495953510436) (lf 100615582834823)) (node (lf 12282388627) (lf 117660629778496) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 7896161332227578953792) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057823917) (lf 8560262102494514708488) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 85837127537679366701088780) (lf 11678277678) (lf 8707836081472738623544) (lf 85837127537679366701088780)) (node (lf 35737953558581) (lf 7084360455804573614104) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 698139315632504846) (lf 6510288983) (lf 6510288983)) (node (lf 16577880243) (lf 7674674273965792755724) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1106053) (lf 1103514964915290292) (lf 9002677718788222386190) (lf 1106053)) (node (lf 855771350710796430) (lf 16912769148) (lf 1071986461069115460) (lf 855771350710796430)) (node (lf 12953526425) (lf 900803493592891416) (lf 12953526425) (lf 12953526425)) (node (lf 123709622493385) (lf 698140415546802196) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1138699) (lf 3350935) (lf 9002839851673342902292) (lf 1138699)) (node (lf 15637815461) (lf 1135014321366990912) (lf 15637815461) (lf 15637815461)) (node (lf 96716463925156082222497824) (lf 9297969747952281223198) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1843297) (lf 1044931880975925296) (lf 1843297) (lf 1843297))) (node (node (lf 46732801187861) (lf 3391797) (lf 936849882931986464) (lf 46732801187861)) (node (lf 97318524510351) (lf 100067101294636) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 900815588220796974) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 747672307484590088) (lf 16577798375) (lf 16577798375))) (node (node (lf 18143619768329) (lf 3408225) (lf 9076843009546522525732) (lf 18143619768329)) (node (lf 134702322573461) (lf 16107044942) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 1080981565829988430) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192090799) (lf 7674512144379207122956) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 872488965) (lf 7986815065) (lf 6789140487533087719438) (lf 872488965)) (node (lf 10625756967207516225560) (lf 878297595318222876) (lf 9003074085033454960744) (lf 10625756967207516225560)) (node (lf 1466539) (lf 7379409283991684235292) (lf 1466539) (lf 1466539)) (node (lf 1007699) (lf 85222218039318) (lf 1007699) (lf 1007699))) (node (node (lf 9887797121270128132100) (lf 3195149) (lf 9076861015148939018260) (lf 9887797121270128132100)) (node (lf 11745468587) (lf 1135030262339436640) (lf 11745468587) (lf 11745468587)) (node (lf 5839118409) (lf 1080950779504345118) (lf 5839118409) (lf 5839118409)) (node (lf 843877) (lf 129752774836292) (lf 843877) (lf 843877))) (node (node (lf 117110136316053) (lf 3506491) (lf 1071971067906097184) (lf 117110136316053)) (node (lf 35737416622125) (lf 116559910174766) (lf 35737416622125) (lf 35737416622125)) (node (lf 1062970472097464460) (lf 7822320306140008218676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976939) (lf 6494001586253917896712) (lf 7449976939) (lf 7449976939))) (node (node (lf 84628054252200188107194376) (lf 3244399) (lf 9076843010646034153510) (lf 84628054252200188107194376)) (node (lf 65424767508519) (lf 6715317487938654404632) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854716114) (lf 792718755695558664) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7584194665) (lf 1044912086343483404) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 738671712145571973) (lf 8389566573) (lf 972855590743736334) (lf 738671712145571973)) (node (lf 11611185285) (lf 783720904101576748) (lf 11611185285) (lf 11611185285)) (node (lf 12953559197) (lf 7084369465202851627036) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 129752774836256) (lf 6510321741) (lf 6510321741))) (node (node (lf 25840603750411) (lf 3473693) (lf 828744799372115990) (lf 25840603750411)) (node (lf 90673421238059478307651596) (lf 123155503644696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416009) (lf 7379562415175108132908) (lf 5436416009) (lf 5436416009)) (node (lf 1925283) (lf 1071986464089030764) (lf 1925283) (lf 1925283))) (node (node (lf 47830836371475) (lf 3375437) (lf 7674593222366639472676) (lf 47830836371475)) (node (lf 16174686381) (lf 109963377180726) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412361) (lf 8855401025763917086774) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016382146554406048989228) (lf 936823494653018120) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 237595) (lf 3539325) (lf 9076843016143592292400) (lf 237595)) (node (lf 135801968418983) (lf 6641602569237720039448) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 792710503452598284) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057660081) (lf 747674508521160716) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11208351879) (lf 1024097) (lf 1098959680723746836) (lf 11208351879)) (node (lf 15503646887) (lf 954862087988478004) (lf 15503646887) (lf 15503646887)) (node (lf 12953575607) (lf 1080949679992717340) (lf 12953575607) (lf 12953575607)) (node (lf 16980353229) (lf 1062939682415673380) (lf 16980353229) (lf 16980353229))) (node (node (lf 1204243) (lf 3162407) (lf 972867685371379744) (lf 1204243)) (node (lf 8707709976289488486540) (lf 138548935098396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127557845983368) (lf 7527082325669036064814) (lf 127557845983368) (lf 127557845983368)) (node (lf 16443580645) (lf 639585916024897544) (lf 16443580645) (lf 16443580645))) (node (node (lf 118208171532435) (lf 3539285) (lf 8707691955289546227748) (lf 118208171532435)) (node (lf 31339638579237) (lf 112163608428616) (lf 31339638579237) (lf 31339638579237)) (node (lf 131956429430984) (lf 9298122889031309770816) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127590605) (lf 8707908112678497615880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 103914386137229) (lf 13087801408) (lf 9076843020541638803512) (lf 103914386137229)) (node (lf 4362543159) (lf 9297969744653746339864) (lf 4362543159) (lf 4362543159)) (node (lf 5973401625) (lf 738668406630473742) (lf 5973401625) (lf 5973401625)) (node (lf 7852679253) (lf 9002839847275296391180) (lf 7852679253) (lf 7852679253))))) (node (node (node (node (lf 1597573) (lf 7986667575) (lf 7969669057857863204878) (lf 1597573)) (node (lf 18144022470681) (lf 878288798956634136) (lf 8707908152260916215888) (lf 18144022470681)) (node (lf 1007677) (lf 8855337958876459368472) (lf 1007677) (lf 1007677)) (node (lf 1008925627905638600) (lf 792718756500865044) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 11476770955) (lf 3547567) (lf 1062930883168206868) (lf 11476770955)) (node (lf 12416589961) (lf 109964249645128) (lf 12416589961) (lf 12416589961)) (node (lf 106115624304824) (lf 8855256897381701435422) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332287299617) (lf 1107982275759226928) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 83418980840614172431630340) (lf 3522869) (lf 1098979471933243424) (lf 83418980840614172431630340)) (node (lf 131403384971431) (lf 11543363628) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 9298077843139431333934) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 972852292208558088) (lf 16577781927) (lf 16577781927))) (node (node (lf 48929945346057) (lf 3162467) (lf 8560081975002093977638) (lf 48929945346057)) (node (lf 134702591025301) (lf 131955623329876) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610133) (lf 85221547401228) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040943791) (lf 9002677717688710758412) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1409392645) (lf 958521) (lf 8560027918612425900046) (lf 1409392645)) (node (lf 1351843) (lf 900827138327379996) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 9297870667660967264284) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1062934734277804054) (lf 1810643) (lf 1810643))) (node (node (lf 112711552835723) (lf 3490067) (lf 972859988789952534) (lf 112711552835723)) (node (lf 15772016811) (lf 85772107743256) (lf 15772016811) (lf 15772016811)) (node (lf 5839118343) (lf 9298239963929923944478) (lf 5839118343) (lf 5839118343)) (node (lf 13060808272824844976162) (lf 1044949473161969744) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 117110136283269) (lf 3408193) (lf 1071975465952673824) (lf 117110136283269)) (node (lf 1369129474381430828) (lf 138550143057966) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5436465167) (lf 954862082686828596) (lf 5436465167) (lf 5436465167)) (node (lf 16040943819) (lf 9002758780282980319240) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462601) (lf 3482023) (lf 8707691961886615994416) (lf 101715094462601)) (node (lf 93694038668630720082395158) (lf 8855139800492854706200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854716052) (lf 972862740790706184) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7584161873) (lf 1107962482066194444) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 2617319431) (lf 139104597409980) (lf 8707800029585975410702) (lf 2617319431)) (node (lf 15369281669) (lf 918841537910636588) (lf 15369281669) (lf 15369281669)) (node (lf 16980091061) (lf 7527136358968959959068) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 135248185573408) (lf 8389369941) (lf 8389369941))) (node (node (lf 9961448981879698046982) (lf 3408159) (lf 1044917583901917206) (lf 9961448981879698046982)) (node (lf 130304007577771) (lf 94568469331996) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 7527172396562072010796) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 1108015258960576620) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84023517438318590189256710) (lf 3359055) (lf 792723698934480932) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 7822338327135587500096) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 1098953083654275080) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1302683) (lf 10939990040) (lf 1044936275599589432) (lf 1302683)) (node (lf 135801968320663) (lf 8855211858086892765208) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568621101206) (lf 85221546950668) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1085498367650955440) (lf 6789194529629104635916) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1188963496369373188) (lf 8389402689) (lf 6789140490831622602772) (lf 1188963496369373188)) (node (lf 11879637157) (lf 963877534855512118) (lf 11879637157) (lf 11879637157)) (node (lf 12819292335) (lf 6641602572536254922782) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 828753601303609382) (lf 6510338135) (lf 6510338135))) (node (node (lf 82814444134824463330082835) (lf 3309863) (lf 828753594659684384) (lf 82814444134824463330082835)) (node (lf 26941189349415) (lf 100066161770526) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181295691) (lf 7084369475098456277038) (lf 7181295691) (lf 7181295691)) (node (lf 16443547813) (lf 6789068426640514777096) (lf 16443547813) (lf 16443547813))) (node (node (lf 118209782210711) (lf 3490135) (lf 1062939679261229092) (lf 118209782210711)) (node (lf 64324987412501) (lf 123158724870216) (lf 64324987412501) (lf 64324987412501)) (node (lf 5704933395) (lf 1135017065582280776) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007368016167116) (lf 9003074032256896827400) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 990895282651873428) (lf 13691543628) (lf 1044949469739221060) (lf 990895282651873428)) (node (lf 3825639449) (lf 7822239225953552613400) (lf 3825639449) (lf 3825639449)) (node (lf 48933972287513) (lf 792718756098211854) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852433461) (lf 1107962482066489356) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1597575) (lf 16577781943) (lf 936826793187606542) (lf 1597575)) (node (lf 53328528793625) (lf 900809545872900120) (lf 9076861048134287851600) (lf 53328528793625)) (node (lf 94905178124558540946620442) (lf 1080947480969461784) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627771322520) (lf 1044920335634071572) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7453250302387237781643) (lf 3227913) (lf 8707800032884510294036) (lf 7453250302387237781643)) (node (lf 828759099600830600) (lf 138551552344142) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663171) (lf 864777995108745246) (lf 1663171) (lf 1663171)) (node (lf 123710025179345) (lf 936849885817864248) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 117108257235091) (lf 3506487) (lf 127550328700960) (lf 117108257235091)) (node (lf 131404458745999) (lf 131952938975276) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871693) (lf 7379517383576880857140) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145191) (lf 6125057697579801018376) (lf 16175145191) (lf 16175145191))) (node (node (lf 31337759285257) (lf 3211625) (lf 972868784883269670) (lf 31337759285257)) (node (lf 9002857885867424759956) (lf 138552827412566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 135250333098102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 8559964867118130970636) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630683653) (lf 860217) (lf 7969741115451901263886) (lf 4630683653)) (node (lf 1351717) (lf 774708756708950046) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 7084333436405832597532) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 91269867290656) (lf 1827019) (lf 1827019))) (node (node (lf 112711552966797) (lf 3162391) (lf 6493992586751244533782) (lf 112711552966797)) (node (lf 26941055131685) (lf 98966247473176) (lf 26941055131685) (lf 26941055131685)) (node (lf 1468229559387799558) (lf 6715425585324827770924) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1876163) (lf 1044953871208480856) (lf 1876163) (lf 1876163))) (node (node (lf 7822230218758660702340) (lf 3227973) (lf 1108013059601661984) (lf 7822230218758660702340)) (node (lf 1369155863667154988) (lf 112162266251316) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 7449862223) (lf 7379562420672666271798) (lf 7449862223) (lf 7449862223)) (node (lf 68726792478797) (lf 8560081958509419560968) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 119307280490633) (lf 3449251) (lf 1062946276330995760) (lf 119307280490633)) (node (lf 93696104730988573316399126) (lf 7084261376612771282968) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401623) (lf 1098963530357309448) (lf 5973401623) (lf 5973401623)) (node (lf 111225344864161882050265136) (lf 738667309266403340) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 122887) (lf 16577847519) (lf 9076842997451894620174) (lf 122887)) (node (lf 10846928735012479320070) (lf 1135014320024813612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9298023808193998979228) (lf 8855301932278463594524) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369885) (lf 792723702625468452) (lf 8389369885) (lf 8389369885))) (node (node (lf 96217938911371) (lf 3522847) (lf 8781623039076013375510) (lf 96217938911371)) (node (lf 130304007577765) (lf 105563585773596) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 8265060173910305767468) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 6051162634893771505672) (lf 7047258181) (lf 7047258181))) (node (node (lf 118207768879251) (lf 3539279) (lf 8707655926492527198244) (lf 118207768879251)) (node (lf 3691405331) (lf 109964048269376) (lf 3691405331) (lf 3691405331)) (node (lf 12396716473473078755400) (lf 954868679756595264) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104127639725) (lf 8707800026287440527368) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 18143888187405) (lf 10940039198) (lf 7969930289725995352120) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 783709903281045528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 1062934733606715404) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896691) (lf 8560081960708442816524) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1188989885655097350) (lf 7584096321) (lf 9002749779680795328532) (lf 1188989885655097350)) (node (lf 12416589991) (lf 107215269249088) (lf 12416589991) (lf 12416589991)) (node (lf 1564847) (lf 7084333437505344225310) (lf 1564847) (lf 1564847)) (node (lf 6376054815) (lf 1062940781927301158) (lf 6376054815) (lf 6376054815))) (node (node (lf 12013723795) (lf 3440943) (lf 828759092217905184) (lf 12013723795)) (node (lf 61026184060967) (lf 10603839518) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 8855256906177794457646) (lf 15772246155) (lf 15772246155)) (node (lf 860263) (lf 8707529810309797806088) (lf 860263) (lf 860263))) (node (node (lf 7896026205551489900690) (lf 3359067) (lf 8707800041680603316260) (lf 7896026205551489900690)) (node (lf 64325255864341) (lf 116561923440716) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 8855401035659521736776) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 6051171644292049518604) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18144022421519) (lf 14228676692) (lf 1107999865461932100) (lf 18144022421519)) (node (lf 12416639157) (lf 7527136356769936703512) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 78073580519438) (lf 5973286937) (lf 5973286937)) (node (lf 134706483601589) (lf 8560262104693537964044) (lf 134706483601589) (lf 134706483601589)))))) (node (node (node (node (node (lf 155655) (lf 1135041812513980628) (lf 9003074034455920082956) (lf 155655)) (node (lf 86441664369572064459407374) (lf 16107044899) (lf 1062977062656868420) (lf 86441664369572064459407374)) (node (lf 12953526453) (lf 8855301930079440338968) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509769) (lf 1071941932995690510) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13490004101) (lf 3219847) (lf 9002803822876323872788) (lf 13490004101)) (node (lf 15637733513) (lf 1080969474624847936) (lf 15637733513) (lf 15637733513)) (node (lf 4362543153) (lf 810734799580200990) (lf 4362543153) (lf 4362543153)) (node (lf 1827031) (lf 96767425675312) (lf 1827031) (lf 1827031))) (node (node (lf 29139004497941) (lf 3244337) (lf 1071953475719790624) (lf 29139004497941)) (node (lf 61026049777679) (lf 138549069316126) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132727140421) (lf 7896071250339426730030) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986798631) (lf 8559964864919107715080) (lf 7986798631) (lf 7986798631))) (node (node (lf 18143619768341) (lf 3539291) (lf 8707836070477622345764) (lf 18143619768341)) (node (lf 101716973740197) (lf 14227767374) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 8855401037858544992332) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13503521126143666995246) (lf 666609712812425228) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1597587) (lf 974953) (lf 1107963581577822222) (lf 1597587)) (node (lf 53330676293657) (lf 1135014318682636312) (lf 8781713147352444665944) (lf 53330676293657)) (node (lf 1564851) (lf 9298239960631389061144) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 82471626735638) (lf 778315) (lf 778315))) (node (node (lf 42333143932933) (lf 3457291) (lf 9003056024455457079316) (lf 42333143932933)) (node (lf 1044936280432214152) (lf 1080981571400237142) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 11953940561512800755716) (lf 9298059819944828796958) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123709958095056) (lf 114359611818052) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 117108525703317) (lf 3391803) (lf 972891874627551264) (lf 117108525703317)) (node (lf 8781505959783715618958) (lf 109962840309806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990906280989769868) (lf 8855301945472603127860) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175145161) (lf 8707601867903835865096) (lf 16175145161) (lf 16175145161))) (node (node (lf 48932092846089) (lf 3244397) (lf 8707836071577133973542) (lf 48932092846089)) (node (lf 31339772796967) (lf 6346382606463792283672) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510599237781) (lf 85221278220296) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913457) (lf 76970377609228) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 10000375941) (lf 1007731) (lf 7969822180245194080270) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 107212987547678) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389107741) (lf 7084360458003596869660) (lf 8389107741) (lf 8389107741)) (node (lf 999920077649821850) (lf 114359611818016) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7527046286980775231620) (lf 3375389) (lf 7969741119849947774998) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 10201186328) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899512329) (lf 9297969755648862617644) (lf 4899512329) (lf 4899512329)) (node (lf 1892515) (lf 1071984265065775208) (lf 1892515) (lf 1892515))) (node (node (lf 30238650343447) (lf 3227975) (lf 6494001601647080685604) (lf 30238650343447)) (node (lf 16174686383) (lf 131953475846196) (lf 16174686383) (lf 16174686383)) (node (lf 44535523156041) (lf 8855355989767643299894) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 7674674271766769500168) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878684850667656) (lf 3416479) (lf 8707836077074692112432) (lf 972878684850667656)) (node (lf 135802102669479) (lf 7895918115857467949080) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 85221546655756) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074417) (lf 9002749775282748817420) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10134560903) (lf 15973728446) (lf 81368424120340) (lf 10134560903)) (node (lf 12282355879) (lf 107214061289518) (lf 12282355879) (lf 12282355879)) (node (lf 4228309039) (lf 9298059818845317169180) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 936838890701586468) (lf 14832804045) (lf 14832804045))) (node (node (lf 95668115988618) (lf 3260709) (lf 828752495148040224) (lf 95668115988618)) (node (lf 6936768500368374268044) (lf 117658213859356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 9298239971626505338924) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564517) (lf 7969624018563054534664) (lf 7852564517) (lf 7852564517))) (node (node (lf 118207768879239) (lf 3391829) (lf 7674674287159932289060) (lf 118207768879239)) (node (lf 16308953267) (lf 123158187999296) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 8855392024062220468288) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104396091597) (lf 8707836055084459556872) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 85837127663781805736280084) (lf 13087653934) (lf 8781623057767711047736) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 7379508360984463310872) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 698140415144149006) (lf 53332287348761) (lf 53332287348761)) (node (lf 16309182643) (lf 7969822179145682452492) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1138821) (lf 9298262528114529304756) (lf 675618011578810382) (lf 1138821)) (node (lf 999886538786652302) (lf 16913031292) (lf 1099008059235991620) (lf 999886538786652302)) (node (lf 864792845495992472) (lf 7822320290746845429784) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622493337) (lf 85222083526676) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1006739467) (lf 3449251) (lf 936830091722784788) (lf 1006739467)) (node (lf 12416491657) (lf 918844280247222307) (lf 12416491657) (lf 12416491657)) (node (lf 106115691389105) (lf 7084369466302363254814) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338081) (lf 1062946279485440048) (lf 6510338081) (lf 6510338081))) (node (node (lf 83417800140907063963435012) (lf 3424565) (lf 972878680487821344) (lf 83417800140907063963435012)) (node (lf 131403519221931) (lf 105564659515436) (lf 131403519221931) (lf 131403519221931)) (node (lf 51132458639373) (lf 9298059828740921819182) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257831) (lf 792708304429383688) (lf 15638257831) (lf 15638257831))) (node (node (lf 31338296188951) (lf 3440993) (lf 9076861023945032040484) (lf 31338296188951)) (node (lf 103916265447573) (lf 16912449614) (lf 103916265447573) (lf 103916265447573)) (node (lf 46734814781461) (lf 1135039055815114830) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 7969660049559096819724) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1409359877) (lf 7986815033) (lf 738668408778031118) (lf 1409359877)) (node (lf 10625756967207516209176) (lf 810737553593761820) (lf 9076861061328427384936) (lf 10625756967207516209176)) (node (lf 1466523) (lf 7526983236581629083676) (lf 1466523) (lf 1466523)) (node (lf 679963) (lf 936833944711200790) (lf 679963) (lf 679963))) (node (node (lf 81000834017453136196747268) (lf 3244301) (lf 828744798566613014) (lf 81000834017453136196747268)) (node (lf 11611234443) (lf 1135030264486920288) (lf 11611234443) (lf 11611234443)) (node (lf 6912925769) (lf 8855392005370522796062) (lf 6912925769) (lf 6912925769)) (node (lf 876645) (lf 130852286480452) (lf 876645) (lf 876645))) (node (node (lf 99516339626117) (lf 3522875) (lf 1098992666072973344) (lf 99516339626117)) (node (lf 62125695688749) (lf 117659421818926) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472298815628) (lf 9298059832039456702516) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040960235) (lf 7674593206973476683784) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122774184073) (lf 3285391) (lf 9076861025044543668262) (lf 84122774184073)) (node (lf 30239992635415) (lf 7084252369413516525592) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573217428) (lf 828747552714588168) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129722695761) (lf 1062926485121400844) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1105927) (lf 114852565098911132447113276) (lf 1044913185855406094) (lf 1105927)) (node (lf 15369347237) (lf 878297596391964716) (lf 15369347237) (lf 15369347237)) (node (lf 16980123837) (lf 819740899323330588) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 130852286480416) (lf 8389402717) (lf 8389402717))) (node (node (lf 43432789794827) (lf 3490077) (lf 7674674279463350894614) (lf 43432789794827)) (node (lf 90673421238057828838834188) (lf 131951596797976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 7527136367765052981292) (lf 7047159881) (lf 7047159881)) (node (lf 1990851) (lf 1099008061853302892) (lf 1990851) (lf 1990851))) (node (node (lf 47832446984211) (lf 3391821) (lf 7969741127546529169444) (lf 47832446984211)) (node (lf 132504104607917) (lf 112162400469046) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434569) (lf 7527172407557188288576) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630434348) (lf 972852292208853000) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 253979) (lf 3383707) (lf 9076861030542101807152) (lf 253979)) (node (lf 135801968418967) (lf 7084324427007554584600) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568621101266) (lf 792718755963994124) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 132506789224625) (lf 7969741114352389636108) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11208417415) (lf 1024065) (lf 1107966880112705556) (lf 11208417415)) (node (lf 15503515783) (lf 1080971125033140276) (lf 15503515783) (lf 15503515783)) (node (lf 12953575599) (lf 1134992876326469660) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1071946881670430756) (lf 14832738461) (lf 14832738461))) (node (node (lf 1543675923) (lf 3211559) (lf 1044925280483049504) (lf 1543675923)) (node (lf 8707709974640019669132) (lf 94568603549726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874766045320) (lf 810743595673223214) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638241445) (lf 666607513789169672) (lf 15638241445) (lf 15638241445))) (node (node (lf 118209782145171) (lf 3359063) (lf 936838887815807012) (lf 118209782145171)) (node (lf 31339638579221) (lf 13422411848) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898653896) (lf 8855446067257749012544) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127590573) (lf 9003056017858387312648) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 121506572181645) (lf 13423108168) (lf 9003074058645175894072) (lf 121506572181645)) (node (lf 3825655833) (lf 7084369463003828371480) (lf 3825655833) (lf 3825655833)) (node (lf 6510288981) (lf 738675560569667598) (lf 6510288981) (lf 6510288981)) (node (lf 64329148440629) (lf 972854491232108556) (lf 64329148440629) (lf 64329148440629))))) (node (node (node (node (lf 1138823) (lf 16577880279) (lf 738668406630514702) (lf 1138823)) (node (lf 35736342749213) (lf 783709901133471768) (lf 9003056057440805912656) (lf 35736342749213)) (node (lf 516147) (lf 9298059816646293913624) (lf 516147) (lf 516147)) (node (lf 1008925627905638552) (lf 828747553519894548) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 13624254603) (lf 3383707) (lf 1098959680724041748) (lf 13624254603)) (node (lf 15637881009) (lf 1080976073842098252) (lf 15637881009) (lf 15637881009)) (node (lf 106115624304816) (lf 9297978755151535980574) (lf 106115624304816) (lf 106115624304816)) (node (lf 6510288929) (lf 101165472186424) (lf 6510288929) (lf 6510288929))) (node (node (lf 83418980840616371656237060) (lf 3359031) (lf 1107986671322202144) (lf 83418980840616371656237060)) (node (lf 131403384971407) (lf 116559775957036) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 963865983540903982) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 1044909887320227848) (lf 1908841) (lf 1908841))) (node (node (lf 48932092846103) (lf 3195235) (lf 9002803832771928522790) (lf 48932092846103)) (node (lf 134702322458773) (lf 138552693194836) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 90170356359204) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911023) (lf 9076464693983683182604) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483134469) (lf 7852597337) (lf 8781388847497343172622) (lf 2483134469)) (node (lf 1368227) (lf 918841536836894748) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 7379472334386467536924) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 1071941933532561430) (lf 1810635) (lf 1810635))) (node (node (lf 95118293049477) (lf 3522835) (lf 1044917583901622294) (lf 95118293049477)) (node (lf 15771984011) (lf 86871619387416) (lf 15771984011) (lf 15771984011)) (node (lf 1468220762757857286) (lf 6715398563727063498796) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1892581) (lf 1062963871671484496) (lf 1892581) (lf 1892581))) (node (node (lf 6641530511650192507012) (lf 3547567) (lf 1098997064119549984) (lf 6641530511650192507012)) (node (lf 11216124835161333678124) (lf 100067638165556) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 61028331806735) (lf 1080962874132250676) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 792708305771692040) (lf 16040943787) (lf 16040943787))) (node (node (lf 119307280507017) (lf 3424627) (lf 936845484885573680) (lf 119307280507017)) (node (lf 93696104730989123407855638) (lf 9297861658262689251352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1044920334828765192) (lf 1761367) (lf 1761367)) (node (lf 7584161841) (lf 6125057699778824273932) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 73735) (lf 139104597278908) (lf 8560262105793049591822) (lf 73735)) (node (lf 99517413499013) (lf 94568939372588) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 864776895597117468) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 747687708499165220) (lf 6241820701) (lf 6241820701))) (node (node (lf 9961593097067773902854) (lf 3440927) (lf 1062931982679834646) (lf 9961593097067773902854)) (node (lf 130303739125925) (lf 95667980976156) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 900814488709169196) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 5239505895649074839560) (lf 1876069) (lf 1876069))) (node (node (lf 84023517546404981246148614) (lf 3408207) (lf 7674638258362913259556) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 7896125303430559924288) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873101) (lf 1107960283043233800) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1269907) (lf 13087473688) (lf 1062950674377506872) (lf 1269907)) (node (lf 7010591510958326464662) (lf 6641611576436974796824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 936833944040112140) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1085497268139327664) (lf 792710504794947596) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 9740205143286557491204) (lf 925793) (lf 7674584206371291693076) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 1080971125167358006) (lf 12416508069) (lf 12416508069)) (node (lf 12819292319) (lf 7084324430306089467934) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 91269867536422) (lf 6510338127) (lf 6510338127))) (node (node (lf 10134659219) (lf 3326247) (lf 91264028819488) (lf 10134659219)) (node (lf 26941189349391) (lf 105563719991326) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302214667) (lf 7527091332868290822190) (lf 5302214667) (lf 5302214667)) (node (lf 1099008067021611172) (lf 666607516205088776) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 118209782145159) (lf 3539287) (lf 1107975676206022692) (lf 118209782145159)) (node (lf 33538930286629) (lf 131954818023496) (lf 33538930286629) (lf 33538930286629)) (node (lf 7718232147) (lf 8855392028460266979400) (lf 7718232147) (lf 7718232147)) (node (lf 9298240007368016167084) (lf 9076861008551869251592) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 990895282651873420) (lf 13691805772) (lf 1062963868517138500) (lf 990895282651873420)) (node (lf 4362543129) (lf 8264961083723387158552) (lf 4362543129) (lf 4362543129)) (node (lf 5973385241) (lf 828747553117241358) (lf 5973385241) (lf 5973385241)) (node (lf 68727329169461) (lf 8560226075896518934540) (lf 68727329169461) (lf 68727329169461))))) (node (node (node (node (lf 1204363) (lf 16577650871) (lf 972855590743441422) (lf 1204363)) (node (lf 53330676293663) (lf 900827138058944536) (lf 8707908156658962727000) (lf 53330676293663)) (node (lf 1564861) (lf 7896161310237346398232) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 1062934734143586324) (lf 778333) (lf 778333))) (node (node (lf 1155085) (lf 3260681) (lf 9002947938064399990804) (lf 1155085)) (node (lf 1044936280432230564) (lf 1008922877850550356) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1728707) (lf 7896071241543333707806) (lf 1728707) (lf 1728707)) (node (lf 123709890961617) (lf 972878684984377400) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 99516339626131) (lf 3211577) (lf 129749620391968) (lf 99516339626131)) (node (lf 7010555477762724118670) (lf 138550008840236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960662733) (lf 9297978767246163886132) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638257865) (lf 6493992579054663139336) (lf 15638257865) (lf 15638257865))) (node (node (lf 48929945329673) (lf 3228009) (lf 1062940778772856870) (lf 48929945329673)) (node (lf 9002839869819446395028) (lf 131956428636256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 698134917183275016) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211053) (lf 9002686724887965515788) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 4630814725) (lf 729145) (lf 6789194530728616263694) (lf 4630814725)) (node (lf 55528894341157) (lf 878296495940796446) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074909) (lf 7527055294175667142684) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 96767425511456) (lf 1826971) (lf 1826971))) (node (node (lf 774704907278172292) (lf 3277079) (lf 738672806824542230) (lf 774704907278172292)) (node (lf 24741897609229) (lf 100065759117336) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 7084360466799689891884) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1062968269717995608) (lf 1876131) (lf 1876131))) (node (node (lf 7822230220957683957892) (lf 3293509) (lf 1099008059235991584) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 12080234548) (lf 11879702701) (lf 11879702701)) (node (lf 6375989263) (lf 7527136373262611120182) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930637) (lf 8707655911099364409352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119309428007061) (lf 3187075) (lf 1098975073886830640) (lf 119309428007061)) (node (lf 101717107957911) (lf 7379409281792660979736) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151127) (lf 1107970729612066824) (lf 5839151127) (lf 5839151127)) (node (lf 132507192107241) (lf 7674584201973245181964) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 2617434119) (lf 16577847487) (lf 9076861011850404134926) (lf 2617434119)) (node (lf 10847144912193109418018) (lf 900815593925050414) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1564735) (lf 9298023790048298139676) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 828752501791981604) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911367) (lf 3244321) (lf 9076843001849941131286) (lf 96217938911367)) (node (lf 103915728511117) (lf 109961632350236) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 8855355984270085161004) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 6124949611188743929864) (lf 7047258149) (lf 7047258149))) (node (node (lf 87421443301511) (lf 3178833) (lf 8781442902787499622436) (lf 87421443301511)) (node (lf 12282405043) (lf 112163071557696) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 963875879145553984) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307900154029) (lf 8781587002582412951560) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 33537319477261) (lf 13087522846) (lf 8560226100085774745656) (lf 33537319477261)) (node (lf 9076653869361651826838) (lf 7822203197156533583896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 1071941932861472780) (lf 5973401685) (lf 5973401685)) (node (lf 16443662547) (lf 8707655913298387664908) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1188989885655097348) (lf 1729450434148171840) (lf 6494001592850987663380) (lf 1188989885655097348)) (node (lf 11879637129) (lf 954870336271843392) (lf 11879637129) (lf 11879637129)) (node (lf 1564831) (lf 783713201815928862) (lf 1564831) (lf 1564831)) (node (lf 6375989279) (lf 1071947981182058534) (lf 6375989279) (lf 6375989279))) (node (node (lf 14161207443) (lf 3457327) (lf 96761587040288) (lf 14161207443)) (node (lf 34637904994319) (lf 116558836432926) (lf 34637904994319) (lf 34637904994319)) (node (lf 1053954476615417994) (lf 9297978763947629002798) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047274535) (lf 8781316786604770230280) (lf 7047274535) (lf 7047274535))) (node (node (lf 7896026202252887867526) (lf 3391835) (lf 8781587017975575740452) (lf 7896026202252887867526)) (node (lf 64324987297813) (lf 117661435084876) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 9298122893429356281928) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007367613317292) (lf 639588117464072204) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 86440483642843358226989070) (lf 14362894422) (lf 1044953867785797700) (lf 86440483642843358226989070)) (node (lf 101717107974297) (lf 864774696573861912) (lf 101717107974297) (lf 101717107974297)) (node (lf 103971162662587912732344344) (lf 936833944174329870) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 139104664461525) (lf 8707836057283482812428) (lf 139104664461525) (lf 139104664461525)))))))
set_option maxRecDepth 524288 in
private def p40126 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22649cd53b39292172413053b190421b243ec87990d6a1cb48bf53af8e0a16ec25d53ad88fe4eae345821085bf26fc44c807a85a70b7c1698432a7534a644a253a7906246029d2c5a927470e5409e53a1904e460a9cfc8210e224b6a2e4c98911e9171e2e485c70c8d4e76982899aa73701f49ccc1a321d54e5e17e8260a72b1b2440353938dca1644254539186fa04522eac36b1019174e2e9863b0ba94e3e2c984a8a71b063c875538b831a43aa9c4c7050b8212ea9c3c07b07bf262445043dd87ba109c1ef538580824d5a978c23125e14dee119937a81ab08cc17d826101aa4e0e47888b3937222ca9c0c011001a05e29bfc00d02f54df61198261265a01ea9bdc6ff00be098a1d1c23301de062c1d5826302af055c47989af117d0e7e1d18421073d4de632f86810d45493e319818188f221920bec181003205f2408c0f7026d202e40886bb10151dfe00f80b3249d1dee3bf86b90ef54dde35284e30d4d4dd633185650d4d4dce20f8866a6e3157c330852e91f726d447d536f83e603dc927536d85520c2a9b5c093017d0f0e3ee88088427109420f868504250f061e183c108654da623b847b04e54d9e23a83d6a6cb1b44014536381ee05ea9b0c94f138e255a9afc47109294d7649889a2848b08c401b82cb04894d6e397877ca6b3024c07253578126030a9aac7dd1019270e2388496937710744dd89c2a4cb07549328646a6a708dc9a8c71504e54d3e21184290d570d2c24b46a98d5618cc354492f883a24dc497491b937a246a9a6c2e905e20abc06041f783a607da9a5c09301814d260ec81d301814d1e2be87e8a68b024c071534384720abc014531780ae4c5a9a0d23d081a04da99fc3ad04c54cf62378490a6770bcc3cc533980361b5299bc70909714cd603184baa66706fc09c5331846e1c4c36a532f84c64cb60748898a65703fc2e38586a6531334988532785f62caa992d32516921fc45a053258fe61fd45cb532380f2238e47193219382226a483c9b9120d4c7e38d8261263b03a44cd531b937e240a988d309262201e298cd30512bd4c5e25c931580f24c4e4a19311937e2262987c2ad063d4c3629a8b6e92d326f44b4530b96d22bac10b8b04a61308cc476894304c6205425d530787de0fdc69e49bb939e2492124c231251e0922447c88f13754c164df8942a60718e4322852698a708c41224c2d98a630b410d8bb0a603019c04552ff956e085c56052fd863e1e6297dcacb157e054455b52f984d21e62706ce0d1b4a061c6d14e0d8332063470652f78e161ca297ac6dd09aa129a979c7df0c8d4bc61bc86df0076091a977c80310ad4bb607b8138a5d711fc10840c98d1611fc43340c5818a003c064524b88ee492a974c6670a4d4b9e343881f10c94b9643183c7064d4b8e0e78469028e080a970c1cf08d6034c10252df8ffe1fe436a421183aa084296ec4730d062194388844f0cc621643978140a5b71a0c96cc47310cd4b5e2e192d5a52e235a24dc66d10b1050642b88590fba1bc436a413b827600440a044998936107c24c48878016221c44252d38e6a13fa968c0970a36030a93ec34124f923164de88c4a59f11f443452cd8dbe0912965c47910c54b262d48616a58f1f741e48820a58b0d9c21952c386be0f62960c45508b2096295fc2bb06a54af607b817e924326bc49052bb8af6191a95cc9c1117126ae4df89aaa56f381c323493f931224fa95ac9c111c54ace3ee882091d7012c1cb813c911b2234475409d83b202724bdc9af12f5234e1268028825704ac46952b191222362957c6f30ef14ab613987130e2a21a2955c23704e54aa607b8178a54f157c35148cf8cca233a098c45703e904ae4e7898a824304c40908028823b0474095802883eb19ac0fa52a58cce16ba949c1d325254a8e2268496a54319842af85268f7b20f43de529f927a22be4dc88aea53b113c24b529183a64a424aac9cf12a922ee4d788ba934f26e44d349158fba201a44ac89512294a6e331845510b14a664e0893a92df273c4b7495b91922632448c89112b525d64c98974a52f223c4b9529592ea264c48e528783a64a1a949c66f252311340fb528f927e26244744979927627044bc40bd8cde02f2946c90f137a232a943c671250d4a2e49d89c113394a260ea81d901c54a1e22d81f6a46f1ad491b89a4a50b1cbc3bb527b868a49ea941c88f12360eda940c2ad064149fe38687289397224c4e5527d8896124293dc40d092149e605c81f6a4ef08e411d8432a4eb0ab4176527389f6191a938c423064149be03580e2a4db1184926526b926a23264e388c8a4d31144156833f0496499c29082e8a4cf092c22882e6a4cb03fc108490d938e2432931c49d093e191a4f7c9f113de00a2930c3570705497e3ee880aa4bb177c2b9859ca4b715cc2e15259855a11442195257839a19740f3525588a6049491a525396de034c57c4897912e25bc2e152519586088456f524f83ee07cc229813ca49b0d5c1db524b83aa0584108524988162022923c6ed0e51265647080e9937e23b2073c0e7002e03a2441c883132a1ad247fc9b511fd491607b8028a487075410949c5938e2712920c933247f273c46948db9326236a91ec40724771124248523988a20ba291bc9bf132902f60e980bd119f115c0fb48939126233a0fac1d3024e07d291ac1d303e9) (ReplayFast.packedGroup 6 0x16dca148589095204541be86ad0dae1b848c084b922fa1f742a093df0da9033e44c89bf117a228c498894b1136270444284bb02aa12dc35980cf00150eb6027871f00de01ac8a691671e4640c43848233030a4f0c9be807b05e60bec18388a31142455c8bf893113120eb438587c7129623d48c193b71ccb1b243cc471f8e3e3992a14d07728464604a13c6e50b3212a2a11c6ed0fba2034403882106be11541cc471fa18206147919167009e003400c8017284601f48a688a300da0a04135893112964e248c1939b1e46061403e889d1372237c44d89c11276455c818871f22ce4f0c305861122de20843ee87e523021b9425484a70b32140483b90eb03fa121411481db018204fc7df839b015211242288b0ea84b01ec9969420a8471c249974e65809e459c86081851e464f0c03d88a1131223d4a108e65229950861d593b09ccb43ac8608e6500da40c40fe8af90d16083aa0fc1bd283b010c04545b588e648f22d8c5b10c6a16d29fcc06327f1500622582e684e709cc791917b05365002a0dc6850d4d50662db85bb23061c3495954178e12018c1f785ed2762172425d54158972504e06c88b3128d504633581f2a81f1ae43cc540da6ce11d4216831ea817098419d931ba63623b2a00d16728020a648ab916721d65026242849916b9501e211831ea80b12145ae8b4d280711b41eb842109215006273939aa7ff26fc45e46b18d621ab49fec3ab04c54fee2a08788a7e316a49f8438f8b960f240be438b872a16a4406430d87160c342194389871e0e2421953f9a75e172499fc233267d1d36396874ca7ef1f9421953f58d8a1b1c01453f385e603929f7c3b327124ec42e4c5c91291248e2cc918084e745ec491827285ab0c3416a809905710eb602a83ad2792098a9ecd31300f94c4602b93ae87a71f8421943cd879a0f4c21949238d5a015c98889232306015c9f793c300f222844c488f527b245349f993b122ae0eb414b9166a7b3460c142882b22cd248e491917927b245ba9f9c6b10d5a22844c488f504c20bcc17e917f27b71efc98453d980ae00cc372807927b64602491c0570d5a4f0c98b80791136228c4508899138224c44c489bf110a252c47a8923117a12ec2db93d9229a4edc3ee93f1a3021b948b753d9a7b24f0c140915727a21b5c35887dd10420e9413383d52182064c9e580ef20ee16a4406836b090e0fe2988c70f0e1a45348c193c326214fbe8be86e122dd4f6e3ee86ad114622844988989129623d425d93b70b6e16f49ed914ca7db18f435349979382265c35a53eba7264fa69908076a7cf4e6c8b353e5a0ee066487553e3803e031a9efc72f22fd4cfe383933e80ff1cbc3bc407d80fa000403f5399806612a2984c72f0f314af60d892bc8fb31efc385879884e745ec13993988f0b0aec3bc427384e6459c142914d27861c24119805727be09841798079262e226c4518899138224c44df899712964c248c1870d276e1b243ec86b50f0a45fc9f0c7bf0f314f7e02b93c991da24264df8899278601e2139c057278601e445188a1113224c44c489bf129623d4139914d0e124c248c1870d27a64eda139c057107e45e49e180791142262448489231136270449d86eb046e1c3c9e483a507da09cc14082f322ae0cd419d82bb0f3645bc25385010ef21cbc3d4917ea7934f249e053dda72a1dd29e4c28122ae4f0c9ee93c9030a064c0ce90c120ee172c95e53dda7860a048ab83d52182064c9e453db90420f5486053d9850a459a9ebc8c911a94f5615a8432a6434c8449d41ed83da04fa9e3c03327254e6e41f9178a73345f48bd805727324f0c03c88a3114224c44c4894b11ea4e6c1d293b1229a4f1c8b383c7078a460c9c490c0a78f015c8bd93c300f2228c498894b278e43049c481931142262447a939b074a4ec48a689231136270449d918322f60e941409157279320d4243918107f21bb43ee836b279e20329e3c057278601e4450898911ea4e6c1d293b1229a24249e393c19056460a9d8c2330e12098a9cdc057278601e44508989121223d445189311296226c4e08885273643049c491832792453411987092762098c25d826122ae053c17982fb05fa002c818917f011a217c42e821101d54e6e45089891212226c4e0893b113226fc9ea916703724f5c9e0939aa7af22844c4890911ea4f1c2e5914d02fe08cc38493b1003e09848ab82f305f6039481853d5a7aa460c3829309229a0a048ab93cd0e1e08dc140915704e60bcc19d83350e86129c8b753d58e1a172c41093d38fba4f4641a9180a79f1624254916ea79b121487553cb82a6002c0fd808d019e03ac81853c98e1e08dc1398281050a0bcc8ab93c522cd4f1e3878237050a0f548b3827305020bcc8ab93c58f66121c19d53c3806645ba9e0c709114624c44a584bb0b6e05f49dfc47f0d162192997c23303260eac997807ca77b06848755399a2f220fc8b3939927370a148a65399a2f24e649cd53b18e1a1c24119889b114622849d889c1126226243e38997129623d48bf93b70e5a1f6435a53998e1a015c9cc807d114622844988989129623d49db87dd277720cc8c053b985f609829dbc2330e12098c25d83a50b6e20829dac2f301d54ec638482331136228c45089c1126226244cb894b11ea12ec13085b705e64ec29cdd17900ae460c9d78943137e)) (q (ReplayFast.packedGroup 6 0x165e01e88ef11ee2704498893b1296165a4b9c03d133a266c4e089bf1276250c2cbc4a7095212ec25c85970b1e19ec279863112e6170a9e6c00f01c94e769ce871a9213242438d477f8cde1dfa16fc2df12853c8e79180cf09a60442481c90322fd4f264c68967938e259a9e1c6dd271d4ee6935848c822304449dc9178a7831c541e392b2a7674bcc32380ff0b0d4e2e3d1871a84c708cc13150eb84661bfc9fe4111819e044487585cb274143ae8608f23022216dc9c590ea85ab1ccc16a50eb819e1bf4791805727b212ea088d0eb277604441e48903277603241c748a18466055418393b2822304448ab93bb04fa45348608f23271643044508f2300ae4f0c03d48a184663c8c02b80cf0dfa22844c488f526f609841d2890305e645fc18390310192039a481c0cf0e22240a9dec71126114d46037823707aa4d429ddc0cf107a459a088c111277320ec0675397805e067c03d53918b7a12ea9c6c233272d4d76318897392e626f44c051818dfe248a8bec6dd0df61e9c38d4111822245e28bdc03300f124263db80ce875b20f406741118656033c38b82a7022243041508f2309d60eb245fc48b04590eb602b80cf09a61bf41e2806f075a22fc2db84bb1212250a45fc1b902fe03dc9f243ad80ae033c26986fd078a06e403788bf17e212ec2db8815075a186c30c817f2306197c07f8715256616ca088cf2327160442875d1831a7b209c0674111822212fc79180530656033c38b82a705421bf445f93890976460c2db8715078e240a4d8c8a326ba1c6a088cf230656033c38b82a7054204441d289b09a3b4d7445149b180a6033c37e84d3117e4e2425d91830b6e1c54481d2b3274d0eb60df83ad0c3122fe06784d327b122e63d8871a875b033c269858927e245bc01993e90951044645f907701de00bc02980cf0dfa134c1d6807b08161034202889b114622648758d3d1a3a270449889bf1172252c45e93890976054c8c185b7042e1c5495981110fea460245fc1bf075b014c06784d317e20f1c8c193d927110e8e2d18646822b017c1d140cfa2f622fc791829b022a22fc7918069229a1c24032903100ce4304027917b22ce508447b89311296033c385870d22fe460c2a085c10979033e1d680cf22ad0eb645f8f23053245ea067d167278245ec1d68115117e3c8c0278067218201a48a6942111da26fc48188f7126226c4032903105f61c2400d801d019e12fc8bd872927a61e6c36a872b27f645fc3df93c522f904569c68114935b26e44d6538da2f60a6c9c8474d858e1b84288874c9f7f015c0c480ef02ad2f6e98d8338871f06e41c749af803e03aa0abc3b30b82055c9d84115822a4f9a479c233281504568bd8115117e0a6479148bfa71a033a42fc8ed137e226403a4115a7724ef4791811522ce033c25f93c1036e172c30c861b0cbe1c7e34186a6822b4ee49de8f23229a459c03180cf097e45ec860942111de270445c81150e3e1bb48c0916f0316217c01e8bda822b4ee48a6806322ce43049de8f230e12033c25f8115230617041d1871fa83e41da08ad3b9229a018c8b391572182508447689bf1206033c25f917b0e1a1ca408a903105f61e6c9dd4115a2de43048b393b9277a3c8c06784bf22f645348ab8063284223b44df89030e1a1ca4a0f9077031623cc4d788bf075603bc0a981fb0e120e8c2db879b11de270445c88850466045401e800f010a01040058fbf0c321624070811105e6028419c4115819e45ec38693b9229a018c8b390c1284223bc4e088b9110a1c24119907703160e8c01e80ef0b6e12b4005808d022a508c38f4115a18203bc8b3818b22ae162408a837d23021f74410847907ae121c11d842106ca124c53e8028a77b01cc14e53bba79a0cea492c9cf124a10729dcd17b050e4e460678f23271b131c8b74bdb81de4e421d6c6ed27a109ce11982fb00fa4cb412e40cf84e645ec067829b075921762398496875b45ec13980cf1e460eb48a6870910ba4e345ed539b8e6e1e629c6c06b2062013c9e4892297b70a5c8ab492384664ee242ecf2321824e2c79193c3009e01ec45188a1126226244a588f5009e43049c491830e1a0eb48a6870910ba08cc067829704c24edc8ab82f30d920bf48bf87990e4e2b0a42ec185075a45343848f23019e013c42e81b902ca06c48bc9077005e01dc4518931129612eca0c93ba90bb0eb48a68f23019e013c0c293c310ba01da42fc6ed124645ba42ed0c1114624c44a5938923061c3438484bb1142262447a90eb04660a5c20693b104c24edc8ab815105e60bf4364917f0f32217c42e87270422122c64c43ad850a033e067916727360204034806500ce43048b384e7271a45348b390c1075640c45f8829922ae0beca068bda819f3c8c1d693e722ce013c067806f00d6453481893c3277a1c249be807b05e60bec18388a31142455c8bf893113121f1c385894b11ea12ec99f93b10b6e460c1d287990d922082067d3c322ce013c86093cf019e45329e7c1932849033e8b390c103264f0c027800d003201b481890eb03fa01dc44d889d019e27044dc893b11be4f3c09c81db091208a29efc6eb0e5e1efc3bc53cfa7e24f3a38fd1810d670df42cc811482ab1c042a084b8819f41dc077806d20621c3c8b3804f0036007444d88a3138224c449d88b912964e248c1916f019e) (q (ReplayFast.packedGroup 6 0x4f664b1893ca7a70eac5a653d18b7a2dca986d30d01994f3e342820ea7972e3c4378b60a78713248b450c38992430a988c4fb0139460e26590c4a0e3142c2534f7d894e1ab425c4e679cce4c448c18f7d0086033414c828705364f0c29a9071205a2b0c0cd9016a787460c5b75311a306399c0218041262203328c1c0671cce004406689cf036e05ec0bf84772306490a9bcc4c1205d4c460db8b6f262214d480b4f7d9cce0104015801100ce0334042817f074a4de49e190351efa40bc37e937d12724a64074899d25824e9c81487b904fe40aa9e1c0cd26f24c32966d28b274d399e0668e67259a0a64143829b22a64524816805b0a6a4dcc9dbc4c122c94b3603380cd1cce4b349db808aa07320c481c53bba74e1b7401e899d253212a29dbc1b5261a40b29d9c6fd0971460602d9180a7631bfc13053a78dba1c6a9d2c4cb22d54e0e265915aa55b1bf43dc84b92632156a06dc05b05f609849c180da9ccf019c9568e66a747459c9b7c5c92581399e0668e6726dd4e863758728a6df4dbc80b931d0a6a438e14c828721c54dbe03392ad26dd4df628592f4a6f3132c2609172a1c7405c87190e500ba4dce38482fb24db49b48b3536fa1da21048775369899643ba98ec4c921d9399e03380cd1cce0a1c9b4808b036e4c729b4ce67050e4b3296ec48525b941c64849073201641c499bd2e70e124c7e17d926ca5bb12645fd4e67a63e4b740668067011606dc73386950d522dd298fd2dd263e0332995c47726531a14921531f80ce022c0db84c91ccf40cc29a8e66a5bb0a6496e8067011606dc066931d96de14d4819884120694c465b785352066402c7be869503ba2dd456f92e58cca07ca96ec299259b019c0669279255b06dc04540d981b24e0c13052798992132c8c2526d929645bc13049cf8992273a733d159229e0bec02d870904c223d44a484b9139f13048b849c780c64eda383c7072651270693193b281ab016c06a49bf80aa4df24dec1d326dd26e623c92e491db1bfc47648b98db222e2450c7011141055e0318156936f17f4a0b49b5846e4ab24ccc06f1ccd264e0df93a4932301448c0474d8f421d324c4c05512451ac602f86b0930f018c9f7498380c650824c0c231259925fe96e92da83cf07340f341ff839e07fa102c1cf040925f63379278909f211442742438462090a120c2310481091e118824683d307340f441eb839a07aa0f1c1cd03c507960e681e4926f0f949364207839e081a101c1cf040508060e7820084bb08cc12e42618466098212fc23304bd033e26c80ce81eb24dc07a48a9926e22a246ec93711b9234649b88d0914b264c45248a79326229a4b5c993132124c64c9896a914724c4451488b9312222a4a4c989129122c64c488b0911326d44444951936a25423edc9bd0fb5243e4de890e924f271c49348ab938e22aa4a7c9c7129d24a64e78928922f273c48b49639372258a46fc9b911bd22b64e088ac910326fc44047db936e1f6a35ac9990d6918c64c38630925b2604318492b930618c2494c97d0c61249e4bf8630883b24b420e48b79252107245ac92b083922ae493841c81eb22dc07a48a5916a03d2048c8a5012122a64558090914f22a40484889914e0242005c88900152206440800a9117222c00552e78e12018c29a84b8a5c3074ca08415580ba0552969c60126f14b0603193b0a4fb1344988525f846e4da2122c6e3048945fe24f932aa2cf018c99b51578d064dca8a6c49d25a5430633f92e09e4711bc93e49a3846a4b02467c1d3119d04060eb8100857308e415c44ff893a13fa0f8c1d303e107ce0e981f283f3074c0fc4259846a09621b4c23b06d1161e24f8586841f0754107420d83aa083216ac23905a9261623c92e692872cac59784ad164d242602e8063205103360668063279e4532481c57b0b9d22160ac8028875b1abc3c442f181ee4e8a175c2eb08460bc20e2c10303890e2e318841d22fe2612132c4d92785033e01e93c2819b033c13280cf07160eb48b380cd110a455a066c0cf019a4e8247bc72f0ee903364d183ad22ce033406786fd1e460a0c2e583c9229a23b448140cd819a455c1d69167110b0a5479140cd819e099486080cf279e45344a180cf019a1bf4484893111ee4ec40a58884a3071a1430d517f932624b28bcc2bb0155399e07b8e669a7b0dac09e40cd819e03341c5c83b22f1033606680cf075a459c69e918307164e9a8b7c93111ed0e2e79181bd008616a41ca87dd274a04ec92f838b004e009422d86710d6e1ae40a050778c6a173a818c3a50b6e05fa733c3d502fd398e27d852a9347033c4a1c6dd22dd0336067883b019e0334132c4c522dd03369dd93cf229a41dc13290c1019e3c8c14a9157019a4e9a484c0cf0dfa268c48440cda7de460c07780cf0dfa1f748b786dd007a03341d288ed22fe1c4441085b7110923b611988ec819b033c36e86fd019a165a132d07702860992476c2fd0f4e4c7a45ed31d0e350996791829522ae033c37e916f0dba0994442c4bb129226244d085978f6e1c6a132cf23052a455c11980cf0dfa16dc13293b104c20e9440a82fd1206460a132d16f019e1b7437e8e671cc6209c2cb40cd8466033c37e8f23133a266c4e089bf110a22f447689430016054c13284b9019a0bcc9e5806520614f3e9dd82831e4524ee388872f0da9) (ReplayFast.packedGroup 6 0x463c175819703230b0c55c400b80160224870922b0ba616f456581912281002e00585e2a0232dcc561814915f1178e91585d30bc62dcc2f68ac28bc743842679011245e071614d91f0806b2aec560832d1571002e94f91cf01964384915800b215a06ec8a091f1090a07f401a849915ed02ae21482ec806b083410793cf08e21a245ae8b670bc62d92005d29f239e023c870805901de00d40e2914103ba0a3c8c78231058602ac457800aa66f091c8c7531d87ba4f4a986c83d245d4b768a4922ea59b14042b452ad907648aa94fc299245e0a548c6c83d23e1460e09284530cde48d28b6c03f0dbe1c6c4ce9299256a129c629850105764e128b5c7a32461459618980e4a2a30c4c9ac5149908247c269ec03f0952091c2c48d3c86e3226c44c92b501d2091c629826104c610f41b882a908ce22ac297c919076d14a629486370a5d273e07490eb2582007c4e750ef8e12018c11980e9260a43ac96084bb011a053c44050ed8e12018c17e853324d940a601e9028a1d71c2403190e781d2438e9f98260a18b0c6c861c7132555169e9668c108b0b16143f281008747169c1d150bf81de062c0a950bb8b120dac09d469580c24e4206bc69501ae0a1c14190baa0f710cc83ac2d90e6640ca7bec0390a1615644b0895f25324c147be503b80ba05541809412a02316f4808503986be0e6281bc367268d266615a86d48d2b035c14186951332439c81b84e7107e43b281bd0e7107a43ba4ccc0cd0a6a035c34a84bf050e09fc0449039207645ac81b89991056463281dc05d0a6a1a649565039a2b620f48a95037a18643124ccc99920f6066c56350358e6e40ce04a82b8984717ec2f28c22a05f1c2c984502da7b23042815c6e1011e00e416380ad253e129a814c593094940460cb8aca9a9311e421941e183be07841c54cab9956051c6a4500b8cc6214a7ddc3bf02fd036e02f90ea81af1a5425f80d709ce0a6414d80db229220fc8a740db81b640b441f903281b7033402d80db266e456206dc0cd1bda20fc8a940d78d2a12fc06680d701b640d48a88ded22b537c632f85ae9bdb016c99b40db81ae1a5425f80cd01b637b4814902b00be1bfc3dc8987207640bc36e93a711da266c81b80e9260a1c444e387dd207137b6066869501ae036c25f80591bda451c3dc853520e937b634a84bf019a37b485f91809bdb1bfc25f8fba81b7035c14f8695010612fc06680db1be237b4808902920561bfc3dc8909107640bc36e93a7133603a498292c109760e9440a92bd12e6402a06dc0cd0d2a035c25f930d01b6451c3dc853500ba41d637e84b9260a266c9d3914a9ccf17ec2f28aca81b7033429a80cd097e022437f8e67074a05f40fd80db1f774b9c9828fbb22a9399e25f93a281af1a5425f80cd052a035c733903522a245ac29a93e6829b05344434e67852a399c34a80cd20ea0a5441e9148a0eb0a5425f86ff107a459483a92e6a17f23d44a492e681af0a5406b90bba06a399e41e902c81af1a5425f80cd01ae431485d86ff25ce4c144cd88b3217d035e14a86950106022404384bf019a035c733915122d614d49d183ef158d399e0668e67229614d402e86fd097241d69828fbb933622ca733c0cd0e1220f48b2853525ce1b749d18945260a0e9494c899b02fe4e9c00f80f70f5e41d48b6803d05c2129c28080c2981b11fc4a3c68b248522ce3da93a681af0a5434a8089097e0334459883d2292035c7dd48b3a2a23f0c06bc05b011e14d497393a3128e0e94459817d03f6035a4e7c3a502fd1a567338695139e30348c19011050609fc815902d202e063c96e4c1180724df2606c9cf0d2a399c6088c0d263a0a6c8149011205a0eac8159017031e12145f8940317f5303606686951cce273c608931d053614d49fe937305364524871818f18194dce02e937327ce454a98ec2991823460c814931d206a40ac06687b90dfe399c808805f139e1a54608902f274e266c074930526f64da60a584ba98234044066903520561ee437f805f182216f4819861b279e40bc5df93a702a2266c0748262a63b460c73389cf0d2a404414a902d1586063c80b530d8a6a4ff28c1c9cf261943a636e88ec939f273c9bc80cc939f43a414390e9139e1a54733828304fe03349c193a523064da40c781fd090a186c9e78499177949e61838c7ea1d349e434a8e67019a14d49f2829b276e430c8745279819a4c74733918324f20a549c193690e1207f429a80daa63b132c8a85279819a4e9473391830d2a0eac9d2918326d2063c0fe8abf27f62ada861c18f158d036617d80d8939f03344e784c92065273e4e793e90199273e0668e670d2a4f0c861931d03fa430c98e818f24f22adc14c820d27e211c42428ac08d2b1a540e0940b205a405c73389cf280a09fca04902aa80b07048169017202240a41d59411280a40aaa08c0cd037a402c0e0902d28220a6481a54118e12018487593e711de03a494c899b205e00f4a06d3a70a964bd26bdc44d24691a56a058e67202240cc2de89cf019a405c34a86a91af5502e4e7930ca7fb42ec02d937321794fee23b820ca7cf0eac9d149cf9cce03349f29379139e43a40fe81bd0a6a2bf4106820f279e107c2388633171648d49f350e9898243a29f8c4c922b14fbe345820ea7d30a6c93c53e796c2089457153e5898242fa9d4d3a90975)))) (q (q (ReplayFast.packedGroup 6 0x4e0e9c1807a8f4b00b437d87a5289b26c403c544380163ddc10584d3245d14e6105922f00163ddc2698538a80b26841ef807ca7771404253538b801601e47bb453d801650147bb453980163ddc02b9231041648bc37d8ed11daa14e40158047242242b436e853d0e364eec4d0859307be25cc0c4807aa2d7501403d453d841645ac917453980163ddca229231041648bc37d800b1eee015c8a0938b097612e429e85392886027c7688ed52422512c94c899d0f464e9aa25c6dd287551269d39210a717002c7bb80572462082c91786fb1296252445189a1288e01ec0d0818d0332068c8f890e1215a48ac07b899324661b6c9c5544780163ddca22c0332421510e0058f7700ae48c4105922f27864e72a20c289284a47c29cec6fb0f4a14cc9ce543f8dd2129c629850105764d5a105c00b1eee4f4c1059210a87b01e40169008841748c4380800b1eee015c10591cf1da23b54019931700f214e429e85331136226494c92b501d24c1496e84bb235e09ec8c786e927ce50ee25484a72873194c2b9851712a224aaa1bc28523e150d613d918ea8630deca18542b80163ddca14d3d300f1082e9fe9231050246bc14b91f100163ddca149009005a50aca0b820b20bd50ce37484a6841748c4381800b1eee01e4997889921c203a413082f301ce082c1048868a82f1c0c0169416a8631b9c12350718dd241c2a05c701005a502aa17c4f90e7150b61af83daa857002c7bb8055050246baa14c29723e250949188281235e1c0c0058f7700aa0a348c7829723e250ac13093cf05e60c1c870942920bd50ae0058f770062217aa14c06b26b150960058f77284706848a0526d85e649b2a10c66310b1506647a83df00f1505e183941380f24cb413054118e02502e2999316a813136c915540583324502a01c2d108654ff60058f7727a7131c90842df80a20b7a9d2c00b1eee4e0e0c6914085bf0b7c0aa400ba70647c400586fd2749002e9c191f100164e9614d922e8017002c94fc4c52421002e94f91cf2786002c03491af00ca417c8c080e900bf266c2cb400b80be0104005938323e2070404593c300be002c94f91cf097e138c90e921127d24e944cd91af01d2018c6f6826120be0bcc9ac405fa70647c494f91cf20124f4c870828f05360a0c8c7922f235e0b0c01b86ff00be260447080e91246417c03293fd097e43ba9fed38323e20a0c8d7929f239e4f4c870805f053648bc37f828f231e402401b82c313022384074892320be019413082f3001607049f8d3cd01154f4e804938323e24a7c8e7828f05360a0c8c7922f235e1b7c37f93e711c24ad4074899d2302417c9e9921d27d31ee4265871aa7a7002c27193d2a707002c94f91cf261a139c9c1921d27d24024149918f05d60b0c9f88b10a7d3002c98684e700824fec87093e924214fee0db9300a7d34c34149918f007e1ba40058287235e4fa41f1814307564f3c1ee88ef256a4f9412390ad07ea06f455f53f3898237b29f8c4c124214e0e9f891af00164c34273929f239e20d491986ed27060bf4918870b0f8a1ca29c1d29f239e4c3400584e7106a48cc376938327e246bc0319141090a4fa447953838f361ea49c18728a7e30a1c986539da73a12e2945c4a725161c6a9dbc065012643aa9d2c4d5253e473c3dc85a720124e9c4cd9305276e12e402e93a4a7d34fa437e922ea7d31c2414391aea7cf00dc1618c52a7cb00f41bc8246a7a7018c033800b036e4a7c8e7808b001e00ac0228041231e40241618c5321cf439c47053cf80be0eac13153c38dba48429dbd29f239e1ee437e8535274b417c8b68279231d4e8e2ce939192d224b29c6c45124e94e0e3859230a6fb4ad44ce871aa6f718ec3515379807e1ba49c783790bc725044468246801748ac94f91cf26f2463c005802b0086010490890ad2012130c2c982c3032d002e91585e3001507160ee8ad4801748ac0059379231e07148a4c6e9242140c60ee82f1a1d6024c80441c585e248bc8c791492062484407b803f215a4e3c4a0888d048e0de40e2514985e248bc8c7836b229206d441f91f0a63f018c96ec70927194526033929f239e022c14384e5235e487490880630e1237b401f905f048e4c7c470503180ce4dec4778945242200fc96e8941111a091c8a48287235e018c38492c1206212ea8a4c1af036a45229bdd29924224b7601f84a90b12164c85681af027945268f8837921590bc68c792dd05e2452296ed29f239e00ac0218041242242b4804859305864b72178c1b5099e1bf494f91cf050646bc0318837246648449bd85890b260bc4856537b807e1b7c96e84a912724a64074899d04c20cbc38d5379a6f248aa98fd305139e16dc25d52dd89b2065a2e9c05b05f61bfc47940598a922b1a005d0e10016417c91592dd00b24a7c8e78709263e16f42f184ba8017002c80490e12456174c9bd92dda35e0a0c14392dca6f712fc02f809300ca16f438484bb129645bc87145d3a456438441f91f1053648bc2e984cf27a14dce2de84c90975002e915800b26e64de6147829325b94dce04f929f239e463c17582c31622178e2619210832f1ba4629928f0951002e005905f2456022425f806521c24a7c8e785e3235e065c8f8828f0536463c91780370586260487788e0832f0f8c0cb83ab07ba2afa2f1c09f253e473c141827923e2) (q (ReplayFast.packedGroup 6 0x1b949c984a9245606cc87087f5253d0f2e24093fd00163ddc82f8051242200cc03c889d120e03c40c891af255a162c8c7804b0dea096415d834b0795162e95693fd00163ddc82f8051242200cc03c889b253250ac25484a70ca603c411f86b10342227446f92b51da23b546298247087a0db49868229045e19e40fe90e101ee06cc09f922b008e162c8048505057e0e2a986c2bb255a002c7bb921100664ff482f805100f2226c94c942b094e1404078823f286a02a409f93e320114ab6a1593fd00163ddc82f8051242200cc03c889b256a4c3407850bb80163ddc8f89141034212049fe905f00a248440198079113a237c44d92b5253203c485d92ad01ee1a3411781db0d6206cc9159393246650ac11f9435027e4c361b5930ca86b002c7bb921100664ff482f805100f2226c94c84a7256a03c40258047231e40240548c52a8534a1c40552ad80163ddc8f89141034212049fe905f00a248440198079113a237c95686b103b611341148491068a2aec0698ac6a55b03c485d800b1eee47c49fe905f00a24844019807911364a640d9922b285612a4a1492aca8574ff40058f7720be0144908803300f222640748191235e1ab437486dd1246463c917828d239d50a60058f77242200cc9fe905f00a201e444d9299272648cc95a80f10bde0fa45a2930d848e0e5c8c752ad8bde177c5ab8169173142ee8a091f1032246bc82f90e107ba08341d581fd15e91ac69fe800b1eee417c0289211006601e444d92b5253203c4358804b231e1ba425490bb048d1ac69fe800b1eee417c0289211006601e444f892111364ad494c80f1032246bc358836b253e438407b92ed1a7a16248c784a9072e1b94919529f83260eac1fc46b1a7fa002c7bb905f00a248440198079113203a444d929901e206448d7813b1022162487086b109514a5636f80310dfe014444d8899256a03a44c0824713224ec41318357087a0c0c18288f9924a23e41664c2586d60f460df813a85ff1b0c73240f185fe473c856800b1eee03c48f8819d005e417c028807507a230948c743d191364ad40058f77005e0de41e84c25851a4c321e5d1cf05f60cd2120c37904810bfe856800b1eee03c48f8819d032246bc017905f00a201d444c80e903d903ce1a9828d0576314c8c740f1a15a0bfc91792ad0bb20bfc9178191235e1bfc0058f7707c600bc119905f00a24a7c03c889901d24ec41318305005e014403c8899260a226c98b84bb0a7e034444380ef01e603c41db8319a52a170a17fc00b1eee00bc0c891af20be01443848297239e248c47a83df285107b638489228323518c917943703da002c7bb905f28a6473c0288319231e00c4a15889b113a4a6495a88df286248cc0c890e103263094908836b06f21ba4856823f079604ea0c8c00b1eee508ca31922f00163ddca2991cf0632463c018905f00a250ac44d92b5286248cc376929903da0bfc1058713184a0de485680f70e5212fca1a900905d60642a1ac047242234f63748d3ca8131a249214319a8c609ec91741eda422518c917800b1eee417c02881ed246650dc0058f77006650ac44d92b5286250d20f6c00b1eee00cc82f805128a6473c0c2820b0e260bfca31922f063201dc44d92b504f6463c37493e703da40221e5c1db228207f4242822883db518c917946500163ddc019905f00a20614105871305fe518c917831900ee227446f889b256a4a64253850128c648bc13d918f18a60aec0f680c486331bb418ac4bf0e5108fe0058f77006616242d49409095107b6a2991cf28c648bc0f690e1030a417c0ed914103fa08a4242943683db0614a31922f00163ddc82f9453239e082c38980511da601bc14291f107964aac13d82f306320c548c7803100ea226c44e9299256a241ca189233184a0dac1bc90ad036603dc8a0922b090a0cd411f82c32012484426d84a90b1207b49cdc4330fc31f841b443cba8c648bc0c2905f079650d4612c00b1eee0144018807511364ad41e8d149048d0f2e1e583d105fe082c3898ed3184a10cc18a939a984b002c7bb9463245e0a148f8818520be01446129211006601d444d929928ce42b41bc9434a8cf002c7bb8033036648ac26d84a928cb1ba4a1a4c25a8c648bc0058f7720be514c8e78051242216241b5815b00163ddc14291f1030a00cc03a889b256a09ec8c783790dd242b49f3900903db011c0f64c1d983a15246125463a4221bf40058f7709a6514c8e7905f00a200cca30c07907be2684283c7b7274d0bfe0058f7720be514c8e780510a0e0bfa497c6df27cd141e3cd800b1eee484426e803300f20f7c4d085038dfa4e9a19dc09722990bfe3cd800b1eee01441058ed11daa48bc3e2827b050a48748c791f10062121ca15889b1132227494c92b5260a241c4b1833d06760af416082ff2422135c37484a9048e129c1b685070a0624bc29a84b70ab619d42b98630a8bf122c8a0545d920e0ce2a2dc6fd09a600c436f944ca8b31cdc15c5453a8a60a049175457806201e2a2ac03300f5514e13e918ca89f0f7c4d0820b00163ddc26986fd0e3621043cd922b0f3216a4a21c6c90d722032a1ec6df0df61e9c9be93e6a46300b429cc05100f1082e918820b245e1e8c29c83df1342513a29cc00b1eee015ca21800b1eee14e4a1e5451805a01e2a27d4432462082c91786fb2891) (ReplayFast.packedGroup 6 0x77e908800b1eee00cc25f815301e2077c8c786e90412402404982c9113203c40f0820a859312fc155c153271508ae98a84ba84134c8c9f341e1a1d6039418d91ae83bf48440058f77006603b439384bf02a6082c38580f104f60a449c591af23e2226444e870901d24c1446f93cf04c2098c25d90e105e60bd417c83a50b6e1e644d786cb03f645040d0848504520bc42db80ed04f646bc14891f101d2054c3848263074e0e949e790e1046608d40058f7700663b4476a81dd03be42b420e804b01ee05fc01481b3011a48ac44085b91149054e00580571eed03b60058f7700ae03b20a6c0f906d103b60058f77288a002c7bb922f09a61bf4164918f01e2082c9c5889b11322274074930527fe241c25d822b0412050c34a922b03c24ec48d7806d063609d413b823f239e47c41d2883924661bd407681c32282012c1cb848504b20aec19a40ed81e205340fd90bf02a642b4076822e829b285c0758bbb011a0532144d459086508fe03690c4845f16a447541e18592463c917914103c246bc13b918c83c348bc37e800b1eee134c164918f2716226498284bb041216fc074822b097219ec1ef89a1113a237c07880cb04161e047688ed504664b044c18467075e05440a791f111020a2427b82ab239e08bc0f082da845f13dc45488a712ba18c420e85430d22120c116420981e248bc37e800b1eee134c9c58899260a12ec2db90e101d208bc8d792c1074a01ac44e88df045608248f892bd215a0f2c0bf81b9242208fc91543cb879643824d7c06b135e060a16dc00b1eee48bc26986fd04520cc4a24420981d246bc96083a501e201ac005922f0592463c1058ed307c620e4152923322a21bd480483cb030607ec1049141139e42b4025839704b20b4416d939a939f07741f68228879703c4035801f21d508be078806b0592463c0058f77245e134c9c5889901d21bf498284bb0456227c490889d11be226c456820b218a0c6c13a8277239e47c411790ad0592463c917883924661bd41d280f100d6450424283f906d60f2c24281dd045207ec075800f011a45e412c422f8592463c917827723e220e4919820b01e20c6c38983972786513a115c5b70592463c0058f77139e4a7c870822b04ee08ba115c2c9231e002ca2091af054a4b041d292bd04554a7e0058f770326052c8f892c104ee46ba4e7c0f100da01ac8d790e102964b02164d22f01e2032c105878100163ddc7688ed5047a00c402b84d3059201b48d782a1065624ac4e7807a92571b7c018889b11324ad40748981048e4ec421e82a91255273e078806b274a4382164c00b1eee48bc26986fd00ae03c494f9009255a4c348d782c911c223a4074930507be4b0425d807d0b6e06140a589cf21c14c360058f7700ae134c95691cf01e2082c389831b04fa47c4986942300f94c360058f770dbe00c444d92b5048e50c4978836b2466513c85652ad80624c8c497529f801608f4078820b01264544150905f863603924c8c05500f10b26917800b1eee00c44c082bf05921b7c123820b01e2032c3c08ed11daa0154a0c892b8dfe01549d8826306ae119c358c30b11fe22d22c5c047018514f621e835708ce0aa445b891b07d20eda1e5d359201109ce0a783b684cb1a0c432423f805e4e5c9908264845f508c8f8422b8a7a42b20c8d29900aa08cc01986dd110e12a425384f70ca6150c079c891125503c607993fd00163ddc82f8051242200cc03c889901d206448d780f1231e0a44144922f1322473a078c00b1eee484401993fd20be014403c889b253203cc078822f037e48ac9c9942b094e12a48a081b121c207f40c283e3256a040c0c891af1da23b546298247087a08ac9178297239e0af413983af0762249448583828457227446f92950bde02a4115422f81e64ff40058f7720be0144908803300f22264074889b253203c40c891af1da23b541178923239e08fc91786dd095216241e5813b0512463c41892952466027ca1443cb81e64ff40058f7720be0144908803300f2226c95a80f106d60e4499b423f832246bc0058f7720be01449fe9211006601e444c80e9045e248c8e7829701e508be07993fd00163ddc82f8051242200cc03c889b256a4a640788191235e1ab437f84a7245e1404148918f18a60aec14b91cf27ce40240238d3d003e030a079d3fd00163ddc82f8051242200cc03c889901d2226c95a8191235e082c1e5822f074a098c12e86ad0dfe0bcc17d80f2845f1ac411f822f0b16490c345858a81e7473c91787c701e508fe8f893fd00163ddc82f8051242200cc03c889901d2064411f91ae8d6347c40058f77032246bc1179141034211e435890e107562afa358c479045e11fc2c5422fa3e24ff40058f7720be0144908803300f222640748191235e08bc11fc98321c108be0c291f127fa002c7bb905f00a248440198079113a237c44d929901e203dc0d9914124564e4c919942b255a08fc34b86b1091208ba85dc6c910191ac607881db286a04fa1e5d1f127fa002c7bb905f00a248440198079113a237c07884812282068485d845f08da11c41e581db045208bc0fe90e10b1606cc34b922a8b174ff40058f7720be0144908803300f222649828191235e05f42db870909750f2e0058f7709024ff482f8051242200cc03c889f1242226c94c80f1032246bc35883cb2466))) (q (ReplayFast.packedGroup 6 0x161a50eca1d10ee304a15ec2bd070128d61e2806f255128ce57c8c652706287410a8a35146625fc6334a1f8892125250eca1d143e25fc4358c16a7072be49c18af927262ddc332844d25b621743e4871ea7272dd410e8ac2a7174d641854c6598ca2ec410c8c1298cb085410e8c64a7072b0c10a8adea6c722ac48c83b4a6b3236c48049cba48a272c0f553378ac6198438f43cb8cbe0f2a989c35109314c361a28496a53f11bc1a484968c5f0e0c4858913124a24c4317859ca5230aa419782cca48b1d1c32c884ea477116c42c523388b607d2917c4f30a2d48ae2b985df0b854876378807ea42309c49b3520f903220743b287590da921c64388af8a3e3100424851cf869612628d7c24b06c20e628c7c34f10b942b633184590d0611e442c886510ce1d7485649bf88b226fa8c6c24b073145e63878728912322442a14937902a24da4b6c87916ed225644a896ca2d7087c5ba451389e6144a8a8c665119e48d402380b1023200a28a4c4690cfa054440a8207076e450648d88d6a1c3182435450c58d0613da438c87116ba085c10f8adf16ea115c332887916ee26bc85fc86f16f142b638881408d471a0c35150318d021a926c1c6830d493266468896c91c719fc069820690e3238c22588711b06198c42c885705561da464c8e658c124b6c239868310ca1c449594d83889621747328d8190d62de2633c86b18cd21c67bb84732012112c24b834f10e236044358d8290e339944388b78a01311cc2258f03092d3dde5ba821915bd3c0e943867105c2216276ac24b07351ac622583410d613b462bd85d09ccb0d3c5bb4c998cc621643b98a16985b1a0430486a4977713cc2a143718d760dc250bc5690d51273e3f887f31a59238e4718ac2937f198c4d7c76910b1238e10d8b5d06960614471821b10ba2d724cbd2b10a852576236849692432be410d8ac291c7112c22b8c2d11c6088410b8bbe91c72fec10a8c98916b1a1492548a990b21cec28b48a7820e079a452d3d703cd222636087288fdf124421482e88fb711cc3418865273e1c4473247c7826648d2358c46f092d1a462d086468bab19946bd437382960eda167c373059d0f2e34083ca8b7310f432980a90a6304340f544f78cbe1a92241c3b103d50f2e30086a48763254446643afa236077484843718d921dd217cc46d07f648ea178c267063d0b263329290858319940fb42ab88da100c24a422980ae018c0308f0284170154268870900f64c4c25d41ef8dd24f9a0efc1af26c506c65638abb01a62ada0a9c6ed241d03c6028807481db06749f288e300f90246023813f03a607bc323400b81da002c38491af05020a148e780910415002e15593fd0452511c078815301da032c0058f771da23b540d890e103be473c104820b050a46bc9c1822d8462226c44c92b501d24c1462992c1097212ec16082bd07620ebc0a788b5110e13dc444420b81e2002c7bb815327fa511c155822921c2077c8e782092012024c11e820b053a01b482f41df81da0a0414b81df235e47c444c80e9130506c61558229288e082c078815301da032c3c08ed11daa01ac116889b11324ad40748c53048e024421e91cf05020a5c8a891af23e24024960826106da0afc1d486b08123082c078822d113203a4164889b256a4a6404890ad01ee01ac15593fd045208f4a23815300163ddc19582092012024c02380eb242234f40d88161047e0a72155d149045108b69fe822c83bf4ff4a2380ed052e077c8f8422da88e0aaa048c229288e054c076800b1eee3b4476a93fd045a47c414291af0e120bc4048837122d5024617c8091041603b438586d70e510bc617c820b012203b49fe944702a61c2c0058f7703120bc217cc3cb041603c4076822d23e20a148d78709052e473c9fe82290462511c0a980cb00163ddc7688ed50f361f1490e8079262e23cc44d8899113a14c417a82f901d2241c960833d05860b0424180ef075e221c44488b4890703b411691f1050a46bc38493fd02a6511c0058f7700f208a47688ed522920dc21e5c0ed045a47c414b945f239d0bc603d889901d20b243cc86b90e5108b69fe8229047a511c10580f10122054c076870b00163ddc1bc819d00f6226c44f92b5124250c412392330dae08b492380ed04161f1c24391ce845b0f8c38583f9074a08fc39487c7053908a60058f7727a603b48c7829123e2002c7bb822d215a0674078827b235e1c2414691cf288e054c9c589bf1132227417980e9260a237c960898309760e9487085b7135e01ac0fd9141090a40c4114422d81e203b413d91af0e120a348e7829123e2511c0a9800b1eee4844263938b11322274074930511be0b24960898309760e9487085b7135e01aca1280f702fe07ec0d991412456121434b822c85b701ac92242c982a603c410582f3063646bc0f0c70904c1024607687270e4a12fc105870b01e2002c7bb9211006602448e78313052e0a348f8918f0dd21e6436481df11364a6495a84a92862091c2c485d52465077e0a9800b1eee509403d409180163ddc908803301da1c9c25f815304161c2c07880cb1da23b540ef806d00d646bc87082330e120b2444d889925324ad4074930513064b04130916709761a548f8814f075e0bcc17a85bf24560a44443879909c2463c27b872b243a1ba44cb90710952091c3f787db0121) (q (ReplayFast.packedGroup 6 0x336c3fb810d1c450df62888a3f1d2e3ac470c87c506fa331439f8cc6826b0b1c015842508620bb431c8e5700aa522c42d8e71291a01cc32286390a5a33843f987f1009a330409a8cdaa9170b1c376948d29161c2c3e287291cc212fc37084a726434c8403c4d1d81e209ec68e948f83b2075418d80ea9a3b0b1c51e802b1bde023c68e889b115a02b4a46c5111cc13476028802b1a3a01e2815c5112055522e212843105da191431c852b019a14345894cc38b320dfc6614905a56a2412a44c511162503c6218842b01e2521e9448324878b0f149c0540580ae01e268ec4c71cc132e668e80789173015496e40f1884a10c41768a3d01e222e4a408cb91b921b8c3d0802b18a623944838a57280a370265cc6390c8a28f4296842508620bb407888b90f4252040ec81d51972091447289a7120e1d34a0280e11bf550161808338997307640ea8e610a2232e418080e11bdd22e6a408e6f0dc6377c12288e9127e22e24d4c0eb256d22e66ef802b0c8a074c31c852d1d5e144461c84a70956131c6dd8043010a38840848bd081e328f4212843105da19140e98639009614b40788eaf1bbe388428882c71872077472740f18c7219142968a3d084a10c417687a100960114015825101e20b1c4d48db11c3222e473b82fd0e06015419c931b04c122e613b827b1d2e3aac0ce86fb09a6501445c49a9858e074c28886e10e9a32e461c8cc113520bf449f84a7095604347098da304f6137470e40f18f421cb40228dd51b3e1b84a438dcb04f6376437d80f0a90f07640ea82fd0e06015413088f1135a1e2407585411b8128f651e94858c7e520e2158866a9035204a418ddca9030b0c1638e6c94d329a418082fb1cfd29a6322863f0c72190c6f982fd256d295e0ec81d501d5294e0758df4947b109421882ed0c8a18e451e8e8f1b9e295c2968e5b0596294c2888e8694af373c747864503ae18e40ec8235005214b4743851113ed28f6a43842508620bb4a4281d703b228f416282c71b9208d452b802894b314d4a404a57858e18e4322852d1b9610c42159289063e370452b82fb0e8e299252bcdcb086210942158639063e370417d885914d128f6212843105da5214a4386390c8a14b49448a3c94a7075c0ec8a5314aa00a251fca3f0a1a14246ea4a3f9bae14447534a3d8862075c21581d903aa0c7c5268a3f0052295c51e948914a528fe0ea8a5914aa28fca44c0d31bf614446e0548783ae07646ee9487005208d473682c3084a10c417689e0a90f109421882ed290a39f46ee878103b2075475680390e12018ca438e6d05861ba4629948911c1521e73e80630e123ab401c81d903aa521c76282931b72131c03c8899291303a449193b4a90f39f403187091d5a00e46cc84310396074c21584c50dba521c49f89490952129c60884b90976194c28285730cf6249c4ab854301960bec18f8a2d0152293aa43c0630e1207640ea88f523024ed613093b51c0952160eb81d9046e00a4a428ddd1d5a00e4a438e6d04f209ec6dc8ec509ba518602b86fd28c1521e16189e2a90b521416289e2a90b521416389e2a90b075c0e98dd51b921b8413b827904f6374c6cf8dd90066137402b87b10dfa1c6c4ce89a125320f7c254807b0b1206140ce81391b8529360eb81d9149e29340145483858a3722a40d2891b8103c66ea802b008a012c6cf8dc309ba1c6c4d083df01e2067413b8dd281e307640ea80f101c63702100c14904014bbe334845525dd51fe05481e8a8fb099c20282a48eaf1d5c3b186d4a8f7152432680a903d20ec4a3554798de216b2a3bc7350c8d51d611c8237063d51ce32888a6a8e34a1c023942aa8df08941138ab482e705b40b98028a86b0e5ca1a546d893a1492a35c64d245d51a63b087550da9519e3fd88010da9519623b868902ea0842a31c6c30d6e20320b0c47702c208329e1c68902c608427adcadd04322bda490d1f5098e3d6a03fc7c100fd21c69e188711241517e39884fea2d71714323496d8ae617842ce487190e22be44b6916b16b950ae338942aa89310e41969448a8a719c422d8856a47719c491d54358dea0962193c67128690c8e19384290645513e09392e0a8930aa4166496d90e225b45ae54478ae624a2a12c7932889360633286a692db2be44388d8112da3a16332871e96e700a436684fe92db2be45b7867f0a8a51043329425039e2cec1f9868312da158c5b686a509e618245b9848b10de2de422d944710b21f34742544788b64a1c0fa8859013e2dc439d9438a88b11f443354418cca4952a1ac125285550964388af9286a5092a1bc6630e3d50d63318d81285606fc6c1542b88b648d2a14c45b250e148424d5425a17e4f0e4388b5c9b032b7c10b8b5c90e321c46c093c2a8471fcc3fa8d78a7ff11cc9c153fd922e242a9f1c46f06414f4e3fb8382a787103424c835116ed3dde23984909b0321c457c8d811eed4e9639d93929eef3ddc9cdc44d081a4aa293dc46f24f536064388d811ccb113c33188571b0639949cbc44f05554e4e2278858a70711242048494a18b183c86252a988e6125285dc68725b1319e22185b90fee23444e6924494671bc450ed0bb0ef121c6519887115f24e0c50e821d18cd23e615488f898cf11340e98b750cca0b2491a804708e61a0c38f86a510ca4b4432383a30b8a319607d8c138fc6) (ReplayFast.packedGroup 6 0x396c70a824711d2209c1ef8e9500fa0e3c0c48e2a946f075c0ec86cf26c9258e0cf8e8d000a10c40eb842503b2258c0148235046e1afc36682e71ce61bfc7448dcf0c8a18e4743852709aa169c3cd877892c73a240cf8e8d1b9e19140e9863903aa3a1c293850b146e29143da8c11127a258c28584d51c7e08642ae419f9b9e19140eb863903b2067c61c80291d0e378474485270a1627da6f0cdcf03b2075c0cf8c3900523a1c01c86cb0d9e294c00286eb086210943e58cdb1d16130c6f082e71cb61de43748501094e24e44a080e9260a228c8148dad24fa39c474a8e83050a271c739502983aa13940784e7180ae332a6f0ce871d16130c01c86cf0e5213946d68057052209ec7418e7319964fe444c8e9501d24c144e34ccb834e01ea61cc19f14a6001461c8e8b19b61094218823505ce1b3400286eb0c8a18fc21586390a4e332c3bc4c399b9e08d472d8037084a10c417386cd033e294c00286eb1bc21c9c3bc85011871388e44c8078987312fc11a8e5b1d0e1ba461c8939094d385e3e587289bc31bac3948cdd8c7e10ac665c7bf10cd30e611b8e7300c61c240eb81d501d24c1434a84bb1c5616dc0c183a52581294e0eb81d927e92876360877c833f3a1c01580050dd610c42128c391d16067c3df872f143a36b4022804305ce396c70a87790dd2164c28084ab1282223414d93e51d0528760cf870b000a1bac00980150e5e1b5461c8e8b1d0e136c66e825180ae136c44d889925324c149e393af1d261f7474a419f98723a2c7438dcf199636b426d8a1d1d12142c5298e15033e09448144a5389b600ac0ea804b1cb641c44a088a300fa01e40c281a7032a01547418a359c5628d47394a1d9d0e30e47458ccb1b5a136c01580050dd610c421287cb14a6012c1738e5b0dd2337444d9299256a4f1c25384a9048e3a4c280858906d6287266ece8b00fa068c71f4a539d0e332c6d68e911b9e10c4215804d04f639cc1908a52999730e47458e870c72190c0218e150b5e164c1438e91086210ac739832114ae37d41838b2c98733a1c6e78431085630e4385870f1d2239cc1908a531b5a010c70a81d314ae38fc6fa81dd060e2b5a529c06303b20754263941714a530e674380051b9e10c42128ccb0086012c6d682e7187233747484d1d897e1384a058e8898731bac32286390f7e1cbc61c877909c2149a665c0050dd6332c3df872f187213842739303009a09343bc4ccb9d0e00146e78e91199601146d68cdd99b63a2426b940a99b71bac3e584e10e51332e00286eb009a139c394804d1d0e00146e787cb1d124c0c2858e5b1c2a1094217829b1d060e641bc8b3c98731bac3df8728947b075c215842f03aa05ec0c181b907b107160ea80f190e238fa002c0051d0e00146e78e8f147a1b8428880f10596071472d42519282228c03e41c5808a36b401584c7094e24e44a080e91146012c70a80451b5a075403e8185031206747158e83270209dc1d292c11ce503c631c86450a5a00146e78e8f0a2228f4212843105da03c4022804b1b5a07141288cc0838b385466584c719a903c631c86450a5a00146e78e8f0a2228f4015842508620bb40788dad1cb61444370824511d224fc26384a681e3074c61c80431c2a077471f4005947a109421882ed000a37740788db9008a52040e24cc78a162c4a0e2c0431c3e074c0e28e4c998707545e8c8711c9903c69448005147a3ab40158ddd01e23b1426e86dd1c0a48c41ef89a1147f1bf42cb40f19d5a131c75680f11cda501444c80e917a228fc63cc1d903aa1c244c493b497a3015451fc27b1cf903c60f788e907be015c2638078815b1f142b44075811e02b2002c005084a10c41768a3d01e228fc03a82c70c8a18e45e885110a5a075463c81d3187210942158da7042e125c6674bd1884a10c41768a3d01e200146d88a3f80ea0b1c0e98043147e38640e28e44947f18e4322852d058e52220f6c4c51c9501d60158645084a18e42178d9f008a010c2968dd52902372403a8dd903da330c51f808505362f446e9839907ea3302661c70b09ca1f1492341ed9b8637246ea84250c7210bc3218de1074216cc66140758dc21ec44c092b5133a131437e871a800b001451e92891b8201d42638dd480eb00ac1be8dd900ae01e444d8899256a03a403a827b03da372a03acdc90dc652046298dc8800b28f4015800500ea0df44d8d2891c050df602b87b10db2134c37e944c80eb01d475584c7205501d63d886d909a61bf44d89230800b28f401580750dc6001402b8209026b131c2668ea6800b01d437180f1147a00ac09a8425000a0b1c21882ed098e3ac43e28639084a216c3d9884d19cd001637193e711ca241c45789a7058e00ac1be80ad000a082425f86ed0e160b1c394879b0ea621bc19e437d80561bb4371870b147e1f1439484bf026b015c104407581e21c2c1638a3d0056109421882ed0c8a18e43218d1d026a012c3778251052214b41be8cc70a2228fc74b8e771c321f140ce805500ea2264074933f1d661f74406872909c216ba663c4250c7221646634ccb83a630e431c8643021a041c66d8bd10c2216ba663c1d31872330431c864319c2331c086810719b62f442d7860f10da3372663ccc1085610bc70b880907d21f741ec8cca86fb18e4322852d084a074c321885b0b660df46608c3919c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c44d804d062a00141158a9102094c0e7378c61a6064f7a548d40b25320aec01686450c7e18e4321852727be3abc25386ad262e14d494492b6951f015ca2841058c8a075c0e9863903b237646db8eb5005a133402b949929360b0c73582350a4e13ac7558c61151e2a44050802900963874082949d913601e2082d299110e0414252549b9bb236dc75a949900ae13340168079113622b403a89b0a933142c755548789ae521aa4bc8711c8952564388dc690bf015442f92dca90f07bc947907091130b0c5844315862a10c421594871111524e0eb81d300960e440df8136911308ac4448db7062a3b1c6ec804d1d56131c51a8a571c0552462638eaa9f7f372c73f8a351be52226212843111120b9c18a804d1f7e09ec534842b064a08d40eb81d9049a523e4f38028a91b0c8452b5489805a00cc6ea4fbf884a10c444482e7062a0764218842b03aa03ac13d832091130c5400288891f7e1f2c3758431085652248bc8320a917131c7225489a91210942158496a91300143e58e6900993efe00287cb009a1914218842b25424a241928fbf1cd339a4a0b8b0f065e2da2a0bc32d06622c72734cb091cd22cca7dfc04d086210ac19280050f9610947df8a69050a12427dfcb311ce321dc5994e6986662c92444c88909c218fc00287cb0c721a942b54889800a1f2c37588890ef10c5602680050e5e1f047df8e710dd601fc280941704f60c546cf8da91b620b0c0f7803711ca22bc03a948f1b410c56002872f0f821baca0b827b0e164fd418a8e68a90313442638ea8a7eb00c40168dc89cd307640ea80050dd601fc39787c1282e038c13d8501009a015c7348e611baa0b0c03c8dfb113622b403a4e6980ae001439787c10dd601fca0b827b0a024fd427080791136226494c9305094e129435686e91072177c73453f5800a1f0437592f69ce300147df822b009a37646db8eab005a39c473581ef0dd223a41ef84c7041248c402a8e03291e39ea738cdb70f821bcc73893f50df21c4c02b8e7b00f22264944944ca7eb1cbc3e093f529020144a478e02a9031bcc03f85010e5e1f04755863f085601e444d889925324c1425386ad0dca3b2441c85b70f32219413392b2a89b03a44c48e02a783519c42b4fbf800a08ac0268431084a0b9c9e0944d1bb20aec3e086f31ce23efc0ea84ed28c321c4725527d80ae4c5493e4fbf805a015ca3086f914a61c44389804b1d9639ec70e8fbf00f238cc44c8a3d260a16dc41c5461a8c2015c016807928b622741798907066951862458e4aa8b71f04984544d800a109421882e704f61f0439794178e164fd29fcd289063d4fd6218842b03b207543cc80e3063d4f061158005084a10c41738db7278236d414893c7907e36ba9e0c70b19b539c625f8e7125ee36da738c4c7097e4bdc755422b8456134c51f822a9873134c51fc4c51b61258e0548b08845701344b18c39045600b451f86fd00ae01e444c83df260a26849448e711d2f45f40aa8dfa9ce3141c75747858a021e1251fc963009a30e4115802d0dfa015c03c889907be03a498289a1107216dc7388a3f0db63ac4814883d104e3a5c7598711138e4f0473b4e7192c6013461c822b005a5182115c0050e7637540198e710dfa015c1154e718066151402b86fd1b2a072c98b80790cf6226c94492991b8214eca254c39809a258c61c8dd70f7239c261cc04d12c61c5c0ea8c3909d61ee44388e46a76b30947304c39805a30e475386fd27034c5c9b2c535251237ea61cc02d0dfa015c61c53338142220281dc6c90ef940a641388311d661f747584e718dfa015c6ea8de1806630e665c93a6984b015ca2d4c0b90e2369a4b1c04d12c636ec6cf8a3525123682522c06311d928d604785412075258e002872f1b3e36c401c86dd009a10c421286390f6e258c6d987c10dfa4e9c4ce9299256a12a4253892f0b1214046d486f30ef21dd442b89930fba499c40649938c7e10ac43249638f6e140e6089299133a140a41cc0570975067e3979330823b074c0ea8a13142a085c50d404d809a067c41d8e8c809b067c746804d098a3a1a026c19f1d1a20e41e8802b1d16373c32281d30c720134022804301e23a1c72d8e151d12149c608850b1282223412392f11d06070408e8107010e318208ec087181501360cf8e8d10720f4408e802b1d1636b402b8079107a013474143d18dba3a1a026c89b256a4a6401588271d2a0f44743804d00963854a138e930fba0e4c406404d8056074c72d804d184a091a1e8d299005616242548e86823b20e40158013002a3a2c0cf8e8d000a07640ea86d70de61bc47438e5b1d26258c6d6804d09ba0f442c4811d09522504451888d28623a0c03c805500a628d21e8ce8d1b5a137472d81d3132623a4123943106d60f44741499387be50124b1ce931cb63a1c2128639085e190c0218e150b660e842cc837f168120e674581d703b2291401486bd1d16258c0cf8e8d1d0e13140788dad0dba373c01c88390b1212a44a088a303b2075491880e31be920e67458963033e3a347438a371b9e264c7498e8b098a03c46d680570072075c0e9807911364a64a1388391c2a4ccc7414a4592c63a1c0cf8e8d098a08d411b82a101e3075427180f093273a3474384c51b9e20340e284e31b5a264c41e8e8293270dac26286dd0072075c0ea83931326) (q (ReplayFast.packedGroup 6 0x28ac55c4a5983a639bc6f78e110602077456b4a4d83aa2424438822b000a10942188105062a0114173803500fe01342158321050e0a0c4d58491149a222416184c51cd529360e981d5161e2bbc10b8ad4921308ac00284250862041418a804505ce00d403f804d0856371c727890906420a1c0f68a4c9213011471d82c314ae37a41808b08806b0014082822b062a011402681d50dd624243e0803510e229367258dc71c7650f47274035800a242418a86eb006928b67ad8b66806b08ac00287c1084a10c4082804505ce0214026842b25120c9424b89ab149a07b40e981d5006a2bbc515c21515a926ae4d58dd4921315a411545039212131428149099d56133c754431583ae076418a86bd0d7e00a218ac005020a08ac21881d7084a076451580290d9624243e582930629242652c81d903ae28ac0148005020a08ac02684250856297c03f8a2d050609e4249890911120b0c7358e5f098a121c53d490992122942526c889058639ac7378def098a28d2516c43103a610ac1908a5714d228b452680a914c9297e0ec81d7145600a45298005020a08ac0268431084a10ac173827914be298473b8a6306423abc52b82fd1b8637ea52fc4310856297c73d843108560c847638a5705fa380c6e1c54114cd2986218842b1b860c8452b8a69098a29826e1ca5314c710c42158a5f8f824a2418f930894b307640eb8a2b00521b2c0028105045610c421281d51baa297c173829314b1297e6ea81d50ef21f2c52ccdd9098a5252515c00504560134218842503a610ac11a82370d9a0b9c3bc807f0f960c8452b8a69149a297c5158a63111202a44d5c4c51bb1156624b8adc83db07b4722450389863af2115c1050456140c2ac82871d691566082822b046e140c75386dd1bae00142ac872f0c8a18e4293804d0862075c21281d9050609e417389ab019a4f9c95a899d14b200a435e8779098a1bf43cd93a694b3033474d8425085e010c70d839906f22c2a281c1050456013452c828704f2140c7558e6b0a1600e416186e918a6130466cd28f094d140e3dc84cb0a06398437e8cc7925e1b7c9be4a918a6a27ea52cc1050456375402681d5050e0a0c13c8dd91ba6372426a8a59010e525252cc03f0dba13540eb81d30dfa4fa44ce9299256a12a412392f10b120dac09f8dc28ab30414115804d03ae074c52c828304f2331c2ac8dc91bb2377c6ea8dd3007e1b7c26a917d133a4a6495a84a9048e4bc42c4836b1b86010c09f4559809a04141158a5904f2331c212843105ce191431c852719b22a4444484d50ab12a46322804d020a08ac31c852714b21094218827905ce331c5488b1499b339ac7638eab0a660b0c2858cd8998f375c7538eb91d6a0334262943c997724bca2e88e495232a446638c618a663aba2acc2c30a1639ac737902d0ab129660828287045526ae6eb82c3019922264448dd49213122c2438e4091a7234c6e347d99cae0bec6f743ad8e5e1f62115c22b009a10c42159289063e0eb46e58dc10a6a4c9a1d6c42b08624a2418f8645084a0eb4173822b009a18e452c8527135624241618cc69213395c4848def0e1214d404782fb282929ae29a8dee94b313044d5ce611bf639dc161853505f632ea4b0c4c11d55257e5b68adf01522c42469c2c31c7522b6218842b291922261618e60875b08ac082804d000a191421881d7085618e40ec8235008a149c529802925120c7c1d6888914d24c243cd87bf115a39ec6f98e77099614d402e8f7c915b1c2417d8dfb0982169c701488994ca299c28585351bf50eb66e58dc10a6a0bec533431585ce1de2115d2891cf2375c082804d0862075c212842b03b20c7c6ff82fb13ce2794014804505ce22240664105809a10c421581d903aa0c541d688ad1d7204141908e7901d60bf46ff85411655041618a83ad1b66015ca44804d1bae0414066822b098e3a9a115c2090dd23a9a082c04d062a08ac13d8104915b0014397804d04560c5408287bf0e161e64218842b27f20014026822b062a0414218842518c209ec17343ad915a52241d688d326ca142c52c48d3915a234c266804d062a0eb428080050456041437584250c724c5c37c87010e121c146ef8dcb1bc61cbc3df82370eea27ec0a048d3809a08ac18a8105075a142c46988ad099a00145c687bf14d5234e3dd804c915b0eb46cf850b1b610eb6002804d04560c5408286450c7222b46cf940b1b52149c6d883ad27be1efc11a81d703b21eec54b88d2875b130401c81d903aa36ec3d585330e0228d42ac8da112c2257c075929913560bcc1d684a6a81722b42128431047a0b9c6cf804d0586502c6dd85331629502e2128431047a0b9c026800504560c546308104a6071bac54748ad899a22b2547c7bf25ed22b64568a8e952314cc6ef4a8f80ae52246ea807911364a6425386ad14b24c5a456c04d04560c5408280050c8a10c42128639005a22b411e948705ce149c9ef8a6ba8163aba456c04d062a08ac08280050862109445682e728164c0a456c02d00ae4c5402b8645062a18e42938a8f005a01341158105000a2a4403c940b11362274456890700ea09ec11a81d703b226a439787bf0e164f7c3cc824d04960bcc0148a6b07e60cd24d4c645086218fc21586390c8607640ea8321135115663d585330ab12a4613d82911cea4b9c9448df6951f) (ReplayFast.packedGroup 6 0x15403c889b2532304475644df94b236e4016852b1b32072c73689911d8a137c36f8a611cfa01543d28079255a24aa530c52b1c0a027c4f7c06d000a0c444f749919cda26447564a5f94b213346dc499194b236e401684d7290e41c474789410502228c4c88e7c94b314ac4698e048b4f13542d3452b8a6a15143228639013e14ac756850b16f5295e9ec84a6945b1b6438d49ef83b2075403680ea820b074c0ea810503a6075451649b79606085457448d380ca4a22458ce891d724b7473c48818a663a223d5c431085600d4036832104551e860c6885e8ea3134c746472b898a37ea2e4c0d315c50eae29a82418c8a18fc31c86431bfe14cc95b41958bd605247184105820a2b4c10f8ae8820b089410b8b02810f39f471a8ea31d6e1c24266932e80eb00d403a8da100da36ac0358da5010e06541488daf0756367c6d681051b720b1c212843105da10bc21583d71619065601a8dad00ea36840368087084a10c408282ed009e36e46cf82c7032a1c2c6d587090c8a10ac31c8da90dc6091447088e501d2269c483826105e609043cc8db10a5a1cac28884970ea2337c4398cce8483367c6dc82c70c8a109431c879b0f8a0cf46d9852b10b214344378ce0832b36ac6d68dbb0f420eca082c087006a01d46d0806d1b561c240358da51b5a013c218842b0dd609043cd81051b760c8417e87ab032a36cc386872919b612fc6da92dd0b921a52082c72f010e1c2c120879b0dd600d403a8da100d636940368dab0036007421884250c72041414882e70eee1ca425f8987028236fa082c72f0e161bac0368dad27c20a741f082bb00d636940368dab1b5e260c4788907075610bc21583d703a60754179833515b6041457a43e1803a006c397800d084a18e43bb93c104b10906043803500ea36840368dab0e1201ac6d28d9f1b5a013c31f842b085e190c1f082c31b520a446d783d7075622043df82411b6a17442de8d4c910336ac6d68dbb05fa156624388f287c3021c01a80751b4201ac6d2806d1b5636b4027863f0c860ecc6dd87bf048236d42e885bd173509060439303097e138412043b385fa2f6c96e42419b66021c01a80751b4201b46d58d9f1b5a191431c90ed1b761efc6d885270a162e0a043c03500ea36846cf808705e608ae0ea80e6810f36840368dad1b6e021c15241959b4a36ac31f842b085e190c6df83e10bae17041d98cfa810f36840368dab009e1c2413088f1120e021c6dc88ef256a24bc6d486f300d6369400681d3032a0aec12c840b0722368c6d381dd030e2ad20cacda100da36ac027870904c223c448387b70671041610b8da6810f0b1c3d8833880eb00d40ea80871b6a04140378da504d601d46d985590a6a09ec57e8b511b6e05440a384cb17122b1c3058b6e80eb04146d68195060236ec38982f3010e36d46cf808f048209ec6db8db1045628fc03a42418e2600d40378da51b3e36b4027800d0c8a10c42128639085e0b9c6d482c3006e09046d188811b5e0a9c3e284e11b62491c9818dbd073636e4296837b0a223302440c1d703a606fc14281391b6e162451f81971b61090601b82c3046203bc44088e1125e09046db82851b5d222628289288ab3367c6d68da90586109421882e71b6614d458a4195806a04141348194845736c43e087c51b7236dc51f902a841728fc6db4195806a04140378da503aa369c0fe8af0820b021c6da80cb1b5a00d4218842b1b560c7c03882fb1b3e074c0ea8da715ae2bc40ee82151b4606cc55d4087806a369c082806f010e36aa082c5d90c7e190c0ea8da50ba207f42de8b0081b3150468b4087819600d412d8071085610c418f8dad0e12367c047804f1246036447a85350a8225246d98dbb020a12ec9d785b71b7e1c440438db7106e36f4963883d1b5d021e3888086820b130c6d840878f8a36c403ad309205636e2026c1950b7a082a01ac105006a0224043804d0862075c21281d303b2075403a8029046a27744ec89d505ce085446989e080eb08ac082803509c6022425f804d086210940e981d513ae276c4ef82151b8e392403a82e714ae02a44f1407583a6276c0ea89df042a09e41478e3d136e390201ac005020a10c4212842b006a01d4173824f049a1d7c11a8293051e294c51b86d50922156418a81ec8ab3075c0ec89ee80eb001408281d703b201d411a86f3008a0a4c12c802903ae07642ac81ed13dd1566215923d062b074c0ea89db13be085c4f64075806a0414026842503a610ac0ea831514b201d444482c31162010c0428e1103ba2b4c55a821b0ab122c60ea8871009a0b0c002822b14a6131473586eb1c2d22260eb81d303b207544f08aef15aa278c0148215010a2ae203ac04d0a0204147308889251200dc218842b1bf601d445888e9125e3aac143831f1cee0bec5844a599c8a013401a83150a0200e471d82c303de239445780751455295e71d8e45149b00fc3748cd903dd28ae9448de8862b371c0ea8871062a0414218842b25120c7c14389aa862b0014082822b009a10942158a571b820c5418082fb1bbe372c3e0828312131244734431583ae074c0ec81d513ce2b5c57889e5042a00a40428aba806b0014082822b009a10c421281d303aa0c540228043010a0b9c01a807f1212293452b8a2b1bbe37041808abb15ae08545784a2b83a6075452c82c315de))) (q (ReplayFast.packedGroup 6 0x1f4016882c98f3375c73c802d28324ec251ac4cd09a63ad2383c79314691be65e8802d0df2299473d8e33130e3b2a37cc6f909a601e444c83df260a26849d38c791c5238bc3838e3898f34e247594bd19bb237146e58de309a6261a51ac22b04dd264e0a0899292c3494c1348b2684df001413786f3006a013c51a84d30dfa2f440378961005a01e498b889907be4c144d08cc11bea31e474b8e0698f31e0463c4cc1806a150463cc0050de631e400e80051d5e1cbc814933098f31bf49d3883d04ee1edc74149618dfa134c0e58d951b82258444d889925324c1425c84bb0a7614fc29a9489289637525e8d48900e600d403886fd09a6013c00d801d000a191431f86390c86075403c889901d24c1425d85b717a237d46f992dd25824adc1d2872f02fa31e470587110daa1f744188e0898f301e444c80e924fa4cfc70081b91bed2f4626986fd006a013c03c8899260a12ec2db80e9262e10ac218831f00e601c400281d502aa14d45e88e911ce63a2439792c10f820e94026817d1d2a49f499f8e8b03723a0a5e8c6fd09a64c5c29a80050c7e10ac8c08fbf1cf21cbc3e08ac7809a219253dc6dd094d28d601a804f1d1a3764701802d14ca01e444c80e9146a38cc0378e7b13131c244c44a35800a3a347018dd9006a299451a8ec70e5e013c016807911324c1413786f3003a01cc0a1938900e23b2c99887dd1d9209dc41a8ea094d705043ba426f806a10c4215826f04d20c7a137c03500e60a84137804f27ea299403c8899260a29ec37e931714d6298c6128751255a1e9c6ef4a6b80e6001439787990f361f046128a6b022129ee01a804f27ea299403c889b256a3a347358dd903de3aaa532c4d32921298e6f781551cdd1d463a88df51d1a3a4437d8a3b8a824c5a4d9c70325ba09841838df492c301f4918882c905f3efc739482d9b8e06346e247bd92c23ad22c7c58f042e087c51d458f9462086454244df8a424d2206cc63f086210ac19486430ba238c46f38e291c6e38e42dd830701b10d76571821515f90c1697f8ab484eb109431c877b0ef21bc442b41a783ae076436586cd0051014631f81430c86175c2158431063e3a246fa8e731d223a5429a83070b82345a026c7110f31001626f80511d6e01346dc84e51d8a1bf42718ebf097e075c0ea800512724c1434a882d1c6a3b4c42080671d460f240da8178800b137c0288eb7009a36e42728ec509c63afc75680051cda1ba401f84bf03ae074c254938f0b12387c02181390376298a026c0571d5a0014736803f09be12fc03c80051cda137c75686e9007e12fc212863911364a6495a84a9048e16241b587f51d9e21644054005809a012c70f80451b7200ac75684df097e014475b84250c72015c0028ebf09c23b1436e81a7284e12a476785890dea0c1444c930506ba4e2413a435d9b32072c026804b1c3e3ab426f80511d6e001475f84e11d8a1b7401584bf034e12a42c784a70ca601246ee8505008a36e437e830511324c1441c805713de19ec49389710b6e00340eb81d51c6a170c0bd81b9105e3a8a182c4df009a01146dc8057005609ce25f8078834f137c0288eb7000a3afc2708ec50dfa01340228db900ae012c70f802b001a12fc0eb81d51272250498288a3107216dc03b8185031205ec71a4005809a0034024800509be01142ec828d09d9013675684df097e014475b82731d8a13942708db91d7e00cc02b82911d460a3413d81a700f63a3c73e8899009a03a463c42759da61f7442c880684e7137c0288eb704e636e42718ebf051e298a139c6fd1d5a00cc36e84df097e01446cc81cb14ca29ec0479231262e226c44c83df0a7e14ec2a0929901d24c144d084a9094e20e438d86530ae624a449389b3123209cc73e87b704ea3a3a139c057046626249608261110e1ef440a835d060a09ca53dc6fd1c0a015c756803309be12fc711805703aa03a494480e700da0bcc1308e7c94cb015c756803309be12fc0e981d903aa37745328e0501824a24280806d094e039c73e893914c30bcc5304a659d5a137c25f80511b32072c02b803300f24c5c44d88990a7e14ec94c9305287620e2531c8411d45137e26f8eac94c303a4130404d809e1c240268e3500d63814a0c898889bf07545e884df098e36e226fc4df001a019403480671c0a39f438484c509863b1475f82931c6a39f4218842503a607645308ddd017e0a641744a619c9a07f40eb842503a610bc0478a611c3e06f409c81370b520e6c14b80d51d1d29860fe81d303aa077456944df9d5a137c76284c51985297e56c8b0b01522cf252cc99518a51e96218842503a6076406080c500920ba226fc1d509be1e946dc49ef898e12e23d2cead098e2f42295c52d0ad1137e218842503a607641498299006a0ba402080be810f010406040518a8a18e432285251d5a1e9470284df1cda021c6ee852b26920aec0208db909ae0144495c6e9007e4c8c62947a5a51201b473e87a51d1e075449589918626039a495c70900c64a240328db9099a0754766853324da039a3d2c4df010e37742a28431084a0cac174852b8c8a074c31c85250189137e0438ddd0092151431c86450a4a4d22043c09f0a56381452f808713de39f2043c4df14b236e42958e050a8a027c3d28ec5010e0a34002408780aa096c0358291010d1e9652c8db9005a) (q (ReplayFast.packedGroup 6 0x4a3c62941a78036007401982511d1200141158057005a1bac21286390a6a01e498b889b0d5a1c0494c84a71d22140439787bf14d5053e01681791d0e00cc1288e89000a06441158057086210ac51b81a700f222640749305138e39cc0a78df502aa14d474884b70f7e1e642db82f1104105e6743803304a208ac74a870502f23a44440931682f3015c002822b04d60944744802d1d0e00cc19c81791d2a1c1439787bf262e14d43cc831b1be905e674a870503ae075473989871c5628f42db860b097605e44a583a522de4b0219cce950e0a015c03c9317113214d49828df500d60ce216fc02d04d63a1c01982511d12001411580570dd6191421884250c7200d46e78527003a006c03c8d1d0a16226c44c8e91253203a4397870b27be129c36a82e70dca0a4413d8e931d0639cc3ee933f1d2909ae128807309d109460028191045600b474381c509c2137c745803300ae18fc321803500f249f444c82511d2a03a4982870d138e39cc135806f0ba220820e2c1c50457131c743419183223a1c263800d006a011c0c88e150092396c743802b000a00b437580570ea23a0c14283d11ce63a4445688a11be906460068035009200ac0168005045606441c886f9050a015c45888ed033a0b7c03d875111324c1453142df9d5e0b7c6fd48ed801a00d4023802b1c4220b46f248b19d4a37dc416c70114751d46076819d270e23a2383c89b11324ad498284b90d5a1c046298e6e8df3003401a86db83aa4d12277c225043e2e921e2c219175d0e46387948119b604d20c8c02d04561c3c0068035000a1bac39787bf032108ae115800d006a001401686eb07a2003473b84c7005639fc4568701147637ca115c00d005a001412d8055045652041c883c5115a29a427788990b7f03a40f044ef805601e21e2c7cb001a00d4375872f07890e461159481000a00b43758073072213a4547422b801a00d4002802d0dd608ac0e5839107a31cbc3df83c58e1606460c8872f002600541c9c4250c72264a1c8c25b0056003445682751bfe43b4703427580aa096c03c889901d24c1497388b08397003401a84e1039508ae0068035097e04d40e5c7cb0a4215a20c8c77501761dda076c6e927c901f603e8abd02122b6203ec10d02162ad2016c02d09a65244016c07d1d1a3aac01980ed1cf600b4384805500f20644a268898805b01f40768e7b00aa00b4755803300e600140e580791cd6226c37982e504b24a64152839107263874a138ec881db01f40168073000a074c0ec81d501da39ac1728049018e1484275946081db015c75581cb008e38743748057006600140ea807901da226c44c8ea125324ad498284a9284e4e3c12385891d923af41b586f1101a1f7476593891c6606e41e241cb9d561ba401981d303b201e4495889b05764a649dd80c680fb00b4039800503aa01f43978275039600ac01980310456151436d422b800a074c0ec85bf018e0b9473041cb80e600140e981d907a2072c06084df017e13bc15d82e5128208ac08844ef8a0229ec2df41cb87a213bc04f800503a6076494c86f925ea140406382e503951be62a2807303aa1b6e275949687a3001402486db07a21404277929914f616fc73087b918491b6e024809f057613bc94c92b51302072c73044ef80ae52721e8c1d30189072e36e81cb00ae1bf403c931711320f7c98289a109761be442388491b2e08c44414275800a015c37e84ef00f2226c1ef9299256a268436d870707a21c6c3cd82748e0f14042908e8925ea3a1a36dc00505760b944c08e5a845722344c0407d805a01f4115809f0396015c37e931700f2226c44c83df25324c144d084bb0db6366c75786f98cf61bf436e93e9094e13cca1d46db800a1e9c299917d0db601249da46dba69216fe2908ea6845700140e981d9000200ac019802f1d5e1e9c9da8e1905ca50d40638eb10a421b6c9ce8ea680fb01f40a784ef0ea1053e036928880fb10c4215832100fa01540a78e91114208ac6fa44ef80663a1a137c2e5018d06460069288829f01f402a802d013e072c0a78d9b03220034015804900f239bc94a89a88323001426f814f00e6075472784eb10e1053e37f8055000a074c0ec82fd0f4e4b7447683b311e223d435786dd057626b41ef878900f200ac063852118c23a9a03ec02d00e600140e981d91ce639fc02b87a7184a395c37982e500920a9412c80c7072614847408e790db64e72016c26f0f56299401a804f04de01b403580050e5e1c1c03e84ef084a074c21581d5005a373c3db8dc7092e4c2a016c6fd000a1cbc065863f085600b403c9317113622641ef80e9260a26840a78e2927620bcc563414f8dfa12ec33d8545000a1cbc3c081cb271216fc37c93b125820bcc0a7804d1b3a064475946f99ce6141c73b44ef9bb239ec719802d0e12261c03c8ecb11322984026407d8e0e0014397803504de01ac0368a3500fa13bc73d8e33130e013476544ef84de1c1c51a807d000a1cbc984804d006a09bc035806d009e2f4437c802d00f2226498283390f7239e471789871d750ce671593891d2901f601a806b00da0bcc01a804f00fa376473d802d0e12504a03ec035009e01cc0e98c7900fa4ec47398dcb1c524ab43dc802d1cae281c5758b7700f20a942778899113a524c4838e13067203bc999407d806a013c47a83df00f2) (ReplayFast.packedGroup 6 0x132c75340d5a4a62c9a037c155023a02440378005086210ac26f803500d2019418f833901aa3a1c26280f0867301940ea872b029f21c46f440d580ce01a406a81ed1c7a0bec59340d58dfa075443884c5135639dc06a8e2c823b01bc01680051d1a36dc0aa811d09be392c01a8dd900d201940338e7b1c0638cc38480d5811e07f406a411d80de02440ea87bd28c1024603781d703b212fc048811d09c605540a78e8d1d6a0ce41c88e7b046e00a49448a911c050e4619c8ded13610ce603480651cf637b47014155801a010401a414f867200140e981d902aa053a19cc14f097e001421881d30c7e10ac32181d9017e030415d85010ebe05e4120806900ca019c0c8831f009a175c06b86df04d60b7e7538e771bda37ea120c1d303b2030428080bf0576075c529824100520ce436e826b05be033219ccea705bf1ee45054241a5120902135c03f04d505e672d8e87007e05e2120c23704de27e41d5824105be3ae403188a0823b01bc0168db709d61bf401680751b5a12fc08e8db08397509c1bf85e2823b1b74002852103a6137c0628049057636a419a92b5133a165a048c4bf00de00b40028091023a36b46db8dab00c6072c3e08db121d236ea0e5c11d00de13aa08ec005023a053e0418034812300140488069006a0476020813481231e6c25f806f005a00140e980751b6e1bf42758521026a36c40628049274e0aec6d4899d256a0cd2037c06f0e4e00b403784e71b6236b427084bf000a1bac0e58dab029e1cbc3858091052236a401f811d11c224e419a878528650476384806301d24cec13040918e160014397802d09ce36c42708db31b5a01d425f86eb03ae10940e9842b03b207546d78339012208d4172804907c200a46d38491090a290c518858f042a184c08e433980ea1bac14e823505ca012412c87770672519a0e5c02d00de139c6d884e11b6601d425f80050dd609ec14281cb012252143ee872f26620ce66d78dad084a10ac24987bb090e2a22048cdaf1b5200fc374864503ae109431f842f0c860e6c6de943111d224fc25494270b1202446d141cb850a139c0168dbf105636ba037c0050dd601bc8bc806f000a1bac97b806f000a1bac016843108560c8419c81cb001a013c1c8806514d20e4c1e88431084a2c2414982e687a3109421582bb053624221c9c0050396003401686eb00de0ce4027839109be01940c8c1910c8a18fc31c86431cfe3abc75c93f3256d0646534843108560c840c84391805a00140e981d900ea36ec6d592dd1b62053c4778521256a031c15d82e51b520cd601f86e918a5072e01680050dd601bc19c8035066a01040e5814e866b001403786eb06690ce6218842b064236b473981c504ea00d4020833594a61ca213ac0631d22075403280671bea26cc7158541060e23d463f8949010212f40a48bdc829f36cc6dd8db11b561304876413583a6076405f81118ed60302037ccdd000900b6002802d00de04443e5813482230014037802d02221c3c25f93a082230014016806f097e4c0c0378275029e0cd417e811084eb131c73b411180de0cd4218842b064204440c8c1d501ce2cac2a08240822300140c8806f066a053c08884c71cee10c4215832110be0ce4456806b04e90ce60e981d51bf6150463f8c41042a522a19ac4c71d5d0b7e73c8df30a6e39fa13ace771c8a3abc3d08e2c84df10c421592fc80df01bca44806f006200cc7308005032208ae0e981d902ab0b9405f4111806200cc0e981d929123984290826e80df0644002806f09be04440378057032200b4115827b04ea01e444c930514c60b7c12083ab02aa3ae216fc05700f2226c94c81d303b24c5c38387010576031c28094331d5d09d60ea825180da4d12115c4310856075419080e7038a4c5c12083ab04ea39e2088c06f000a00b4375872f0f7e1c2c11587750eee140429082bb05ca044400285210e161efc397879905e60b7c134825085bf015c03c892b113216fc73b411180ae01cc0888e6100f2226c44c929901d2129c35693170a6a1e646f782f30636078472b422b800a01bc0c8822a84a3015c03c889b256a314c49586ad27023a9a115c1d303b203043b980be834f007499c406f800a00b401a801d003601bc397870b072600d4002802d00de069c03686eb0e161cbc3df805700f22274483889901d2053c21884250eee0aec173879905e60cd40f08291090e39d20d3c70b0e5e1efc218842b25fa1c2c3df872f25f200d2037c1a700ae01e444c930501d200d40a7802d0f5608ac03782510d5a1c046ef820904f6298a128c05700f2226498286450c7e18e432193170976094495b8e370a6a16f475c84e11d81094629985411bfe379c27085bd1c01071638087091cfd069e02b8079113203a401a814f005a00140ea8871260607140d3803503aa08ac4b0824116dd0716002802d26060754438805700f22264074814f0dd61f2c0e29179045720bc53481e0838b015c03c889901d200d40d3c06d1c9e4b7471e414f829e07120bcc00503a6076406080bf0a020aec1728e5b0dd209aa0a7c2511d120644115802d1d0e00cc0a7870d0672294a0a7c2df005a3a1c019822b086210ac0ea8179029e069c6fa806d07220c8407343918036007400286eb084a18e439787bf0daa05043ee87750eee3a4c28082bb05ca1b9472d826b894e)))) (q (q (ReplayFast.packedGroup 6 0x30161f78c049817259c4614bf7869648f21ded14107792f76034935297a301a48614a2b88fa28aa476c5e124b51d4e0a383b68e9f19ac476406d8d1611fc03646af8ea61abc3a74a2b8f2e1e545154aab90de2aaa5b9d26302812b1e23e868b24c61b5406f879706512aae43c8d92822f1d9c24d411383720842001c1170006044a554c6350c8214b21b0c23b06c12a5628891d0910b0ac4219415f82be2212549c47f0196251a51bc24b053d037e06f8a3695235124547c8fb1199095e12b934a94d7490c049899294d31a2c9254a658132264a531c8070739047e08f812f005129861fb83ed17ed294e0b98210936b13ec4c9406d936a01b44a34a3f8d6e503a51ec14b0351266621684230862266251dc42d08460e6a51bc0dd005128d6108926502fd1fa61b187e8945b2aa455586d486c30d840144a2b88a2496493b83630da9281e860846b271527be04f81f89163207445849c7823e00a22c5d2350b1607da4ccd277133210ca4d9c793019126c61b1843293571aec35b88209353269c47249938422490c03580e4930f4904246438788a20e1ca01497d803e05fa4b0c995048d250e3f186d4927714842b5492b90d635ba491c0990571242630885b090d31a2c23f886891db04cc0fc48bd8f2e1b52458c8190da922b63ca942e914f11dc219464588a61912450c1510cfa080a13ac45104960d3413a83a091070d1c3c687d291031d1c7d7484988a648d23c8c2ad05d11e363c687910da9211e2608f7c8b1f14dc2c7439188de0e420e2c4c5038920be37f8a2c8fb312745b947c7888651ea3dec05519951eee37e93e88eff003c3bf43398cea0ce203ac6e700e91eae02b89ee8f431524a354787844651ca100c67d04011e1622c8f028ee310fc453475f88a23b520cbc03f032d1d4601e938e8e5703f47dd41d180b6248a07ac1d101e91c1e22184de84df111c13741058d1a0412382c03f2865078603181e082a71bac0a946f9889e4aa20efc06703bd1b6e22292448c8b19ac3e3460b8cc6360a2f1c47126510e360e9897c83eb11340fa40498de6012207cc38d01f116fe22794208b2f11cc96c893b10c9163e34580c9277e492c38888208a6f11c49e144df8cb651fa25ec65b277251fa25bc6850837183c35243e183ee51c406143d18caa042422381e68777099c9b341818d0606021dcc45722a10eae96b8202872719f40a4820287230d2493884928673176c92d42f188ea0bc2184c4f30ca618c216fd24310e109d6216842104960ba2137c65d03d109ae3b9849a848311f43c98862845719fc432886108be1e044cb82048397106c230848d074e0c22024c04905ca09620e2c0330dba1bf40e2807b1136226494c93050952177c41c41c58dfa00cc36e85f70bda4ea425441958776105c1dc41918e5a1e1a0bcc8471092220a07cc0f90fc1055602a93b0826b4a6495a8d3c823b00fc37484a881e3019c07b81af02fd036637893dc8107085410e8ae880eb0dfc123406f917a0982028c70d10d100b6028802d00ea01bc6da8db3099207542748c0a80eb00b402880751b6e01bc6da84cf03aa13b46054075810610c42158075063e00b4028806f1b6a0a149e3407581b2020c037802d00a20014078811d0f961c3c13d9309050a36bc03a8db11b5208dc6d08db51b5a075c0ec8dbb060215042618a6726f200a40238da2823b00b402880831b4201bc6da8dad1b6e04746dd8301099e15042768d0c823b03c4002871328b503c60168051010636840378db51b5a00146d582fb00b6078447a894901e236dc26788a1275e36ec6df87c1277903c60168051000a01bc6da80831b4236ac02d87cb1b62130c450902f1b750366028802d00ea001400684de810700b40288075000a020c00684df005a0144041806f1b6a01ac6d2806d1b561c2431f86430ba2013c6d68db3099243b49b989871b76252c6df916f0e224b041d292b3106636f2041c02d00a21b6c03a405182aa0014041803509be0144143813480a3020c01a81d5268a020c01a8155000a08ac02884bf02f2076421881d708560c7c06c87d913ca523a06cc051097e00140aa8083006a137c08e408381060146037863f0c86014401a80670ba203640788e2b1d16140c9e840f180de014401a842b00d210c4032831f01e2036431f864300ce17440ea85030322020480841919c520bec6f340f18c7e190c03385d103aa2c9c5978af10102065455d40d980a200d431f864300de019c2e880052606036421580690862019418f8e73038a09d206cc03500ca10ac0348431063e29a44a1405182aa01bc002863f0c86137c11580f114a601a403280670ba2035c08e85030e161c340c8805101b104760ec81d3017e0aec9a48501000a08ac0bc814f05bd03c6002815509be03c408e8135a69200140ec81d3017e1d7c15d8501045604d4037850302f209047358eab029f1ba4135411d82aa4d2400281d903a602fc3af822b026a137c037806900ca140c137819102f103c60028155026a4d240ec81d3017e1dc439440d58dd200fc0e540918116070414f406f805a0754048811d00de28fc605406f823a02440ea815500de035407888711c8e053c29a8a2a829f075c0ec8a93152a00a206ac091023a01bc03281d501aa37fc265814e81ab024408e806f085601a42188065063e075406a80f1898a) (q (ReplayFast.packedGroup 6 0x1c0e38188f29b3f11546cf5141821206a2634c6510c9a192c634408381062adc1118ad28107020c10c8ab4a20f1154a33885aa0771aec81d50f98cde1492879caef15a61c1c57d50e993d6279419689e0943b1adc50e50c3964622845974a95900a0e6a3fec7fd268d1a4621393468b4b193c3268b8489df169434843c5952a4782113c227078a089c5de82231855089e11384ee878b08741e25071884e107c1d043d988f220641ec4c1f8bf6307a817cb630fe22daa816c12b0405307e2f285ef183d35261af8d48a05726ac48a5029a8de2b741118ac09dab3b5457b4d658bca17bc6b24f5b9eb6089410f8ad2a0231fc466e4fbf96520cb45894fbba47e4b8a51bc40b146d3eae18082fb21f13df62f78b909e870c0417d91a89e070c1c8e44ed595de0cb45784ed39fb60b2c8ac4ecf8bf63b3a766cecd043a089c57b4ecf8bde3002766cab7043e2b021cec39d0fba298e6b88a629d970fb455f4ec787de2d2a4bec01712f93b1636786c510410c0e23581cf06053b0633e8151040d3afe36786bd1019371623f8dc489bf02a43a184de9387041c0a485ed08d6270a75ec46b07253aeea29921d24753ae633492df10ad3ade0d488c11186245c46483b708263662735c7f51cd53ad62f68ea58292270e4e38392876b3a944e14303a47e245c49281ff06060ed25b9c1d316e53ace226885c9d6311348f84b738ce22dca3a9c4690ea53abe2398e929d5b1e5c4104eab889a4aa21b4c401080e0da20d3ce61034e1b52753c6f304b1371e07e84328513007c1b28288879f11fc0e9845b24ee371a091c0b7024607c207ec3cf01f93a969df844d26be11fc34582110792303406481d301fa10cc1a580989b97003c6e54ea3801e00340714943a4c6250c3234ea1a6aa21920d3c1a70046038274dc29f053a02243944dc583aa49dc6e24e97a2b220ec8ad40fd81fa1f941b44e8b86ae384e2348e128a6310fc2984161a856046474581608a63195c2984e95881a473a05cc66f024602e21ddc15b07753a4e2038a1e94a71a245294e918f0a270a747c09f250d3a361ab8e6a870310dc1c142bf857e0e0205cc0b903e53a2ea3880de9bdf37bc63f42f585ea0ed24dac63d13693a26085896c8ea7235c48d87529d0f10349894e8391aa3a06154843d1155270e22689c28ea70d5c1f387529cff138ca0f44418882213a73ec40d093139ee48683829cf3003c00f813c9cef11b420084949ceb0f944c34aab8042006c5554a2d90f228b2739c459086539b604d8e6c9cdf093c17544f989f20132736c6670a5939ae21f8e071c313986010801b01c1395e23f81d524ee395c42c4e5f803e006407246ab88961aaa72dc3e7076d395e3ae8d949c7311cc71c4e2f88960d2c42e4a3d8bda28f270ac107087e073470a83810c4638ba727d28d0ee1385621f81071c2a1dc21ecc36707b1393619f826708ea4a02723c01f00220302135c45904d539069358e189c0f043470340bb849a02ec1754e3b869611c471cc44b092d36be2ec8dae9c6f1d9c4294e35829206a2189c0c906263032719c46f261938c608687f507052a3e1a8929c89bf4a4454784de9c5f243c45b4e2d889e12523bfc77f11950eee1b283ba9c570c4c1a94099862e0262714c35108021262710c3450931387e37782ea9c3b15842944e1b821a4f4a70cc43f0cae04340f34e17808604da450c46911413856465890f0701384e0a8867d076e45041014e1186924cf2705c0170571382637688089c0f4a341c14cdd8cba111c66e826e9c0b008400980c09c07127c2d64da188aa368424a4e018b8e44026ffd3d70e0d37ee41d8faa9bef11bc1a4929c9beb115408b48bd8f2a22f26f9c00d027109461928251064137be00b800d018537a60118015017d379e22a88030cd2216a6a1cc0d08f6350c24b4de588924a7a6a1c313019129865308d429bc711d46efc449180b0fec24a4a6194c230126a1ca611a853776237938281670acc05993109bb311842464dd78d921b044104dd58e2a20826e9c239046e0c82555c0e328e905c6032934482d705c40b5802892572aac4954dcf8cce4aea6e5c00d01c9026604c94589b93003c4c94dc78ce2074c91d8d950e5e03226e2c66d09361d6c6ca4373902a0dca6e1c57b0b6537062c18646938f235c3bfc8c503510e36322845303a619bc8c1838d0efe271a6dfc39d1ae24bcc40349c7938e21226b8c3990dea0e72495c92b1ae1229e1af88a69b670aa46d94d0d8cfa1784686441d91b610726dec29f054e01a49554dbb8e1e4aaa6dcc67b12aa25bc2a1862b0b85167e32b81090bee167a6dbc82110d136ce3c18a069b6320542b985df02a2170a66ec8d119b936be0a181a89b5b1a2c93140518e1601426d5c8151b5315cc1d5c67d0755368e156833f05d1366632b8d989b4350ac1ca94529b3f19c4a15839510b5367646281ac9b37195c21d8d998212079a6cbc06500d20c7a0b2c165242136569df80c90d161c445b94d93880e473a6b7c10912d934f600a80270271347622888010ede215204ec63d0162027268bc44724ad34362b983aa99f71a1ca224ce186be0f5a66fc78f019133764e6884e99b33d0c4268f3e822304441734ccb842201ac9214cc388a204bc05b81f0998343cc80c8307220d31fe020808a98f3161c3234c61922e231a620c06702fd) (ReplayFast.packedGroup 6 0x15144b98ff10dc202447fe803b058a3f0c147883f1fd100ee26180c51fa2019408a8fc3007e00ec0cb88e1053e16242c990ef21d63e447ce800f03764bb208acfdd051e3fa42438499199902462b285631fe23f748018fad09164e2c7ee8fad09160194a0f8f911fa21c2404882c51f860114147808b27f63fa424c860f1f3a04542568d5d0942354a048cfdd1f5a122c032941f1f223f4403187090122011414793fb1fd212647ce8115095a3342048cfd100ca3f0c048800f21ce0cd20bcc37d0ac603140bc8277098a3b9213bc37d0ac603140bc85650a7e09dc4388eda84ef05e41be8563018a0b7c3e08eeb0db21e6c76b84831dbe15942f18b5d1622121c1628ee304ee3b7229fc37d0ac603143e081791dd61b642b2879b0a7e1c4c76f831b164d1c4e031806e8a7f0df42b180c50f8205e477582df0aca2c445b6832d271105e62b180c506fa0b7c3e287c10f9215943cd868d02f214fc46989530e263f4c7f980630dba01bc17980e70d0a22fc34f8cd48e271b6406289530d1a1c4c45f883b1f9d22fe37f871b1336267c46f80e900ca031487581e1001e0bcc04580e7030a07ec45f8dfa8e271b64062895311a6151434e869f0e263356032941f0dfa018c38d806f13360bcc98290eb01ce4c9c007801f013616dc045809127f60a3c3078211084e107c42c8dbf0c8e096435d85868e2703143898fb7051e20f47e5495392a633542628fcc99ab335461b4de1a7f6376e022829e99ab1b6403284c519aa23bc95a883d1fc60704147808b1f7a00ac66bc2c518a5335637f806503c20bcc072800f01164fec0e08f9b279e3f8a61bc4c5099e3fba4a9c4c51fe514fe0bc8563018a0df416f87c10f3614fc4a984c51f9a3e9c24585d292a713147bf453f8ac6031429f47138dbe3f4c16286fd26fa00ea29fc79b0a7e3f4c7c184830dba3fca241c05b090514fe2b185650a7e4e1c7bd453f8db2158c2b2879b00ba120c9c38fa289070bec03741798aca158c062837d05be1f043e4879b12e609e44a981791f8a4e1c7d041798dfa03142a282310dbe1c6c4ce899b25324ad4982817900760b146ed8f8300ba4ecc25d853b0a7e120c01f84a928721c12241c71310763ffa01dccd5186e335c1218c53066a13cc32d843f0076120c28a4dcd890e0cda4a9c83b098a1c4c7f74905858a3f02417c33d06691c4e7f986d90e2600ac0228fbd1f4e0b142458c53067b241419e471380d2022c0e0827909323ef47d382c509162c3a16fc7c91dc220bc3e485650f361f047ef86d912a63f244b9871300d220ec7ed869d1f4a21c492f82de92e701a411f831b01ce22d49f84953905e254c41d8fdb0d3a3e94438897308fe4ce24b9cfdb283e3e2403186ff1ba237340a18fd7274e209c4b9495380ce01949b98952905f13147eb437d8ac603143e287c10f921e6c7ea837d1fba3f247ef84d3105d254e41d8fda905f015441789a107be01e40198fd686fb158c06287c50f8215942a2879b27024e3c37e8057018a2c445b78b6d15be13cc2218de10cb614547f9895306fa234401781eaa71f15942b187c10f8a03149c090031f5a4e1e245938aa703134c9c04fd58aca158c3e487c10f8a03143cd9387271e3f5461282771f713f5641e8fd4a71f15942b187c90f821f1406293870f3630949c782771f8a0df40198fbca71f134c24c8b5d271e0df401984871fc54e3e2438feaa70f400c7ee9381270e09dc7f4848727172c445b6938996ba1d1c2df8b78a70f3f747e182c516214e062638ff0a6e71a7410788711f494d9e4be8992a6cb04e49c1813ea6ab4d545d1874717054d563a1874117094d4e22681f0a67f1c2c38982a080df1bfc037430388ca10dc1ab848d060624ca99ec1090efe366299dc44b069e125a6d9c0d31b654ce61088870a66b1a14999c47104214cc60a392e307ce271a92cc0330dc212a2124c6e9049122162289259110a1e6298dc06305fa4b7498d8336a65f019404553278e124cd2991c03f28614c362618f44a607131c8b852ff909a3caa97ec6811da14be632f937b0b594bde60d8bd501522ed2124c249095537ce00c8df2914b197422388a4a5e311249298494a5cf48144269200a5af3d9c4268f6aa577079495bc95b0d354ab6227885494a711c452952ab9a2e4f5c1015295889e045a948c47d10c526a632889a9243b21dc57549a98ca248744d487670c924e4c43d8adca51f1d6ca17528981a6265a93ec43f03cd499626992649b6319f46d841c580ae0712936c21b24d93b062348ec0877710141dd5271889a4d7a456c2b5115912de32f84b680eb00ec03a4787887e1e1a7a1c431005a1cec21282ec897b00c4066422d80c608b21d0c03f287d0d8622184bc823f114c08f836107413c0e7a18f03232533263838cc8a4db11941c950c3a1862bc2935c017001a02fa15bc2b70e71499626391baa4b747c492bcf4f098a3d9279ecf3d098a3cda42dc45510b5494e213841f073549162888fa8a39f08d48e7425788a20ba412b82eca46319c442d521d8c9e1944576474f88a61d3a041c68d010526a6328864d15c11ff611189da86c70d8c3fe48a783aa229a381c2fd0e051d2e4d4874aa42310ec0f451f189a6131c8ff51cf84720ba28e4c4d3098a3d3a8d4c64d0c9635528bec64d0c962df28bcc6f1272a1df28a8cfbf16bd))) (q (ReplayFast.packedGroup 6 0x9fc3e48347233a480c2b7c54114cd140e1478a7c8637140c25f85690ada19846df43018a0612fc00e802306020c6c2b7922120be1b4a2b7c31b03de487c3cf830114150ece34286468637007401180e5098a0c0428184bf0766480c18d86d287670bcc0f784c524021bf41808015097e0074124808b00461e7439683b3233a018c13088f1135a1e2425680e3154e11ec9e143b3a4020a0c13f827904ce474c8dc917114ee0b1452d8da30896114454483e514dd0c0600e81ef004603941a387930fa507be12484bf003a005401181ef0a42022c524856f01861e6c3e687c105760b943b483b30601147e3199234876709240118087097e00744db85668603092418084c514b10c068ff91c52442461482b83350602045447291a5120e0a0c19b848723c507be12487a703de1e6c3e687cb0f823ff48e292210766471451191e283df07bc28f873b142e12fc24e849f12a6191a3d3c1ef0a3e131475484bf12a6131412484bf003a00543b38a59011507be12484bf0d961af4524856f0f361f343e087a7238a3ff48ff92210766478c24388f30efa0aec98d91a504f2461419e81ee91e71c043cd8015097e0074124808b0ed22944161918504f2469403188f294a33a1c52843b3851e0a0c8c291a50586018c1d947a78492131461b91b9240629f4147828322e2467416180630f4d29f641e91d294b31af4367883d1062474c924920494931f2c2b74a178492140c14c802c8adf285c2b74a23890e12644f646d38da61b2c35e8027003a005436780230ada15a407280e30cc20c5c56349ff89322a224d2d1c3098246e24d1c44b231d1d2e8c282c5243d16ae1618ffe872f0e5c8f984c524250e5e26584c123fd09263a58249075e0e5c524879b0f9e1f144ff85ab14460a4413d89a5090e131c02b919d0e06480a479c2fd11e516ae12484c704920ebc4d18285134a16ac1cb8a490f9e27fc24380310f961e6c3a592010dc60b1419e8246934709240188397075e29243e789ff0f8a1f2c3a584c700ae467490089a3240516ae1b5839704920ebc52487cf13fe1f2c3a5848706f60de426386bd0d9e48148489201101a16ac40482c52726216422c8a509493092477183ae94471d2c981824893ff1d2c12484c72371274e0a3814b149126963a58249098e474a4d1c6e3058a296496e474b89a209221d7c4d123e109264ff8397075e127424f82490e961fb43e585f90bd217cc5528a9f0cd22164212874d8d0e191a3a5c249109627fc3cd83970d7a00540118f4f24ae1f2c3e787c524763d9c79d8f690e5a1d2c792827b13463cc408b8bfb134a1d340608ee68e971b8401f82c50e96335a3f6c4c3099e3d42124c3af04922abc4378a8515361fb42568aa48fdb27fc1cb83af0d0e4b643e292570bfa20fc511840d26191d262568a7c849317e41cb824913fe1af4367849f1e9e495c3e587cf0f8a1d2440492d71b6a21ec2d68a8d0c664b623a4c86d10f616d454643979dbe3cf2124c50113fe1e6c35e8015093a1b3c24f80230bf23d3c92b87cb0f8a3d9c7b487010e5a3d641b58749100e162433392a5026614b41cb80bf1e4a0aec01f82488e933d3c7b386e10a02380c96b8f6b13a62a8c3a487ed246d3d6635e86cf1012380c96b8f6b15461fd453949ff897e1b1435e89ff23921ca47b24db59546128454c49ff89861af436284bf1e9e133c3948f50875f0ebc26184d1099e3d4425f86bd0d8a1ca41d784d109863b7c78884cf1ea21f3c3e28f3709164b6c4f647139416283c3a089e2875f36d479e8f5923e21b2c35e8027002a008c26389ff0cbe1984331866501823fbc50789db13ee0ebc054813f13c63dfc50587750e2648027bfc7cb0f9e4b9c1cb82ea93ff127424f86470d0227fa7accf4f1b6a3d644ffc9ff095a27ea7acc3cb0d0227f493184a10cc227da79ecf3d1e9e13047ac4f3d899a131c8f94db5a90236d26dbc6c50d9e058c6db4ee98cc251b2772c66101813b8e25f86c50d7a1ca276fc4d1098613247a64edd86be11448c64edb86864e3276bc47b0421380e3338e029d533aa49314dfb8a1a447a6dfc68324c5299e1838a668f4f1e9c1d9400383ba066c0014cd58e221f0c9844ccd8d6e1b043bc405380a63332668c0e9260a4da41314ccd8062064c03d4bfb81d24c7a5f8c1b51881295e226929e936f19949a2899f8d0a1a924cad2651e791a4e2858a4c85bf1b8416f45bba16a1a4c85945958b7a16ec85c45918b2a419c2c8906c8b2b16542c9912292e71b8c66b49538d0615b2048c6630121211e02a941280bb017429a884691bf017429a93b285bf00e416f48d38ae64e444b640f1874a16dc07848bf80ae00bc0ce807a8e27283c39f89f68db3020c4db8acc8abb3b345668b6704362c0a2acd029159a2d9c1108ae889bb1b7426e93988a7f4c1c5f883ed17f5120e9b7932686fb03dc0d9817e85bf1444253427789ba51520ddc84d0d5d065e7ad8b0316ce085c57441798a121b8452b855c822b1c240e8899506690246227885680771e6c2b187c90f821f14062837d02f23ba401d8f81012203148018fdd1f860b1408a8fe9090e20bc7f84115822a0a0c7e841159fba1c240e888ef256a0cd47f840919fba1e6c13c8fd11f0202441478fe881230bec384805d0ab100ee3e281790ac603142b2837d1dd21f247ee87c12006) (q (ReplayFast.packedGroup 6 0x43e433787770d0e514c3d3861723063afa248c595089a11cc2818a7f002a008c24884930c3a030c0f881bf0929124e2ca81d30cd607d493186870c35124622681d308e6140c3658023092210cc15c864f24f6008c365850305720c5c606830f0b2a28142268a7f0bb2185c53e8687101e11cc4c28493080e21b4513464f8b2a281401186cb0a06074c239844d092210cc15c8317181a291c1878a7f002a030c35e87790bb219ac0fa860303f229f40818eb1092648ec1f1864f0d36263c4628a2513a606a2248c4910d961b1454ec3450f31124623980270d9e0da42484a978b2a28142b592930a4248ec514c87710da2aca281c503145211cc36586c50f320d049514a298a06165454648f1a8a61e9e2d4942a8dcf1b9c3d38a288a07140c36586c50f32008c00a80c1152e23c254dc6631b7d2a5e156847d0d961af401386cf08960d0436982ed08661dd41b48a84951b1d0450248f193da21e45054503941609ac36586c50f321ac428144efa2324914895420b897e1b1435e866d24c61ca461c94910415127e24e849f074613bc4784a8988860b1c0f444df8886137a542c44f09250dee1a0837a8a531b2c35e849d1bd2149c294866d0eed2a064ed821913bd289643b8a24892311342484a7f9416038443b8a0494eb29fc502474190f61d02520c65112b5274e4e98a750292290253fca67141615444fd4a7d93be08744eb4a7989a63d324dbc47d136d299e43d8a6694ef07546d6495b8446256a095c12b218129ce2118f7694df1d9c91d4a4b8d1611fca1289928c9f193c3268a98948f19dc33c8a46944f2a745138a7914e62a8c525867702164cc2533c9ed08e621b45478a0e92b71a6c4ad8786825704ac34d466f83a619bc9314a5b8792126252cc14b2679295608381a894a3430427980d30a92265a527ca0510ee282a4a9d24b12a64efa524c6570fea49721f0c67108b648ec08b83e0948711643b48854935f11644d743e18ed20f82518ce1919321672511c32d14370aa4503c0d3140d285e2a5922e942b16448344a138cd227fe3b49392936f1e4c19247918ed21e424d6c7692475269622d81f892a71b14367882111e711fc9e148f18cd216ca417c35707d22054709480f83a619c493147a78dce290c1108a148f3b1f24064478993be27ec86089e68e971b2c35e849d0a4a149c17087768e93088c08492ba8e8321dc544424981ca3032070c0e104921cb62b286a88dcf1b9c50d821514611b9e10d821714250ece331849d093e0eca369c01d002a4d2401a46a38a9627da2fcc6630d4516560e986651b7d15be34085ce8a0727b44398a0e876707541d942499b06198c1244397872e2a5c3a38a5a872f1cfc3a08a548603157c4f84249941e21ac50541158b2a42d2075c6810ba103864f8801d002a12fc124808b01d60924070829906021262070c0e101d6103441f8114866f11c4a0440eb81d6038419b80eb01c20e5c32f85f314fd0e5e07586a50d021d24540437b88de4c3a19bc5f915090c0614d82488487090c244848b2361090e885848721fd03ae070824901d60a5414d84c3099e46ec245911c83df276c10b89de83231a14093c6650d4903ae070824901d6045414c84c32362122c88541158986133c8ea40eb890e122407584c3099e4472075c299098643fa070c24901c20e5c14c829b134a03ac24389ed049203841cb829905361262075d1d309824772070c249097e07bc1808293050e0a6c07580e123a63a7c8cc91e522d20c6c08a806311c2411c07492dd024e479a070c0eb04920c0414d8293053207bc12180630e1203848c387b3090e27fc3e2918905fa4b7447889ad0321049e3e286d281c303ac243824300c6049c18081ef097e1b1435e86cf0e521e6c3e280e12402489c374803f25ba4c6c47782bb05864ad47ff82471bd20dac91d8e0881c30c0435e86c5097e1ca43e2879b04861c2403180eb04920a4c0f7801d002a008c162931b0ade480c470811501d2416413092c113060bcc1d290dd011636dc070424381d60924180828705260a640f784bf0d8a1af400e8023233a453c8d382c506361ecc24388e5120e0cdc17987290f8a3c0c072903c824f0924180829b050e049c8cc88352355049e0758249060207bc09388ef0a05049e14d8293256a049c8b488352315049e093872d0dce0b1418d824306f6474a396d201264647922b7d20323120c6c91345038e12018c0758301097e1b1435e801d00464b7413081d105e61ca43e2905901920382093d205063648a2075c24906020a1c14c84bf2326018c384812711c203a413082f30d8a1af400e80230e521f1478180c901d64102093c24906020a648dc829322b200fc0f791c70dc20a6c8d984bf0d7a007400a86cf066a03b41229431048e0aec8418fdb23960dac0458de92476049c407431b858a0cd208ac2c502290c0628181ef06361e6c18090570e5a4694124874b238a1f241a3856f24411d2e384921f23fe1e6c17d81d111e2241c3c4874b051e4f148f147898e120744478890705f6045419b9185090e0a3c8f1472da3fe0924141827f04f2478c8e29185090e1d2c4174503898a092418d86fd06024134281872d233a0a0c53e472d8f361cb48dc82fb17b60742396c7c9069a0d1c9018307149d140e262824906360c0482681ef2402140c8b882c52372) (ReplayFast.packedGroup 6 0x20245fd81071f2a41f416190869833004c00d802103a602fc01a4bfb941a1fcc4f44bdb8ee611648e74a1988e2113c93b4a11943204345084ac78292418a088c44b002608e411a8021069e04448e74a39820e28e23bac6cd0d7e02f422b8775239d2ace3f58382955711f45554a598bc22962517c109021628ba4e3c67d0292271a558c013004202fc1358e04955f27ac10b89d8954f198c4cf479186861e42552c1d308b649da551c87915612a863419424953f405c1659022953b0b2c16390e494e329c43fa8aa09537107c1eb4a998fe229b254bc87b10da2a2a546c3571cb52a163aa8a8510ce18cc31e885908461ce2542c41f0852216431b87389503203c9654367903627f2192c3e51d19038623a82ad064a074c22b843306ca0d9c07080b1016e00a253fc54b177529f6042824d05391cfe9aa8b13163a1cfc58f4a778d1a29dc60e8c1a94ef15442ab8c1892d725ac48e4a7595fa152457d4a67864a374c06f40c1802e00340604a5d88e21a1466593350bc6075422785bf253a125416a849e94a705441f4881508d24932527c5df1b5518ae28a862b0b35291e23d9328856b0ad494749fb88f627ea518c6ed122911be2378345247928ae4e58864944b113433282c1144a48d2514c81b102e1b52513cc4100224fea512d33513ae178a507c5db0ae61a6c9e4859c8f4323544a78e8f0f410386156831f24ea03841734a0b8bee0fdc99e4a058d0611cc43249fd8d0e21824fdc6852652005410849f78cc61a924e3c21b08ca080e4e3820293e3115442b49ed8d06198c43289cb10cd279e94490c093c719946c149df8cae043451842e38292343216bc2d705c610ca4edc70d0fca1b524ebc093008e00524e9c41f03ed273e331868508b648d4160947126520844049801493971c4442c872f028126661569281083e0ba24c3c679205a1a6a4bfcd4910410b6e398809709fd005600a82da92bb0054529411f802a047a4a9c015220d22f600a8eb882d700540b5415f802a057a0b0c01502c122c600a88bc871b00541c640df802a037a448c0151455220e00a8998901f00544584807802a483a0cfc015033d0ee600a83b88f1b00543c647fd802a220a2cbc0150b2d05ce00a81728f4f0054a344757802a1d5a3c4c01528cd048600a81208eef0054856474b802a4d0a3a4c01525bd1d0600a897e828300540a046d5802a1b52014c01500511c4e9288b5c826b03dc0d7804302691b9e02a945680df0bcc95f405b860e016c03746cf8086019c0d7808a8d97508c4e78d2e83cb04240f24595888e02a44e54493885a108c1cc41ef858632ea070c0150de6067a011c01126fd007600a83d91179005638980e1003a182400a86830d9500760f786cf03de007401185950dcd008e00a80c8803b038400a801d00461a0c3a0869f13f6124c06480e2892700542494741802a520c6df472b8d062182389c1ef0d9d1b4e97786168d9f281453387408d97219c43084791d891b1623c88668c9f032c32746bd82264d7a351c68b25b119be2398a848c9f3eac66045f188e24cea29ac35112b907be0f78a0514ce07bc527452987f61be2293c10303cd140e2218d98893f1cac219449d88e6218a249c493225a150480e4493802a14cc29a9024862b113c73b41efa5b6005618a8a050b2a0052013c4770421005618a8a05002a009c2b18ee90ed612743308de90a4d00560f7801513ed07be0138315140a038434f869d0f921b4c9314015804e07bc4d18315140a276c24f865f09261b2c35e80150046031c3be86bd0d9e201c50789e313fa02a43a387f1200d127e18a871f1409124e0138315140a07bc2df844f0f8621720f7c1ef13d912469ae88ec8767121c88941ef804e1e0400e802303de0ecc3c980e5181a27dc4f389fb0f12277c27988d901a619fc44843b3876607be013801d004607bc3c9824887670c5450280e1004e27dc4ed8793087627ec2a389f10c2618344eb89fd1b3221bc4638a0f247e0ecc3c44397930e49b218aca67004d0c062f887488417142c2848fae804f009c53a80270a8a0c04774943704150c060138a0b0d4627ea105c6cb0d7a1cec3ba86610e9600b46df402794fe140c013820b06020c5454686c50d7a165434184910dce184c39488710926198434f839723ee131490a4493802a008c05f8528862b082c2818a7f002a008c18a8595092202fc33744918cc62a6c2128858862b009c5464301804e2a341808a770a0629fc00a80230b2a0ecc772866e860329dc345820b004e140c53f801500462a342ca865f0766254c330869f018234f424f420b8a061b2c35e87770ef2009c5468a7f0d8a2a6ca1b8cdb062a07b41804027892612442818a7f0d961af424e8de9004e293c34185bf1cca1de4950820a804f37a4013864f0cdf1b2c35e87770d0614a4330869f072e44aa294c6cb0d7a1ddc24e8712804f1b2c35e87771bd211cc0138015093a4d943378a050d0614a4389d2630a5a0e5c00245298d961af43bb8de90cc21a7c24fc3971ff242740ee89da872f0e5c5598a5d0e862a62249c49314fe1b2c3628713093e19a49c9873b153a00b2105c01d002a14a4045820b06011c4e28186cb0d7a1ddc5148a050cbe36fc38980048cdf1b3c54087fd0b1e275a327ca291409124e3418a4e8923140c53f86cb0d7a12742ca8a970922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fd43cd800b14664512029c05f2212449401f8015227a1b7414a911700a625144a592b522de091c1f492c080a74c9c2db8015227a018c9d9805f2212449470d9139052a445c01f86ff00a623bc0749299133629eca0693a70a0244c43cd856880a7005489e92c101b60e9485c8037836e289a00ac0151e3600dc14c90fa802b005488b8053052243c2029c03721f6005488b805f052e442200ac03721f6015489280331ca6395402990f102aa005447788f525320f7c4a487bd00f644e40c2819d032641bc85c80f7045e451499391670dca19ec253939909e6194c2c68490802b00dc87d8055224a00cc990803721f601548928033262a00dc87d92c1074e0784179898300a643c49939167002a002c1d69143117203ca00ac67b00aa449401982331ca639543709259094e15cc32984f3002a24b444d92970f7a170a00ac4f30cf642e411a91251ca639542b984a30ca624b494b85c30ea241bc07a804b110e02340688015204d014e01b90fb224a00cc7298e550dd20554029889b11324a6495a80e9260a1c1408e8335048e194c1b6837703c24b04993916705520ea42b9867b09e60e2a07ac57501ea0c22029c03721f60154892815522f500de89282871e36131c282906f224a09ec87886e9050e3c6c0198285222e0a04884823700ae00dc7da805311364a6495a870512e60cd4287850100160aec89893df2822450a029d125006614e402983a08a1f449413d90f10dd20a0488482871e36015c01b8fb5006625cc19a800b057614849ef8e3d228620b48134505a24a0a1c78d8285222e09ec87880ed11d20f7c26388be85330a64149910900be43c21d0d0b913ae409a146c6ff04fb09f487d422da2720a3c42041d1907a445a079c28d2211017e079805f1e360556263912480bf03cc25f805f0e12018c892803f0dd21304261913122720a6c88b815511de4ad49f38973066a50c47da800b057645143e58521199a491a0aac26103a24f3c1799027217201949e693fa81e7449402f80f31e360e8489884e51cb639d414d911681e7017c38480630062055489880f31f6a00dc42386e31cae0bcc00583ad22850556018805f0e12018c87691430dce1c2c44d8899256a03a44b9826100160bcc9ed40f38062017c89286e901e6226447089390a7225cc6298705204e002c15d85011c7903ce384806301d209840e882f3204e024c07390eb00d64eb202fd13d0dbe055452287091ca6395402f892f198e238447480e9260a24fc8c09167264e19ec8928a4d023a143c2828a7f0ae603ca0aac1552279017e89e805f02ab1314892405f9f6a1b7c38480631ca6395402f8f1b006237b4074898902aa409c179809301ca01ac85c8cd1045a01ea6f6c0311c45017e36f870900be1a4e07493b72302409a1d0cded204e1a4c7da8041276e238449c83a122491a4e34991249ceb03c483780ed26f223844749139260a24fc993811d0b6e16240db861881e31c24031813511de251413180f1264d396e14d90b904b64c7488b4e578dce4cb445c4e3d8f964d5c3bd9471018938de41d91389c370a54420c841222d18c632c84f30c61382604b851b229936cea1594530b52182a6cdc45b2461365637686eb10a52a9630685650d41136e01984db27d5293e008800d02fd28be5178d94818f199c063477595621dd2524c469149d079632b81e48b2b196c2ca4a35821a29224edc32f1b6508ee11d89da939f2a944e748df8442366a441c4cb11bd0f0e37683c28a3b10a444142db8a3a0b6a209cccb1469072e20981ca8513075c1444d9583aa36521b9c3ef06e528f61f78a3c8413111c70d4037806e0822701c46d1d6137a622c8e56856b1a1c96782b51451374e3438a2910c936fe3438db5889e11cc515ca2b25b12ac655881ec9a5f335c4f54ab188b236d2545c239047629b6239843294332864536886b151528665368a868907119473a88a083db28240f6887913d507b650481ed10ee280a0f6ca1913ba113c6df89d9046e2ac46978e650df22814305847313aa0a5c1c79277042a07b47128e3d028e05242414dbf954a11cc4f58879141136de39d923a87030f941ab83809b6b1da48e74dad803600841244aad846e08e4556479188b21e425edc013004202fc702834d17b536ae1ca840e9a7b1a0c4334d2f847208d422782e7006928660ea8a18955b11f4556439988a20e62686c2370026006c11a856501161f243e282a099b70bbc3e682e6910302a44404cd790de2832660c57313bd299e53389929977181c3544a9d953a3e841628fa498730cb42464a2f83aa28ba527c151149d30de3368e36955b1e4c1904aa38bee4cf2536c86f154528e636386bf046e004c00d823501161ca41504a2f88fe49da510c87b10de2ab2508ca2f14222882517ca2f147229b24d2c671134930664f589e1066628224f4c7bf22bd00d623980348a4b2034a2940c78ac2149201ac0130472006c11d802113d2113c5528433005a00d439d849b018d27a635f86d113d2278460c8449089a20240098235004230dc4268a0c986f02fc54c4c1d8026008405f4c19847208ec60c843297f73f840ee908695332a6416582c722c12a667e382c51fc129c653887f3153127a60169277089a11244f4849889ab135494549e98d7e004c01286d1046a008405f89d913d22784206934113aa) (ReplayFast.packedGroup 6 0x11cc227866d00250cf619e836d17620434607436d820e042c631433d98922f9c0848d2c811b0104032934b011a31fa184c6f10e62017a009c01314550b7e0098db485bb004c6df42b58026374a14ec01305690a6600989d68523004c540428d802628a2140c013139509f600989fa84f7004c4f640e180260382127c01314490076009801c8493004c4ae411f8026047a11cc01312a508de0098942846b004c45e423380262dca0b5c01302d5057e009815e82c3004c0b0422f802622c2116c0130719037e00980de83db004c40741d18026201a0b9c0130f19055600987fc829f004c2cb4141802605ca090c0130f4d044e00987568223004c3c440d580260482061c0130eed023600983b880ff004c3a4407b80261d0203cc0130281017e00986d48053004c014403587a6215a012c2c3067900865af8ae1042e2bea00dc3a30c31004e03d8079006a017c332868500fe035401281f70d4e023411b80130472006c11a80210aca158c04580c305421f2c1744025806a01e403f80d50d0a02340098239004a008420f81111a1a299a088c03500f203d63428d8081ab199423f8685011a08dc11a8211133e044c0db829c80ff00d40a7807b806a48ec01a807b03d901e601a807f00f1017e06a805e80f3035404682370472006c11a80790cca03d40e884570eea233c174871f0aca1f2c63f82a081eb035407a808d0222398480c89f913ba034c4f24111811a2aaa03cc0d501ea023408881d100f22ab40aa40799cc22794046901900f227720e8c08d18322ab4874411181aa0234558805e80ff00d403f80d500260084088944f0262053c061933700bd053e06a8a188223035450c80d500be074c009801b004a1b4401086650d064cdc4f187d90c1231e207ac9eb13aa086c4ee407b88b602343388ab100421d9c2c5403580f6023401a844b239e1cec0168a8a80f703d4046823500f627ac66b8ab1022207b44ec89e1153a4cdc55089f5026a2792088c08d19ae2ac460e40f5811a03d40888ab1006a27aa088c0f5011a1afc009823900360094368823513d600d40e8844b02220aec1748e050a461404116840d0802101c51c8137101212fc0a785b10b66370c306863b02fe4ccc36c414f8d7e1b444048013004a04dc11a8a1114e241f40a79096845b03d44f5808d093103d62408aaf1a5e277407a81ec8417197c30c41d1811a08e411a94010069071622a880c834f086c971419d886e120a0aac155150e21dc541419384163e9a0aac87b0d9a1b1c35f86d1145904d60548a910e0d0476277820b1bf503de32f8aa481eb006c01089b3049103ce2288d4881e31a14550899281b7158c35340d583a6113454540d188fa34f2046c0d1141202344358a0c81a30d444f58cd7011b1b3436386bf0da200840f6834706a20d344f289e11b5a27740d383e113b22f6c557807903da08d47bd8a9f01521d9c4fa407f8d7e1b4419392330a4901ee501887b13d501e606989f880bf2a5c5108a8280a7093c6d140399bb60a9200ac015227a44942628015227a074401c80532212449478d8033023a32e400a805f00a6442406d9131224a22cc89e405fa24a00e478d803300ae01e400a913d0dfa00e48928f1b0066226c1ef9299256a268453d807f274d016e28f821080a700e478d9125011a26841ef80f2807300e400a913d00a6442402d90fb00be43c403d913109c608b203dc0532212016c06890fa80b7005489e86fd00a6442400a913d0f6e016c8928015227a1b7438d928b13361404982807b226214242d3800b1f6a220c813916d270a0b94878407ba24a005489e86dd133a4a64254858913364c1401c84e3227220dc3a88695228a41bc85c81af026a03dc47590f080b7449401f827921e1014e8928015227a1b7402d800b01ea44c43d7850900a6135401f828b21e1014e00a913d0dfe014a02dc039002a44f40aa828b21e2016c8a1827f21f601ec00a913d0dfe44940c9914501aa41bc44180f1204e4eb44c841938f861cbc892803f002a44f437887b5224a005489e86dd2516169c2808fb505c21de202dd125051643c400a913d0dba1bec0c980f52262169c7da916d204e016c02940f58072005407a913c832700543d1913c82ab44c407ac4e31c6d01fe2808015227a20c43db87ad0f46451403f91088073005489e912500723c6c01980f5253229ec28084dd0b124ad437e819d2212071489c8193274e08bc89888310f5a1e8c8a2807f8016450c378815500fd08be019854b262d067600a913d0dfa449401c8f1b01ea4a6426e8589038a44e428381938dfa015c4cd89a1260a0f7c41c82770b6e061430c4155a24a0aec16e833521e1047602a827c81eb226c89280391e3603ce019940481b70054146913c811b449400a913d0dfa141a01cc03921f6005489e828303a1014e13f90fa807302340058015227a449436e805321e20a2c8848a452286034489887c10dfe15a428085211f6a00e43db928a81a3005489e86ff224a1b743dd87b91336169c3498fb4811b014c8788045046a005489e86ff224a1b74046871b133a266c94c80e905be3ed4145828f2212445c8c080db204e42e44eb93fb20de033c89c408d80a643c400a913d0f620a2c884407ba24a00fc00a913d0dfe1b744a2894925324ad44d08a7b023a260412393a70a02162415d874306d6)) (q (ReplayFast.packedGroup 6 0x204483248918f0629fa1e6c35707d239aa091c3cd0fca375204ec47b055a115c091805b0d8e037c0af809d2485016e0ac811900b5220e6eb804c83d310fc0f4488180ce060a434c723068e1beca3e412388ae048a35ac88b0d6909463c9847d06860ab41288eda8d931b0c364879910d1072e23283eb028e07fc46c88d7247e23fc48d8933039502c633280b089df07b49df411d823a13ba423c34f1eed21068608d5e8ffb19743b847bd82861eee2338a8c8167037c05947b9936225fa3d8cc1f0c2e44023c2c147130d16d62da878510824eb4606882d15ce1eec56587b917321ec41128b648f7716d44208785275a30344168ae7044608843de8b988f631ec43dd834f10ee2e6a3d8c7fd159616d43c28c0d1082163c5b282250f61163e23f81d5089e1a8c2c7809927ee4efa3fec8410f0a16d411187b1879e2b9a3c2c78516ca1ec442085b50ffa2c043c28b65042e2b9c9198327043e14145cc478590822c043dd85b5108e22045cc82190f0a2b9a440c8411cca1ff2423c8410ffa211c7328b98908f210422787fd160216d410c887715ce2e6c0e9832724664a1c3389453247611cc6fb87610eaa40cc01a880c90832e744378b650f7621ac1a88b9a8ffb2c042da8acb0436085410e8b6515ce2e642c6c5d5059219940e9868325b6281438f89e31c12163463286468f7721045b287bb108e1ec23ddc8810ffa21043dd8b64908f211c3fe884116ca16d444088831602085c57392330a09220e4208b650ffa16d4440944115ce085c3dd8b009103211c3fe884116ca16d4565821b04422c04573847f139d211e4238b9c90eb11ec523821102b2037a423c84110de2d92420c499081a16d43fe885d08922d0c24c8e3916323acc573807b173a4b6c502871108e61a0c5658215020e2c043f985e3266a332c2ca92c707922dfc4d58a4f257a203c942825926d62a6485547fd8b6a2e643fe8b65043e08945808ae7275a303443a8b9d105b50ac14c92868ffb1e844168b9c8f4311cc94e45b58f42211c5cd8aa1165e16d44408b6510de2e743fe8ae724761f34a1b47fd91022d943fe8b19087221bc5ce87a1108e2e6c5508b2f08c616d419586831082107c22a915710ca2d0c66a878f0f160fcc3bb848d1c822e42440c7a1108e2e6c5508b2f0b6a0cac341847325b6281403d834f0f0233545ce8b891632286c5808695101e2b9c535888116fd211e3d0886b10f22e743dec07b16c916d62da8b190ffa1ef45b247fd8f4221bc43c8b9d137e2e6a3dec5b51c722c622dac7a10b6a2b9c7598b6510de118c21c832d173a0f3c22d8b0107422d541f6848d0ffa24ca2dac7a1088616d45b2886f10f2118c1968b9d1736210422a915716861e3c3c583f306c212345bf89350ece23243bb87bc90831e844378b9d0cc621e45cd811710b22dfc39d81348b6b0bcc3d0868308e64b6c502807b0f021c445ce886b17362e242da8b430fe621045809335101e126453592c716fe02a47d948418cba0aa48608a0711aa23244e28a8908810bd646a88d71156246c17a48398cfe20e241bc45904f51f663a381348f432e643ec882d173a20dc1358b7f17321e844d48ae708e621dc5cd89ff069e290c5c486330cd219bc33b854910ca219c5c887110f1617bc08892b31686100c4ad8aca90731e0c06990c1256229fa41bcb9916321f645cc87a113522b9c4168b9d10ee2e6c94a8b7f17121c1c3e385490cee232439d898d27261a6c3348f7c8f432e643d087d990f62d923d0cb99105a2e741e78b0124761cec5c4887717364a545bf87a10fb120b64368b9886eb0dbc1ba903f1512213a3a9c75325c51af63428471089e297435e89f6901f19842b1941a8d2b1134606868b08fe07544d192d924e20ed46a1809907121a52403cd1d11221c44026888506be375a3fed23f21822e223ecd0c11bee2cba3dece1917211eee3dc886f17391ee6345924b08fe332c60681d500f6198c13d8b6522ae4efc3dc87111bae26ac072809b046d1ee64d987b190f22e6a3d7c6870af619a442988590ffe107c21282b528ee219a3d3c44f04691e3639087d68f131d8495647778cd201fc42947758cd2215c42984210eda1d6c0f68291268e08ba3abc2171c251d462c087e88e93085c86047418f162a122ebc57b0d16175a37fc10707ea498237dc0850776020401446e793de1452371cc0b03511b5691d94530eaa01fc368c78f06cd1b36344833708e24a1ca15829904211b1e23d80df0419072e0e583b68d7f19a416f40d581aa4b8234ac47f0d1629ac9a9469382864eb22cbc47f1d25163634e86651af60b240e992db0aeb38241d14539842a0e4a292c46d1bbd148e3f885948a4311b460240db8cc21a0406d451fa75a172c9df450f8cc2267a028c0510e51141ea14943684fb198435240b188ae233c0589235016e09f2282c6650e3e074c341945324764a1ca3186f10eaa1f0416d82370e55135633281d30d02514c91d86f10eaa0a34395878f0242044497982db09fe39e44d244a98856109413d44a388fa09ea248c7f513bd120e33186a687bf25bc4b243d3889e198c23893350d0a125435281b90c0e29721dcc60d0d490ea622d827a874f198495343a188f209ea1c6c5fb17fd0e2e3b88c6115190dde1f683ef07d22f920c9d25319c1047608e819286db1a140b582108027) (q (ReplayFast.packedGroup 6 0x17466438c310f0e2f0a2e7c5d10b9d26c61fa8a5493432bac3838b1c92c72b8c3838b1492b7258c56b49538aae2b3a496c98b12aa2a4c42a492b90f627aa046c08d270918c6422863081e311fc07846b3807a1aca2a8c6750aa121562a48a248dff10fc37f47e988a246ba1b6c47706d91e164eb892a8c07012c2da4553880e202a181c3e5060515463258a0e8467116c119438d8e82115428181110c6a21543b08121051a1fa2115c87b04560e344fa854913d5140e22a811110ad0e361158687071a1544281822703a619c4943945324761d844f682db25e5140e28183cf044631542a48c568aa3256c111821d0aa20f3c64d85571941154662e855118ad0e3611589530f0a261454b8503071a326c6a98d3f153e17ec2a6814707de235c6a788c50352154c3018d548aa704240858c55134234821c6ca97130a154c2a48c9d1aa20e346a092e3028e0fbc46b88c5035226c46ae8603a5de180c49649b18212042c62b8d2313432684a29495b97fa155c6034953845611fc3c283cf0e820ad44c287610f5e2a1c4a98d550a9235724a9c95b0a92254a4adcc57151635023c2c22b0def1bdc6ac85491ac11bde2a885571aa5140e5fe854917fd08ae43d822b0a061bdc6808bd918fa19344c28cf508d21e12115c87b0456140c4f789f50dee26c2115c98512b611ac37b850304562a642eb8d3f0bf6051c54e89869533256c37b8503136326c411547858bf61e124d8c5fb0c9a26142358679130e1a6c0a3898b247e2a624adc50319361bdc1158985191e119c32685fb10ee0fbc650874112b6514c91d89ad0de231dc4f6828d05522a5c3fd89fd0d36320c20787c113160d5c21e8e991d3a24924adc5fb0c9a30ac54b869b12b6263464188c913621c1c63b422b91d22ff41158bbc907320e45ff422b8d0e19e43268877180e1d045ff90c101a613cc91f822b1316206c40b869b02421ddc7674a9f97fa4b8c69f4a9d8ca246a436a8c549533323c8608d40952f19dc33c8c9c95230cb45ea43018c9a0c02541ca83175d26263838771197d25766648c4c8a0721ec28188ea91ff21b46b4450391fe2b0437b895d18aa354c54886770ca217ec34d895b131a34844648989199e4bbc2818d54952325742eb430181520c02542c8771a11257637b847f150a1d044c293bf056a206c3b087771d9e2a1c4ae4a8b879a348a543c45510022152542cac10dee4efc064881b26121ebc54288771ac12a1676780c90f02261432686770d36262c4c78955118a289406593ef028621dc62e8d451ace0fbc8a04a8390ee26149df80c9180e2fbc40d88170f1604843bb8c01079a2f9422a811110a91bde43d86f6950321b462f4a7b90ee328237bcecd11fe40a22ebc8771ab1065617e819489fb2dec3a38b14816f02dc5af42b789fa0ada12ac2550ded04f609e80951349011614f82a5008a022a0bac175103e175a3d2c02d0f4a3d0a53cc0d314e321b45c74a6790da2d6a52ec86d166929364368b06948b2e1c5a88ae3079a2cfa1c3c44b08e638e41c384949473518c03c404b9c5e012a519c877170528b63c58a14945721b46c74a298cd2191a513cdcb2695289633b8bba94431c8c02f4a1990ee21b46134a1588e60ad21bdc46d25890ba6225934f05d10d0642c88550cd2518a138c467071503861a0837b04e203823d2c73b0f4928463fa8cb0941b19441804a098dd6387a503c24b0926499a2d7c57b0b5e281c04545af808616ba503c0671da117469a885d08493372c238868903aa0844124809b0b8d280e50a91370b32446a060c0c118fd012e02589df130a27e43b489ad0f5e26c443d89fb95ba2d2c5b183cd167127e643d88ea93eb21b46ad49ef90da328a4f6c741051a017c3c789fc93d721b46b149e590da342a4f0c86d1a51277e43d89dd90ee2da24ecc4f301a608aa4ebc87b10ee21b46b949d581a62d824e5c687284926c652189a18e821b4408849898d1211fc43280c91a3a1e2c14642398cda08e24c0c22f053925be214899292cb058c34485d092bb24b42e593ac92a7315469083cd1a7d075e0eb8dc08e971d2c05a802880fb01f45728ac9020e2d024a4c9490aa215245c14949971a155c5bd49458cf219dc57e4943964a43045b0493f9d962b02497c3f71d8d24b62078177221d1cd639a8377813613fa0bbc17706ee24b20bbc377125d05be0bb816f005124be1fb83f317c524b65f783f51a3524865be8549170d016602c8ac491b32bdc416c86f160d17be2f785fb15911d2e3a580288f2324842628a788e971d2c9884389801e04f44d2414184961e42025c68d009605040cb89a306e30bbc10c921c83e321dc6194141809605041b889a310ee07c21b8ce9502810d0e436887717450bbe43b8b0485cf21b443b8cb483e32c1410e8ace829b2b1410e8afa828321ec436887716d626b45b440b78a922d82025c1d50d12519446c8457017a0e2423d82ad2486084406e882d028202dc66181f100960b9c177843306860dc40a6438991b2115c4968471092a0ed43448471042205b466581d519861d2c535838926a524b646c887b11ff0f3c475c86d16d523a64368c0891b338ec4799028919f07b412048bf8032003409e48bd90ee32ca3f0c9bf0cc600ec3e6915710b10ca621987e128a5048e09183288fc71f8c07f858691671dbc3ae805e9163) (ReplayFast.packedGroup 6 0xc84191856705663a8c9ab80e3134a019496484ec86e705b43388741135a1a3454185b50bce039c3d383730da6127c281817d15ea1e3c0a5849d21ba405438a90c70a8249e21b9c7a702da2a0c2da864d027a2bd42f3867515e62bc453a835708ce1a6c4b583728f4f05b44d68a830b6a19340a487a725de127c5388549124229245a847a78292193409e8a710a922cfc1bdc82f16a104f691d87610e8226b422681d308e60a443c782890f4e04841bd82b9001e04f22e8c16d14ae29342e88a83144a16d2538c5e70cea1a6c4c3898b08d648fc8614a258bce19341c4898708d629722e8ca830b6a0524526416d82da16961a887a082db11cc7498a830b6a268c2f386750c9a29340a483890d3617444c3834908d216940b68a2487131524538423585221e3c144823502424b1481a8389057129ce0bb840f215d29560a58149191d09c60a582708257152409549b990da35b24dbcc5b1a4a29546af45a58b4a179c33a85d10d361e4c4c5898d247e23245dd8201019626dc4dc8a728bdf17bc5208bc897ab4a7c24c8423078e0c825e4c86d1a7117462f386750d36262c4c6923f119217445dd90c110da31145208cf2977721b46468771186917462f386750bde1744520853908d633ba180c3010d352ed632690a32122142434d48cf8e82233c3b088589763375c94841e5986607946574b9d92fa4fba532c68b08fe299460647bb82961eea079c2af01e625f25c8c549172124a633a864d1ace15cc49484f31ac12e6e0a5814915e9127ea2988012476074c2248d4905f21ccc50687c30521124e345847f19964eb460681d5089e1a8c37c8099093d0b4616884929733290c3a093bf01921c440884b918aae36324ffca4313fe1d0408886330f1e4b625c4c14b102a1e1c546846718792dfe1f186f896e734ec3c38c7296cb0fd459c44158f0e2ab20f2c1cd0ae636640f2810908292d563fa8e8896871c443dc488989e62d822cdcb0f0e0e2b7220ac59b082a222258cc5e7043a38d2180c5491abd05b64c6830102d92b9e3b88d208baf21ec2eb4a8395ce0164519456b90ee32a2115c22315c1016602c8ae7129101661158ae700b2286458c83cf205221ec541405995ce1a342b5822b16321e14344805908f64efc1e782110ab2172c2fd9126965f19a4a3c87ae96332b9c02c822b0686113c6a14953a74a1f1a115c953045601644e587bc92a708ac4a9821f15ce2c6443b8c0696331a3450c8a0f0db1254e11580590d1a1a1c23e8ae70096254c67d886514321e543cb856b046603147d4887725ed2c0643b887b180d2b9e4e58058955f2f543838bb484570164115821d1d9a020c52b82ee84570164346868708fa272c67d88650f2a1e5c5578785046608aa557c05913961a342b5894900962abc1a18a0f018a3ea4054921c955f01644e58cfb0f2e1a1c0258a93141e1afc5574acb84ce0a8a555cad301522bba0a6c54902992836338923b199a140a47ec4a10a2508ae43b822b0b3b21ec650422b844e261411586790c9a21ec11386f7155508ae33c887704550c064c5898d247e232497187710e0e32f20b6c8c902d908ae4c5923f25c62d620b6c7710e0e31d20a6c55719590166115830100b20534025816d06ab21b45c24059860208ac1aa8a0f00b21a541a1405984560c041aa8a0f089a012c343859d15722b443a38a1925b2217407380590f861f240d890548b3b0874526435580961a3436c816d0b3a1a3436c835506d321b4568416d88e61a1c108816d066e075422786f925b2219404c881706d210ca1aac337019611cc3438211028651940ea804b04462b6c56a846707de2ab422787a125b2219419587810132204c9b6843311fa0d5494147bd90ee2f222d2c21d044621b461a459d9576088c56b430184560c043438473130a219496c881b0b3a33dc43b886d1a2634543c5838d0d7e08cc6768d11079a30fa2cec68704560c0432685a505ba1afc33887bd141a012c2fd895b15962b9c2ce88771a312b9e43b8c429597155c5994a0d90ee2f823dec5a504560b74338868708e6219440d881725b2048402580c50f421f2408e45a594ba0c0618085a504550c0611583010f7927be43b8d328f7b1a1c239886510364b644c28b4f10ee21b45c18b850f160e3435f8233167a189e5be83cd15c10c06180822a8c4b21dc671459d821228340f286270c4a2334465895112d216722f7c86d18dd0c0634392d90f0211cc432881b1026261402584fd05ba1afc33885ef155e1ef490e89490152137c3838b95159e23344658301021225444b486270c4a167628b89ef0b391ef634386bf0bde0b74338804b071a291433b854914a21a6c4c5898d12aa245c464885521e61c1c0658ab515b62b643de93ee9563050c5464aaf930a012c5868b1715aa21dc1e68b1d071a2c2a27ec343154a29c45288a4d0d2a2ab43e387470a9213f45684aad90da2bb227ec0a90e0e23344648951131a13f4555c5fb0d3513f631386770a2e13f45c74aa590da2c7a54fc87718d52a7643b8d469533051c1f78202952f15242ab8c6c93df1cec4f7492590da21dc6c442cf888a1d1c42287070152231c4668cdd124a23ec1674a9390da21dc6734a8b8a924ada52ac5491481294633c8a50944b21b46284a0f8ce20b722d2c64905ba16924f7c7eb255927ae67887871885)))) (q (q (ReplayFast.packedGroup 6 0x38c2fd868d05be1d042da85e70ca2155c0a48621041a115497786d3085a0d7c2b390b48c43179c33a88c7119248fc4c6926d016e1a6a2fdc87b18a916ee32884110bce16ec0a5852910f634822ddc87b1a7d0efe1df90688acf493c01183c903da4bb46b8420d90f608322abc87b1935104643d8d5685bf038c43d89f483e3038c2dd8a9f06e6179c54180e306aa16ec2b384110d160b7c32493bf0d461c4454e89ab1bae20840a587dd03e24ab44f78d930ef1104634582df0c921afc208855713de1dc4465896910ee2d546c245ef829209c22ddca8301c6159c1aa86a30f1e1a2c35f844f0d1a185c2fd84fd0b762b8227ec4fd277d16ee351878f0d161afc4d993bf0e821e6c227884b082220640f6813b077e04843c490a321221bb437a90a10bde41e426280c50e0a3e3c49e82cb134e1aba2b3c35501c62a0c34685b50df2179c1f18ae10ace1b4c1fd817d092642d22b3c5e70ca22bec0a482711679155e43b8d8686ab038c1aa452987ce09c6138877083e307c43b844b58c42225a249c14b02923242216c7410a060e2635b8388827b19c422d88cf027910663a080c9277e1e3c20ac81903da0484543441188aa229c35183fb277e1cdc40e81ed02222a1c3798a3a877f041c0848d3087131e3c1484387896612d435a433987924eb216bcde710061ccc1cd82d7255d089e2348815075508365738c5483e3041c1fa877e81c721ec07141e5a482053621c84631871048e3c08a5081c721dc09180e316d1048e07081d501c611c4091844f029a49c4748923b28a650ac94394710de24d5c3bc820d0e6610cc1df80f8829b038c0a6822324390536541812301c2038c2498877243a180c2f3868b0d7e180c06493bf08e207545ca85730922201c5a3412381c22a0c091811f823e113423881d501924efc60683b50e2202643dc411fa4e211c40ea868b01924efc9d683b519961c441e480f3149e4b1c1c3811e8247038c091822310ee155a091c87701c62a0c091814d0cea179c3268a930aae1c1c464898d03ca1a6a0a6cd9118e233943a387c71b19048e0718949150616d42f386750c9a1a6c4c68a8301c2112c06493bf0e2211c40ea80e306721ee4216888481c321dc071814d0cd62da4070821d05dd03861778a830b6a179c326867105be19cc4a4869b131648fc0a4898708d611a41008877019611cc91d94530de2116c0e98b59166603843bc87330e5e4f54091849c83cb1524515414d81c619ac0a6822714f6038c541887718ba35ac37b81490bce19e40e7864d0d3629044c3898b1a4e10649778928829b0534111821d03e10536541814d10ee2a0c0f285bb0822152433c8a97082a4bbc294838911aa23245ac87071492189220acb7f082910460a485e70cf219344c3841115d6193434d898d1192159c6cc870725de18922ddca8303ca21dc33c864d18e233946118707119226345c8869a83cb16ec0a6c8bd10ee053461985e70cea193434d8a411316263464588c912ce4bbc0f245bb90ee193434686f90c0619dc2a2814907c62a5c20a92ef07f6185c0be85ba882b152420a88cb118a2c640838d368cef05242f386790d36261c4c6846b08d223245ac83fb0d6227aa335c0e30685159e326869b131a232452087071989155e4368c72882b155c2a4864d152e1dc469b4389a5c6352a19cc8c910da2dca138c1070efd038e54180e303aa1a2c06493bf0f02204c1c48567079e09c4111868f0d2e30349d68c5b18ae032c39a814310aa256494b83390b8631642b88a2884e3159c07180c90f1e1e2c4d993bf0d1611fc1388769148611645cc87770fba20345328a6b0dea336c08e42719506038c1c485fb0ace0f3c9df881301921e3c3c589b30c9a19dc410841508aa19ac33a82710a921a6c4c5898d122e23244c4895d1712311a138cd0318ae348c1388d408cef17ec326881903da04843bb8a870cd619d433b85490d36263446489671312311c5aa8c588cef315c6918d5d0ae61242335cd5f0cee26da2b3c0e307124efc40980c90f021a2c0ea8a830ace088c3478697181a4eb40658735028624ac4dc885512b24a5c19c85c30ae2191c540866b11fd159e071838901921e0432685fb125619dc2a4892d0d350e2654186950712088c4d1849315590e26064878f277e2a0c2b38389089e13f6410841581921e2c4d993bf08fe07543ee87e5148613f4219438986e61a5420a838889fb0ae44918b9c882b03243c089b31b2613f21c4c5e70c9a19d41c4869b131a232420a85d190da2d222b3c3730bce19d434a8a83277e03243c7878b0d161e6c346881903da159c35f81210f12185c54386ed0dea17422f7c695069e211c9a683c91b964fba2e8c13b00fa2ed48509079131e20f46128d9c8acf03249df88190f1e26cc0ea8a830ace1124532897e8acf0dcc2f3864d0cea0e2434d898b12aa1a54064878113664efc2f7885501964fbc1e4854109fb193427e8a5c8a83112c4234373950616d2071c64d15061a3407185b51d9a19d42f38373016e150434d8567284a18cc4d7898d1192233c22d859a8acf05f452a90b50da629ca2a0ca8301c616d42f386751d9a193405b869b131648fc4a18af686e727e4071c68d01c61b640b6c44d06a22172071c47315061a340b6844d0ba226b43a0867128a60dcc3c98241069201e438687150faa) (q (ReplayFast.packedGroup 6 0x19b47678e00809b11fc0ea80c9277e013438882b10f7122f627e89f881e7012c07948b788aa3712063c0c71c3a18f453548ad88ba0262453c24b2071225e15793108da311543a086d0912b17942da4885879e07c217bca8b0e0d07fe0e7814705ea07fc17d82f726c50e5e23283968133075423f80c9277e303404c93ac87231e4c1c8452f86ae119c740852e90b711ac471485588ea1e4c1ec851d0641211e98486b725090e5e10d8396820310840804839802200340c140998132371a403c7c301911dbe388805e8c7f18e431f876f29091ffe5278810826f003409b47f985d60bb437a84291d4113f620a845501920e343c784fc8fdb0fdc1b047e588422a6a21ec741277e03243888776857b10f448682bd1155155e3a083890aad12d608381a9096a09c23f0c57b0e99163e2c78c0c8f4f4eb43c4c3c9277d12d625a88c0877b05441de88a08c474b8c3a9933111aa20943114775828e0fbc55142898512382c0bd4623921a1bfa15fc1490bda09c20f1c1cd08c210e41ab8107277e204c546838b1232246c31188c9121a22dc15f81e2853b0a743ba875b0eda1fe41178290833f11541408859033e4b0a3a8ca35112a1d1214ec8ad0eea1ddc3ff8797052108e611c875b0eda260414687fb0ea108e6336885b115a08e4400879705391e0e06987831d824d649b64077897e01da3bfc75b0eda07b23b8c76d047117862f0933c8edf0a0443247499b624b5476043818e820904a12863300f10b361c082a9065a244447d8db705991a463a086908da30e3421646918c0a27b415a828d0ff21a422abc7410eee01fc3b08557024107960f290c0885b0754606847f277e03244918b42871b1b441c644158e8210b4927881d08290936126813e8e8b10fc718473d887e14c43fa8e068e4314c464c8a3487671c8424583b28e43441424491b48def1bdc94685308def043437b470581a62242094c2171bfe1d2208dc11b025200a237bc7f50701181630286db8af62cba357c6051205155e0f69036892315cc2ef849081eb2b342ab80f48c5f4b6c502803b0c5d09262f186811bee198c124462f8b961aa22abcac5092618bc32f83bf25b6268c2ab871e8c5f2b14249862f077e2b244d18ab51572319c7578abc8c5f01ec5684493959e01ec249454386ae04343174513946a32642dc430b8a864d8428940f595821abc56680f5158a21bc185401b9542006a185c30b1542032400d8ad1137e50dc2abc55700750c2e18583051b6615e2185c3050cca1c7c4f185650c3213542bc40a78ae6029c18546d38cf6511a35ac86b18111abe567887915811a8e3518a91180d1a8e198832f179d1a5e433886505fe1c4402688210b8a51da26fc45504f50b3e236879317aa090207ac4df01ea268c07a8acd09be2a841678ac4849309244fb468f889e14d2167c68f077e155c96d803b06a20b3a347c3bf00f6155c06292db0d0628144c2878b007607b435486a70cbe18643908fad156a2b4413788d1139a2ae441886da859f1264203807b10ba1c7c21a865f0aa604ec34b868f059e2f345f580a90e8e4042167c1cd0fe641b40868bd317be2fd41548467059d1a5e5d38ba917562eb45db87f30552119c1ab88451ca226ec36d468f80f61c7c5f68bf90cbe0f34610441d883a430207ac0f5158117ee23c818110ce074440c881d0f1628843eb40f5959a137c2fd80f48c631e0436245fb937e15e64378ad08aef2374318453f83da0602220c759051903d656684df154203d20f9c4230566162a0c8c7fb024103d656684df158a2b044378ac115761104064878f0f16006c55c80f515a2198c28140f5865a118c55a8abd07e60d8200dc0c9277e11fc0ea86830cca03d40c8856514d64eb460681f30b961cd400d444195720cb422080c50aae3e9456887e1286d110655b8e850aca11042da8ad109ab1b5426a44418aee48fc499814d088217ec256853e8aef228455f844184562b42053c5c312ea2402051c8d51192271449381e9088215dc2bc80a701461d1439e838689bf137c56645bb8cb61d0c05487070762285a26fc49f00f6137a2c6c82f0b69137e24f858d159e1a3c43c8bfd17b22f3c26f8baf079e16ea347c87917fa2f3c3a1868f175e196c38380a9119a254450b8bfe8d1f116c25146778cb64842339c33315711636567858d10f22ff2335c07d20c9189622c876f00a50ebe92d83af0fd917ee5f983ed17fd163624f84590946198c2c68de90bf5188655d8331158117ee43c85bb90722ef22c6c87917b1159e405913e8aaf2ad40548ab8893f2b3c249c86b15a10efe502868325b6074c33282c90b1a049c38f8e0922d50d561aa886f10d6301a1aacc2710f2302211ac20d01c62492106c1f101c62a0c346813d041a0f3c115817d0822179c249823505bf1b4c85a423581c607c4106822b079e2a0c09e8411092605f4539422ba4761d844d686710e82116c0e98479085a233c11a420d85be04f60f880e3150611cc34a85b506aa268c09e8da115f62d3c4178b3c827b127c09e41f181c608ac07181f10bae07c40718a830bf608341df841988fe1a2c4d9936727590efe16f8a830b6a179c071868d02fa124c85a86d30b75083654181f101c617ec2da85e70d1a0b7c3a0820d01924efc4d98c0d08321e3c40c8e5f1b96048409b87770c2e0efa106c1f11506) (ReplayFast.packedGroup 6 0x19d434d8987131626340a8923f1192430467b8225187633e42dc8cb68647262c4c6923f11922284191432f865e1e0a2b5c78f0fa90b3621b92872856027c08182cc8aa321143fb93a282571934095454d89e61b4c4a688fc8237007c205811b0fd1015601880548a9326cc3c245218cfe279a26aca6f09a914160c288d08693195c6b742b18ec60ac2167c349059d04f60c2813c8a07109431f43898d820e220cfc36b033d01661b58058893702d444b40e38a02038a0f8c18503e10bd623382f48397086c0e544119b66141218cc61124fa07a4081809f0822242437883188823184448492a507f715f440443db87b63b4c163890487b7461c2d591c6876f2bcc10c8ad886e7253c4b3862a86c72c3c10f8aee866f1d342da40b3839e0544059432986ae0fa48a4432392ba34fa18ccaa925490c3e3b3843c82c3103424a4101839a02ce23383570cea0fa42f288150a5e0edc316831880b7016c23d81d5285619c40b0845b0232162c159832880b702e402d81590166057a02dc47b0d8e084408c805b0c760402173c0a906ae0fa439e42df86ae0fa43a842b986ae1d42144d2ef071a1852140c51d0e7109a63ee8eac84a311cc37c84091b42020a11ac15116a108b622a84091c2108360db93ac828309a415140e18b362d7a00bc36b002e038410686b11602050411a420d861e03841b58017051208b4106859c845b1a3413587850ed60942070c0e1045a0834140830104690a061b5801701c250943198241045a0834144845525de0e0442c88570e2a1cec3f582b906e637dc43d828085731e4c1068a8317822ee45e28bc7178621ec3e38549177a2e942a8834902060c8c4d28ea326ad08d643d88e8845b03846fa89f901c20dac6f2801681c303841168235143108b6070836b002e1154116835f1bc611f431f93d5160228340f8422d81c22a0c9778c1f05120dac00b822d141a3aec5d8422d83e20ae43de867914ee1a6c4c688c910ee08b2070c34305120dac00b868d08aa4bbc24d866d05be1d6c28182e7061e2c0407082390f2e185c89a8291252205f438690b52266051c0a487a31a990c3e1b5846f002d0b9e9778239183d015602a896104b90b7e35b86b90ee10ae6328864d17650a261b5801713660b7c14485b706d6005c173844908f6075406493bf061e0ae218bc36300bd0c362a292e885cf1a345808785116e221216fc2890b6e0dac00b847b03aa1a3416f80c9277e1e5c60683170f7211543c242df86d6005c23d923c85731e5c3dc428986d6005c1448449253e0ae216bc54d171d0ae61b985b506860a24224836b002e19b419b8857089211ec0ea8495061a125a144c28906d626cc00b42898b6a1a343c288b71505067e026819f002d06c62bb885a833f3abc766401780b2013400b819f08e611242db80e7092a0fec0be81b125f6403a0cfc0170892148400b819f06020d0a0cfc04d00b216dc0be8017033e05242f3868d05bd067e292819f06020b9a0cfc28925de067a144c20d01c615aa0cfc5b70d1a185c0be85e7252a42d40a588771929005e43d819f002e01640268bbd050321b460492ef082a30045248bee833f005c43d88c10419005e4eb8b01002e09ac2ce401793ae01340cf8059044a0a041a992ef0d1a0b5c00b86a303e219b42f3847908aa16dc30b82b91c92352442c877f0eb60a2443142d7a5de16dc0be868d183e185c85a814902a221ec5f742b98b6e1a3460f86170f6242d40a486a285030134070401788f20d7c22a85b70d1a1ec471f86691bce352439989230572406400b801f02f60f6c140877f0c9e0f1c16b43db86be0ff41ed419f88aa016402681d30ce20384a29923b10021fec20884791a9241d439989a505220e540cf44118b6e1a349778617183e05f485a81490821167607185d6882305445ac887d17dd038643b859c80b316d420880e10a024ffc02c441181c20c042088a328a9b15345bc44118d0e004c1a14301889222f2070c87b0822193447188a7044a013464f867901c221b46b6832725de316c6b28219108248fc4c5830081c30384601441191c6229c20848e393be0e344fc48a7914e277a460cdf511d5229e6fa89f88b2f034c5c743b5a18223544648a8914350896590886d076a4ffc1da804d0b2e089410f82191a160c9c61e422598fa320411288c08b2f229c02688fb11c6165c977887b1a0e3414524841519e923ee453838d0b2d238e43d8c7c844f054411348c1864e30a21dac8c1076a2f5c0268c7b043a21b443b8cf319e2234694a813c91830ed443d8ce8876b3abc1da48bd880e0d447bb43b5876a229e43d8a848da30ccc5e543b5876a37d42cbc87b13c90ed643d8bd901c63402026c04d10f60ed459c89a30b1f21dc5a343b5876a013443d8b390b1e17421dac68b009a21ec1da8abd167207c400985d0876b013443d83b5079e2782152cde1054903ce6e5932e80730a7c01c8ea6809b03cc23f93830b2e03cc368804c8f1b11441ff88a6809b23cc228804c8da321ec2cb8b9911d5165e079847f270621ec4ee887b0da223aa2b0c253152903ce2cb80f2856315843c6422d955e306a079c68b08fe21ec0ea80f3205230349d68ccb14ca114c1168e5f1a922a0c0bf40f3917a1a2c23f81d50d1a30349d68ccb14ca264c72f80f301360d4c734878508aa35240bf8a831b9e))) (q (ReplayFast.packedGroup 6 0x39b2025c673159d00763128e4d04ce007200bc05910f60584025801715ed012e0258059802e277a026c1cf0361012e036804d00b226bc3199425044a11ac32481fb002e26b47ad804b0b6a1da452187410106225420a8111020a1e3c0a88861130e1c342a287d080b301644e585b50482204c02680831bea4bbc20a8895020a11a40a880e30d3236a449040e3820a0544234808325de45f40fd801701c63b344c34059809a005c0418df525de0e3420a8059033e225408280e30d3221ec5248b6281c7020c977917d064e038a082c01710f62d2a071c67903f6005c7ad869b10f60c8a041c01700da21ec59c404d93f2005e04180e3009a09449ff8016809b038c224806d0099020e0418342809b350c02640e3810601b42c740838106048c0829295043e01b455e80e31679048e04193ff14ae067a041c16100da020c94a81f10256048c00b8abc8247020c0b08123025701b412883b68247020c0b0806d024616d409581e9040a10544ff8b0d15de292458b420580da268c58541e994264bbc5854123a52a0584036838d139642ec59f8af3167a048c112412b81064a5409582bb02c2251403681e9082a08b411285e5040a2b4c57e82f715f508162358945040a24842b98219044e2d4210cca490b3508164d489870aee08d20f4c06d15b22cfc2f282f7167904ae0b0894500da4bbc3488ad9167e2cf42ce85b4810705840958083002e04120b0c06d13660132095d3ff020b01b42e841018e1e0f7207ec3e50b7102ce2cb8b3480db01b44ef806d06d611cc05981d5277e032438893ad181a03f41a1844f0df21e8404c843305aa012c96392ac816701b40598101020a40241b8410582021ac403682ef020202cc43b86030cea09ac0368b33170617940958b8c820311cc0598503089e01b4080831506e219c4a29923b246a4a1c07c84330e6638cc8194101816601b41778101243a283c2da8161020a283c2da81e91cce01b443b8acf01c605241fa8b83053a2e543258b5502161b8a0f4c4031d55058650785b5089e11cc03681611cce0414a29923b0de201b43468877159e2e3459980e302920fd4860846b17063ad446b875b0206231414889a5035612b41d6893b00e613ac5bb410180da0bbc059844f1c66040209ecb95079a2d62082c877105e2d62080c06d1ce219440ed867900da040446a923f1192262c70c81e9013e21dc4d08b95170619a435f863d061a0b7444a869a8203430443b8b8c81670d0c036c10101660dac036844f01321a2c35f9295089e03249df871113661a54025834f0a82290c3b492c70ff2289c9f7406d820202cc34a806d155a088c743836880db0404059806d0be22a92036c101136629740598695155a26a4064878b277e204c154810500da299c1ab846706a239f41b4813d07ce14a41c58e150b6a050c11e8a1527de1c8c15880f30541041608080b30d2a2ab4064878b277e1c44534898509de20641b48e670b6a04f433a8113148215141a887230fad04060598473151e29340598473151e040410c821d01660da49cd8aac8203041405981010a0a4a541028abf156e2a0c2c64205816625140828101252a0dac10f820515fa2bd457d8ad3079a2bfc509866912a62bba102c36b0166087c10282cf0b6a37dc12d42cf93961a445918ad7079a2cb212dc82f1645087e3a0844f08e619c4a29923b03ea4a8ca3187c300f21272102c0b3252a087c10285b4843f02cc94a836b21761a443c08a4514a2189c5a7420586f6430446b891b0bca294c0958b4e820b02cc3478101816604041678a4d039e02cc080894514ba039c082846b040a2354464821f06d21e1c556844d0a69087e46a89c5119202cc4c285b508063aac2a08aad13522a9421f927d0e0e0d4410f884506ea3a0210fc8d5119238644d4923f13160dac5c28b970632179416b869a820302cc5338a4d043e09044e588130b6a3a2c08083e304b60e4210fca4d039e299c1ab80b3128a11cc52e80e708ce041410288d5043e1aac5528e81081a0fa46fc421f816625145338a4d08e620bc2da868710ca204c3a98368820b29e452e410186ae11a41de40b386d627e443d80b303aa26cc9df847f079e041481493ad14ca29a49e1814301fa16d47398b2515ba2d2c0808b0e820b27e405983cf10f62d8456e810516c619a4187843d135e2d7c39d87c7161d041624883cd0b6a02de4c28b4a816727e43a0836b016611e41c48503016e3d6c10f928708b648ec4d682f320664b1409040b78166261443d89f90aae35942da838915ee2d8c325849115ba116c5378381016e175a059c87b13f20dac57b8b4b0bb63b340828f5b043e4a1c1f092330ce2514c91d89ad012e518c09083630fbe02cc19b45db90f62bdc5a5846906ae20bc2da860313962c3c5928af7039e2d844a180e701a623546f58e80843f1d04766821f1eb648cc120867108b628e4a29459b95ea2d4c2cd8b4e8683290c3b487dd06822082190c38904ce10141908855056621a22ebc6750d36262c91f89428b7310dc6ec421f95e2087c59245ab8e6a191a29dc76d0eb60a32100c447108a07346cc88c7247e1b4c29d82008b3b179417bc65105ed0cbe234832e8a53088c32885e70a51166e2ed812a8b171c14958885a85eb0fd425a419d914205440e78437033a0f941ab82f48a53052c294457798d2) (q (ReplayFast.packedGroup 6 0x10861728b6903f20d8c93688d71236294c1d08b5886cf040c083942b15d50b9603d8362843f1a0430489f683f32d1c0fd836309b207e4219821f16d2281429287dd273d087e1b18481043d07e65a381f9159e4ffc5b4849d06c62d1c0fc8acf27fe2da426c86830cc611542518859100620041d08b33172a2d6452483ed0b6a1824350854505c22c740f28b8c85c30d8c341826b0eba2e0c14689d9171907e626c8b4706c610d45758665077e114c5b483f7089a21bc5d184a32476200c3fd83a116662e545ac85f7149210842da88d7247e231449981a9035605340818073163a07e417082e511664cfc1b3444d86c6051c5ac83a1093910d62268435028e26145ac4435889a2d1c21a836307720f2c5ca444d89b22d1c2da844d16b229247578b9516d2200c24e444d889a2d1a26ccb47086a0d8c5a3849b093b21bc5d1421f843e4c2ca208ace8937198c4f8444d86c611e426f8ba31d5e0b5a219c433086b3abc5b4443386c6120410f8acf288223cc985421f86c6088410d8aeb160a114c160821f181a0a649d6442188662da41b19441159e10840d34433a7fe2b3c97184218cfe2e321f3c1090a450f963ed92da8773088421d8a0a8607197c1dc40fd828e086c07e8303126618a47dd43d9868a0f6407c43e188e226d496d884707c10f661ec834500f62cd21ecc86b07b10f86330868308e60f76535852c87b30d141a88b32877b1cfc2df834f062a1d0c1b143b78292052c64a43919c1a383c6d381891c490e26041821b05dd05b6226816d049f38cc07c416d82da048c1278315023e0c841b484690f420cac1a88363141e0bdc3c185b4849f05b4804812282db05b4036411f8d2a093c08f86cd070301b4091411f8b6a00d408f4279889a39da0a0c2790702050420a816487030544041409d94d2065c092809c84f3020c1f68368824b0d7c01a812508a6191419385b520720e740b483dd04f2070a0bcc4d702f1033e26c80cf12f20d0a1bdcd9b08b641ec94343758a32171a07ac57b0cc61a0425487af0c0a191c398828d0d5d005e00b80f482f3005c0bc4371802e29821b6c01714010da600b8b5686c7005c5cf434f802e2e021a3c01710fd0d0e00b85fe866f005c2ad4323802e2e4a190c01716050c5600b8b1a861b005c57442f7802e2e2a177c01715990b6e00b8b7482d747fc19a918481bb03740b542d790de2da216ac0dd06d90b3e62e821b18650b364378aec85232b7c1488ae0856b05ac93742b18eca39ba105c6830d52082c35342918a8e2b8a12dc66524aa04aa12cc80506be0ff41298561073e10d429342518cfe162a11ac6070d020e9a119c5f7153108b621d93b911bd089e23e82648157107c05542259366372a111c13b0cd5087e3328848814713cc33e865d108a073405190c0843b0cb447c42198b820052102c20519121fc464642058fe628420fac665006a30b42da412b806a16d4095809d82ca00d42da923328a648ec378867128c6116ca218079250e027415a89fd08fa4c2204ec6870daa02720d8c01716ce2c6c1968b308283005c5a283f316cd016e74a80350b6a016c095c6090d02049a02dc165002e19c44d7812b010500d602d80351bba050402d944102cb07c40914141864e016a08cc68510e902e6309872c80b7059402d8665006a16dc0e9868308fa2a844f1826501a21a9c3098dd713561e5c2b482370e5202f405c851b09f609649728119037a06fc0a0802882cb016c102803500b619942db86831542278c35386130ad202e4341866503a60eec20281b10c8e146c27d82c1005210840b241b18776099c20283d90b0d016e00b8b45006a016c226927a80b7020c437805a82431e4c23e83470641027633881d328a648eca3182db0241016e01a81b1013a016c2a441b1802e2c0c5d08b6703622d5c529891d12ea48cc6d88b928363005c22d8671006a233c095403583620efc0d8944101c600d45a4886f167107c64378082836300d408281b110de4ffc04141b1802e00d40828327174104c600b8b0314922d5a082c017168900d62db8131006a03c40d84035820a21bc01a4105802e0414098869516cd03c69d680f1181906ce05e856882434bcc09040f193c603c40d9809325c906c69d6815908fe3034332868503a629ac4c9944f0136191c60986c90b0d04c601a886f03e20efc57b81f1036200d40988b0f03ea2d8c102c60f13c507d60e78665108a195499b871f16be15142b28b610e8e15345ae413183e2199401a8457017a04c491a81030cfa073c5b18b5f0ae619542ef88890aa107c60418017160607d4226801716622e4c5c582ab01a61d245ab41e990d632820d8c105077e00d44358b68820b00d4036c01710d62e7a01ac017006a04141b58b3108222cd201ac06d006a0414332871f0aca05865c784ad16f101b601a810506d6104201ac0171742041403689ad0e82005ca29923b0de21fac58d845b0ce20dac0e99233250e0b34406903316ae11e401a410580da041443c8ba2820b04140b0419f88b60e820b0c06d02a3005c095c879173d048e00b8ba081f3005c598406d824601b4091844d0556074ca29923b250e50ac07c907514d9048e5b58083020b0dac071d2872466514c91d86f10ce2074c341943728c6510c406823325e638243954083802e2d9a036c017077e2e8202cc49b0126) (ReplayFast.packedGroup 6 0xbcc06e89b305ee00ac01385bb22160ccc25984a521fa24e418880e904be43d2285ca6902210906437812282230264041811102a20bbc12081648223026404188790222059221ec0990f4e020c437833990f2087204cc30d087a02649df8339080e04143f993bf102621ac01389b301f20da423383511cfa0bbc37f890b275a245c5584099887a101c04c81228907155c4c28323092216d204cc7a1089e0d2c04c443d88e210f47168122887b11c450f830d10d6009c2a08315277e204c4d980f90d1621140e68105087a492c9d68369028614f221ec1050fe60c3443580270a820c5434589b3109611c4177810707ea16541ef834f0cce12644c98a6b100e1e74731405980b2264a216c2f70b760c52204c9db05ed084e33292e5246a31fc0328212868319fc17b4327a75a01ac606430f88b21da41a689af148618cc33487f8843b048c0ffc1ff004e087474382ee85131024989421d83fe0bbc088c327004e04444d786690646290c3f5830d01060da410e81970a160c94082421d88b24efc5cc88f3068104460a08369004e044419192ef020a0d5c18a8083061a10ec0e684610d2216d440a8757064226cc187843d01f206c406284830e76201c6e8821c82230c340418369004e0a243f58741085a0c94082811119be142a216c741061a065c479868b0b6a10b416f810485130c54041830d06d230dc06284830dee0a24082442d88aa0e34a12842c851305042058fed106220cc7f48fe70e4e0a220ffc02703fe148c09183210483020c1e7830d030a15641b483eb09fa30349d68225020a103c12045238a46048a293ce4f0dfd148e01381ff089e0c84238838986a2125a0ffc02703fe1694091437183f606140b686d883ff0da409181ff004d09060c281db020e22c20ffc14708d20904041818506e211a40fd838901f2142c082840f06ae10dc07e8e4303fd142e977838d064604c42da4241830a07ec1c489cb048216d40be881314e60b8c97783228a0b052c49b450381360e8a0b7c16f285913de1fa8b4689df430408388a487ff0f6424c438193660e02092c3ff024913660a4814b192512d609d83a309ed127610a85ee89070d3c054830c889b2d8c1108ae4886b02a458b443390de2d7a210c71d1441106e34f85c687c341dc35243df901604ec03e932521190f4e8e884c71e8d0c9e193812a819f164c067437587fa3b721b3c8790d690d8e31a937a85cb061c86842c7858e132c3c84189a16e062483542cf859e088410a8ca085c3475c8f0850b1fd50b5e4358026858f1e4426084cd1ea103d643c80f4857b034c4cb885a844718dc9f641eb87ea3ad20f1c68509060f4c2b4410b87be23b207ac86f1969009e0858ba301ea2c141b183cf15d611fc26f8b4703c616dc35e8b69004e2e5424882df0442088a0f1c5b506c6042c5d1866301ea2c1434281d503c62da499a83d32726120c4fb83750ad1078e2da810b174603d458281e3159e07ac21d82bd004e2e5407a8b0504421a4c55141e386c618240f142bd81ea2c141b183ed07ee088e5ac88b5159d009e01381e386c6042c5d1866301ea267c582402786c603d458286850c1e180456785b50446078c0a1814b004e2d62111c36301ea2c140858ba30c021af45b4860f159e08844788aea83c70d8c3078acf01ea2c140858ba30c021af45b483f70b6a176434281e316b211dc4e78aeb10ca137c4098b4703f312d430f827083c7042c5d180f5160a078c0f5c3cf15d5078e1b1860f159e03d4582810b1746180435e8b6907ee198c6f492ef163a078c5a3410b85ae3abc5a387f302162b3c07a8b05023e2bac08384470cba0d8c99a85e300d6050c425868503f22d6437f890b1226243c48b889313924b6450287fd03d6213c3888813013e2a342338b3306261ac458e873f058e198435285cb06fa4acc5fd41f99d5e2d1c3f9810b159e03d4582811f15d6041c2388363266a212c50283c909321254189844b163a16541f08b82827b0f2c2da410b81ea2c14238810b27062d1a085c36301ea2c1445a8b590a6e16d408f8aeb05be12dc5ca40f586c603d4170810b159e0d8c07a81f9057a2e8c11186610cbe2e0c09e8b94857b0b9407a4223844616d40858acf06c61a0c352861316ee12b45c6422382162b3c1b186810c121a940fc83630cbe03d40858acf043e2e8c5ca8661170604f66338e95163903d611185b516d2042c56781f906d607ec1b1812b15d64c2c4378ba3130a03d409e422386c61a0c5b4810b159e07e40fd803515d64c2c437849117462e54331841a8217042c5d182d7044616d40a4867d03f20d8c1df8a0515d6204c10a85ed05e9088e1b1822316d20af4170c3bf15d50af64c28b59028e11a41118b6902162e8c0fc8363042a19741c588131409088e085849c840707fc07e410b830a07e41b5836305ca2da410d83f105c20af4101840f0c02042c11142bd85c22d640a381f906ae0d9c1728b6907e2086c2328437030a073c0fd85b502fa49b41cb84211c4e235422c82bd16390b860fc836705ca2da41f8821b08ca261475a85b484070d8c33190308217116c0fc82e516d20fc410d8465086e0d8c1708b95021617dc25183a1089a2ccc5ac820301fa0d5c31481fe85c3116c21085b506c618041728b69043607e425183a10db61ebc2fc8b3316b2151407e82e1282d))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6c105886b004e203c2f8822481470b6c04c887108e21a2499c80a3026209f2051c09910e211c43449339014604c62e58a048147026407c887108e21a24051933881330b6c03d80988223041c0f540998262026407c8adf02221ff45bc41119d5e2cea04cc2db00f6026457c8b7916de0b6c0888aa105ad044609888c7247e19fc9718b4d218204442928cea813304c408888c705b64cd407c8a05013205d42e580a38d5215a42f880a282eb281440992db01fa082c2f185450f02032c99a81430b6a17b46dc8b6e81334b6c3c08a051026178c065933502861a14330827d0e3e17642e585450b6a36e469584490a4a0262098c0fd1585044609888cb118a0b6c088807b02e9044609881111196231416d80fd01f22b7c32e886b182a35f41fa85ed136217bc0a19335194905d616d80fd01f22b7c60b8d7f0bda26c40a18149266a329a098c2db01f22b7c21f88cb121e03f44c28b4d06ae0fa41e6817502621bfc1c18c0f020618042bd92a482630b6c07c8adf079a04c20bacb4d01fa03e456f80170dfe04c63f587f301220f2c6bc411185b605d41e580fd0b6a2b0c07c8adf020e0444098843f1196223c48788c505b61fcc1fa85ed070a06b4502823d00e6204c421871706a21004153417585b60dac07e80f9027605d4088884b10161fcc836411185b60dac46588c501fa03e40cb81750276044440586cb20d904461b580fd01f204ec16d81750b7e024422789bf252a198c3b0875528c6203400b80790fbe0fd4088861912be03147cb88291f1d044616d844f0b7e198c3aa807901fa4a5400b89bf0ade1764088419782621a3c0cb4111835206b40a1807301fa4a5400b80f912be0314088419785b6197c07c8adf11962314463923f01fa305c08383f5032e1a1499a8daf0d49065e16d8ca71542065a098c1b1169a0d5c07c8adf087e0dac465890f05b603f41f483cd03ce05d40988d7883cf06c45a682db1196243c46288c7122e03f407c8adf0cbe079c00b81070dfe28f43f580911afe18042bd85ac83cf4a542b1880f25a6329c5298d7e83632d3416d88cb121e231c48b80fd01f22b7c1e687f30dfe005c6078563101e4b4c5df8a530b6903f69ff80fd0a6e21c416d8609043e0f2c40586cb036103f616d81e7116a21c42018499272e03f41b58e87218a281496d880b0d96207488a883d22761ca41a28a3e83cf03f474382db169a431403d80f915be16d416f8d7710d635e20d8d137107e103488a40fda7fe2cea07cc01b16ba0efc16d401b90f22ddc00d933705b5006e24082db01f22b7c12d801707ee079c0138b2700362be411681b1167610dc07e8397169a09264c285b48363120416d80f915be096c013801b15f206c44378b790c8a13541158b710b6a29245a6422d83ce2c9c16d8027065a2c444df90be81f342fc0f38b2708c60b6c0138b6d03b606c42408663137e2c4407c832d06c21cec1f9885908aa2cea112c95f007508761fb822c83ff1a0c2fd41e785b62a840f141b190e20b6c24081b10e26078c99b801a83c721e401341b185b621c4479848104b616d456f90bf116a2d3423f84df096e2cec16f8b70832f343c8608d7481e303c400d41758206175419e416d82960fac2f0413195660242090caab15f504467c38ed9031a3e12082cb6319822ce207ccadf16ba2c445b68135164d037631e86a4818f1444286908e8147257c317409d89e6148204cc471101e1a140ea86611a861a5a036c68503aa198c99a86bd154e16fc12486a7083614640f1405984360884569401d82da004e00e806d013a21ac051809900da01641868123043a1a1c009834f085a38bc036401d861a007402c806d0132028c717831506d204141e6832306ae0c8423481cd018e048c422886b004e272c17b80f91d064302063c66905b9028e4c2809980da11cc02c801d06420c3404c83e3014604141f483690d560c540638123090619bc013840907b1031e1fa82ef07d20da421f81cd108a21ac013812105ee03e4860846b0552235445588c906de345a051c3e300da11cc50f409980da16d402c801d0132041405192ef0646149409840a380da048c435809d8602009a04cc5b500b20074190830d0132048c32e886b004e027415f82ee813b0c842da882f06d2027409080f8813b0bdc09187f30cba16d4248832306d60c841b690c1014623541a788c9063212b416d409980b20c3400e832100da113c41783690556093c4e182ee80db0164186808300da16d443c886f02ca009c10e84150aae0414248832280db020c4c28165109621e40ff4059803a065c36c80590246103437c4059803a1b640cb840d09320d44036401d813210f4088801d013a156200ec0c7062a044421e8059003a0e0202cc0f90132020c02c8331004e031c18a8c0d02ca08941358b9926960c3a02cc099010603e423180c7062a044423b830d087605042468933126a2554464868b181a059406e80cb004e06c419181750b6a0bdc33d8891069e1dcc02c41b18876195c46f8e1903ce0bbc08281030f1903760b28b990aae041470c8322818f044423b843d01320504041830d0576142c177855928ca16d42f6910f0c2e186c06e80f90362118c87e836106a6201c063834e81bb044404c850b28ca05042ac843d05de16d42f6910f0c3612fc30b858901060c349d68c0d074a) (q (ReplayFast.packedGroup 6 0x48714287819a03bc3da915a80c3454c077883d22b500066088fb90002018403192f5217a451c28082990506005c839836f22a505e60c690e482af4554077830f22b50506077882722b503be0bc8f1f09ce03bc06682f722a903be0a081791e3e139c34f90e501de0a1c14d9153093212240ab8c0706ce106c415916282af05e478f829b22a643942738156850f03bc0a090e502f23c7c27385630536005c8a98157831e066c85e86cf20e503be0a090e502f23c7c27381c10c1e18248a984990912455407785b502ca357404185631aa503be0bc8f1f22aa06f483981b7217a03bc0e09153030a139c14391471306055c477916325721c34359924722c105060bc8f1f0536454c24c814086df066c872417982f20334270831122a905e602b832122aa00cc009861302f21ab43849147050a454c1d683731282228c1b78076875b140400b836f834243920bcc32100261c940bc91550066015c1d6836f088a252a1d6c0330642015c299915f08860eb41b98941088b228c13943ad8dc21b948ae91610e5e0eb412882268887152c0134337a5320dca0bcd1550f3605e419b915d0e0227a219bc79b064205e48ae87bf22be14cc19b93190f5510f62408ae104b6005c10d8afa8873004c43c8027137e0f6221bc4b7057d044610a8110885b19ec46943cf879e2cd21f3c3cb16f90f3e5968ad716520f9c58443a195fe2c1c57d8ad307ce2bba100cb2d15ae2bc455d8b2b166a19541004397888e111456a432f88720e5a18bc1ed062d0b9e341801284f702a43a3851684a31f743b74117802609442da827b16be09ac58782e71b8a128c1d0811715ee2c945a58027065e2d82173c27b16be004c12885b5085a116c22a885115ba2ce4390809f26e205945b0427b84a216d413d845b08aa116456e8b390a262c3a13dc01304a216d413d84a3074211fc5928b4b15ee27543a44251802626145a582e715ba038c16383cf07522b040138af708fa051c592830916be09445b043098a0e004a173c013130a2d2c331868305ce09ac58784430d4a30b428f8ac105b22bda173c013130a10b4331868316be0b9c9df8af70d4a004c3048607002e048c0418109042a442c6d5906685cf004c4c28b4b085a198c2c487dd0612071442c880108b22ce41738b0e86131f7440d80130952198c34183090c8e1714352442d8026198c3418853054e514c42b8b3915ba107c22c8865161e10b42da89850a762d2c1738b5e885b004c331885708b22c3c341841f10ca514c56e82a71672214c39082df01522d2c3bf8b5e8557112c15542bfa75a03249df8c0d057e16aa20dcd9524fd105605c80128813164450143f19686219a1f4c3e922660c3488e43e986460c3c88d40eb985a18d407543e1a03e0c3480d43d990de2e121e9c021010609061208afe878b0f1410b902e878b09043f88aec877b0c6418791fa875f46141869172872b1aa400940dd8c6e03721c5d1bb061a47121c2c32323710e0e12d8012870321bc59a437b897e1c6a1a1c4bf06850cde25f833686e712fc2534371897e12ea1b7c4bf0971006e2a7801a86db151c00d43698be6006a1b0c4d700350d3e2f5801a868317a400d433d8bba006a19cc4d300350cb6268801a8647133c00d4321899a006a18cc4cb00350c56264801a8623131c00d430f898a006a186c4c300350bde260801a85df12c400d42dd895e006a051c21b01450876110821c83ff0d340ff416d844205b216dc73b07790af633f82bc85b308543ba404d8cfe01320bcc03302f10b5616a8a46858f1354071d44101c50ac61a682b08237006408d42bf8b9a1f8a153c49b002509f626f8012818f42740638f8c84f318341b192a4826f006409b427180462042059c0b3160d097e2fa801a849f08540838469028e093c30f8622849f0fd42938271104a0e2a0e2c859038a214a120cae5042e2d8a10ccb61042e2b8a08ac219022908f62af801284671a041f0422d8ca60dca112c6a30da1080e1fb8b6483e7074c0ea805980b22bdc10a8adc83e3066c0c7906082f7019c620932b02f507ae38c801a824b049400d41e78aaa006a0d8cca1029235aa0d6c50d078906a62bf85b2832f198c0094175932a006a0b7c01b098a43220b2c4ad003505462f689b082631a14009412f8c0e004a00ec5e3003904ae5279300824b0f4c26084cd1e89048e497893e823f0b847f185091fc903f627582c7003503e61d7801a8107128400d4013823e03f409282ef003a050404180fd023e0d7c009845303a6352423c812b025e040c1ca80f9064215742328eb510de16d40918671250e367c1bd82d9047207ca07cc013079e03e2097c01d010604bc009412b803a020c009812b025f50ac120412b802604ac09183cf0256048c00980fd025e040c08f847903a6114c6a482ef003a050404183210aba119475a92870b6a025440f816e825700740f84125824a004a08fc0f9002619c41b480fd0256047c92a92ef141e0c8417783230b6a0dc4524412b81fa004c338812b24aa0bba095c01306d219c409583cf064104ae041846101fa004c10d864510920c8c0818341046503f600e808301f2212c19c801d0106054407c801d002604ac11540f9803a0592051c35708ca0fc421b8202803b007413c8012813317f400dc01b16ba0b6c04c887100da028c07e80f916f2) (ReplayFast.packedGroup 6 0xdac7f98575264903361428297233e46848a582c500261ecc426900b19ce43dc05dc2e9091635ca023c7250622011a015c0010e4600aa02ac7a90e05011e00d828505361c8c392830d008e0334798856d00020a6c37782851e3a1bac79982c50dda3cd400d82970e461a7c7868d950f6621342458ce705d235ca023c93911c202ec00d800105361bbc37586ed0e4a1ae436b805502f200fc18d824727ce12ac7b3836b1dd616240df88bf027639e402381c50c32187433280290d3a075a0bcc9d105363c9c78592ff09161ecc1a340cd8e4a1c8c37686eb0dde0a6c00080cd00c603a40f092dd05e628fc794800105361bac3918a3f1ee60b1418d88e5134e01543d981ba819b018c2608f75007e05e44b940bb80020a1414d86ef0dd61bb43918725019a00f405d84c11e6a3dd44b9806302f3238407481e125ba0bcc51f8f78819b3bcc7788efd00c600fc4b988e101d2078496e82f3147e3bfa05dc599007a0004142829b0dde1c8c36b8055095624e44a080e9111a01d478e806303c24b741798a3f1e510156392801b0e464b3200dc001050a0a6c00d86ef0dd61c8c39280cd054e01c44b988e101d20152038c4c523ed015602a87250e46006c000828500e20c448cd40719172014c18891f880ab3d3479784c900a707841798a3e80571ecc0134001852e0a6c00d87250002131c8db4001852e000414d872502f10006377829700020a1414d86eb0dda1c8c39286b70d761b5c009869f0d3a365412282cb00aa0bcc01584cb00a60ab491c86b11332024c18e842508ae15a413286470a0202ec2e28821074a101416a82b5099e12d430c82290b12097202ac7250e460a6c14b828500261a7c6ca82450d3a28fc433842b0c8e1cac36284a080570bcc16587250e460a6c14b828500261a7c6ca82450d3a1bbc00086ed044e11f424185010056015420286091355015634e869f0d6e1aec36b8071071e4d14114926b03a6191c2e288210c320e942c485a304ba3cdc8df919100aa420212ec03f04b901c634e869f0a3e4bac1e48412805711f417986ef052e0004142829b0dda1c9435b86bb0dae303423a831f071e217421882b300e208a432385c510420e9420286190b12168c2bf9235005200ac267825d895624e44a080e9111a0974123919706fe41fa267cf3721fe43240c6830489071c94391856885971c94391829b052e0a14009869f1b2a0914375852a848b1bbc37586ed0d7207145048001048a46f48df8fd7109a0b2c58f4245848a2384074848306223cfc7968cd903c2339c179879f147e3d02241c0010622120a122c00106223cfc1228ee082f305e41c544cd85ae069e0d38026899711d402944c986223cbc98f8f5e898f0c4479c44c586223d72261c3111e2513061888f2a897b0c84788401b8dd61bb43928013201612f400d84bf90d62e3a25ec723004d105e4378d6685eb0bdc1908f52834f21e45b541518cfe069a088c215029219f42f68111020e0fd40a882f5082e230c4118e7a865f0fdc19744bb9e120c4486b44b9a1aa0c4478341ad835a3d8418891fa896748b441e91ee89633c64188911e86c30d847b3830d1ea50d86188832d24010b861869206854f033425e803f1e9906b60d683211ea906b61b082a6823f0b840d6811e87e30fc443242f990d60be41a88026895f434c0c791d2894f129c18c82f722390c5e1af8561062d12b6885830f222112a63328012883b073c20e43b1a3be0c3c8e8427b8cb61c1c1d8827a894f446418791288927005c0099337092512960be897d08e21a144c944938926004a112c6a3044a2f621eec6830cc211fc06493bf0e2213e498483dc8947005c99b826b1c5e0d5202ac37f00a912862e289aa89371884013448d87da123205ec017017a0c12241cee105963cfa1c5cf3b062246e21c2c38b061e0e1223ac41f280d116e2b280128097012c560445988ea0ab46cb444f868216d2222c445209a0c3c82b4445861a0c8c8274443861a3c4220dc41b1ffa0c347f8441b86460c3c7f743ada0b60c3c828437b806a16d21b9c2f71ead0d9e8fe83111ec5071604b81c4866f0cdc1b342a785ee3d820c8c191054d0dc629f878b0d890dbe4d5927e86cf3c441878f1684d3089c13480d08687448c187913a850f05941438d5c866f0ce4188911c841314c49468208850f020c6a941c58a3613fa0bcc29b02830cb41868f36800300048ac81791e3e0cb40bc8f1f000245640e281791e3e050400b8001047a13a20bcc15702f109de10c8afc82af09dc272815684ef00048ac830d22a909ce2b18012838b068c872414180024564196814122a905e6000839482af000474b4141800245640a0882922c50506000807309da1c3427480130aca00cc02b818522b21c9426d807722c2226444f87dd260a25ec02f814106e20d0c380858922be28c439786630389050600091590b6e16f441090bd080a0f5474d400182ae0004077c613002500060a080ef22b6055c00084e31e3e455402b827700661b7437e85d91cb23974139889b11324a6498284dd06e61eac1b8865309e619ec2b9892712e205e42e1427780661b7413b80171136140419b4001800203bc07e406181ce03940359334800301840ab80130c0e184c06680ef22b6035c8aa80650dba1bf414385a706f63ee44ce899b01264a640748283228e))) (q (ReplayFast.packedGroup 6 0x54455c825b15aa04a458682df102a0d5c58b8757096e2bba0a8c86f163e004c0a8819d0a0a067c586419d82a2004c48e88db24da2bbc07881e282a317b41f98ad5025208845868815029607e201ac013006a049e03d8b1e806b049c55c803515aa004c4358027218a4c4c58b840305be2c32093c1510026065458f886b004e0efc5028aa115aa204c5848127161a1bfc9fe87ba832b01ec009415180261fac3f98091163d049e1fa85ed002601ec5028b1f0cba12740938aee82532b5400983f302522ae42f681070442271c577818110261a4c0fc4129802622d4577821710de124458f8b170aae078a093d3350792038698982d681a7182407540b796a2034c59140a3869e097c2da86810796049c572409f970a2bb40548b1e8043008404ecaa10025008622d80130ac61a0c010809f0cca0efc0fa8017013a278c5b08b2b014608ac0e740a396f6005c0fd8b51028e02dc71380a3167e19145c38083216102de0e9817d0b96171c43088650676274a050c0670389027601080a108ca02740a890c10726067204ec0a1013e004c22d809d02ca16d41638380813b028404f80130ac6116c04e8207058e0f6204ec0d311ae246c05081850026027c1df80210d06116c2a2809d13b205943c088130b6a1b14163812310de2d6c0a38195039502860c2867f0026027c1df866500421a0c2b1845b0a8a250c5928b5f11aa235c23584f3013a253c462878102ca219c36285b5083e2d2c163814702462dac04c8a990cb206ac08183110dcd027e01080130ac6116c05080b7002e04a404f894315ba038446a89bf11922dac0b283d10b6a0f2c5b1419d8b6a2614591413590de2e5a094c0a1016e004c2b1801700422dec5b08ae308ca10ec09488d51192258c4df81ce825314e42da898507962d4416c8b86816f028401081fb0026039c22d8135013e2d8406981650b6a18241f0409f826a004c34180b70f0221843628867083e158c01080a10852117c0ce8129137e116c4378b8f15da430446a88c9069a19dc0b2809f0b6a0ac422080aa826b004c34180b70f0221843628867083e158c01080a10852117c0ce8129137e0aca094c0a10042004c2b1854501c204a456b8b2b12b62c2432d84f3242209ec4668b3512a2198c45440e192864f5c0704129804204a45718ad515b60fb40f24129804204d40948b150fb22e3a094c129040321bc58f41358042004c22d86630e82216403c873b103604d42da8165162906765bd8b5f16522b845a790c10876235491f88c9126606747df848c833b2d7c4df834d170a2114137809f05620bb49338759167a0a340ce85b4839f21bc5c740b78a8a004c2b18021016e02841008219018a073c01d8fb08433004c4df821905670e045924219802626fc2a285630042080404e93ca84032dec5af8b291446029621c8b1281433a1c0508013140a204c96d878100f600842b181fb0a8a005c05285b5040211ac1718218814b1514009856300424b6c3c08017014211cc1a8807b130a48f4052421996fa02745c340a5816e0294522809d165a2c841e68b22814311cc1a8923d13460282052cb7b167a2ca42778b8481431514009856300424b6c3c080b70cbe1e2c3c78351140a01ec341803b14be10fc0e78b7b165227cc5c28b130a4211ac15488450cba0ed405080a509e213d420e802d0fc208dc1ad83590b6a1b5c1c341cf92b602a404e8b14816f2b8456b809d15c50086009856308b602dc01092db00f6268c3c081cf079643142da8017042a059457141cf8ac6116c2a281cf042a3a1c00b41cf95c22b5c57185c915da2b5457280830ca619fc27987470615008605b81fb0026158c11690c50482039c22d80210432086c0e7808305664c9415a42b388b6198c6168206845b016400b421b8432034c56b82171649073e05b81cf042e086c1c682cc843702dc10c845b040d073e22d80b70432073c103c1650b69073e05b8add042a2b0422d80130ac607ec01082410106039c3048369209902de0fd801301ce158c0e7845b0a8a19944f183bf03ea176400b821b16be2d84592867f01a613cc23582b308a6191442481f716c6040c04f80830ca614541168dfd129a235436982070b6a051c05b42b380260efc2b18b5f16c213cc59280d303ea005c0fd80e708b615142088b3916d60acc5b180830fee0ad640590508567034c34183cb0b6a0ca40a48b4b0c620af2153cf4904db0c3c0eb425da16e0c3c85840f1a66e03c2089c11304da00e2122c30f095d090e3099337002d08a6243824309120c4478740d98892101c5fb824b24a6036403a41e1877e004a038c2f500e1075e7a2833923a904660428118838b197c0458a4f0c0216ba0ddc70b02a505e638587c502a7000439440cd819a0c8c17040cda4020c3c90f40bb9dea0c44844407586961fba02ac4c3223100060098723004e21ac37586ed20161c8c00081a680630cb4221402b806200aa029c1b700464fea023c03f095500c6196830d1ea900ae90283111ed50006000872325b6388451f401b8cbe004a000c013008e000414b829b0dde1bac37687230036402c7908f551ea60b143d9884d19ce02ec788401b8e4a1c8c37686eb0dde000400d8047019a018c80586d7065a00ac8ba920102a600c434e911f09160154906807511c203a40294075800a01d412393e7212a) (q (ReplayFast.packedGroup 6 0x71202cc05906090f36385870d06150cc61988af0879708042728394872f0c8c850430d872e478c18691d4872f0c3c1cb43a984020ea41ca4307a34a48841839056877f0aa4405428180f60904041828087530c7c0f285688503202c1b49325240905ce02f817305010e4e288807a862b0e4c18a830d23e90e9e848830f21410c8e186832321250e5e19191d2819f033c41f8100864b321457f8c9b19220c94617439386460712151c25300020a8a0ecc1e503b249ca1c7c07b004e152c5b0438d804e21cc0d341e983d2328a1c5c6f112290e262bd835a86d30da412041c5838a47cc18c91fe838b0bdc187921280270714009419f833e004a051c0a300250e1e862801281e303c400941198232004a1c0d29b00250dfe80580128143028400942438486004a134c269002507d60fa801281d703ac0094371a5fa004a1b1c37100250d6e6f8801286b3129400943479b06004a19fc50f002501860308012867b0f74009427984f2004a11ac235002505ee0bd801281bb037400942338466004a0ffc1ff00250cee25a80128427084c009406d80da004a111c22300250cb61d4801286530d8c00943038606004a18fcc2d00250c761f28012844f089c009431b906e004a046c08d00250c2e395801285f327dc00942f59976004a163c2c700250bb61d3801281ef03dc00942e99b66004a132c26500250346068801285c7267c00942e1940a004a01dc03b00250b7e97c801285ab175400942cba66a004a048c091002506060c080128593506c00942c5a882004a160d43700250af62df801285731c7c00942b5937e004a159c2c100250ab616480128187030c00942a98c16004a13dd2e5002509be969801284b74e7c009424fa6e2004a124d375002508ae9bb8012843f4b6c009421d8d02004a10cc69d0025085e30080128417183c00942098c1a004a100c609002507ee353801283ef1a9400941e78d3e004a0f2c6610025077e009868308fa01420edc56f0025073e8ab8012815302a456e41cda64a159a0e5c4a3002505c6105801281630cfc0098457055a02c433281f702e211f418f4127824e01ea07cc4ed01f100c60188f150622446a0a0c1410715064e1cf81df032505b638e856a829b201412840cfa3b247ac8f480cf2119049e0f380268223020c03d40e1880a000407040d381a6004a080d205061e488a071d0e10025038605c81010e5102e6000927e816f0b5c053c1db00f60d4474380a7016e11c42f8923d01b601f49928594816f3a1c053801703b602dc10a89a3074102de0098aa101ce02dc57a8aff079a0c0457940b780262a84223830103b601f4992880b0276403405c824f016d02e659b82d91681029e009865f00f6004c34186a7014b076c00992db134600ec05480da80f7004c0538b5f00f62e140528b3d10d60be4013816d169d029e0528b3d014e11e413e83d8814f2d3c0b681e2814b029c57d801301722d7c05282170879029605c8b5f014e2bec00980e115c202945a7847907520f62070c0e116fa12441e685b5130a2d3a070c0b916be21bc5c280e1004e05b42ab8b4e81c302e443c8b5e817302e400b81e115c2029c57d824f169e10fc08882488173004c05c90c516f902e605c8b4f272e100c0708b848173038c5c280b905ad038e009821f03ea16d416f8ae0814f004c0718b5f00da2e1405382d681c7029c0f140a587b2004c1d480e308fa005c594812707d649b491f8933029a02920b6c0a715f60084009816d286e2e120b6c433017311cc05c933b162502e600983bf15c20d4403d847315422ca40538afb08d6008434182a926260f8c5c2865d088e211400986a70d5248f432f85d9167a2df49928542814f004c5508b2908fe4efc078881315c207340e78b4f014e2d7c03683510be24cd45c28499247a2c4c0a1884507c614bc59e40a780262a8459481cf169e119c0788ae1014e005c05c85b503960f9a05cc01301e22b8421d81cf169e029c00b80b902da2df20e7c01301e22b840538017277e2a845948985038a16d45af80b908c62df40e5c21d08723efa0e2c35114b64cd205cc0130d0603dc0b28b7a814f029c5af8013033e0f62053c013033e029c589847f27860dec57088b5169e16d422593ff255212dc59e83e305722df2053c01308fe4f0c1bd8ae1116a2d3c2da80a716be4ffc25b8b3d05be2df2053cb85014e21cc01340a7802622d45a7846109020aec9d6814308fe4ca406593c30b6a1a1455093bf017243148a88b2910262dec4338b7d055219ec3c0833d014d067e331868503aa10da083c13d16be1fcc1738013020e2b7433280f115ee008435341078cb221141738013039a041c5b084f3085a2d8c07b8164827b4cdc00940db81b62c3c10080db161e00d42da813d15aa04a458b8151157208841dc8985161a051c1e68aef033a2c2a0a8c21f002504f606d8b0f002600d4093c5b5058e078a06dc013024e00d42da8473002604f458b86550fe221ac01383bf130a0d4456a8397161a036c989923d16260f8c585835704121d14489890f126227244278511081a167c55c413d802600d409e41298796004a01ac129161e00d45858449002601ec2398b1f10d60e24013405180020142094c20102520544585419d88fe09f20a8c4550026198c43c80270e8228bc5778021286d04a6240801307e6) (ReplayFast.packedGroup 6 0xd622d87d700760d4417380f7005600d40c083fd07924eb4405822d00a900d61a683e3025e0d4419585b505ce03dc01584190069038e4be8a4a806b005c116802f006a0cbc46c402f96962b745b58b63088e2962015c415005e00aa066d0ff061e440a015c0e3005602363e287cb011a065c1b3408d8f8a0324010882d011900c61758030811b1f140648021043e2bda015c02b0b6a038c046809d01ce1114010802b06f62b4c13982a9016601ec43780a515ed0236071827300f604c417c8a6901f200ac9df80c9181a0e1c3e0808d20560584066841b0a220d0497340eb80f602a60548b0e81c700bc1ca403187b6036a015c201043a0be40888031101600ac20a820107d223cc144802b01c609cc0888201082a0b141b483d323fe20f420591d2806300c401580cf840203e2018c02b040210542db818501d606bc0da830d106a033a015c0e304e6044420a8201043a07d401580eb05f208cc0b181af036a28c4989802115fe10240bc82808057080420a80e30f96002c0fa87cf0222087417c831f028200c4119863514622594015884d1d0e0f14651411184020e24096801b0af616b410e811112061a441e1411184021054055c38906e21b3c07c409796d61d1c5874055a64a01ec0e6912f0a1a3eca01dc45b072900be09e803b005e015474382010b6a0dec077820b01fa08640f383d9010f075415f40559d0e0804077802f00760dec10585b500aa021c09281b9275a0f62043c0ef040216d4017837b015a03241ec4055832e0b0405687cb06cd00be01d80ef066e015410c87c525b203bc01d833700aa1f3c3e28273030a025c0df836d010e3c4487f9121005e217c14290f6810f03bc01d820b066e01543e282730192021a02ac2bd00a9025e077803b066e082c1008097033e03240568124812f16d415e8337010e446488587cf004205941148c9c810f0af42618021022100ee100837b01de082c0e081bd262616d4149821903ce09cc01d8021041a0c2c43386c515fe109c20f83d9010e2164815839d040a0c940419122810f09cc98987cb0f9a12b441e911d080a0a1a01dc2930f921f0413980ef015a021c100820b03824c4c0de837b00420274106803b015609941588a07056a039c48a8304807709cc090803a810f0804149820b04e6079c10c81c1262606dc1bd80ef011a03147238087012e4fbc15a834d0f4a191c2c387df0fce1d7c14b80ad00420274182c205075a0bde059886f15ed0a5e149821903ce09cc100837b018a0d343d28087012e191c723820b18262182149c29305820704989820106f603bc105813d041a0c1413b84a7052e20ac41a801514620bdc8914293858208040e085b5037a0dec077820b041a0f9c149931302ca09dc992912e85270e7c149832087cf4c4c2da816504ee4434253882b14620052190c071106a0ef20d6c41f04c9049607e8125106a20ac00081ad122a0c820c8c19107010f762e084b906720c3c78243cd8926018a0c4c33903110ede725830f1c890ec625683eb0762018a110cb6104422b8a050c10901410ece1db8d4d028e32ca1d8c18b04b90a9e866830f21a10666845830f211102ee19b80bb0332066c1534373841e084423d8dca86c3126413f836086db419c1888eee86c31f9473b40bb81760cdc0d08efb061e3bda18cc5df05ae2e5a16fc20905bd0286050836c85f70b9c1f8407180e20ec215ec2f7097901c617b8070852f0bdc885417985260e7a038c31923a9002e03882fb00160d840f384b102f208042da815304e61f143e7829709160d9c0fa8165171e2d8457193130806029a14bc311237905e60bc8152831b2b0415e8ad082f30d84258800b04e6005c0c684bb052e00040bc42978f8a18642e5830a82f31f1410f82170b6a09cc00b87cf043205e4116923b0c8a041c1b1840f076505e63e280c882a70f340a94063802e09cc1aa400b86c20bec0318179052e002a0bccf3f004e1ea40dd8f7280c7018c0f38273002e0c7c1058f530b6a01ec0b28083170d018e1b98f6d07ba05e47b982971e7e1ea478c848b050a3ccc031870287bb05e41b98f6d04323d2c00593130d8a24ba005cf4b017220ac005417986e605e47b643738e2e0bea1b3c1cf10b104460888afe85f70bec90383391ea50bee187841c83fb0c3c14a883d2111028618c82f7212500960fe80a1002a0c3c0c2802523b6063c0cd8366804b0a54141828f2382468c8bb87b709161b7c2e99053265e01047fa802527cd07f6050830f06723d5a050c0a11ee20c4490540a1813248940c2920b05ee0f7410c801503fa437c03386cf18fe42a413d9005033607748f68295239a122c56e84070802028403e41fd8132489400a8143030e063c85491ed1cfe0a541418065239a46b482e93ef05f6122c0fe8af115ee11d47194367a1b21b3c84c41f38856109424a81f280bf1c2c39783e700bd0c861b3832106e510761888f6c87d70fac83541418282122c0184411861e4082202c489090e440a1f6c337091605d21f5c30f20cd0f9632183e487cf0c2c11382fe87cb16844e043e18afe1862083cb6b020e2ce21dec3bd05ee0c64904436d86da426a06ac27b0a0603521dec3bd242d0f7690c830f23f90f660b2827685fb097c041919d05fa480a1e8d0d3061e436a1b6c30f211d0c561fb8b62860b0db403d41c5862a)))) (q (q (ReplayFast.packedGroup 6 0x1dec02d80d91e460d2c09f8dbb14f90186100804d00560f2c0e3815d039208d40a8806100b6112c06c824d00e901860308635063d01860a8804d0402076c5188201005608d40a893ff05b64c948f7883f24510136067808900560ea201ac23d04f1004e0388061009a00840158013043e065430c8a2d06020004039880b006a0ef2039c02100c2013401580710026186410f8a2d03c20c04000813b1a6a2fa40508c4a80e301841808b3f00c20b84409802100360b24015826f092607841ae804d041216d42ec83f500e201cc0fc8c31105e313a038c2e700420d8c200800100e101ce26c8caa80c34f2c02ac0210581013601083948077008401340398ad20086010879d004211fc0108055011a116c04c8021026208444a3803b03ce09cc0158017007201ec03981d500161f4c39a86470b8e0f942da861907da0dfc2d1809704ea041a01dc099004209cc1a88499003a11c401d84970e6a0ddc04d84230e62013403040998072023403980f880db12a4035829901aa26f201cc02101e200e2024c21300861b3c99793ee807300e43ce80208073116c0158273009201b42da808d00720262051c131265e022c107801902f5026600b83e902ca0882036c08d00720124036408780360d1a036c02128ca00ac139801708b61e6c07c80ab070a0fa4060807b0132106c091844d061a020c147828322e247fc01881ef0f820bf201cc021181a008401c80558f82032201cc1e7004204c422d81d500aa191c036802b00ba00e40438ed702aa037c2e383e504a9021e22d804900aa01b401581e7004204c40ea864704e6005c079800b010e085c2d0833702ea16d41bf807b0916025c0838a6504ad021e098808680db116c0f38021026207543238273015a1f2c015805d02621c74000806d08421ce415b896e80bb160402e406d826207540158ed702e6171c02ec57d0c3101560108c0d0136292a024c021026209cc22d8499003a11c424b8423009200ec04d87351326517c026d3e3050a1f4a024c07b08e248f42f880c500da126409881d50056005c0fb80dd00360cec03e80490536154c99283230201012677c8ed904be10d4051403b804211c4165813103aa00ac0f385c71c52104a01cc58307c1008604e8039004200ec0f08af6807700844168afd0072116c16382068073008401d827300f600ac00b8af115a6012457b846300720ad406d8ed50fd900e602482f700710126139804900f500ee139807b0056013201cc03901ce09cc22d802b00f600ec026c22d004201260528ad280773dec80d80c106223bb201cc0e704e600ac03d803b00b200e201dc27306a200840908273005601ec01c8e39045900e622d901b0a2210443e59022806b1fd43f98d8a805f065c0d68858805b116c0158035002600bc17a8039081e00ec39d82e70d8a1f0c01683630ec207fc0c0809d20ea049201dc02b005e004c22d803b05ea00e42078727006a0b9c1b1809d01ce1b143e18181078e1bcc15080d70ec6005c1e486f10ec207fc2da80f7264a036c0838049018e4112024ced5058605247cf4039806a00e43e1830b05ce1b141a6845b1bae015201cc727007600bc0098035013a116c01580e7009a0a7c01c80490ed607fc054801702fa01742da404d813a0b9c22d804d025e0ca42e7404d8e4e116c3ea809d0b6a01345e884ea809b00ec04e8727005e004c01a82e700560d8c0c081d11032044c3b086f1002e080c0738141016621bc083403b806a03c4017801300761d843b288ac80770b9c9df93ad005603243c58363051a038a017c03505ce03dc22d802b005e03249df847f09fa1efc1c5803b06c61bcc07e804d073e0f249d5404d88fe03c4015804325da4eaa01dc04d006a00bc9df80c90f1600ec097845b00ab26ac08e404d85ce00bc01d812f08fe075422883f1055e292a017c13d007604bc2da809d01ce1c9c00982e701ee116c0158017009a0ad41a6824b03fe05b40be8dbd07c601542548059005e2e6c80780c790de02ca02ac45b05710136015803b025e16d404e87270bb2004c01a82e701ee116c08f805522f22874026830b030209943e18dbd08be41c41f181030222005c02c8ea50741013601a811f00aa287417380f722f240ec0158017007604bc2da809d0026204c41083fd06be0e6c229805900f60e8402680c680bb116c015879b02462e6c02e411f8e4e00ec097803508b61bcc08f819102da0a2c07e411f85ce0d8c81d8a1d26b62084185411d827a0b043be40c796c601ec06d83cf172e1f64572401385ce03dc01a82e1032a0e2c0f08473043e0d4422d802b072a0bd409e933b262648f412185b526b604ec4d583c900264c9403e8ac7074100d639380348153116c17a405da19a3e64867805d202500d609e80350152116c096811f00f502a6054812d08b61f5c01d812f0b6a0d4417380f7013a00ac0918181049e204c00b807b04060e0418a804d07ee2bda026c573029219f4476897711ba49b45b58b25009a2d82054c45b0fae0d3404e845b007603c409680350fae0d4417380f70056303472f8dcb048604f409c811d00f6047c0cd80c702c20fdc05441619f1614247c9411d823a01ea0a0d0491062412a01ac035025b116c3eb834d022204f4062412587fa0f04088845c806b116c01a811189520ae201ac055027a00d202ac2e70491) (q (ReplayFast.packedGroup 6 0x23bc47a9299256a0cd412382bb06d622fc2c484ab0a02005c6f781450836023c4454003806e029400685b5001603e4011883d072e113c8ff82ef02ca0b7400483af06f203b447088e511ce03a445788bb04fe46944c1826321b60e94033812b06f602141f480031ffa00ec0ac8276807700a40c180931819002614580f8800f02d42b44003807a00840ee8003021e020c003800904c201bc0574037801603e40118295006e0c32006c00b01f2008c0268493052a0c34006803787d2003e0d2819b074d0036005802301f2013414a830d09261b3c1f481a5031e091486d400b804602940308619008a0d2c0058337052a0a2c0068e7f0b52010c00c92f103a6385a006c00b014a0cdc14a84ad00c2124c1a2821907d6062c01b825c801702940308345069608640f38021001a0a5424784070802002c0078413136a15a2007c061014a079c30c817d001e19042d98265004b1f7412d400f80c20294249800f0432079c32385b500ba0f7412d8024801f07540be83908017018424980a50432079c30c80210b6a002c1d1841303a609c40548da5067212e2005c0610c3216a404880a5004201d4005800f055a146c16d400f814a018430c85a9012201d4005849300761eb42da80210e7e1ffc4da80a90971003603084930c32003405d85a9001e20f41364075804214643bd400f801e3d2418881d6801f20d403a400d814a018424981f306960d1410c86190516010c006800f006f00dc9fd805308ee3722007c1f105ca0662006c0a500c218641a5849303e60a2c021834500420c3c006800f033607f2007c0a500c2022c008800f0c32124c0f980430332061c86680e502f50036249800d00ce028c1b0883d03d60ecc86640438432018473f80430b520e8c97892d1055a04da022c0610c3202940118045066e011c04dc03b0042026a059c33d0ad1011e0f38061004223c402c80c9181a37a47154045814a0864030861900460a5402280470146003c008800d008602cc01b817b08ee459443340b3895a08441d8847725de05da023c0a5052a0114256827f0b6a018430c802100a6011c12e80b3002e072c031835325de0a740bb40b380c200840a4818b015a0fac97781371cfd011e256821900c2074c32288f102ee0ec43f286c507463824159404580c21864010804500b223c4266404580c2028c007800d019245946064023870a05d40308619019a008c24c804718fe507402292e100b24eb49df83d5006d011e0528385004612642da80cd00c218640ba8021001a019c05180b300b223c41e681490159008e0528385019a0864030861902ea008c249804701820034051805911e2018a060cc7f283a022c970837300b1011e01b878900a5008e0ba80470046019c059d0c9061e432a011c047070a05d40598023219502ce023838502ea05bc011c061011600dc3c48022808f0e14066806102ea061c023941d210a0c3c8404047870a03340c3804700c2186418790810b5220c48df404782ea019402780a5070a0a3c0ab82310506018430c8589208646548dd86e9007e16d40a58145258223bc94c92b5110e011c19a808f0a020aec6f78fdc815b03d40f440a98292052c0ca83b310d6325a052c1c500c205c2009c5b502ca004a050c48110d60634568876d029d026e43581a681331e6c7ec87b70f523fdc0dd8ffa812f0dfc18d8778811b1bc41284081836a016a038c1af00b5018603880970432079c04081b9011a03bc015833700c207545348c0d08fe032411f869706260a9204bc0ef0056054c04680fc81030204038c0ef00e10206040808d01de0cda040c0ef275a0202046c1b700b50206026838304020f642da4061809a0e0c10582410056009c43c886b022e2daa02dc05b00c201ce0988ed680c3022404b805b01a6018404c8073011a0344069802b00b61e5438880b9043206f410583b703ca00ac0428081014226ac04d882081431bec1dd8c1303b101ce03980608133089c02d406180c2025e06985b500560e540778153072a03bc0fa804d07b2129a02dd3ad01a6016c044808d809a16d40fa83d880b70234015808901c2016c1f4408d80b616d4044802b022a0dbc1f4405ba75a02240e0807100b6005441584ac80b7022402d80710432079c015804d038206f41058081010a07d404689ab17ba375c256809706a60a2c04c8883290a026c40688350685026e3618585046e00a427d856881330e641688451084e10bc17d40978416013401580cd090e39a451b89fa811b022402d8071043207040de820b0bb201342da81f5005611e4362808d095a03342438e6915ba0dd441a8104811b0704040808501120134015835304fe26441eb83650e9615a202dc0890056054c253404d832a1034046805b01de082c026802b05ce087c170847327fe0144954880b264a1094225809703ce026427c831d05fe191c8bf8c1306c203ec0e140998ef61cfc259409783f60794093877b0e7e486a046c2f3081a0ffa03ad20906223dba030c02b0ad1016e02d804d0b6a1034015821f05c206541a393ff25520c744d5801b03ca112c134928500c1016e9cb804d0b6a00ac1a393ff0556006c0f2880b264a1dec16d805a80e707941a340718056054a030c2db264a016e18c9228809b00ac1d48387081a0804026802b0796071c0ae816902ce072411a815100c2) (ReplayFast.packedGroup 6 0x4c9403e906d004608540538b07172e2d242f88357013e1cf2011c2e7003e4c4c02a802103f6006c2a9802b0c7212a42038223067601f4992909f03ca00b4148401f803e01540158579001e007c02a802104de0ae425483950a3e23641668147077204d200fc021001e09bc5b1805516d600ac56082b909520e5456e851f088e0b6446c401182123ada005c1290b69002603081f6800b00040948004800f01841544005800a01841548005009a001c2664005800e00044c2882b107a0014013801710d608d40a9800902ee0d5411c838104d6089429d8353239900260ca8ad0800b001c0008985107e20d441e83ef07ea00241708195043e0014179800b147e24540088394803307940094011825e054c1de400b85c211cc10f8195130a0874005801080272b6c05b8b5a8023054c2b48a3f03ca24549118ec90d2d002e0978a3f122a488c2728f6b034244da002c00510d62d1c2378cfc800b001468f4009800226140914007800226140158011024500162378cfe8003003c0008005009a124c0ca83ef07ea001c4358eaf1a3d001e7578b46800b0004091800105ce003c41f8835105620f40c2806103ea00141798227288a11f43ca82691356488c761823b02a602241768f6b012e23dc03d9229240a14440198057200201dc06282d3113a0aec8e589070f663732002c06105ce13340028861005e4894375805e800b01840cb82e31bae26ac00292230fba0944410871500c2039c183802710f22c92002c1970e1a01e43cc81ce8003003c41f8835107a004c0008005099a07d403082e70d8a060406183531cd247148e580b900160bb48dc91c7018a0e4c7ed40058002001400f801308f20604007883d0032030c19682a900b20d4c73482c12206138405c4001800a007c00982e70d8a060440c8479106a20f41f1822f000e00640008197065a000c0008059045644ec37a8aca800f0b9c3628181103208bc41f8835107a0f8c000806124461bd40038aca800b004c17386c50302206423c83a5001e20fc41a883d04fa0d7c002818500c200240118025045e000407c80078112001a012c02505760dac1f183f9123e4ad4125875f146205aa012c3531cd2471451891ca804711e413e838c80130e1c002c01f001e004c23c827d015a0d7c17386c50302206441f883510560f8c24f83f70012008c0188819103a009423c827d1ae635ac0d88c5d059e342432e8005084a00a2018c8190f2a08bc133814d04a6064c151402980360b9c2358ebd075623542b888c928ee09640f6400588f209f46b98819103a009462e865d1ad619f43c083170f2a1cbc39b8d091ac21ee4235800525560ed4081837519a500961af81d308a604cc3a78d490ac20dd428e9034801302b45b5886b082e35ac0d885730caa19f42e1800912e231744b3845312da040c531401f8026003c534801f033a127c1fb8027004721ac5b5401f94d2004c00f83f507e62b0200fc013001e2d1c43c8b388033003c24f83f707ea13dc4358d288027003c0268493032a0fd42928b4710d62d22008c3e32625003e01680128013042c1a44003814a001c0308619001a0044001805911e2026a001c0190022003c00685b5014a001c03086190006008419b8053001209740a480ad00420a742b440198022003c00685b5014a001c03080030042126c7348019066e014c12e8149018602b200cc0070006003405280211cd2018400881b300b1004600780a5000e000c00880210165004610c847704220cac13382a507920602007c00d014a001c03080030042003c0e5804a801f00342da800700c2003c008805902fa2e6c12e4011a75a029400381e700c2186419393bf01920df40bf8dd7135609440d4400f801a0294003821900c218640e98645081e003c02493ad181a02ec527806c801f0034003806102ee103c2568003091616d452a817d054d003605280070432018430c8021001a074c16a82ad0746146c2b4400d800e0294001832b0932101c200806103ce186400682cb003a1ffc4be8a4f00d600a472f82690351003600380a500060cac24c84070802018424985b503ce1864170825b004a01742d98137283a0cdc0b2835c800f001c2da400b8e5e0232003c00707d10026010804b002e09ac03140078682002c0048003014a00841d38007001a124c0258017067e02f2006c00301f202041868485009a0dec534805b02b6019c1958af715ba077420d80410052024c04a844505e2086a003c00b001203e400180a500420034026837b0102016c1868485000e220441c801f01fe0d6c1208add001e077408d80bf0835003e56e810d1671001e00180f9014a0084005800d01020c34242805b06f6013456e81dd0836010408c815f000e39a2006c493009604ac24d80730179002e00480f900060cac0c2800f069e0c341d3818707a2019c045801117e20d3c1d380f9030a061c1e8806718fe09ec007830d051e0ff403e80310b620d6c15486f107f5002607c8003065602940108071283a1b3c00c8069001216d41a7800b00920f440a480271736380c57b833106661164577400b81f201c4a0e80871be5002603880210926012c24d801724d202c470b40038046002c07c85b5052a0c34001828b068203e414a830d0d9e20f407c8071283a01942228069009e0ebc8ff90db234a08c4374803f1306))) (q (ReplayFast.packedGroup 4 0x1401c8098800f008c56e800315ee0044003822c8023003c011811716c64bbc59c800300f6009c2dd882f161e030c5a54005808e0b02001c00f03c600144c282e70b6a0014001801116c20bb40b24011801e16d4002800316c200ac1048164800300041ef400385ce003c4c2846d03ca0ae411e805100050026026807d009a4c94405813b214d00160028008801b003c16b400585ce079401482e703ca07dc00782e70bb2054c013801505c2204c0f08195009a003440b8021014221ac0028b0716b62e5c5768469028e0854008401585c201340f282cb067e0ae42e58359047a007c0064009801e002456e830909990026007802d0b6a00bc57b8b4b08d200240be8ac10296085429c88d7118a4a5c0918a3d1b6217b440a810316c606ac00a803501720622017c00f05ce0754004802d03ca13349df80c9022e375c38889ab16c61ddc03f82370a320b7c0b8402d805a003c10b802a805b003c15484cc80130b9c0f2800880572d8c08b84cc805308f40fd4025960e08545684023801e078a010c2170155007e04e81de8033065c6f4400f803e008c007801910de2d2a00cc2e7003e003c02a802103f612a400c402380aa007c5ad800f930a003a00fc2e700aa008401583a5003e4c4c20383e303f6088c31c84a90036079419d8553002e) (q (ReplayFast.packedGroup 3 0x6c181803905710006173800505c207840ca804d0596001c40f83c90a4a16d4000830302c9001e0038959252e255c486800503c20654001804d002e3abc0048129264a00340098b490dfe2bb2004c2e70596050c96c8003003a1cd41708813032a11cc02685b5082619ec00d922b001a2e5a003c00f05ce001496c8003003a1cd406582cb03aa1e040f082e1032a013400b807b004e29fc33d85b50252172c1ca80391d5e0efc19d807d264a429483681a31e02139441d8008800b003c2668023022e2d8c0058023022e2d8c174800f0046045c5b18b6100060e3c03d802715ba001c00c8b0f01d6031415485bb0412) (ReplayFast.packedGroup 1 0xf000a009c0ca84bf0002000c00280071d5e003c00281e1032a0134013932500fa202c09d906d10d60094576400785ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40126 : (runProg 6 (evenMask 217) (s40126,get4 s40126 0) p40126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h35 h60 h64 h72 h80 h84 h98 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s40126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2990,Z7019,(R u1 Z3 1)⟩,⟨Z746,(R (R Z4029 u8 8) u72 72),(R Z7749 u98 98),Z746⟩,⟨(R u84 Z1444 84),Z5005,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2269,Z6142,Z2269,Z2269⟩⟩,⟨⟨(R u84 Z175 84),Z3317,(R Z7228 u98 98),(R u84 Z175 84)⟩,⟨(R u84 Z1022 84),Z4532,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1606,Z5233,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6438,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z455,Z3542,(R Z7427 u80 80),Z455⟩,⟨Z1158,(R (R Z4778 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1924,Z5533,Z1924,Z1924⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6761,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z563,Z3737,Z7543,Z563⟩,⟨Z1328,(R (R Z4871 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z5779,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,Z6895,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3049 u124 124),(R Z7076 u80 80),(R u65 Z29 65)⟩,⟨Z789,Z4094,Z7819,Z789⟩,⟨(R u93 Z1485 93),Z5040,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6218,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z255,Z3357,Z7272,Z255⟩,⟨(R u84 Z1038 84),Z4666,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1723,Z5264,Z1723,Z1723⟩,⟨(R Z2482 u128 128),Z6510,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z492,Z3585,(R (R Z7449 u80 80) u98 98),Z492⟩,⟨Z1196,(R (R Z4813 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1966,Z5599,Z1966,Z1966⟩,⟨Z2666,(R Z6796 u98 98),Z2666,Z2666⟩⟩,⟨⟨Z582,Z3799,(R Z7594 u98 98),Z582⟩,⟨Z1358,(R (R Z4896 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2165,Z5958,Z2165,Z2165⟩,⟨Z2844,(R Z6932 u80 80),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z3072 60),Z7111,(R u65 Z62 65)⟩,⟨(R Z904 u20 20),Z4208,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1507 29),(R Z5107 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),(R Z6306 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3432,Z7312,(R Z295 u72 72)⟩,⟨Z1106,(R (R Z4740 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u35 Z1819 35),Z5434,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2511 113),Z6638,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z511,Z3641,(R Z7481 u80 80),Z511⟩,⟨Z1229,(R (R Z4831 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u35 Z1996 35),(R Z5655 u103 103),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2749,Z6825,Z2749,Z2749⟩⟩,⟨⟨Z611,Z3868,(R Z7650 u98 98),Z611⟩,⟨Z1390,Z4928,Z1390,Z1390⟩,⟨(R u35 Z2209 35),Z6030,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2869,Z6952,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7182,(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z959 u20 20),Z4384,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1554 29),Z5148,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R Z6362 u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3488,Z7390,(R Z347 u72 72)⟩,⟨Z1137,(R (R Z4759 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1861,Z5479,Z1861,Z1861⟩,⟨(R u49 Z2528 49),Z6719,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z544,Z3690,Z7509,Z544⟩,⟨(R u93 Z1286 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,(R Z5728 u103 103),Z2068,Z2068⟩,⟨Z2771,Z6860,Z2771,Z2771⟩⟩,⟨⟨Z686,(R (R Z3990 u8 8) u72 72),Z7707,Z686⟩,⟨Z1412,Z4975,Z1412,Z1412⟩,⟨Z2246,Z6090,Z2246,Z2246⟩,⟨(R u113 Z2928 113),Z6979,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2994 u124 124),Z7029,(R u1 Z12 1)⟩,⟨Z767,(R (R Z4034 u8 8) u72 72),(R Z7756 u98 98),Z767⟩,⟨Z1451,Z5010,Z1451,Z1451⟩,⟨Z2275,Z6158,Z2275,Z2275⟩⟩,⟨⟨(R u84 Z187 84),Z3321,(R Z7238 u98 98),(R u84 Z187 84)⟩,⟨(R u84 Z1026 84),Z4540,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u64 Z1625 64),Z5240,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2421 109),Z6462,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z472,Z3550,(R Z7432 u80 80),Z472⟩,⟨Z1169,(R (R Z4799 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1936,Z5538,Z1936,Z1936⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6774,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z567,Z3756,Z7548,Z567⟩,⟨Z1336,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1336,Z1336⟩,⟨Z2136,Z5812,Z2136,Z2136⟩,⟨Z2810,Z6905,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u60 Z3058 60) 64),Z7082,(R u65 Z34 65)⟩,⟨(R Z798 u8 8),Z4124,Z7824,(R Z798 u8 8)⟩,⟨(R u93 Z1490 93),Z5059,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2304 45),Z6242,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z267,Z3368,Z7281,Z267⟩,⟨(R u29 Z1044 29),Z4694,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1736 u33 33),Z5281,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6542 u98 98),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z499,Z3593,(R Z7462 u80 80),Z499⟩,⟨Z1200,(R (R Z4817 u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z1973 u98 98),Z5606,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2675 u124 124),Z6802,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z588,Z3816,Z7614,Z588⟩,⟨Z1365,Z4907,Z1365,Z1365⟩,⟨Z2178,Z5974,Z2178,Z2178⟩,⟨(R u64 Z2849 64),(R Z6938 u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3125 29) 45),Z7122,(R u65 Z67 65)⟩,⟨Z908,Z4232,Z908,Z908⟩,⟨(R u93 Z1527 93),Z5117,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R Z6322 u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z299 u72 72),Z3452,(R Z7333 u98 98),(R Z299 u72 72)⟩,⟨Z1112,(R (R Z4744 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u35 Z1823 35),Z5443,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2515 113),Z6662,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z519,Z3649,Z7490,Z519⟩,⟨Z1236,(R (R Z4836 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2032,(R Z5681 u103 103),Z2032,Z2032⟩,⟨Z2755,Z6833,Z2755,Z2755⟩⟩,⟨⟨(R Z617 u80 80),Z3876,Z7669,(R Z617 u80 80)⟩,⟨Z1396,Z4933,Z1396,Z1396⟩,⟨Z2222,Z6046,Z2222,Z2222⟩,⟨Z2876,Z6959,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 (R Z3263 u125 125) 127),(R Z7195 u80 80),(R u65 Z117 65)⟩,⟨(R u84 Z968 84),Z4416,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1565 29),Z5158,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),Z6374,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3495,(R (R Z7401 u80 80) u98 98),(R (R Z351 u72 72) u103 103)⟩,⟨Z1143,(R (R Z4763 u8 8) u72 72),Z1143,Z1143⟩,⟨(R (R Z1866 u98 98) u99 99),Z5510,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u49 Z2532 49),Z6725,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z548,Z3710,Z7515,Z548⟩,⟨Z1304,(R (R Z4855 u8 8) u72 72),Z1304,Z1304⟩,⟨(R (R Z2079 u72 72) u103 103),Z5736,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2775,Z6865,Z2775,Z2775⟩⟩,⟨⟨Z695,(R (R Z3998 u8 8) u72 72),Z7715,Z695⟩,⟨(R u60 Z1417 60),(R Z4983 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),(R Z6110 u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2942 u125 125),Z6986,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2998 u124 124),Z7054,(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4050,(R Z7761 u98 98),(R Z773 u80 80)⟩,⟨(R u29 Z1468 29),Z5015,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2283,Z6178,Z2283,Z2283⟩⟩,⟨⟨Z218,Z3335,(R Z7250 u98 98),Z218⟩,⟨(R u84 Z1030 84),Z4556,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1653 u80 80),Z5249,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2450,Z6478,Z2450,Z2450⟩⟩,⟨⟨Z481,Z3568,(R Z7438 u80 80),Z481⟩,⟨Z1180,(R (R Z4803 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1943,Z5552,Z1943,Z1943⟩,⟨(R u113 Z2612 113),(R (R Z6783 u80 80) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z572,Z3762,(R Z7568 u98 98),Z572⟩,⟨Z1347,(R (R Z4883 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2150,Z5858,Z2150,Z2150⟩,⟨Z2820,Z6911,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 (R u60 Z3063 60) 64),Z7087,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4148,Z7844,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),(R Z5065 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),Z6266,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z281,Z3378,(R (R Z7297 u80 80) u98 98),Z281⟩,⟨(R u93 Z1077 93),Z4714,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u35 Z1774 35),Z5296,(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u49 Z2494 49),(R Z6558 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z503,Z3613,(R Z7466 u80 80),Z503⟩,⟨Z1210,(R (R Z4821 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u35 Z1978 35),Z5618,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u113 Z2713 113),Z6811,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z594,Z3825,(R Z7633 u98 98),Z594⟩,⟨Z1377,Z4911,Z1377,Z1377⟩,⟨(R Z2186 u98 98),(R Z5990 u98 98),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2853,(R Z6942 u80 80),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3202,(R Z7134 u98 98),(R u1 Z89 1)⟩,⟨(R u84 Z923 84),Z4328,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1531 93),Z5136,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),(R Z6337 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z316,Z3458,Z7347,Z316⟩,⟨Z1122,(R (R Z4749 u8 8) u72 72),Z1122,Z1122⟩,⟨(R u35 Z1827 35),(R Z5456 u103 103),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u113 Z2519 113),Z6681,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z531,Z3675,Z7495,Z531⟩,⟨(R u84 Z1245 84),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2038,(R Z5709 u103 103),Z2038,Z2038⟩,⟨Z2759,(R Z6842 u98 98),Z2759,Z2759⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3887,(R Z7689 u98 98),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1403,Z4957,Z1403,Z1403⟩,⟨(R Z2237 u99 99),Z6055,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z2887 u128 128),Z6965,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R u64 Z3278 64),Z7202,(R Z139 u99 99)⟩,⟨Z979,Z4462,Z979,Z979⟩,⟨(R u93 Z1582 93),Z5179,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2365 109),Z6390,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3501,(R Z7409 u80 80),(R u1 Z414 1)⟩,⟨Z1147,(R (R Z4770 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1871,Z5517,Z1871,Z1871⟩,⟨(R u113 Z2553 113),Z6750,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z555,Z3718,(R Z7524 u98 98),Z555⟩,⟨Z1315,(R (R Z4861 u8 8) u72 72),Z1315,Z1315⟩,⟨Z2083,Z5745,Z2083,Z2083⟩,⟨Z2779,Z6872,Z2779,Z2779⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4012 u8 8) u72 72),Z7725,(R Z718 u80 80)⟩,⟨Z1425,Z4992,Z1425,Z1425⟩,⟨Z2255,Z6115,Z2255,Z2255⟩,⟨(R u60 Z2958 60),(R Z6995 u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3038 127),(R Z7070 u80 80),(R u65 Z25 65)⟩,⟨Z781,Z4070,Z7806,Z781⟩,⟨(R u29 Z1476 29),(R Z5021 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2292 u124 124),(R Z6194 u98 98),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3351,(R Z7255 u98 98),(R u65 Z232 65)⟩,⟨(R u84 Z1034 84),Z4616,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5258,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u64 Z2455 64),Z6501,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z486,Z3574,(R (R Z7445 u80 80) u98 98),Z486⟩,⟨Z1192,(R (R Z4807 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1953,Z5568,Z1953,Z1953⟩,⟨(R u60 Z2645 60),(R Z6788 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z576,Z3773,Z7581,Z576⟩,⟨Z1354,(R (R Z4889 u8 8) u72 72),Z1354,Z1354⟩,⟨Z2156,Z5935,Z2156,Z2156⟩,⟨(R Z2836 u103 103),Z6921,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u60 Z3067 60),Z7092,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4162,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z5093,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z6286,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z291,Z3413,(R Z7305 u80 80),Z291⟩,⟨Z1091,(R (R Z4736 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5422,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2507 113),Z6614,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z507,Z3632,(R Z7472 u80 80),Z507⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4827 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u35 Z1989 35),(R Z5630 u103 103),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R Z2731 u125 125),Z6821,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z601,Z3854,(R Z7645 u98 98),Z601⟩,⟨Z1384,Z4922,Z1384,Z1384⟩,⟨(R u35 Z2191 35),Z6010,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z2859,Z6947,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3208 u125 125) u128 128),Z7154,(R u1 Z99 1)⟩,⟨Z934,(R Z4340 u103 103),Z934,Z934⟩,⟨(R u93 Z1535 93),Z5141,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6353,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z323 u8 8),Z3464,(R Z7360 u98 98),(R Z323 u8 8)⟩,⟨Z1131,(R (R Z4755 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1832,(R Z5473 u103 103),Z1832,Z1832⟩,⟨(R u49 Z2523 49),Z6714,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z539,Z3683,Z7505,Z539⟩,⟨(R u29 Z1260 29),(R (R Z4845 u8 8) u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2053 u8 8),Z5721,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2764,Z6856,Z2764,Z2764⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z3978 u8 8) u72 72),(R Z7694 u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,Z4968,Z1408,Z1408⟩,⟨Z2242,Z6078,Z2242,Z2242⟩,⟨Z2893,Z6974,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R u64 (R u60 Z3282 60) 64),Z7208,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1018 84),Z4508,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5213,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2386 45),Z6418,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3527,(R Z7419 u80 80),(R u65 Z440 65)⟩,⟨Z1153,(R (R Z4774 u8 8) u72 72),Z1153,Z1153⟩,⟨(R u109 Z1905 109),Z5525,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,Z6757,Z2575,Z2575⟩⟩,⟨⟨Z559,Z3726,Z7539,Z559⟩,⟨Z1321,(R (R Z4866 u8 8) u72 72),Z1321,Z1321⟩,⟨(R u45 Z2096 45),Z5772,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2783,Z6878,Z2783,Z2783⟩⟩,⟨⟨Z722,(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z7744 u98 98),Z722⟩,⟨(R Z1434 u20 20),Z5000,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 Z2259 60),Z6127,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2978,Z7011,Z2978,Z2978⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2991,Z7022,(R u1 Z5 1)⟩,⟨Z747,(R (R Z4030 u8 8) u72 72),(R Z7750 u98 98),Z747⟩,⟨Z1445,Z5006,Z1445,Z1445⟩,⟨Z2270,Z6146,Z2270,Z2270⟩⟩,⟨⟨(R u84 Z177 84),Z3318,Z7231,(R u84 Z177 84)⟩,⟨(R u84 Z1023 84),Z4534,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1620,Z5236,Z1620,Z1620⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6450,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z459,Z3545,(R Z7428 u80 80),Z459⟩,⟨Z1160,(R (R Z4779 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1925,(R Z5534 u103 103),Z1925,Z1925⟩,⟨(R u49 Z2588 49),Z6766,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z564,Z3738,Z7544,Z564⟩,⟨Z1330,(R (R Z4872 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5781,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2797,Z6896,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R u60 Z3053 60) 64),(R Z7077 u80 80),(R u65 Z30 65)⟩,⟨Z790,Z4104,Z7820,Z790⟩,⟨(R u93 Z1486 93),Z5043,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),Z6222,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z256,Z3359,Z7273,Z256⟩,⟨(R u84 Z1039 84),Z4668,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1729,Z5266,Z1729,Z1729⟩,⟨(R Z2483 u80 80),Z6514,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z496,Z3586,(R (R Z7450 u80 80) u98 98),Z496⟩,⟨Z1197,(R (R Z4814 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1970,(R Z5600 u103 103),Z1970,Z1970⟩,⟨(R u84 Z2667 84),Z6798,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z583,Z3800,(R Z7595 u98 98),Z583⟩,⟨Z1359,(R (R Z4899 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2166,Z5962,Z2166,Z2166⟩,⟨(R u64 Z2845 64),(R Z6933 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z3076 60),Z7112,(R u65 Z63 65)⟩,⟨(R Z905 u20 20),Z4212,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1508 29),Z5111,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),(R Z6307 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3433,Z7313,(R Z296 u72 72)⟩,⟨Z1107,(R (R Z4741 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u35 Z1820 35),Z5436,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2512 113),Z6642,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z512,Z3642,(R Z7484 u80 80),Z512⟩,⟨Z1231,(R (R Z4832 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2001,Z5658,Z2001,Z2001⟩,⟨Z2750,Z6826,Z2750,Z2750⟩⟩,⟨⟨(R Z612 u80 80),Z3873,Z7660,(R Z612 u80 80)⟩,⟨Z1393,(R Z4929 u103 103),Z1393,Z1393⟩,⟨Z2212,Z6034,Z2212,Z2212⟩,⟨Z2870,Z6953,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7185,(R u35 (R u1 Z104 1) 35)⟩,⟨(R Z960 u20 20),Z4386,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1555 29),Z5150,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6369,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3489,(R Z7398 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1139,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1139,Z1139⟩,⟨Z1862,Z5490,Z1862,Z1862⟩,⟨(R u49 Z2529 49),Z6720,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z545,Z3691,Z7510,Z545⟩,⟨(R u93 Z1287 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,(R Z5730 u103 103),Z2070,Z2070⟩,⟨Z2772,Z6861,Z2772,Z2772⟩⟩,⟨⟨Z692,(R (R Z3992 u8 8) u72 72),Z7712,Z692⟩,⟨Z1413,Z4979,Z1413,Z1413⟩,⟨Z2247,Z6094,Z2247,Z2247⟩,⟨(R u113 Z2933 113),(R Z6982 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z2995 u124 124),Z7039,(R (R u1 Z18 1) u33 33)⟩,⟨Z768,(R (R Z4036 u8 8) u72 72),(R Z7757 u98 98),Z768⟩,⟨(R u84 Z1453 84),Z5012,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2277,Z6162,Z2277,Z2277⟩⟩,⟨⟨(R Z189 u72 72),Z3325,Z7242,(R Z189 u72 72)⟩,⟨(R u84 Z1027 84),Z4546,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u64 Z1626 64),Z5243,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6466,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z475,Z3563,(R (R Z7434 u80 80) u98 98),Z475⟩,⟨Z1172,(R (R Z4800 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1937,Z5540,Z1937,Z1937⟩,⟨(R u113 Z2602 113),(R Z6779 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z568,Z3758,Z7549,Z568⟩,⟨Z1337,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1337,Z1337⟩,⟨Z2138,(R Z5821 u103 103),Z2138,Z2138⟩,⟨(R u127 Z2815 127),(R Z6907 u98 98),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u60 Z3059 60) 64),Z7083,Z35⟩,⟨(R Z799 u8 8),Z4134,Z7825,(R Z799 u8 8)⟩,⟨(R u93 Z1491 93),Z5062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),Z6246,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3370,Z7284,(R Z268 u8 8)⟩,⟨(R u29 Z1056 29),Z4696,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1737 u33 33),(R Z5286 u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6546 u98 98),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z500,Z3594,(R Z7463 u80 80),Z500⟩,⟨Z1201,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1201,Z1201⟩,⟨Z1974,(R Z5609 u103 103),Z1974,Z1974⟩,⟨Z2681,Z6803,Z2681,Z2681⟩⟩,⟨⟨Z590,Z3818,Z7615,Z590⟩,⟨Z1368,Z4908,Z1368,Z1368⟩,⟨Z2181,Z5978,Z2181,Z2181⟩,⟨Z2850,(R Z6939 u80 80),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3158,Z7125,(R u65 Z69 65)⟩,⟨(R u84 Z920 84),Z4248,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1528 93),(R Z5119 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),(R Z6326 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3454,Z7337,Z300⟩,⟨Z1114,(R (R Z4745 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u35 Z1824 35),Z5445,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2516 113),Z6666,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z522,Z3651,(R Z7491 u98 98),Z522⟩,⟨(R u84 Z1238 84),(R (R Z4838 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2033,(R Z5683 u103 103),Z2033,Z2033⟩,⟨Z2756,Z6834,Z2756,Z2756⟩⟩,⟨⟨Z618,Z3878,Z7670,Z618⟩,⟨Z1400,Z4952,Z1400,Z1400⟩,⟨Z2225,Z6050,Z2225,Z2225⟩,⟨Z2878,Z6960,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 (R u60 Z3275 60) 64),(R Z7196 u80 80),(R u65 Z125 65)⟩,⟨(R u84 Z970 84),Z4436,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1567 29),Z5161,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z6378,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3496,(R Z7403 u80 80),(R Z352 u103 103)⟩,⟨Z1144,(R (R Z4764 u8 8) u72 72),Z1144,Z1144⟩,⟨(R (R Z1867 u98 98) u99 99),Z5511,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u113 Z2549 113),Z6726,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z550,Z3713,Z7516,Z550⟩,⟨Z1307,(R (R Z4857 u8 8) u72 72),Z1307,Z1307⟩,⟨(R (R Z2080 u72 72) u103 103),Z5739,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2776,Z6866,Z2776,Z2776⟩⟩,⟨⟨Z696,(R (R Z4006 u8 8) u72 72),Z7720,Z696⟩,⟨Z1419,Z4984,Z1419,Z1419⟩,⟨Z2251,(R Z6111 u80 80),Z2251,Z2251⟩,⟨Z2946,Z6987,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2999,Z7057,(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z4052,Z7797,(R Z774 u80 80)⟩,⟨(R u29 Z1469 29),Z5016,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2286,Z6182,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z221 65),Z3337,(R Z7251 u98 98),(R u65 Z221 65)⟩,⟨(R u84 Z1031 84),(R Z4558 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1654 u128 128),(R Z5250 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u64 Z2452 64),Z6482,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z482,Z3569,(R Z7439 u80 80),Z482⟩,⟨Z1184,(R (R Z4804 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1945,Z5555,Z1945,Z1945⟩,⟨(R u113 Z2614 113),(R Z6785 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z573,Z3763,Z7571,Z573⟩,⟨Z1348,(R (R Z4884 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2151,Z5864,Z2151,Z2151⟩,⟨(R u127 Z2822 127),Z6912,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 (R u60 Z3064 60) 64),Z7088,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4150,Z7846,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5069,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2313 109),Z6270,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z282,Z3385,(R Z7299 u80 80),Z282⟩,⟨(R u93 Z1082 93),Z4716,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u35 Z1782 35),Z5299,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u49 Z2498 49),(R Z6562 u98 98),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z504,Z3614,(R Z7468 u80 80),Z504⟩,⟨Z1216,(R (R Z4822 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u35 Z1983 35),Z5621,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R u113 Z2714 113),Z6813,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z595,Z3826,Z7636,Z595⟩,⟨Z1380,Z4912,Z1380,Z1380⟩,⟨(R Z2187 u98 98),Z5998,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u64 Z2855 64),(R Z6943 u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3205 u125 125) u128 128),(R Z7135 u98 98),(R u1 Z90 1)⟩,⟨(R u84 Z924 84),Z4334,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1532 93),Z5138,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),(R Z6341 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z320,Z3460,(R Z7355 u98 98),Z320⟩,⟨Z1124,(R (R Z4751 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u35 Z1828 35),Z5460,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2520 113),Z6682,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z533,Z3679,Z7501,Z533⟩,⟨(R Z1251 u72 72),(R (R Z4842 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2041,(R Z5717 u103 103),Z2041,Z2041⟩,⟨Z2760,(R Z6843 u98 98),Z2760,Z2760⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3966,(R Z7690 u98 98),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1404,Z4959,Z1404,Z1404⟩,⟨(R Z2239 u99 99),Z6058,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2888 u128 128),Z6966,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3279 64),Z7203,Z141⟩,⟨Z988,Z4464,Z988,Z988⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5188,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2382,Z6402,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z415 1),Z3503,(R Z7411 u80 80),(R u1 Z415 1)⟩,⟨Z1148,(R (R Z4771 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u45 Z1873 45),Z5519,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),Z6751,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z556,Z3719,(R Z7525 u98 98),Z556⟩,⟨Z1316,(R (R Z4862 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z5748,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,Z6874,Z2780,Z2780⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4013 u8 8) u72 72),(R Z7741 u98 98),(R Z719 u80 80)⟩,⟨(R u60 Z1426 60),(R Z4994 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2256 60),Z6118,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z2959 60),(R Z6996 u98 98),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3042 127),(R (R Z7072 u80 80) u98 98),(R u65 Z26 65)⟩,⟨Z783,Z4080,Z7809,Z783⟩,⟨(R u29 Z1477 29),Z5025,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2293 u124 124),Z6202,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3352,Z7266,(R u65 Z233 65)⟩,⟨(R u84 Z1035 84),(R Z4632 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5259,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2457,Z6502,Z2457,Z2457⟩⟩,⟨⟨Z488,Z3575,(R (R Z7446 u80 80) u98 98),Z488⟩,⟨Z1193,(R (R Z4808 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1954,Z5587,Z1954,Z1954⟩,⟨(R Z2651 u20 20),(R Z6791 u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z577,Z3793,(R Z7589 u98 98),Z577⟩,⟨Z1355,(R (R Z4890 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2158,Z5939,Z2158,Z2158⟩,⟨Z2840,(R Z6922 u98 98),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 (R u60 Z3069 60) 64),Z7093,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4172,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),Z5103,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),(R Z6294 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z292,Z3417,Z7307,Z292⟩,⟨Z1095,(R (R Z4737 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5423 u103 103),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2508 113),Z6622,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z508,Z3633,(R Z7476 u80 80),Z508⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4828 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u35 Z1990 35),Z5648,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2734,Z6822,Z2734,Z2734⟩⟩,⟨⟨Z605,Z3860,(R Z7646 u98 98),Z605⟩,⟨Z1385,Z4923,Z1385,Z1385⟩,⟨(R u35 Z2197 35),Z6014,(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u64 Z2860 64),Z6948,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3209 u125 125),Z7160,(R u1 Z100 1)⟩,⟨Z936,Z4356,Z936,Z936⟩,⟨(R u93 Z1536 93),Z5142,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z6354,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z325 u8 8),Z3465,Z7377,(R Z325 u8 8)⟩,⟨Z1132,(R (R Z4756 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1833,Z5474,Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R Z6716 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z541,Z3684,Z7506,Z541⟩,⟨(R u29 Z1261 29),(R (R Z4847 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2055 u8 8),Z5723,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2768,Z6857,Z2768,Z2768⟩⟩,⟨⟨Z671,(R (R Z3980 u8 8) u72 72),(R Z7695 u98 98),Z671⟩,⟨Z1409,Z4969,Z1409,Z1409⟩,⟨Z2243,Z6081,Z2243,Z2243⟩,⟨Z2916,Z6975,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u64 (R u60 Z3283 60) 64),Z7209,(R Z165 u20 20)⟩,⟨(R u84 Z1019 84),Z4516,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1593 93),Z5222,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),Z6426,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3531,(R Z7421 u80 80),(R u65 Z441 65)⟩,⟨Z1154,(R (R Z4775 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u109 Z1906 109),Z5526,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),Z6758,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z560,Z3729,Z7540,Z560⟩,⟨Z1322,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z5774,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2784,(R Z6886 u80 80),Z2784,Z2784⟩⟩,⟨⟨Z724,(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z7745 u98 98),Z724⟩,⟨Z1440,Z5002,Z1440,Z1440⟩,⟨(R u60 Z2261 60),(R Z6130 u98 98),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z2979,Z7012,Z2979,Z2979⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2992,Z7025,(R u1 Z8 1)⟩,⟨Z748,(R (R Z4032 u8 8) u72 72),(R Z7751 u98 98),Z748⟩,⟨(R u84 Z1447 84),Z5007,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2272,Z6150,Z2272,Z2272⟩⟩,⟨⟨(R u84 Z181 84),Z3319,Z7232,(R u84 Z181 84)⟩,⟨(R u84 Z1024 84),Z4536,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1623,Z5238,Z1623,Z1623⟩,⟨(R u109 Z2412 109),Z6451,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z466,Z3546,(R Z7429 u80 80),Z466⟩,⟨Z1165,(R (R Z4780 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1931,Z5535,Z1931,Z1931⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z6769 u98 98),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z565,Z3739,Z7546,Z565⟩,⟨Z1333,(R (R Z4874 u8 8) u72 72),Z1333,Z1333⟩,⟨(R u109 Z2128 109),Z5798,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2803,Z6901,Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u60 Z3055 60),(R Z7078 u80 80),(R u65 Z31 65)⟩,⟨Z793,Z4108,Z7821,Z793⟩,⟨(R u93 Z1487 93),Z5047,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),(R Z6234 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z264,Z3365,Z7275,Z264⟩,⟨(R u84 Z1040 84),Z4676,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1734 u33 33),Z5273,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6518,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z497,Z3589,(R (R Z7451 u80 80) u98 98),Z497⟩,⟨Z1198,(R (R Z4815 u8 8) u72 72),Z1198,Z1198⟩,⟨(R Z1971 u98 98),Z5602,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u84 Z2670 84),Z6799,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z584,Z3810,Z7612,Z584⟩,⟨Z1360,Z4904,Z1360,Z1360⟩,⟨Z2174,Z5966,Z2174,Z2174⟩,⟨Z2846,(R Z6934 u80 80),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 (R u29 Z3115 29) 45),Z7115,(R u65 Z64 65)⟩,⟨(R Z906 u20 20),Z4220,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1509 29),Z5113,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),(R (R Z6310 u80 80) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3434,Z7314,(R Z297 u72 72)⟩,⟨Z1108,(R (R Z4742 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u35 Z1821 35),Z5439,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2513 113),Z6654,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z516,Z3644,(R Z7486 u80 80),Z516⟩,⟨(R u84 Z1232 84),(R (R Z4833 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2030,Z5659,Z2030,Z2030⟩,⟨Z2751,(R Z6829 u98 98),Z2751,Z2751⟩⟩,⟨⟨(R Z614 u80 80),Z3874,Z7667,(R Z614 u80 80)⟩,⟨Z1394,Z4930,Z1394,Z1394⟩,⟨Z2218,Z6038,Z2218,Z2218⟩,⟨Z2872,Z6954,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7191 u80 80),(R u65 Z115 65)⟩,⟨Z962,Z4388,Z962,Z962⟩,⟨(R u29 Z1556 29),Z5152,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6370,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3491,(R Z7399 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1140,(R (R Z4761 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1863,Z5495,Z1863,Z1863⟩,⟨(R u49 Z2530 49),(R Z6721 u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z546,Z3707,(R Z7512 u98 98),Z546⟩,⟨(R u93 Z1292 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,Z5732,Z2073,Z2073⟩,⟨Z2773,Z6863,Z2773,Z2773⟩⟩,⟨⟨Z693,(R (R Z3994 u8 8) u72 72),Z7713,Z693⟩,⟨Z1414,Z4980,Z1414,Z1414⟩,⟨(R u60 Z2248 60),Z6102,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u113 Z2934 113),Z6984,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2996 u124 124),Z7050,(R u65 Z19 65)⟩,⟨(R Z771 u80 80),(R (R Z4042 u8 8) u72 72),(R Z7759 u98 98),(R Z771 u80 80)⟩,⟨(R u84 Z1456 84),(R Z5013 u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2279,Z6170,Z2279,Z2279⟩⟩,⟨⟨Z194,Z3328,Z7245,Z194⟩,⟨(R u84 Z1028 84),Z4548,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1627,Z5245,Z1627,Z1627⟩,⟨Z2435,Z6470,Z2435,Z2435⟩⟩,⟨⟨Z478,Z3564,(R Z7436 u80 80),Z478⟩,⟨Z1177,(R (R Z4801 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1940,(R Z5543 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2603 113),(R Z6780 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z570,Z3759,Z7555,Z570⟩,⟨Z1343,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1343,Z1343⟩,⟨Z2144,(R Z5824 u103 103),Z2144,Z2144⟩,⟨Z2817,Z6909,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u60 Z3060 60),Z7084,(R u1 Z36 1)⟩,⟨(R Z802 u8 8),Z4136,Z7834,(R Z802 u8 8)⟩,⟨(R u93 Z1493 93),Z5063,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),(R Z6254 u98 98),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3373,Z7285,(R Z270 u8 8)⟩,⟨(R u93 Z1070 93),Z4702,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u35 Z1770 35),(R Z5288 u103 103),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 Z2490 49),(R Z6550 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z501,Z3595,(R Z7464 u80 80),Z501⟩,⟨Z1203,(R (R Z4819 u8 8) u72 72),Z1203,Z1203⟩,⟨(R Z1975 u98 98),Z5610,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u49 Z2682 49),Z6806,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z591,Z3821,Z7621,Z591⟩,⟨Z1369,Z4909,Z1369,Z1369⟩,⟨(R Z2183 u98 98),Z5982,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 Z2851 64),(R Z6940 u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u64 Z3169 64),(R Z7130 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z921 84),Z4314,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1529 93),Z5127,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R Z6330 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z314,Z3455,(R Z7343 u98 98),Z314⟩,⟨Z1119,(R (R Z4746 u8 8) u72 72),Z1119,Z1119⟩,⟨(R u35 Z1825 35),Z5454,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2517 113),Z6674,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z525,Z3671,Z7493,Z525⟩,⟨(R u84 Z1240 84),(R (R Z4839 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2035,Z5694,Z2035,Z2035⟩,⟨Z2757,(R Z6840 u98 98),Z2757,Z2757⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3879,Z7676,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1401,Z4953,Z1401,Z1401⟩,⟨Z2231,Z6053,Z2231,Z2231⟩,⟨Z2882,(R Z6961 u98 98),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 (R u60 Z3276 60) 64),(R Z7199 u80 80),(R u65 Z126 65)⟩,⟨(R u84 Z971 84),Z4442,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1580 93),(R Z5168 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2363 109),Z6382,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z406,Z3498,(R Z7404 u80 80),Z406⟩,⟨Z1145,(R (R Z4766 u8 8) u72 72),Z1145,Z1145⟩,⟨(R (R Z1868 u98 98) u99 99),Z5512,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u113 Z2550 113),(R Z6733 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z551,Z3715,Z7517,Z551⟩,⟨Z1309,(R (R Z4859 u8 8) u72 72),Z1309,Z1309⟩,⟨(R (R Z2081 u72 72) u103 103),Z5741,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2777,Z6869,Z2777,Z2777⟩⟩,⟨⟨Z714,(R (R Z4008 u8 8) u72 72),Z7721,Z714⟩,⟨(R u60 Z1420 60),Z4989,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2252 60),Z6113,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z2949 60),Z6989,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u60 Z3009 60),Z7061,(R u65 Z23 65)⟩,⟨Z778,Z4056,Z7803,Z778⟩,⟨(R u29 Z1472 29),Z5017,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2289 u124 124),Z6186,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3339,(R Z7252 u98 98),(R u65 Z226 65)⟩,⟨(R u84 Z1032 84),(R Z4560 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5254,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2453,Z6486,Z2453,Z2453⟩⟩,⟨⟨Z483,Z3570,(R Z7441 u80 80),Z483⟩,⟨Z1187,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1187,Z1187⟩,⟨Z1946,Z5557,Z1946,Z1946⟩,⟨(R u113 Z2616 113),(R Z6786 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z574,Z3765,Z7572,Z574⟩,⟨Z1349,(R (R Z4885 u8 8) u72 72),Z1349,Z1349⟩,⟨Z2152,Z5879,Z2152,Z2152⟩,⟨(R u127 Z2828 127),Z6914,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R u60 Z3065 60) 64),Z7089,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4152,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,Z5071,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6274,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z283,Z3408,(R Z7300 u80 80),Z283⟩,⟨(R u93 Z1083 93),(R (R Z4733 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u35 Z1783 35),Z5308,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6606,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z505,Z3615,(R Z7470 u80 80),Z505⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4824 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u35 Z1984 35),(R Z5625 u103 103),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R u113 Z2719 113),Z6815,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z599,Z3830,Z7638,Z599⟩,⟨Z1381,Z4917,Z1381,Z1381⟩,⟨(R Z2188 u98 98),Z6002,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u64 Z2857 64),(R Z6944 u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3206 u125 125) u128 128),Z7147,(R u1 Z91 1)⟩,⟨(R u84 Z925 84),Z4336,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1533 93),Z5139,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z6343 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3462,(R Z7356 u98 98),(R Z321 u8 8)⟩,⟨Z1125,(R (R Z4753 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1830,Z5464,Z1830,Z1830⟩,⟨(R u113 Z2521 113),Z6683,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z534,Z3680,(R Z7502 u98 98),Z534⟩,⟨Z1254,(R (R Z4843 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2042,Z5718,Z2042,Z2042⟩,⟨Z2762,(R Z6845 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z3974 u8 8) u72 72),(R Z7691 u98 98),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,Z4962,Z1406,Z1406⟩,⟨(R Z2240 u99 99),(R Z6062 u98 98),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2891 u128 128),Z6971,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R u64 Z3280 64),Z7204,(R (R Z162 u8 8) u20 20)⟩,⟨(R u84 Z1016 84),Z4492,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1590 93),Z5209,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z6406,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z429,Z3505,(R Z7412 u80 80),Z429⟩,⟨Z1149,(R (R Z4772 u8 8) u72 72),Z1149,Z1149⟩,⟨(R u45 Z1885 45),Z5521,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2557 113),Z6753,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z557,Z3722,(R Z7526 u98 98),Z557⟩,⟨Z1317,(R (R Z4863 u8 8) u72 72),Z1317,Z1317⟩,⟨(R u45 Z2090 45),(R Z5766 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2781,Z6875,Z2781,Z2781⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4014 u8 8) u72 72),(R Z7742 u98 98),(R Z720 u80 80)⟩,⟨(R u60 Z1429 60),Z4995,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2257,Z6122,Z2257,Z2257⟩,⟨(R u60 Z2962 60),(R Z6999 u98 98),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3043 127),(R Z7074 u80 80),(R u65 Z27 65)⟩,⟨Z784,Z4082,Z7810,Z784⟩,⟨(R u29 Z1483 29),(R Z5032 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2294 u124 124),Z6210,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z244,Z3353,Z7267,Z244⟩,⟨(R u84 Z1036 84),(R Z4644 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2466,Z6503,Z2466,Z2466⟩⟩,⟨⟨Z489,Z3578,(R (R Z7447 u80 80) u98 98),Z489⟩,⟨Z1194,(R (R Z4809 u8 8) u72 72),Z1194,Z1194⟩,⟨Z1960,Z5588,Z1960,Z1960⟩,⟨(R u84 Z2661 84),Z6793,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z579,Z3794,(R Z7590 u98 98),Z579⟩,⟨Z1356,(R (R Z4892 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2159,Z5947,Z2159,Z2159⟩,⟨Z2841,Z6926,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R u60 Z3070 60) 64),Z7100,(R u1 Z44 1)⟩,⟨Z883,Z4194,Z883,Z883⟩,⟨(R u29 Z1505 29),Z5104,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R Z6298 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z293,Z3422,Z7308,Z293⟩,⟨Z1096,(R (R Z4738 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5431,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2509 113),Z6630,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z509,Z3635,(R Z7477 u80 80),Z509⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4829 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u35 Z1994 35),Z5653,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2742,Z6823,Z2742,Z2742⟩⟩,⟨⟨Z606,Z3861,(R Z7647 u98 98),Z606⟩,⟨Z1386,Z4926,Z1386,Z1386⟩,⟨(R u35 Z2198 35),Z6018,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2863,(R Z6949 u98 98),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R u127 Z3254 127),Z7161,(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z957 u20 20),Z4364,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1552,Z5144,Z1552,Z1552⟩,⟨(R u45 Z2339 45),Z6355,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z340,Z3467,Z7379,Z340⟩,⟨Z1134,(R (R Z4757 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1834,Z5476,Z1834,Z1834⟩,⟨(R u49 Z2525 49),Z6717,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z542,Z3688,Z7507,Z542⟩,⟨(R u29 Z1266 29),(R (R Z4849 u8 8) u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2056 u8 8),(R Z5725 u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2769,Z6858,Z2769,Z2769⟩⟩,⟨⟨Z682,(R (R Z3982 u8 8) u72 72),Z7705,Z682⟩,⟨Z1410,(R Z4971 u103 103),Z1410,Z1410⟩,⟨Z2244,Z6082,Z2244,Z2244⟩,⟨(R u113 Z2921 113),Z6976,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R u64 Z3284 64),Z7212,(R (R Z166 u8 8) u20 20)⟩,⟨(R u84 Z1020 84),(R Z4524 u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5224,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2395 45),Z6430,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3539,(R Z7423 u80 80),(R u65 Z446 65)⟩,⟨Z1155,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1155,Z1155⟩,⟨(R u109 Z1917 109),Z5528,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6759,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z561,Z3733,Z7541,Z561⟩,⟨Z1323,(R (R Z4869 u8 8) u72 72),Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z5775,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,Z6887,Z2785,Z2785⟩⟩,⟨⟨Z729,(R (R Z4024 u8 8) u72 72),(R Z7746 u98 98),Z729⟩,⟨(R u84 Z1441 84),Z5003,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2262 60),(R Z6131 u98 98),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z2982,Z7016,Z2982,Z2982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2993 u124 124),Z7028,(R u1 Z9 1)⟩,⟨Z750,(R (R Z4033 u8 8) u72 72),(R Z7754 u98 98),Z750⟩,⟨(R u84 Z1450 84),Z5008,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2273,Z6154,Z2273,Z2273⟩⟩,⟨⟨(R u84 Z183 84),Z3320,Z7235,(R u84 Z183 84)⟩,⟨(R u84 Z1025 84),Z4538,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u64 Z1624 64),(R Z5239 u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6454 u98 98),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z471,Z3547,(R Z7430 u80 80),Z471⟩,⟨Z1167,(R (R Z4782 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1935,Z5536,Z1935,Z1935⟩,⟨(R u49 Z2590 49),Z6773,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z566,Z3741,Z7547,Z566⟩,⟨Z1335,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1335,Z1335⟩,⟨Z2133,Z5803,Z2133,Z2133⟩,⟨(R Z2809 u63 63),(R Z6902 u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u60 Z3057 60) 64),(R Z7080 u80 80),(R u65 Z32 65)⟩,⟨Z796,Z4116,Z7823,Z796⟩,⟨(R u93 Z1489 93),Z5052,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),(R Z6235 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z265,Z3366,Z7280,Z265⟩,⟨(R u84 Z1041 84),Z4680,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1735 u33 33),Z5275,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6538 u98 98),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z498,Z3591,(R Z7461 u80 80),Z498⟩,⟨Z1199,(R (R Z4816 u8 8) u72 72),Z1199,Z1199⟩,⟨(R Z1972 u98 98),Z5604,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u84 Z2673 84),Z6801,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z585,Z3813,Z7613,Z585⟩,⟨Z1362,Z4906,Z1362,Z1362⟩,⟨Z2175,(R Z5970 u80 80),Z2175,Z2175⟩,⟨Z2847,(R (R Z6936 u80 80) u98 98),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 (R u29 Z3124 29) 45),Z7121,(R u65 Z66 65)⟩,⟨(R Z907 u20 20),(R Z4224 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1510 29),Z5116,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6318 u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z298,Z3451,Z7325,Z298⟩,⟨Z1111,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1111,Z1111⟩,⟨(R u35 Z1822 35),Z5441,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2514 113),Z6658,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z518,Z3645,Z7489,Z518⟩,⟨(R u84 Z1234 84),(R (R Z4834 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2031,Z5676,Z2031,Z2031⟩,⟨Z2754,Z6831,Z2754,Z2754⟩⟩,⟨⟨(R Z616 u80 80),Z3875,Z7668,(R Z616 u80 80)⟩,⟨Z1395,Z4931,Z1395,Z1395⟩,⟨Z2219,(R Z6042 u80 80),Z2219,Z2219⟩,⟨Z2873,Z6956,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7192 u80 80) u98 98),(R u65 Z116 65)⟩,⟨(R u84 Z967 84),(R Z4392 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1564 29),Z5155,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6371,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3493,(R Z7400 u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1142,(R (R Z4762 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1864,Z5504,Z1864,Z1864⟩,⟨(R u49 Z2531 49),Z6724,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z547,Z3708,Z7514,Z547⟩,⟨(R u93 Z1293 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5734,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2774,Z6864,Z2774,Z2774⟩⟩,⟨⟨Z694,(R (R Z3996 u8 8) u72 72),Z7714,Z694⟩,⟨Z1416,Z4981,Z1416,Z1416⟩,⟨Z2249,Z6106,Z2249,Z2249⟩,⟨(R u113 Z2939 113),Z6985,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2997,(R Z7053 u80 80),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),(R (R Z4044 u8 8) u72 72),(R Z7760 u98 98),(R Z772 u80 80)⟩,⟨(R Z1462 u124 124),Z5014,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2281,(R Z6174 u80 80),Z2281,Z2281⟩⟩,⟨⟨(R u1 Z195 1),Z3333,(R Z7249 u98 98),(R u1 Z195 1)⟩,⟨(R u84 Z1029 84),Z4553,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1637,Z5247,Z1637,Z1637⟩,⟨(R u64 Z2445 64),Z6474,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z480,Z3566,(R Z7437 u80 80),Z480⟩,⟨Z1178,(R (R Z4802 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1942,Z5549,Z1942,Z1942⟩,⟨(R u113 Z2605 113),(R Z6781 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z571,Z3760,Z7559,Z571⟩,⟨Z1345,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1345,Z1345⟩,⟨Z2145,(R Z5833 u103 103),Z2145,Z2145⟩,⟨(R u127 Z2818 127),Z6910,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 Z3061 60),(R Z7085 u98 98),(R u1 Z37 1)⟩,⟨(R Z803 u8 8),Z4138,Z7835,(R Z803 u8 8)⟩,⟨(R u93 Z1494 93),Z5064,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2308 45),Z6262,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z272,Z3375,(R Z7296 u80 80),Z272⟩,⟨(R u93 Z1076 93),Z4704,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u35 Z1773 35),Z5294,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u49 Z2491 49),(R Z6554 u98 98),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z502,Z3596,(R Z7465 u80 80),Z502⟩,⟨Z1205,(R (R Z4820 u8 8) u72 72),Z1205,Z1205⟩,⟨(R Z1976 u98 98),Z5615,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2708 113),Z6810,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z593,Z3823,Z7625,Z593⟩,⟨Z1374,Z4910,Z1374,Z1374⟩,⟨(R Z2184 u98 98),Z5986,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2852,(R Z6941 u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z88,Z3183,(R Z7131 u98 98),Z88⟩,⟨(R u84 Z922 84),Z4316,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1530 93),(R Z5130 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R Z6334 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z315,Z3456,Z7345,Z315⟩,⟨Z1120,(R (R Z4747 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u35 Z1826 35),Z5455,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u113 Z2518 113),Z6678,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z528,Z3672,Z7494,Z528⟩,⟨Z1242,(R (R Z4840 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2036,Z5708,Z2036,Z2036⟩,⟨Z2758,(R Z6841 u98 98),Z2758,Z2758⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3881,Z7680,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1402,Z4955,Z1402,Z1402⟩,⟨(R Z2236 u99 99),Z6054,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2885,Z6964,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 (R u60 Z3277 60) 64),(R Z7200 u80 80),(R u65 Z128 65)⟩,⟨(R u84 Z972 84),Z4456,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1581 93),(R Z5170 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2364 109),Z6386,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3500,(R Z7405 u80 80),(R u1 Z408 1)⟩,⟨Z1146,(R (R Z4769 u8 8) u72 72),Z1146,Z1146⟩,⟨(R Z1869 u99 99),(R Z5513 u103 103),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2552 113),(R Z6749 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z554,Z3716,(R Z7523 u98 98),Z554⟩,⟨Z1310,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1310,Z1310⟩,⟨(R Z2082 u72 72),Z5743,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2778,Z6871,Z2778,Z2778⟩⟩,⟨⟨Z715,(R (R Z4010 u8 8) u72 72),Z7724,Z715⟩,⟨(R u60 Z1423 60),Z4991,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2254 60),Z6114,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2956,(R Z6994 u98 98),Z2956,Z2956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3037 127),(R Z7068 u80 80),(R u65 Z24 65)⟩,⟨Z780,Z4065,Z7805,Z780⟩,⟨(R u29 Z1473 29),Z5019,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2291 u124 124),Z6190,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3341,(R Z7254 u98 98),(R u65 Z227 65)⟩,⟨(R u84 Z1033 84),Z4608,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5256,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u64 Z2454 64),(R Z6494 u98 98),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z485,Z3572,(R Z7442 u80 80),Z485⟩,⟨Z1190,(R (R Z4806 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1948,(R Z5560 u103 103),Z1948,Z1948⟩,⟨Z2628,(R Z6787 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z575,Z3767,Z7575,Z575⟩,⟨Z1353,(R (R Z4887 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2154,Z5899,Z2154,Z2154⟩,⟨(R u127 Z2831 127),Z6915,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u60 Z3066 60),Z7091,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4156,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),Z5092,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z6278,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z290,Z3410,(R Z7301 u80 80),Z290⟩,⟨(R u93 Z1088 93),(R (R Z4734 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5419,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2506 113),Z6610,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z506,Z3620,(R Z7471 u80 80),Z506⟩,⟨(R Z1223 u20 20),(R (R Z4826 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1987,(R Z5628 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z6819 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z600,Z3837,(R Z7644 u98 98),Z600⟩,⟨Z1383,Z4919,Z1383,Z1383⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u64 Z2858 64),Z6946,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R Z3207 u125 125) u128 128),Z7152,(R u35 (R u1 Z92 1) 35)⟩,⟨Z926,(R Z4338 u103 103),Z926,Z926⟩,⟨(R u93 Z1534 93),(R Z5140 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z322 u8 8),Z3463,(R Z7357 u98 98),(R Z322 u8 8)⟩,⟨Z1128,(R (R Z4754 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1831,(R Z5465 u103 103),Z1831,Z1831⟩,⟨Z2522,Z6713,Z2522,Z2522⟩⟩,⟨⟨Z536,Z3682,Z7504,Z536⟩,⟨(R u29 Z1255 29),(R (R Z4844 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z5719,Z2044,Z2044⟩,⟨Z2763,(R Z6846 u98 98),Z2763,Z2763⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z3976 u8 8) u72 72),(R Z7692 u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,Z4966,Z1407,Z1407⟩,⟨(R Z2241 u99 99),Z6070,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2892 u128 128),(R Z6972 u98 98),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u64 (R u60 Z3281 60) 64),Z7207,(R Z163 u8 8)⟩,⟨(R u84 Z1017 84),Z4500,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1591 93),Z5211,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2384 45),(R Z6410 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3506,(R (R Z7413 u80 80) u98 98),(R u65 Z434 65)⟩,⟨Z1151,(R (R Z4773 u8 8) u72 72),Z1151,Z1151⟩,⟨(R u45 Z1886 45),Z5523,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2574 u98 98),(R Z6754 u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z558,Z3724,(R Z7529 u98 98),Z558⟩,⟨Z1318,(R (R Z4864 u8 8) u72 72),Z1318,Z1318⟩,⟨(R u45 Z2095 45),Z5770,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2782,Z6876,Z2782,Z2782⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4016 u8 8) u72 72),(R Z7743 u98 98),(R Z721 u80 80)⟩,⟨(R u60 Z1432 60),Z4997,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2258 60),Z6126,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z2965,Z7010,Z2965,Z2965⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3044 127),(R Z7075 u80 80),(R u65 Z28 65)⟩,⟨Z787,Z4084,Z7818,Z787⟩,⟨(R u93 Z1484 93),Z5036,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6214,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z247,Z3355,Z7269,Z247⟩,⟨(R u84 Z1037 84),Z4656,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2472,Z6506,Z2472,Z2472⟩⟩,⟨⟨Z491,Z3582,(R (R Z7448 u80 80) u98 98),Z491⟩,⟨Z1195,(R (R Z4811 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1964,Z5596,Z1964,Z1964⟩,⟨(R u84 Z2664 84),Z6794,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z580,Z3795,(R Z7592 u98 98),Z580⟩,⟨Z1357,(R (R Z4894 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2162,Z5954,Z2162,Z2162⟩,⟨(R u64 Z2842 64),Z6929,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u60 Z3071 60) 64),Z7107,(R u1 Z45 1)⟩,⟨Z901,Z4196,Z901,Z901⟩,⟨(R u29 Z1506 29),Z5106,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),(R Z6302 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3427,(R Z7310 u98 98),(R Z294 u72 72)⟩,⟨Z1101,(R (R Z4739 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1818,Z5432,Z1818,Z1818⟩,⟨(R u113 Z2510 113),Z6634,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z510,Z3639,(R Z7480 u80 80),Z510⟩,⟨(R u84 Z1228 84),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u35 Z1995 35),Z5654,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2748,Z6824,Z2748,Z2748⟩⟩,⟨⟨Z607,Z3866,(R Z7649 u98 98),Z607⟩,⟨Z1389,Z4927,Z1389,Z1389⟩,⟨(R u35 Z2204 35),Z6022,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z2867,Z6951,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3255 127),Z7165,(R u1 Z102 1)⟩,⟨(R Z958 u20 20),Z4382,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1553,Z5146,Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6358,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z343,Z3471,Z7386,Z343⟩,⟨Z1135,(R (R Z4758 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1837,Z5477,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6718,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z543,Z3689,Z7508,Z543⟩,⟨(R u93 Z1281 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,(R Z5726 u103 103),Z2067,Z2067⟩,⟨Z2770,Z6859,Z2770,Z2770⟩⟩,⟨⟨Z685,(R (R Z3984 u8 8) u72 72),Z7706,Z685⟩,⟨Z1411,Z4972,Z1411,Z1411⟩,⟨(R u60 Z2245 60),Z6086,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2927 113),Z6977,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R u64 (R Z3288 u63 63) 64),Z7215,(R (R Z167 u8 8) u20 20)⟩,⟨(R u84 Z1021 84),Z4528,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5227 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2397 45),Z6434,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3540,(R (R Z7424 u80 80) u98 98),(R u65 Z447 65)⟩,⟨Z1156,(R (R Z4777 u8 8) u72 72),Z1156,Z1156⟩,⟨(R Z1920 u103 103),Z5530,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2579 49),Z6760,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z562,Z3735,Z7542,Z562⟩,⟨Z1327,(R (R Z4870 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z5777,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2786,(R Z6891 u98 98),Z2786,Z2786⟩⟩,⟨⟨Z745,(R (R Z4028 u8 8) u72 72),(R Z7748 u98 98),Z745⟩,⟨Z1442,(R Z5004 u103 103),Z1442,Z1442⟩,⟨Z2264,Z6138,Z2264,Z2264⟩,⟨Z2989,Z7017,Z2989,Z2989⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40126 ok40126)
