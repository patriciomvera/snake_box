import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s31802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 1153049057485979662) (lf 57349)) (node (lf 11745468585) (lf 878297596123529256) (lf 11745468585) (lf 11745468585)) (node (lf 12322848423588385046542) (lf 138552827412566) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9150666052579048063144) (lf 1044920335231418382) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1140957189) (lf 3359031) (lf 9076861023945032040484) (lf 1140957189)) (node (lf 104465887019174) (lf 918841539252813888) (lf 104465887019174) (lf 104465887019174)) (node (lf 12618104422856248672326) (lf 9371954888128416448552) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9372026984762366017710) (lf 129752774836280) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1252047979033059334) (lf 3211625) (lf 8560226107782356140102) (lf 1252047979033059334)) (node (lf 4362592311) (lf 138548129792016) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 8265096207105371308084) (lf 16980353237) (lf 16980353237)) (node (lf 139104933028021) (lf 140754334629998) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 57727112241189) (lf 954842291477438480) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 98967723868206) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 9371954912317672259668) (lf 6778560549) (lf 6778560549)) (node (lf 17249018101) (lf 140753058463752) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1597579) (lf 3260681) (lf 1062940778772611094) (lf 1597579)) (node (lf 12953395345) (lf 1144021519011135528) (lf 12953395345) (lf 12953395345)) (node (lf 62128917192781) (lf 7895981175048344272936) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930661) (lf 138004682096660) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 918828891447050372) (lf 3547567) (lf 1153035864956862502) (lf 918828891447050372)) (node (lf 11511056563710617616424) (lf 1117002666804314179) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2040023) (lf 8265060173910305767468) (lf 2040023) (lf 2040023)) (node (lf 132507192107241) (lf 1130533261996294212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 319523) (lf 3391859) (lf 9076861048134287851600) (lf 319523)) (node (lf 175926223028284) (lf 6715425569931664982032) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 9150503894947532996662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440377399) (lf 140747017928712) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 3020251147) (lf 13087637548) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035269) (lf 117659824472116) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986864231) (lf 85221680726024) (lf 7986864231) (lf 7986864231)) (node (lf 114852565098911132447113276) (lf 1098955282677137420) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221798021) (lf 3326231) (lf 140750776483862) (lf 13221798021)) (node (lf 12148170899) (lf 1080958479508570156) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 7822239234749645635624) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104396091597) (lf 747687708499165220) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9346855575561) (lf 3539277) (lf 140750776483896) (lf 9346855575561)) (node (lf 1548443) (lf 1008922875703066708) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 9371765740242601426990) (lf 680011) (lf 680011)) (node (lf 16175145169) (lf 1130538759688732742) (lf 16175145169) (lf 16175145169))) (node (node (lf 99517413499013) (lf 3539321) (lf 1153056760912593012) (lf 99517413499013)) (node (lf 1728707) (lf 8265060158517142978576) (lf 1728707) (lf 1728707)) (node (lf 827459) (lf 8265096213702441074752) (lf 827459) (lf 827459)) (node (lf 140204444672183) (lf 1044926379994693640) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11068316684945203691532) (lf 13422362691) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 112163071557696) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 138002668584968) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304358887615) (lf 1153029266142167052) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 40133315338247) (lf 3309863) (lf 1071946878650089508) (lf 40133315338247)) (node (lf 134702322573477) (lf 864790095440904244) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 9371846801737359360040) (lf 1744981) (lf 1744981)) (node (lf 62129856897071) (lf 1044926383417786406) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940557) (lf 3539291) (lf 7674737355146901635140) (lf 14026940557)) (node (lf 532541) (lf 1144046257687216240) (lf 532541) (lf 532541)) (node (lf 9224371956932425629850) (lf 9150593962542034059310) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528306159669) (lf 1130534363923857512) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 88859811120685952352403462) (lf 107214061027363) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839069255) (lf 136350717116456) (lf 5839069255) (lf 5839069255)) (node (lf 1925315) (lf 9298167929425630068808) (lf 1925315) (lf 1925315)) (node (lf 2039929) (lf 1107993268392067080) (lf 2039929) (lf 2039929))) (node (node (lf 61027123585063) (lf 16107724912) (lf 61027123585063) (lf 61027123585063)) (node (lf 121509793800333) (lf 116561923440716) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751456828358694338600) (lf 1130511268005314572) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304358772929) (lf 7674584203072756809742) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 548883) (lf 3293443) (lf 936838887815544852) (lf 548883)) (node (lf 12953444521) (lf 900812289282998307) (lf 12953444521) (lf 12953444521)) (node (lf 5436448841) (lf 138553498501216) (lf 5436448841) (lf 5436448841)) (node (lf 9150666052578913616040) (lf 140747891392526) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3020005381) (lf 3309881) (lf 1044926379994841126) (lf 3020005381)) (node (lf 135252682399910) (lf 1008911880586788928) (lf 135252682399910) (lf 135252682399910)) (node (lf 14967038151) (lf 7379481350381815316524) (lf 14967038151) (lf 14967038151)) (node (lf 1144045712696983726) (lf 138005084799032) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 4093812749) (lf 3342697) (lf 9076734941847163109446) (lf 4093812749)) (node (lf 8523341879) (lf 6715371526736136437776) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 9371954894725486215220) (lf 6510338135) (lf 6510338135)) (node (lf 139104664461493) (lf 639588113840177160) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31338833158153) (lf 1080943082922860560) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 112161863598126) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 9371954913417183887446) (lf 15638241445) (lf 15638241445)) (node (lf 2056315) (lf 140753326931976) (lf 2056315) (lf 2056315)))) (node (node (node (lf 872488965) (lf 3195149) (lf 140748628738070) (lf 872488965)) (node (lf 1080969475363537064) (lf 819749701120606252) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 53331750363153) (lf 9371720700947792756776) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722466349) (lf 137999849668630) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3154255887) (lf 3260741) (lf 9076861025044543668262) (lf 3154255887)) (node (lf 516157) (lf 1144024269602144328) (lf 516157) (lf 516157)) (node (lf 16711852233) (lf 9150548925446248644652) (lf 16711852233) (lf 16711852233)) (node (lf 16175194345) (lf 1130538759554515012) (lf 16175194345) (lf 16175194345))) (node (node (lf 1368227) (lf 3309941) (lf 1153055658985029712) (lf 1368227)) (node (lf 17248559295) (lf 9297969740255699828752) (lf 17248559295) (lf 17248559295)) (node (lf 193520556802128) (lf 8265105215404137693238) (lf 193520556802128) (lf 193520556802128)) (node (lf 69826975260759) (lf 114354578178056) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11745468587) (lf 12080021539) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 138550545711156) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 90170355646472) (lf 7986798631) (lf 7986798631)) (node (lf 9445872513900345000124) (lf 7674584201973245181964) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543577607) (lf 3473693) (lf 140751447654422) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 1135014320024813612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8855446076609772716176) (lf 9150404808059149271080) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 139104127590573) (lf 1044925283906158628) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1224988445433233416) (lf 3342675) (lf 1098992666072973368) (lf 1224988445433233416)) (node (lf 1564827) (lf 1008923977362178134) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 9150485876150976970798) (lf 1810635) (lf 1810635)) (node (lf 7986913395) (lf 1044949473161969744) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412526040113757855906) (lf 3391869) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 9372062961325334003728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 8855446067257749012544) (lf 942147) (lf 942147)) (node (lf 140204310421719) (lf 108856349229064) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11068532865973856010252) (lf 13691805772) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947084) (lf 131954281152576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 57731273269289) (lf 138004547862536) (lf 57731273269289) (lf 57731273269289)) (node (lf 9445881521099733975230) (lf 9076734909961325903884) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79791760605864921497911300) (lf 3375405) (lf 8560172045895129923620) (lf 79791760605864921497911300)) (node (lf 134153036538034) (lf 963877534721294388) (lf 134153036538034) (lf 134153036538034)) (node (lf 12544308438262509879364) (lf 8855355982071061905448) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826438324271) (lf 1130534359494672422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5570207763) (lf 3440993) (lf 1153030369411907652) (lf 5570207763)) (node (lf 8389107765) (lf 94567664025616) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 8264961099116549947444) (lf 8389402717) (lf 8389402717)) (node (lf 68727597867061) (lf 140754334580840) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 127004935774343) (lf 13087408144) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217821732469624815622) (lf 98967589650476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 8855401037858544992332) (lf 1597603) (lf 1597603)) (node (lf 66528306077753) (lf 1098987168514752520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11142328842320922066958) (lf 16644595832) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707800064226900869260) (lf 136353133035596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404873) (lf 1130531059214909452) (lf 132506789404873) (lf 132506789404873)) (node (lf 141304224686305) (lf 1153012773601722382) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1108015258624950292) (lf 1204357)) (node (lf 16174817455) (lf 954870334661230632) (lf 16174817455) (lf 16174817455)) (node (lf 6510223433) (lf 139654083887216) (lf 6510223433) (lf 6510223433)) (node (lf 15906726059) (lf 137999849668628) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 3522875) (lf 1153029267886997542) (lf 112709673787531)) (node (lf 66524279136309) (lf 1144019869408149568) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430150857) (lf 7896026213243641315372) (lf 14430150857) (lf 14430150857)) (node (lf 62129856913489) (lf 891820488761327684) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 156136825651212) (lf 3162479) (lf 1153049061244076102) (lf 156136825651212)) (node (lf 17114341567) (lf 8855193839290336739344) (lf 17114341567) (lf 17114341567)) (node (lf 8523604055) (lf 9371810780636921724982) (lf 8523604055) (lf 8523604055)) (node (lf 9298276040563618513076) (lf 1062926485121237000) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10920940896786378440740) (lf 1134986279256612880) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12101532530700077006856) (lf 131953073193006) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443547845) (lf 9298240000213807661152) (lf 16443547845) (lf 16443547845)) (node (lf 2072827) (lf 6051171644292049518604) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409392645) (lf 3522833) (lf 936856480001851414) (lf 1409392645)) (node (lf 1080969475229286544) (lf 900814488306475052) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 132505178579145) (lf 6715425583125804515368) (lf 132505178579145) (lf 132505178579145)) (node (lf 110016382146554406048989228) (lf 138002668584982) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96216999387271) (lf 3211591) (lf 891820483057057848) (lf 96216999387271)) (node (lf 516147) (lf 1008918479804039244) (lf 516147) (lf 516147)) (node (lf 2040033) (lf 9298167914032467279916) (lf 2040033) (lf 2040033)) (node (lf 141303419347177) (lf 936857584546742342) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 29140078370853) (lf 3277175) (lf 1153052362060709992) (lf 29140078370853)) (node (lf 1597507) (lf 7822284257551779889168) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 9371954895824997842998) (lf 17248821469) (lf 17248821469)) (node (lf 65427854778423) (lf 90163711868936) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 15772016811) (lf 12215148598) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 112162400469046) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 10402332680) (lf 15638257863) (lf 15638257863)) (node (lf 14093884496544902529118) (lf 7305658327697637818380) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 7674593222366639472676) (lf 2617368583)) (node (lf 64325255864357) (lf 864786796906020910) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 8265006128515753967656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167084) (lf 1130537657895387172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956877) (lf 3359063) (lf 1099005860212703288) (lf 9731956877)) (node (lf 2056371) (lf 1080987068958376032) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 8855355985369596788782) (lf 1827019) (lf 1827019)) (node (lf 16443662547) (lf 1130534362313244752) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 100066832859176) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 9372062987713613070400) (lf 1990885) (lf 1990885)) (node (lf 140204310192311) (lf 135247849521160) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15906218149) (lf 14362001475) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 112163608428616) (lf 130305886871749) (lf 130305886871749)) (node (lf 57731139051561) (lf 138005219033096) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304359002353) (lf 1153051256375050252) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1006739467) (lf 3359023) (lf 8560226089090658467876) (lf 1006739467)) (node (lf 1499191) (lf 954870335600754742) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 8265096200508301541416) (lf 14832804037) (lf 14832804037)) (node (lf 140203907735787) (lf 140754334040102) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3556941829) (lf 3539297) (lf 9076734940747651481668) (lf 3556941829)) (node (lf 12953559221) (lf 105562780467216) (lf 12953559221) (lf 12953559221)) (node (lf 761941) (lf 8265006135112823734324) (lf 761941) (lf 761941)) (node (lf 68727329169461) (lf 1108015261108060268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6715398561535624495238) (lf 783705504496336912) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 112161729380396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 9298167931624653324364) (lf 7852597349) (lf 7852597349)) (node (lf 1693419988130267192) (lf 1062963868517138440) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 16040452267) (lf 16913031292) (lf 16040452267) (lf 16040452267)) (node (lf 7449747527) (lf 123159530176596) (lf 7449747527) (lf 7449747527)) (node (lf 136905372803301) (lf 1130537656284774412) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482770506747171700960) (lf 8781532962685419290638) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 882796790993436694) (lf 1204359)) (node (lf 16174653609) (lf 1080971124227833896) (lf 16174653609) (lf 16174653609)) (node (lf 6510223377) (lf 6715389554328785485864) (lf 6510223377) (lf 6510223377)) (node (lf 68727060930667) (lf 138002668584980) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774698310208405636) (lf 3440961) (lf 8707800042780114944038) (lf 774698310208405636)) (node (lf 35737953542185) (lf 954873085252239432) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711950551) (lf 8265006130714777223212) (lf 16711950551) (lf 16711950551)) (node (lf 13577312605488510992464) (lf 1130517868833275972) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1843393) (lf 3457393) (lf 9003056057440805912656) (lf 1843393)) (node (lf 1581121) (lf 6641602564839673528336) (lf 1581121) (lf 1581121)) (node (lf 17114587351) (lf 9150485880549023481910) (lf 17114587351) (lf 17114587351)) (node (lf 9298276040562678857908) (lf 936826793187459080) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15637749927) (lf 1144021517400522768) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 105565196386356) (lf 14027399367) (lf 14027399367)) (node (lf 7449944167) (lf 9372063014101892137072) (lf 7449944167) (lf 7449944167)) (node (lf 2072701) (lf 7674485122781442850828) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3162391) (lf 1062958370958917654) (lf 4630683653)) (node (lf 7717969971) (lf 954870334929666092) (lf 7717969971) (lf 7717969971)) (node (lf 132505178579089) (lf 8264952085320225423400) (lf 132505178579089) (lf 132505178579089)) (node (lf 139104127639757) (lf 138004682096662) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95667176464522) (lf 3457353) (lf 140750642249784) (lf 95667176464522)) (node (lf 11585104751533025017898) (lf 1135019267223158860) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761931) (lf 8264952088618760306734) (lf 761931) (lf 761931)) (node (lf 17248952557) (lf 1062958374113345606) (lf 17248952557) (lf 17248952557))) (node (node (lf 88255274414894044026257412) (lf 3408249) (lf 9076897092324469669996) (lf 88255274414894044026257412)) (node (lf 680003) (lf 7822320286348798918672) (lf 680003) (lf 680003)) (node (lf 1843409) (lf 9372080996614564446262) (lf 1843409) (lf 1843409)) (node (lf 140204444672243) (lf 140748494503944) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 24741897609229) (lf 12886237248) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 136351656640566) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 108862053597192) (lf 16040911015) (lf 16040911015)) (node (lf 115457101795695841518534718) (lf 936825693676175372) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 891802890870915108) (lf 11208351879)) (node (lf 93091568025198314593337380) (lf 954870335063883822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 8265042157312772997160) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 137999849816102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14026940559) (lf 3391835) (lf 140753326932024) (lf 14026940559)) (node (lf 9224227824150015983770) (lf 1144037463741677664) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 8265105211006091182126) (lf 2056403) (lf 2056403)) (node (lf 9224480056519836713138) (lf 140754334384208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 88858040197222780681601030) (lf 3408255) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 116559507521576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 8855355999663247949896) (lf 1990887) (lf 1990887)) (node (lf 9372063017957968232630) (lf 1044942872669356040) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1433647) (lf 15033172035) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 131954818023496) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500509225) (lf 137998104707084) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304358969569) (lf 882783596853772302) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1155085) (lf 3277107) (lf 9076734923155465437220) (lf 1155085)) (node (lf 65424767508503) (lf 1135007172595253302) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 9150548923247225389096) (lf 1761367) (lf 1761367)) (node (lf 140203907735727) (lf 114357464334392) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832446984211) (lf 3260771) (lf 1153049061109858372) (lf 47832446984211)) (node (lf 16980091061) (lf 117657408552976) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 8265042163909842763828) (lf 15101305045) (lf 15101305045)) (node (lf 139104664576213) (lf 140754334613612) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8486322024707295297670) (lf 878307490117713936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 131952938975276) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 9372062994310682837068) (lf 7315693637) (lf 7315693637)) (node (lf 141303956300009) (lf 140751447654408) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12819226767) (lf 17047249022) (lf 12819226767) (lf 12819226767)) (node (lf 7449698319) (lf 139652204838996) (lf 7449698319) (lf 7449698319)) (node (lf 136905372803273) (lf 747675611723776014) (lf 136905372803273) (lf 136905372803273)) (node (lf 9482770504547611443392) (lf 8781587005880947834894) (lf 9482770504547611443392) (lf 9482770504547611443392)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 9076861011850404134926) (lf 155653)) (node (lf 12953444525) (lf 810740302842593320) (lf 12953444525) (lf 12953444525)) (node (lf 12322920488879407054862) (lf 139652339056726) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 8855486620552901755048) (lf 1130531059349127182) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3020038157) (lf 3178809) (lf 1153051257985663012) (lf 3020038157)) (node (lf 1107989974220161190) (lf 954868685058244672) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12617996332616565440534) (lf 9150666016837537234984) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1080995317913796782) (lf 138004547862584) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256777044238822162438) (lf 3228009) (lf 8707800060372300988486) (lf 10256777044238822162438)) (node (lf 4362592303) (lf 139647641436176) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 8855446060660679245876) (lf 16980353229) (lf 16980353229)) (node (lf 136905641205941) (lf 1130538762775740532) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31338833174537) (lf 954870333050617872) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 100067235512366) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 9372062998708729348180) (lf 15906709733) (lf 15906709733)) (node (lf 16712114409) (lf 1071986461069115400) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1597587) (lf 3293449) (lf 1071947978161569814) (lf 1597587)) (node (lf 16174817449) (lf 878297596391964716) (lf 16174817449) (lf 16174817449)) (node (lf 53331750395921) (lf 8264916056523206393896) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722662957) (lf 138005084798996) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 918828891648401540) (lf 3178821) (lf 8707908129171172032550) (lf 918828891648401540)) (node (lf 11511308765289750364200) (lf 1135017065582231619) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101239497) (lf 9298077842039919706156) (lf 15101239497) (lf 15101239497)) (node (lf 16175194349) (lf 1130534361507938372) (lf 16175194349) (lf 16175194349))) (node (node (lf 352291) (lf 3506547) (lf 1153051260938453072) (lf 352291)) (node (lf 175926223028280) (lf 7084360451406527102992) (lf 175926223028280) (lf 175926223028280)) (node (lf 193520556818524) (lf 9371864823832450269238) (lf 193520556818524) (lf 193520556818524)) (node (lf 69827109511255) (lf 91262015422472) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7181017131) (lf 11677319203) (lf 7181017131) (lf 7181017131)) (node (lf 15638012101) (lf 123157382692916) (lf 15638012101) (lf 15638012101)) (node (lf 7449927751) (lf 137998238859272) (lf 7449927751) (lf 7449927751)) (node (lf 141304224719085) (lf 140746883760140) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 107763146522757) (lf 3375389) (lf 1044949469739221014) (lf 107763146522757)) (node (lf 16308936883) (lf 1080971124496269356) (lf 16308936883) (lf 16308936883)) (node (lf 1080978823225868432) (lf 7896026211044618059816) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 139104396091565) (lf 1130494776941264932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898509) (lf 3359055) (lf 1044949469739221048) (lf 44531361898509)) (node (lf 2056381) (lf 1008922877850550356) (lf 2056381) (lf 2056381)) (node (lf 12765696389844770111562) (lf 8265006131814288850990) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 17248952529) (lf 140750777180230) (lf 17248952529) (lf 17248952529))) (node (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8855355968876922372112) (lf 1613893) (lf 1613893)) (node (lf 827427) (lf 8265105220901695832128) (lf 827427) (lf 827427)) (node (lf 136905775440087) (lf 1062940778772611080) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11068532865973856059428) (lf 13423370312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 116561118134336) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 127553751547912) (lf 1908841) (lf 1908841)) (node (lf 140204310388959) (lf 9076689873965052117004) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 40134926016521) (lf 3326247) (lf 140748494667812) (lf 40134926016521)) (node (lf 134702859460773) (lf 900827139937992756) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 7822338313941447966760) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523751535) (lf 1130531060959739942) (lf 8523751535) (lf 8523751535))) (node (node (lf 1712273) (lf 3318163) (lf 8560181070686570725444) (lf 1712273)) (node (lf 8389140541) (lf 1135043456478969976) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 9298167915131978907694) (lf 1810525) (lf 1810525)) (node (lf 68727329415253) (lf 1130537662458789992) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100617059377319) (lf 116561319460899) (lf 100617059377319) (lf 100617059377319)) (node (lf 6912925767) (lf 138549740404776) (lf 6912925767) (lf 6912925767)) (node (lf 1925283) (lf 8265096220299510841420) (lf 1925283) (lf 1925283)) (node (lf 66528440393833) (lf 140750642249736) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 61026049777679) (lf 16643981347) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 117661435084876) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807751488355205487591464) (lf 1130512367516958732) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141304224751857) (lf 8560027918612425900046) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 140748494503956) (lf 77978150488493595035746308)) (node (lf 11745435793) (lf 900827139132686376) (lf 11745435793) (lf 11745435793)) (node (lf 6510223437) (lf 139653010145376) (lf 6510223437) (lf 6510223437)) (node (lf 7449976939) (lf 140754333843470) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167489029) (lf 3359035) (lf 1062940778772758566) (lf 5167489029)) (node (lf 1107989974220161190) (lf 1080969474624847936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16577650887) (lf 8264925065921484406828) (lf 16577650887) (lf 16577650887)) (node (lf 1974385) (lf 138005219033144) (lf 1974385) (lf 1974385))) (node (node (lf 156134677839884) (lf 3178861) (lf 1153035867104346182) (lf 156134677839884)) (node (lf 8523341871) (lf 7379454313390888255504) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 7896071254737473241142) (lf 794719) (lf 794719)) (node (lf 139104664330421) (lf 747674506507681800) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 57728185999397) (lf 1080971122617221136) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532530700077023300) (lf 116559910174766) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16443613413) (lf 9150666042126304673878) (lf 16443613413) (lf 16443613413)) (node (lf 1024123) (lf 140753461166088) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409359877) (lf 3375377) (lf 108856349229078) (lf 1409359877)) (node (lf 1080959579624636560) (lf 878301994438541356) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 62127843385361) (lf 7379481348182792060968) (lf 62127843385361) (lf 62127843385361)) (node (lf 68726792429613) (lf 16844783638) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3154239499) (lf 3293509) (lf 1153051258119880742) (lf 3154239499)) (node (lf 499763) (lf 954875284275494988) (lf 499763) (lf 499763)) (node (lf 1745097) (lf 9371909854331165917228) (lf 1745097) (lf 1745097)) (node (lf 141303419363537) (lf 140750642962500) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1400995) (lf 3342709) (lf 1153056758496673872) (lf 1400995)) (node (lf 1581245) (lf 7084369458605781860368) (lf 1581245) (lf 1581245)) (node (lf 1843423) (lf 8855401025763917086774) (lf 1843423) (lf 1843423)) (node (lf 69826975260727) (lf 127550328324104) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11611234443) (lf 12080930868) (lf 11611234443) (lf 11611234443)) (node (lf 630859) (lf 139650057355316) (lf 630859) (lf 630859)) (node (lf 6912794663) (lf 137999715434504) (lf 6912794663) (lf 6912794663)) (node (lf 9445872513899808129212) (lf 8781388846397831544844) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617319431) (lf 3490077) (lf 140753058463766) (lf 2617319431)) (node (lf 1482805) (lf 1144008874291871788) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 9297978760649094119464) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 1130531060825522212) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080250851340) (lf 3391829) (lf 1107999865461932088) (lf 1225023080250851340)) (node (lf 2056383) (lf 1117010366271782998) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 9298059828740921819182) (lf 2056413) (lf 2056413)) (node (lf 7852679219) (lf 1130531063778312272) (lf 7852679219) (lf 7852679219))) (node (node (lf 8412490009117514285188) (lf 3416479) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 94569274638376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 9150593972437638709312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310421687) (lf 114354578456584) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11611234469) (lf 14228414548) (lf 11611234469) (lf 11611234469)) (node (lf 114912724082885) (lf 136352327729216) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642341) (lf 130852286480392) (lf 66528037642341) (lf 66528037642341)) (node (lf 9445881521099197104318) (lf 1153035863212032012) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205152082650513412) (lf 3391789) (lf 7674737337554715590692) (lf 9740205152082650513412)) (node (lf 134152566751396) (lf 1008905283517022260) (lf 134152566751396) (lf 134152566751396)) (node (lf 12544200348022960848916) (lf 9150503887250951602216) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7449960495) (lf 1130537658029604902) (lf 7449960495) (lf 7449960495))) (node (node (lf 115460667555987) (lf 3473761) (lf 8560226106682844512324) (lf 115460667555987)) (node (lf 499757) (lf 95667175669776) (lf 499757) (lf 499757)) (node (lf 794717) (lf 9150404814656219037748) (lf 794717) (lf 794717)) (node (lf 66528306044981) (lf 1071986464089030764) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 100617059360903) (lf 878294295977984016) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789314) (lf 100067101294636) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 9371909871923351961676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1693419988264583272) (lf 1107994367903711240) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11142328850567594852366) (lf 16912449571) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 138552156323916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789404841) (lf 1062934733606715404) (lf 132506789404841) (lf 132506789404841)) (node (lf 141304224686273) (lf 936826793187803150) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 891802890870751254) (lf 1335429)) (node (lf 16174669969) (lf 1008898686447255592) (lf 16174669969) (lf 16174669969)) (node (lf 7583965257) (lf 138555109113976) (lf 7583965257) (lf 7583965257)) (node (lf 16040943787) (lf 16844783636) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 3350935) (lf 7674737338654227218470) (lf 112711552835723)) (node (lf 35737953558569) (lf 1144021520621748288) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711868629) (lf 8264961094718503436332) (lf 16711868629) (lf 16711868629)) (node (lf 62129722695761) (lf 891820486613844036) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1279072875734794252) (lf 3285391) (lf 9076861042636729712710) (lf 1279072875734794252)) (node (lf 12819292335) (lf 9150341744470226436112) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 7896107283534492270646) (lf 1040479) (lf 1040479)) (node (lf 9298276040563618382004) (lf 140746883694600) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10920940896786378424328) (lf 1135014318145765392) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912455614661) (lf 136351119769646) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 9372026976508780085344) (lf 16443547813) (lf 16443547813)) (node (lf 2089211) (lf 6124958620587021942796) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 1044942872669356054) (lf 2483134469)) (node (lf 1466419) (lf 900827139401121836) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 7379508369780556333096) (lf 114912724066449) (lf 114912724066449)) (node (lf 110016824868412175078228012) (lf 138004279394326) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 783705509597364358) (lf 3260743) (lf 936856480001851448) (lf 783705509597364358)) (node (lf 516139) (lf 1080976071694614604) (lf 516139) (lf 516139)) (node (lf 2040009) (lf 9371954890327439704108) (lf 2040009) (lf 2040009)) (node (lf 132507057856721) (lf 1130517868967493702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88253503491431971867082756) (lf 3309943) (lf 1153055660595642472) (lf 88253503491431971867082756)) (node (lf 565315) (lf 9150449830861283524624) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 9150666024534118629430) (lf 1843421) (lf 1843421)) (node (lf 113039213253971786519593014) (lf 936838887815544840) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 15771984011) (lf 12214362166) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 117659958689846) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 16844783624) (lf 15638257831) (lf 15638257831)) (node (lf 14093884496544902529086) (lf 7674593209172499939340) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 8560036937906308562980) (lf 2617434119)) (node (lf 64325255864341) (lf 900815587818102830) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 7527172394363048755240) (lf 14430150867) (lf 14430150867)) (node (lf 8855504637150434525356) (lf 140748495478820) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731956877) (lf 3424599) (lf 140753058463800) (lf 9731956877)) (node (lf 1400987) (lf 1117015865977405536) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 9150503890549486485550) (lf 2056415) (lf 2056415)) (node (lf 16443662515) (lf 1130537660848177232) (lf 16443662515) (lf 16443662515))) (node (node (lf 30239724216359) (lf 3539325) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747289221) (lf 105564391079976) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 7822338331533634011208) (lf 1876163) (lf 1876163)) (node (lf 135805189939383) (lf 17180327944) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15906218125) (lf 14362894422) (lf 15906218125) (lf 15906218125)) (node (lf 112713566560397) (lf 116561655005256) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642313) (lf 17181138952) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304359002337) (lf 1153055654421626892) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 5033271307) (lf 3408175) (lf 8707800041680603316260) (lf 5033271307)) (node (lf 31339772796967) (lf 963870386754863158) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443482325) (lf 8855392010868080934952) (lf 16443482325) (lf 16443482325)) (node (lf 132507192090799) (lf 138001863180344) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5704425477) (lf 3162467) (lf 1153035866970128452) (lf 5704425477)) (node (lf 12953559213) (lf 109960827043856) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 8855301945472603127860) (lf 8389369933) (lf 8389369933)) (node (lf 112434528969722038816768052) (lf 1108015258960576620) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8486322024707362447522) (lf 878297594512916496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 116559775957036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 9371954907919625748556) (lf 7047258181) (lf 7047258181)) (node (lf 141303956300021) (lf 1071971067906097160) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12819226791) (lf 17046683683) (lf 12819226791) (lf 12819226791)) (node (lf 5436399631) (lf 131955623329876) (lf 5436399631) (lf 5436399631)) (node (lf 132506789388457) (lf 140747891376140) (lf 132506789388457) (lf 132506789388457)) (node (lf 9482770506747171700928) (lf 1153029266276384782) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 891803990382395414) (lf 1335431)) (node (lf 12953428113) (lf 1116999921246863400) (lf 12953428113) (lf 12953428113)) (node (lf 7583965201) (lf 7379472340983537303592) (lf 7583965201) (lf 7583965201)) (node (lf 62129722712109) (lf 138004279394324) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 918813498284261508) (lf 3473729) (lf 8781587019075087368230) (lf 918813498284261508)) (node (lf 66524816023605) (lf 963880284506996808) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843415) (lf 7527172396562072010796) (lf 1843415) (lf 1843415)) (node (lf 1657386792662171728) (lf 1044942876092203076) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 15101075601) (lf 3482023) (lf 9076843033735778336848) (lf 15101075601)) (node (lf 1441187619047702584) (lf 7379472327789397770256) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 139653010940118) (lf 9298059833138968330294) (lf 139653010940118) (lf 139653010940118)) (node (lf 2023543) (lf 1044913185854963720) (lf 2023543) (lf 2023543))) (node (node (lf 15637749925) (lf 11275624488) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035271) (lf 109963242962996) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986815079) (lf 9372081032898448162936) (lf 7986815079) (lf 7986815079)) (node (lf 14020088513050675347516) (lf 9002650696090946486284) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630814725) (lf 3211543) (lf 1071965570347876374) (lf 4630814725)) (node (lf 7717937171) (lf 963877534184423468) (lf 7717937171) (lf 7717937171)) (node (lf 132506252353737) (lf 8855247895680004816936) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127639725) (lf 138005084798998) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95667176464518) (lf 3391821) (lf 936857579513495608) (lf 95667176464518)) (node (lf 1564861) (lf 1135019269370642508) (lf 1564861) (lf 1564861)) (node (lf 1007709) (lf 7084369475098456277038) (lf 1007709) (lf 1007709)) (node (lf 16175177937) (lf 1130533262130511942) (lf 16175177937) (lf 16175177937))) (node (node (lf 99517413531813) (lf 3424633) (lf 1153055660864077932) (lf 99517413531813)) (node (lf 1614019) (lf 8855337954478412857360) (lf 1614019) (lf 1614019)) (node (lf 2105569) (lf 7822320312737077985344) (lf 2105569) (lf 2105569)) (node (lf 136905775538359) (lf 91263223513096) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 59926403964941) (lf 12885450816) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 138550679928886) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781959) (lf 138001997414408) (lf 16577781959) (lf 16577781959)) (node (lf 141304358953199) (lf 1044912086343680012) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 936838887815708708) (lf 13355835527)) (node (lf 93091568025198314593337364) (lf 1080959579020197934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 8855337967672552390696) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1130511269750145062) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 3440987) (lf 140753461166136) (lf 14026940559)) (node (lf 1548349) (lf 1117024662070427760) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 8855401021365870575662) (lf 1728667) (lf 1728667)) (node (lf 2007157) (lf 1062977065811017832) (lf 2007157) (lf 2007157))) (node (node (lf 88859811120685952419553314) (lf 3473791) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670170696942895236) (lf 117659019165736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 9298077857433082495048) (lf 1892547) (lf 1892547)) (node (lf 9150697582724241866934) (lf 1062957271447273480) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 25841409253391) (lf 15033983072) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 136352864600136) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205487820872) (lf 1130494775330652172) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304358969537) (lf 891790796242731022) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1140957195) (lf 3391797) (lf 1153035864822644772) (lf 1140957195)) (node (lf 65424633159703) (lf 1135014320695902262) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 8855446054063609479208) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203773485231) (lf 138002668585016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832446984199) (lf 3309923) (lf 9076861041537218084932) (lf 47832446984199)) (node (lf 16980091053) (lf 123154966773776) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 9298059832039456702516) (lf 15101305037) (lf 15101305037)) (node (lf 139104664576181) (lf 1130537662861443182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1384489) (lf 900799095143686160) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 136350985551916) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 8855446078252865290324) (lf 7315693605) (lf 7315693605)) (node (lf 17249018103) (lf 1062977062656868360) (lf 17249018103) (lf 17249018103))) (node (node (lf 16040452239) (lf 774711497837576227) (lf 16040452239) (lf 16040452239)) (node (lf 7449862215) (lf 123159664394326) (lf 7449862215) (lf 7449862215)) (node (lf 132506789159081) (lf 1130494775464869902) (lf 132506789159081) (lf 132506789159081)) (node (lf 9482761497348356702400) (lf 9002947934765865107470) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 286727) (lf 3260675) (lf 1153052356020912142) (lf 286727)) (node (lf 11745468561) (lf 819747502097350696) (lf 11745468561) (lf 11745468561)) (node (lf 12322920488879407022094) (lf 131956428636256) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 9150634525732254580904) (lf 1062934733740933134) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5167521805) (lf 3211577) (lf 1153052357497307172) (lf 5167521805)) (node (lf 135252682399922) (lf 954870336271843392) (lf 135252682399922) (lf 135252682399922)) (node (lf 12618104422856248672278) (lf 9372026945722454507560) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1144046262788374702) (lf 130852286480440) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1269907) (lf 3260777) (lf 8781587036667273412678) (lf 1269907)) (node (lf 8523358271) (lf 6346436645261274316816) (lf 8523358271) (lf 8523358271)) (node (lf 1135030266232471756) (lf 9150593965840568942644) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905641074869) (lf 140754334679156) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 57728185999399) (lf 1008895936393117712) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 105564793733166) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 8855446079352376918102) (lf 16443580645) (lf 16443580645)) (node (lf 17249018089) (lf 1099008059235991560) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 1098969576328445974) (lf 7158066364012550996100)) (node (lf 16174620817) (lf 810742501865848876) (lf 16174620817) (lf 16174620817)) (node (lf 62127843418129) (lf 9150359772062875484200) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930637) (lf 138005219033108) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3195205) (lf 1153049059096592422) (lf 1171471)) (node (lf 11511308769138242404392) (lf 1135017070347386952) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16711950549) (lf 8265096202707324796972) (lf 16711950549) (lf 16711950549)) (node (lf 141303419363561) (lf 1098986071620747332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 417827) (lf 3178869) (lf 9076870055333542608976) (lf 417827)) (node (lf 175926223011896) (lf 7379508356586416799760) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348688) (lf 8265096208204882935862) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69827109511223) (lf 107756703105032) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7181033515) (lf 11678277678) (lf 7181033515) (lf 7181033515)) (node (lf 15638077641) (lf 131953475846196) (lf 15638077641) (lf 15638077641)) (node (lf 7449927719) (lf 16844488712) (lf 7449927719) (lf 7449927719)) (node (lf 9445872513900345131228) (lf 6125057699778824273932) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3391773) (lf 1098992666072973334) (lf 1105927)) (node (lf 12282388627) (lf 1116999921515298860) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653840) (lf 8264961092519480180776) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057627309) (lf 90170355810340) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 3457359) (lf 1062963868517138488) (lf 44531361898505)) (node (lf 1564851) (lf 1080980471888609364) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 9371810776238875213870) (lf 1827037) (lf 1827037)) (node (lf 9445818464107210014928) (lf 140750776918086) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 125905692565637) (lf 3219847) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 9298077826646756917264) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 9150548936441364922432) (lf 843843) (lf 843843)) (node (lf 136905775440055) (lf 140748628738056) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11068532857727317475340) (lf 13691543628) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 117660629778496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642343) (lf 138004279394312) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445881521099734106334) (lf 1153030365653811212) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740061023700435124228) (lf 3457321) (lf 7305793448880598712356) (lf 9740061023700435124228)) (node (lf 103366241173668) (lf 918841538447507508) (lf 103366241173668) (lf 103366241173668)) (node (lf 64327135158293) (lf 7896125290236420390952) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826572574767) (lf 1062940781927301158) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 3375457) (lf 9002902928456405270596) (lf 1543675923)) (node (lf 4094074925) (lf 1135043458626453624) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 9371954891426951331886) (lf 6510321749) (lf 6510321749)) (node (lf 68727329415221) (lf 1130538761970434152) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100616656707719) (lf 10939924496) (lf 100616656707719) (lf 100616656707719)) (node (lf 5839052807) (lf 139649252048936) (lf 5839052807) (lf 5839052807)) (node (lf 1990851) (lf 8855392030659290234956) (lf 1990851) (lf 1990851)) (node (lf 66528440393785) (lf 936857579513495560) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11142112669538808283150) (lf 16644333688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132676) (lf 123158993305676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751488355205353373736) (lf 936833944040112140) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141304224751841) (lf 9076536752677232869390) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 127550328602644) (lf 1106053)) (node (lf 16174669993) (lf 918826688060915747) (lf 16174669993) (lf 16174669993)) (node (lf 7583965261) (lf 136355548954736) (lf 7583965261) (lf 7583965261)) (node (lf 16040960235) (lf 16844505108) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167751181) (lf 3391803) (lf 140748628885542) (lf 5167751181)) (node (lf 35737953558581) (lf 1116998271643877440) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 8264952087519248678956) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 62129856946281) (lf 17181139000) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 156136825323532) (lf 3195245) (lf 9003056051943247773766) (lf 156136825323532)) (node (lf 12953575607) (lf 7527028265980833103888) (lf 12953575607) (lf 12953575607)) (node (lf 8523620447) (lf 8265006136212335362102) (lf 8523620447) (lf 8523620447)) (node (lf 134705544077493) (lf 76969572139016) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 57727112224777) (lf 1116971880478695440) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101424440460528091144) (lf 117659421818926) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676933) (lf 9372026971011221946454) (lf 15906676933) (lf 15906676933)) (node (lf 1040507) (lf 140753863868424) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483101701) (lf 3408145) (lf 114354578456598) (lf 2483101701)) (node (lf 1080969475363537040) (lf 864785697394393132) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 62128917192721) (lf 7822203205952626606120) (lf 62128917192721) (lf 62128917192721)) (node (lf 68726792233005) (lf 138001863180310) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154239495) (lf 3342661) (lf 1153052357631524902) (lf 3154239495)) (node (lf 499755) (lf 963882483530252364) (lf 499755) (lf 499755)) (node (lf 2040021) (lf 8855446056262632734764) (lf 2040021) (lf 2040021)) (node (lf 17248952559) (lf 140750642700356) (lf 17248952559) (lf 17248952559))) (node (node (lf 1466531) (lf 3162487) (lf 8781713156148537688168) (lf 1466531)) (node (lf 17248559293) (lf 9150404794865009737744) (lf 17248559293) (lf 17248559293)) (node (lf 15101321425) (lf 9298122883533751631926) (lf 15101321425) (lf 15101321425)) (node (lf 69826975162455) (lf 129749620015112) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 15772000427) (lf 12080144436) (lf 15772000427) (lf 15772000427)) (node (lf 876619) (lf 105565330604086) (lf 876619) (lf 876619)) (node (lf 16040927463) (lf 91269867290632) (lf 16040927463) (lf 16040927463)) (node (lf 9335178535360133824700) (lf 1153011673955860492) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 1108015258624950294) (lf 4764803079)) (node (lf 29140480991253) (lf 1144021519279570988) (lf 29140480991253) (lf 29140480991253)) (node (lf 7718215763) (lf 9371765736944066543656) (lf 7718215763) (lf 7718215763)) (node (lf 139104127393965) (lf 1062939682415673380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225023080250851336) (lf 3424597) (lf 140751447654456) (lf 1225023080250851336)) (node (lf 1466539) (lf 1135024766928781398) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 7822338317239982850094) (lf 1810587) (lf 1810587)) (node (lf 111830139851395719213236274) (lf 1062963871671484496) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 8412526037914533249156) (lf 3441021) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 95668786282536) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 9298167925027583557696) (lf 1892581) (lf 1892581)) (node (lf 140204310323415) (lf 127550328602632) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12684992677) (lf 14227767363) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323595) (lf 138551351017536) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129454227529) (lf 138004682096648) (lf 62129454227529) (lf 62129454227529)) (node (lf 9408965512754617893054) (lf 1153049057351761932) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205152083120300038) (lf 3457325) (lf 8560181053094384680996) (lf 9740205152083120300038)) (node (lf 1098981675319574692) (lf 1008913530995081268) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12544308438262509879316) (lf 9298077839840896450600) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523735087) (lf 1130538757541249062) (lf 8523735087) (lf 8523735087))) (node (node (lf 3556941843) (lf 3490145) (lf 8707800059272789360708) (lf 3556941843)) (node (lf 8389107757) (lf 98965710602256) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 9371765743541136310324) (lf 6241820749) (lf 6241820749)) (node (lf 66528305913909) (lf 1130534364192292972) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 127005875364007) (lf 774698305241579536) (lf 127005875364007) (lf 127005875364007)) (node (lf 963880284776317062) (lf 105564659515436) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 8855446073854818779212) (lf 1876069) (lf 1876069)) (node (lf 1693419988264583224) (lf 140750776483848) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 11142328850567594819598) (lf 16912769148) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 139651667968076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915977) (lf 1130533258238197772) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304224555201) (lf 1044913185855307790) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 936838887815544854) (lf 1597573)) (node (lf 12953428137) (lf 1008913530189774888) (lf 12953428137) (lf 12953428137)) (node (lf 5436416017) (lf 139654620758136) (lf 5436416017) (lf 5436416017)) (node (lf 9224444023324234301610) (lf 138001863180308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 3375425) (lf 8560181054193896308774) (lf 112711552868493)) (node (lf 66524816023607) (lf 918844288233209928) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761493) (lf 9150404810258172526636) (lf 1761493) (lf 1761493)) (node (lf 13577312605488510992464) (lf 1130512371275055172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1581201) (lf 3375473) (lf 1153051260267364422) (lf 1581201)) (node (lf 17114325175) (lf 9297915697060171284496) (lf 17114325175) (lf 17114325175)) (node (lf 15101321431) (lf 8265042165009354391606) (lf 15101321431) (lf 15101321431)) (node (lf 9150688575524852891828) (lf 738668406630367240) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 11342766245) (lf 1144003925214478352) (lf 11342766245) (lf 11342766245)) (node (lf 13490512069) (lf 138550143057966) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 9298276029010826690656) (lf 15369543845) (lf 15369543845)) (node (lf 2056435) (lf 639588116658765836) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 936857579513495574) (lf 4630618117)) (node (lf 3691421747) (lf 918828892922937388) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353741) (lf 7527082322370501181480) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091627) (lf 129752774836246) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79174434898054) (lf 3293511) (lf 1044942872669356088) (lf 79174434898054)) (node (lf 1007679) (lf 1080976073842098252) (lf 1007679) (lf 1007679)) (node (lf 1117015867253227720) (lf 9372062976718496792620) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16175177961) (lf 1044943975603830854) (lf 16175177961) (lf 16175177961))) (node (node (lf 88255274378863047984037892) (lf 3342711) (lf 1153056760107286632) (lf 88255274378863047984037892)) (node (lf 581699) (lf 9298023783451228373008) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 9372026953419035902006) (lf 15101305041) (lf 15101305041)) (node (lf 113038991888536552793096246) (lf 1044925280483049480) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8633859947400709554314) (lf 13087719478) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 123157516910646) (lf 15772246155) (lf 15772246155)) (node (lf 16577847527) (lf 107762541953032) (lf 16577847527) (lf 16577847527)) (node (lf 14093884496544902398014) (lf 8781397853597086302220) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 8707610890496253411364) (lf 4764917767)) (node (lf 64324987297813) (lf 918841538044854318) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 7822320299542938452008) (lf 16309199059) (lf 16309199059)) (node (lf 9298240007368015970476) (lf 140754334023716) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114908697059469) (lf 3490135) (lf 1099008059235991608) (lf 114908697059469)) (node (lf 2056363) (lf 1135030262339436640) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 8265096203806836424750) (lf 1826971) (lf 1826971)) (node (lf 16577880275) (lf 1130538760359821392) (lf 16577880275) (lf 16577880275))) (node (node (lf 30239724199943) (lf 3359103) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172896167502018) (lf 109962437656616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 7896125307828606435400) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968363734) (lf 891820483057057800) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 130303739076749) (lf 15033172003) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 117661166649416) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528037642281) (lf 17181925384) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304359002305) (lf 738668406630432782) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9597722763) (lf 3457327) (lf 8781587017975575740452) (lf 9597722763)) (node (lf 31339772698647) (lf 1008913531129298998) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 9298113868637915480104) (lf 16443416773) (lf 16443416773)) (node (lf 140203907735783) (lf 138001997414456) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704687637) (lf 3195235) (lf 8707908145663846449220) (lf 5704687637)) (node (lf 16980123837) (lf 112159850332176) (lf 16980123837) (lf 16980123837)) (node (lf 761933) (lf 7527172400960118521908) (lf 761933) (lf 761933)) (node (lf 139104933028083) (lf 1130538762238869612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8486285992611741450374) (lf 878300893047848976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 117659287601196) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 9150666036628746534988) (lf 7047258149) (lf 7047258149)) (node (lf 136905775554793) (lf 1098992666072973320) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11745419407) (lf 17046986878) (lf 11745419407) (lf 11745419407)) (node (lf 7449747471) (lf 136353669906516) (lf 7449747471) (lf 7449747471)) (node (lf 136904835899561) (lf 140754333827084) (lf 136904835899561) (lf 136904835899561)) (node (lf 9482770506747171569856) (lf 7674737325460087685134) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 936839987327189014) (lf 1597575)) (node (lf 16174817453) (lf 1135014319756378152) (lf 16174817453) (lf 16174817453)) (node (lf 53331750395977) (lf 7527046293573482151976) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792478797) (lf 129752774836244) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046280383705464964) (lf 3506497) (lf 9002947947960004640806) (lf 7527046280383705464964)) (node (lf 66524279119913) (lf 1080973869248479299) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711868617) (lf 8265042159511796252716) (lf 16711868617) (lf 16711868617)) (node (lf 1657386792662138960) (lf 1130531062973005892) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 15033958544) (lf 3506545) (lf 1153049061915164752) (lf 15033958544)) (node (lf 1441187619047702584) (lf 7822203192758487072784) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 9371846809433940754486) (lf 1843297) (lf 1843297)) (node (lf 69827109511283) (lf 1062927584632881160) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 127554691580068) (lf 11543085091) (lf 127554691580068) (lf 127554691580068)) (node (lf 15638012103) (lf 112162266251316) (lf 15638012103) (lf 15638012103)) (node (lf 7047274567) (lf 129752774959212) (lf 7047274567) (lf 7047274567)) (node (lf 14020088513050675216444) (lf 1152999579327774732) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074117765) (lf 3277079) (lf 1098987168514752534) (lf 11074117765)) (node (lf 92487031301390908245950482) (lf 1008900885470511148) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178546321) (lf 7379517376979811090472) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104396091621) (lf 138005219033110) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95667109314694) (lf 3457357) (lf 1044943972181000248) (lf 95667109314694)) (node (lf 1548467) (lf 1144026468625399884) (lf 1548467) (lf 1548467)) (node (lf 778323) (lf 7379517380278345973806) (lf 778323) (lf 778323)) (node (lf 141303419314385) (lf 1130534361642156102) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99517145063557) (lf 3449251) (lf 1153056760375722092) (lf 99517145063557)) (node (lf 1630403) (lf 9150485859658302554128) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 8265042170506912530496) (lf 843877) (lf 843877)) (node (lf 140204444672231) (lf 891803990382395400) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 33538124849165) (lf 13087801408) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162629) (lf 139650191573046) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 114359611817992) (lf 16577781927) (lf 16577781927)) (node (lf 141304358953183) (lf 140746884055052) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 1044925280483213348) (lf 13356032135)) (node (lf 93091568025196665124454420) (lf 1116999921649516590) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309182611) (lf 9150485872852442087464) (lf 16309182611) (lf 16309182611)) (node (lf 69826572574827) (lf 1130512369261789222) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187981) (lf 3473755) (lf 140753863868472) (lf 1187981)) (node (lf 4362575925) (lf 1135039058432458864) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 9371909855430677545006) (lf 2056395) (lf 2056395)) (node (lf 68727597867123) (lf 1130533264412213352) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88859811084653856798556166) (lf 3506559) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 123156577386536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 8855446071655795523656) (lf 1892515) (lf 1892515)) (node (lf 9372063017957162926262) (lf 1071964470836232200) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 61026049810471) (lf 16107462768) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 138551887888456) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205487820840) (lf 137998104985612) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304358904033) (lf 936826793187524622) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 3020005387) (lf 3424565) (lf 8707908128071660404772) (lf 3020005387)) (node (lf 93696104730989123407855654) (lf 900825489529700416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907479) (lf 9150593959243499175976) (lf 65427317907479) (lf 65427317907479)) (node (lf 140203773452463) (lf 127553751547960) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252030384766599174) (lf 3342691) (lf 1153052359644790852) (lf 1252030384766599174)) (node (lf 1135012671898681516) (lf 131951059927056) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980386013) (lf 9371846808334429126708) (lf 16980386013) (lf 16980386013)) (node (lf 139104933028069) (lf 1130538762373087342) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31338833174565) (lf 900827137522073616) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 138550008840236) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 9150593983432754987092) (lf 7852564549) (lf 7852564549)) (node (lf 16712130793) (lf 1099005860212703240) (lf 16712130793) (lf 16712130793))) (node (node (lf 131403384938639) (lf 774711505823563816) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449665551) (lf 131955757547606) (lf 7449665551) (lf 7449665551)) (node (lf 136904835670185) (lf 85221681070094) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162371) (lf 9076734911060837531662) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 90163711868948) (lf 548871)) (node (lf 16174669997) (lf 864783498371137576) (lf 16174669997) (lf 16174669997)) (node (lf 1712209) (lf 136354475212896) (lf 1712209) (lf 1712209)) (node (lf 9150666052579047833768) (lf 1130533258372415502) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 42334217707533) (lf 3277113) (lf 936839987327336486) (lf 42334217707533)) (node (lf 135252212596902) (lf 963875884313002048) (lf 135252212596902) (lf 135252212596902)) (node (lf 14430134471) (lf 9298275998224501112872) (lf 14430134471) (lf 14430134471)) (node (lf 1144046262788341934) (lf 138004682096696) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1269899) (lf 3309929) (lf 9002947965552190685254) (lf 1269899)) (node (lf 4228309039) (lf 6641584550441164013584) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 9298167918430513791028) (lf 1826911) (lf 1826911)) (node (lf 139104664461525) (lf 140754334695542) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 57727112241161) (lf 1008913528579162128) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 109962840309806) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 9150593984532266614870) (lf 15638241477) (lf 15638241477)) (node (lf 1153058410315284712) (lf 1108015258624950280) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1089541) (lf 3178765) (lf 1107976775717404694) (lf 1089541)) (node (lf 16174817425) (lf 878300894926897196) (lf 16174817425) (lf 16174817425)) (node (lf 62128917192777) (lf 9297933724652820332584) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930605) (lf 17181925396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973575) (lf 3227973) (lf 8781713119864653971494) (lf 1140973575)) (node (lf 11511308769138242388008) (lf 1144024264971190339) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1843413) (lf 8265105209906579554348) (lf 1843413) (lf 1843413)) (node (lf 132507192074449) (lf 1130537660042870852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1351843) (lf 3228021) (lf 1153052360450097232) (lf 1351843)) (node (lf 1581247) (lf 8855247882485865283600) (lf 1581247) (lf 1581247)) (node (lf 193520556818512) (lf 9150539923744552026166) (lf 193520556818512) (lf 193520556818512)) (node (lf 66528440148023) (lf 108856348950536) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 90068884478223274941366282) (lf 13087653934) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747652) (lf 136351522422836) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986798663) (lf 16844505096) (lf 7986798663) (lf 7986798663)) (node (lf 9445872513900345131196) (lf 7305649320498383061004) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1006706695) (lf 3440925) (lf 1107999865461932054) (lf 1006706695)) (node (lf 16308953267) (lf 1135001675037114412) (lf 16308953267) (lf 16308953267)) (node (lf 1080987069898621072) (lf 8855256902879259574312) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139104127590605) (lf 137999715598372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361882121) (lf 3162451) (lf 1071971067906097208) (lf 44531361882121)) (node (lf 1564843) (lf 1135023667417153620) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 8265042160611307880494) (lf 1810643) (lf 1810643)) (node (lf 1990771) (lf 140754334302278) (lf 1990771) (lf 1990771))) (node (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 9371900831738748370960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876611) (lf 9371909865326282195008) (lf 876611) (lf 876611)) (node (lf 136905775308983) (lf 107756703383560) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11068532865973856059404) (lf 13690830915) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 123158187999296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454243881) (lf 129752774836232) (lf 62129454243881) (lf 62129454243881)) (node (lf 9445881521099734106302) (lf 9002947933666353479692) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 9740205138888510980100) (lf 3162411) (lf 7674728330355460833316) (lf 9740205138888510980100)) (node (lf 1098981675319574692) (lf 954870335466537012) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135043605) (lf 8265060171711282511912) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584210991) (lf 1130533259983028262) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 3408225) (lf 9076689904751377694788) (lf 3422724115)) (node (lf 499765) (lf 92368640737296) (lf 499765) (lf 499765)) (node (lf 6510321741) (lf 7896026217641687826484) (lf 6510321741) (lf 6510321741)) (node (lf 68727597867093) (lf 140753058881640) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 127005875314855) (lf 9664225296) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912794631) (lf 95669054717996) (lf 6912794631) (lf 6912794631)) (node (lf 1990819) (lf 8265105227498765598796) (lf 1990819) (lf 1990819)) (node (lf 66528440295481) (lf 1044943972181000200) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 11142328850567594852390) (lf 16643981379) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8117504253868195217548) (lf 131955086458956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803303) (lf 1130517865075179532) (lf 136905372803303) (lf 136905372803303)) (node (lf 141304224751809) (lf 7674593210272011567118) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 140751447654420) (lf 1138821)) (node (lf 12953444497) (lf 918841537642201128) (lf 12953444497) (lf 12953444497)) (node (lf 5436448785) (lf 138554572243056) (lf 5436448785) (lf 5436448785)) (node (lf 15906726091) (lf 137999715434516) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 7674728331454972461094) (lf 81000834017446539126980612)) (node (lf 31339772813353) (lf 1135014321366990912) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101255893) (lf 9297969755648862617644) (lf 15101255893) (lf 15101255893)) (node (lf 62129856946257) (lf 17181925432) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 156136825651220) (lf 3244397) (lf 9076843028238220197958) (lf 156136825651220)) (node (lf 12953575599) (lf 7822176171160722800656) (lf 12953575599) (lf 12953575599)) (node (lf 778327) (lf 9150449851752004452406) (lf 778327) (lf 778327)) (node (lf 9298276040563618513108) (lf 1044912086343319560) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 57728185999369) (lf 1116999919636250640) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532530700077023240) (lf 123156980039726) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15906676901) (lf 9150666047623862812768) (lf 15906676901) (lf 15906676901)) (node (lf 1007731) (lf 140753998102536) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 891820483057057814) (lf 4630585349)) (node (lf 1080969475363504272) (lf 878307491996762156) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 123709085556937) (lf 8264925063722461151272) (lf 123709085556937) (lf 123709085556937)) (node (lf 110016824881924623630630988) (lf 138001997414422) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 96216999387275) (lf 3162439) (lf 1153056755678101542) (lf 96216999387275)) (node (lf 1007677) (lf 1008918477656555596) (lf 1007677) (lf 1007677)) (node (lf 1843401) (lf 9150593961442522431532) (lf 1843401) (lf 1843401)) (node (lf 16175194321) (lf 140754334285892) (lf 16175194321) (lf 16175194321))) (node (node (lf 1351717) (lf 3252619) (lf 9076861061328427384936) (lf 1351717)) (node (lf 2105537) (lf 9371765723749927010320) (lf 2105537) (lf 2105537)) (node (lf 15101305041) (lf 9150593966940080570422) (lf 15101305041) (lf 15101305041)) (node (lf 69826975031351) (lf 747687700647411720) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11745452171) (lf 13087703092) (lf 11745452171) (lf 11745452171)) (node (lf 614411) (lf 109963377180726) (lf 614411) (lf 614411)) (node (lf 16577798375) (lf 137999849668616) (lf 16577798375) (lf 16577798375)) (node (lf 2089087) (lf 747674507715854348) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543626759) (lf 3178789) (lf 747687701855387684) (lf 1543626759)) (node (lf 31339638464533) (lf 878301994572759086) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839151123) (lf 7379562412976084877352) (lf 5839151123) (lf 5839151123)) (node (lf 9298240007368016167116) (lf 1130534359360454692) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1225023080250834952) (lf 3539285) (lf 1062977062656868408) (lf 1225023080250834952)) (node (lf 1466523) (lf 1080987066810892384) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 8265060175009817395246) (lf 1827027) (lf 1827027)) (node (lf 16577896691) (lf 1130533262801600592) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526040113556504708) (lf 3473789) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 98967321215016) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 9371954901322555981888) (lf 1925349) (lf 1925349)) (node (lf 140204310323383) (lf 129749620293640) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11611185293) (lf 14228676692) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082829) (lf 139650862661696) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738633) (lf 138005084798984) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304359002361) (lf 9076861010750892507148) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 9740205152083120300036) (lf 3506477) (lf 1153030367264423972) (lf 9740205152083120300036)) (node (lf 134153036538020) (lf 1116991674574110772) (lf 134153036538020) (lf 134153036538020)) (node (lf 16443416787) (lf 9371864816135868874792) (lf 16443416787) (lf 16443416787)) (node (lf 110621361578709332567834670) (lf 140748629696550) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5704425491) (lf 3514795) (lf 9002947964452679057476) (lf 5704425491)) (node (lf 1024061) (lf 100065222246416) (lf 1024061) (lf 1024061)) (node (lf 8389369941) (lf 7379562419573154644020) (lf 8389369941) (lf 8389369941)) (node (lf 68727329300565) (lf 1130537662727225452) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 127005875298439) (lf 878296495001272336) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035937878814244998) (lf 109962706092076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315726437) (lf 9150593979034708475980) (lf 7315726437) (lf 7315726437)) (node (lf 1693419988264484920) (lf 1044949469739221000) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 11745452199) (lf 16912449603) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898083468) (lf 117661971955796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835915945) (lf 1130534357749841932) (lf 136904835915945) (lf 136904835915945)) (node (lf 141303956250817) (lf 140747018272782) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 91263223513110) (lf 1138823)) (node (lf 11611218065) (lf 1080956280485314600) (lf 11611218065) (lf 11611218065)) (node (lf 7584096337) (lf 139654889193596) (lf 7584096337) (lf 7584096337)) (node (lf 1941613) (lf 138001997414420) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 3408193) (lf 1153030367398641702) (lf 112711552835717)) (node (lf 66524279136297) (lf 954873077803057219) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101255881) (lf 9371765739143089799212) (lf 15101255881) (lf 15101255881)) (node (lf 1657386792662171752) (lf 936856485035114564) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1843345) (lf 3408241) (lf 1153056757825585222) (lf 1843345)) (node (lf 17114325167) (lf 9371702673355143708688) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 8855337975369133785142) (lf 17114603743) (lf 17114603743)) (node (lf 9298262528114529304756) (lf 78069083783176) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 128104447402149) (lf 1143993478645571600) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 139649654702126) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 9372063005305799114848) (lf 1892455) (lf 1892455)) (node (lf 2056427) (lf 7305550241306580729868) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 1044943972181000214) (lf 2483200005)) (node (lf 7717953587) (lf 918841537910636588) (lf 7717953587) (lf 7717953587)) (node (lf 123709085556881) (lf 7822230227550390878248) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057873101) (lf 138004547862550) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783705509597364358) (lf 3342663) (lf 1098986069003108408) (lf 783705509597364358)) (node (lf 417835) (lf 1117004870861127756) (lf 417835) (lf 417835)) (node (lf 778333) (lf 7379508373079091216430) (lf 778333) (lf 778333)) (node (lf 141303419347153) (lf 1130531063107223622) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88255274414891845003001860) (lf 3375481) (lf 9076870070726705397868) (lf 88255274414891845003001860)) (node (lf 614467) (lf 7527172381168909221904) (lf 614467) (lf 614467)) (node (lf 17248821457) (lf 9298276005921082507318) (lf 17248821457) (lf 17248821457)) (node (lf 113039213249465437307715638) (lf 1062939679260966920) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1417261) (lf 12885426211) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 131953610063926) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 138001863180296) (lf 16040911047) (lf 16040911047)) (node (lf 14093884496544365527102) (lf 1153012773467504652) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 1153012775078117412) (lf 4765048839)) (node (lf 93089501971846011145191444) (lf 954858784151683107) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 7896107275837910876200) (lf 14295916691) (lf 14295916691)) (node (lf 9298226494919463764140) (lf 91269867438118) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1187983) (lf 3359067) (lf 1108015258624950328) (lf 1187983)) (node (lf 2056347) (lf 1144037461594194016) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 8855392014166615818286) (lf 1728715) (lf 1728715)) (node (lf 16577880243) (lf 140751448268880) (lf 16577880243) (lf 16577880243))) (node (node (lf 56628540203047) (lf 3383707) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 112161460944936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 8265060189303468556360) (lf 1925351) (lf 1925351)) (node (lf 9372063017957968363702) (lf 936856480001851400) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8707709974640019669132) (lf 15033720928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301381) (lf 123158724870216) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129453998121) (lf 137998104690700) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304358969585) (lf 747675606019391502) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 7453250302387237781643) (lf 3506479) (lf 9002947946860493013028) (lf 7453250302387237781643)) (node (lf 65424767508519) (lf 1116992774085738550) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 8265105207707556298792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507192058031) (lf 114359611818040) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645083369476) (lf 3228003) (lf 9076843027138708570180) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 116557896908816) (lf 12685058221) (lf 12685058221)) (node (lf 1024093) (lf 7896107282434980642868) (lf 1024093) (lf 1024093)) (node (lf 136905641320629) (lf 140753327317100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8486322021408760414342) (lf 878301992559493136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 123156845821996) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 9298239989218691383372) (lf 7852630117) (lf 7852630117)) (node (lf 16712130805) (lf 1107999865461932040) (lf 16712130805) (lf 16712130805))) (node (node (lf 16040452263) (lf 17046683715) (lf 16040452263) (lf 16040452263)) (node (lf 7449698375) (lf 138552693194836) (lf 7449698375) (lf 7449698375)) (node (lf 128108474212521) (lf 137998238924814) (lf 128108474212521) (lf 128108474212521)) (node (lf 9482770506746634698944) (lf 8707800029585975410702) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 1044926379994693654) (lf 1335435)) (node (lf 16174653585) (lf 1144006672785104936) (lf 16174653585) (lf 16174653585)) (node (lf 44535388905489) (lf 7822194198753371848744) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792478765) (lf 138004547862548) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891648401546) (lf 3522881) (lf 9076734924254977064998) (lf 918828891648401546)) (node (lf 66524816023593) (lf 1080973874818842696) (lf 66524816023593) (lf 66524816023593)) (node (lf 1761481) (lf 7896125292435443646508) (lf 1761481) (lf 1761481)) (node (lf 1657386792527921232) (lf 1062957274601717828) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 303139) (lf 3539313) (lf 9003074071839315427408) (lf 303139)) (node (lf 1441187619047702584) (lf 9150368766067990708240) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 8265060179407863906358) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 66528440377431) (lf 1098956382188716040) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 3154485291) (lf 11544059948) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 116560312827956) (lf 14027399365) (lf 14027399365)) (node (lf 7047274535) (lf 137998104625160) (lf 7047274535) (lf 7047274535)) (node (lf 14020088513050138345532) (lf 76969572204556) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221601413) (lf 3293463) (lf 1107994367903711254) (lf 13221601413)) (node (lf 12282405043) (lf 1008913530458210348) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 7527091329569755938856) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057823949) (lf 17181925398) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1187857) (lf 3490125) (lf 1107994367903711288) (lf 1187857)) (node (lf 1548459) (lf 963886881576763476) (lf 1548459) (lf 1548459)) (node (lf 778315) (lf 8264961095818015064110) (lf 778315) (lf 778315)) (node (lf 17248952553) (lf 1130537660177088582) (lf 17248952553) (lf 17248952553))) (node (node (lf 125906229469349) (lf 3506553) (lf 1153056760509939822) (lf 125906229469349)) (node (lf 1663171) (lf 9298059812248247402512) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 8265060184905422045248) (lf 942181) (lf 942181)) (node (lf 140204444672215) (lf 936839987327189000) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 59926403915789) (lf 13423108168) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 109964048269376) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 114357464334344) (lf 15503777959) (lf 15503777959)) (node (lf 141304358887647) (lf 7674728317161321299980) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 22541129293831) (lf 3260711) (lf 1062939679261130788) (lf 22541129293831)) (node (lf 93091568025198314593222676) (lf 819754099167117364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 9298059825442386935848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211047) (lf 1130517866820010022) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 3490139) (lf 140753998102584) (lf 14026940557)) (node (lf 4362575917) (lf 1135039060579942512) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 8855446057362144362542) (lf 1663131) (lf 1663131)) (node (lf 66528306159701) (lf 1071984265065775208) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88859811120682653817520134) (lf 3539327) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 131952670539816) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 9150593976835685220424) (lf 1990891) (lf 1990891)) (node (lf 9372058511608756486326) (lf 1098986069003108360) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 34637770711055) (lf 16107044931) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 139651399532616) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807456308923179341512744) (lf 882790748511567884) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304358904001) (lf 738668407972724750) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 5167489035) (lf 3522869) (lf 1153049058962374692) (lf 5167489035)) (node (lf 135801968418983) (lf 918839888039215168) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 9298167911833444024360) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788374758) (lf 138004279394360) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10256777044238822162438) (lf 3178857) (lf 1153055658179723332) (lf 10256777044238822162438)) (node (lf 1564735) (lf 136349106503696) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 8265060178308352278580) (lf 14832804045) (lf 14832804045)) (node (lf 139104933028053) (lf 140753461534830) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 22542605918217) (lf 918841536031588368) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 139649520484396) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 9298167936022699835476) (lf 7852564517) (lf 7852564517)) (node (lf 141303956283625) (lf 1108013059601661960) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8781505959233624260750) (lf 783718705078321192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407054918) (lf 136353804124246) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9150666052579048063176) (lf 1130511268139532302) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3187075) (lf 1153035863346249742) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p31802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c3f0901f86221f2a80bc5030f55404e3c887a90f561b3c2c5856a9fb7207c401c00b100620027ebc7930e721f2426786d89a3314943db892fa2ae2392443c3170f9905e62c38354817716240cb860280c315d409a4005818e0124025804d008e011405d90351fb6406c0fa9021206e018481d91d7205600143b38178800b012405d804d008a012c80d80471fb607d481090370252018481d85b902ea031c81a91d7000a166c0bcd03f0f764102030c04901760134063903500c202fc0bc902b110e410429c91da910f1d84024804d008a012c80d80471fb607d481090370ed240f48208539073e0cbc36187fb205e1e643d190390786182c346892e82f3012405d804d008a012c80d80471fb607d481090370b32031c81a80bf000a05e48204807862a1f1a0bcc32f0d8608ba002c04901760134022804b2036011c7ed81f5204240dc063903502f2017c03080bf000a00040ca9013205615d42f08901120a200c4038851110e04d415281b7037e0c6411686bb207102ee06380490096011419e80bb203a16fc1b981f9893e46ea05dc04b23aa012402280471fae02fc05d8d190096475402480471fae07e43b0804b009201148e2901f202e47643b48767204a409c24585bb238d346602591d5009201140238fd7017e346405d51db8d86111a68cc04b23aa01240238fd703f234648ecc045067a0a242dd848b06e53466022817900c20cf41cc836d094234628ebc6af0d09475602291d38b7e0e648dd51cb8d820e6c30351bf89160dc2811c51d0239408609485b3033205d229fc7350a7e178280cc4ff07d53f6611f828292530b8c1904885a3922212479c1b70459216616f91528f9b1e4c3e6466f9226221a0bcc271018e017c0308049009601340238045000a000442c866f206a3f6c817901b03ea04a40bc81710a9a155c2cb85bd0b66065481f9037202640ac2ba87670bc224044018851026a06dc0df91cb207119be13880490096011c022866f203a46fc8d7466f84e202fc024804b008e011447990191fae0e4c8dd85b70b76408c8138929204202ec0258049008a471480f805f00c207643378767202d23ce0248047008a16fc8d788f31fb1474619d8127008200928e7c2110239473622984e0a3970f6435d86528a6b14d41eb844092530f6435d844292230bc408e480b901624a2479c39323751ffe2ca804106b119be2d08007000a15bc346860b0bc223fc3ff88f31222152c395866e92b7238c455485992b609c402f80610092012c02680452396406c094817902e216f42dc85b3032a40fc81d90372026216481551cb84e2256c05f80490096011c02291af01723f5a8e4c94510a121663b38858a38f1b3c3ad51c5873646562d891ba90b316642b98005000246542f08087121204d4407c80f10b1470e407883680ef041c03b51bd83e607bc16c495b92b6031c024804b008e46fa4adc95b00be018405f8049009601340238045238646f422191bb0d7608342df90210786314a8dec047009a012c02491bca3873f6c0fa901aa3830cf41b651bf9fba07d480e51bda37a0e6480d51bd83ea0e647ed495b8106256a8ddc33d06dd256e063807912b613ec1a1805f00c202fc0248047008a46ec1f383b3016a3f728ddc42f16de46e61008b5492b7256c40d51b1867a46e24adc05f010646c2462c95b11893f660fa8fd8a37316fc1b751b7825205e2461c6e7102225248b4481b817e0472200c50b09d6100440d88c2a36b0cf41b951b3a33a14928d8c20304122d2a8d7c1290b7e05e28d6c64d233546562cc9194906b20d407b51978ae6465a8d5c9571185468e4898834925f001c0008579068e468c317490f925e243a43fc6cf0e1d206640c887ea3531e443d551a7928a22928d2c5bf02ed468e487892f114d468647288d192ae23428cfd17911cd21ae4a5886a9037206c4728524a33b456447348d591de23528cdc50307d9466643e893d108d465e2bc869e908b2044422810e8f8f1e4c3e35195800e00042b983470bc2464e45289451201464637482e90f39245648a869aa31f16bc2ff46098a9a1d5a303c6070a9a18228c6c54d0a9e19fa8c5c81712a146262da875692ab25243138811122e1a7a48ac95512ae245248cc69b102b205448c517385d645ca8c3c78d0a26198c3d8517d85ce45f28c2c28b059a07fa8c1c12b025a0b628a9c78d0cc6454a8c0c79105f619343d6517f8baa1a728b4c78b22d145f63c584f70dd21e728bdc89722f3252c4224867a2da0c720d3c7ff10ce069a43dc94b10f545de19f834109c145d6225846c812f025c0a081d6a2b7456c34f517389ee189c3cf5171847e06a417b82d8a2df13dc087479b8f160a6c374831d0f3645b68ac8896a2ab12dc8aa516b827608ba8b4c4f70f39459e2c8835aa2cb213c343c94310b51a1634285570d0d02e605c80170175257e4af9163863a227e40c889ea2c31ffc479854a92b7246c4ad487583d6256c48d887490e3255c438515f827a06728aec69b0f3e456e48b9159929625228abc95712a9455625c8402a2a70c1428987b722a30c848a7c95512ae22528a6c30310970b841908083113a044440bc8171095452e04181112293032c422894b1059451e20b83258a161492191c32505520c8a8a2c4eb05c2043a294c6670d39149e29484b70a4d450e30a82d309c1) (ReplayFast.packedGroup 6 0x4a6e0f882d8a533155c3004cf785ee09b2459c6cf0ea922a62af8682906b3ccc835901519ee416c0229257074612cc24f84ab20ce4a6c92b905b066a01142d9900901ca20d483c847f04f222ca41ad00920b64a7494c88a920ee244c129846710694a76804929920ee15f42338348a533161436787150e1e1d6c11f82f904c933de80a8f3320d64a6482d804524ae33dc94dd0512407060c03591f7251533de82d85b3246e41dc804826b04a6480c3be84a120f211fc67b529982f64054799905b008a495c035882311c62184945819920a14a2e13a926c87c30f8479951a582524692938c06d0d92499639a928b10c523d619d835a9073153c3414543928620e21f0d07120b649ac47a83e10a86060c9384543a02a0f8447a9265009201ac41188e310c2150c938d0510b6215b40cc928f251249c22a1c5430a7a4a1e13a815e8d8f0cec01f86c6a4e34a6483948f591ea49c494352998af2419a938d27111eb41ac82d925707c2150c29e929911ea414294cc04d00d6208c47188612532057a1f0d26b07c101b6090806c915f22bc4a1881d009a4a4a94cc27520294a5e3058630a52b01ec00543e187c24a1c1f0817b24e20e7490152718b6604a40bd817524e241aa93ac049202949962d8833d24c90f861f0927520d540860fa9020a507156c2ae802487c301341f0907911ea414480a9279866a09ec91e926d24ab495445a48f5a4e24082335c04d00d50f8694a85af07c2160c9479051009619ac92b804b00d519ae40f88251046251444988e311ea22dc430866a914b22944a2881f00d51b1e1f1835887c31b1c94a43d387c20f4c27052738b0e4a0a932c02f24f11b1e92b927320a2012c839806b1046499447182710d8d49ce9399295a0d646fe19e85af073a46fa939c1290b5e06649395293a4ae01aa948c7390ad54a3e0cc86b50c0122ae3d187111156092c18c82a0a51b0e5c301528b912624d28f3c94511ea152a455c7a323ce1c3a0bbc12902ed202e40588aa925b250c49652898b620e5c2c38604a50f41440c1905aa407480c303528580ea034c05b52038d7e41ea037c121009601b62d49202800301b4000806ea5070e5c2ff5281866600bc1a452698c1a1a0a363c86124d919ae2d5812102ba076419a85af24d2157c363854b0cd641d43508682a4ff1b3c3d1870e8ef316a43bc9078a4fb04840af81590b4a076483a86a50f761a1293dc1b105b149e6833839706dd49de09085a904f6057a93ac5b1067a0e741b7527382ea49c693181f524df41d41fe8fe0a4db04842d5815ea4d71e1483d5267824209d40af926710b549962d785ab02420cd440f8825104649944a2889311c61aa447a88b710c241d4934860b0d8e152a934c335024216ac0af836904e211e43ad52658b56048419a881f104a208c4a2889311c623d445b886106d2057423c81d924ca1d6a933c943103a01b2932c55f0d8e1a0c2a5860b20e9498e0fb90208ef31de483d526184960a8a92fc18f20b549069208862a4bb09d43b48253110648ba92dc00d003a164423a835aa4b3207403552578056402292ac8e310c1494e2b785e0a4a3478c47f524f84a603da926c7570cf615aa925c59b031e1cd415186c72493092c38a51b180ba46c2923c6cf0b2215aa459d23d116603fa8b3c33b22cd491602480ff000601aa921c27b245d490644989090bb948fe1ba83950bc215cc83348b3a45222ca91ec5a708fe0da291dd21b009a48e6483806b0513238c4114287850e0b1414452378b0a1e0c30251d5823e475291ac70f04861962917c121245d48ce0908277030a057c8f985e2a46304840c1815d23ee01aa917c59f00a6057a916c33d06d548ae09080e504ea057c07f885f2453244c41e426f80b60dba135c26f057a09aa8d2c05d2349489e245836aa44b0e842c385fe991f0b8c16e82df191d488e26584c5062a1f2238cc741100d1c4e093803d028d196638c85510e25195632c854f0ca9488616182bb0fa61f2a90fc78b09e6021c81e862d038e48764a7886d923621b290dc59d0bc148660cf81eaa42f16540a7521580ea0262909c6cf0e2148461898280a41f15342a78680a41b224c4844135823e00cc0df8134a41701d404e52098f261e443fa475d8d9e1c523acc7590ab21d72448c2b911422242903c4550db1481603a80b4835704ac0d58024a40709dc0af5201803615aa8ffc33500ae0da28fec23f05b147ee2788468a3f304a42dc856aa12b42547b380571e814256025804d212947de343881ca3eb01a4428c851128a207a8f9c68711fd47c61c4837d1b7547be744824f1c4547b6234894d119b24f4466515d8f1645728f5c56b0f2a1b5427051e98b5a18028f3c4a30ff52526181831c9023252440891e591ce148a49dc94d0eda204e409893a868f0ccc1a351e3928622ba8f0c4cd09be0f9a8efc11f026947762d685fe8da31e5436851db870e2c2a8ecc3330ae60e0c1a346d18da213828eac24f0aea00dc09b48838546216c4a18882a38f1c2c3d440a38756139c1e3409f813e003c0515039a072148a820c7930a321d443e44929860624a237cc7070df215aa81fc78d0e461ec281ec2ed0c5a1e7a81dc52520730c8481bc8ed11de22723d5c7930622145c3f087c90b6a0bd427e87ab0c1a404a812c517204940ae272851ea04f13cc312915ca04b)) (q (ReplayFast.packedGroup 6 0x2136450884c90632284418488f91de223a45fc8ef11d9224e47788be901b224c406482591262092404c8e3101122d647188b4907f238c41f48bd923622f245cc91b1171219648d8864905f246c417487d927a21f246fc94b11bd22364a5888c900b252c40248bb929622ea463c957118d22064ab8880847b244c11e48e1922624c2414c945105121e64a188788ffb250c3fe46cd92461b3246fc9210d99152e47e854a91bb23ec2a548d991f2152a46bc8f70a95130e47084c29193237426148c791ae130a447c8df0985223646c84c288a323242284879918e114215cc88f0571201644682b8847b21e411e400b900a002a3fec7fd00152026404800a901b203400550738b6e48b2835c05724d909be19e826ea0cf049c90b505b8f2a481a09ac57b0269414628b9220a02f1e4480b50418316475280fc793203d05e619d8178817716cc05d40eb820a03aa36cc7950db106d609581b48f8b1e4c3e247c98f261f223e5c7930f9505d6094817482e704a40b943b7867e0eda0a7c127029d0536093814c8293049c0a4414b824e052a0b8c12902e10d5e19d835686bb0cec1ae46158f2e18523d4c7910f511e9e3c887a68f4b1e443d24371867a0dc2124c12d0491117e1a0845e828f049c0a347ad8f221eb2810c2ef22d10d6619d835886ab0cec1aa501580b24082804c31520813f8602e91ae8fff0cec3ff4fa98a064602799c3db06b1057e012855b02e904062cf81210202057a49ac68d0bb50db619e847906d9236e2db91ba8d8f163436348d3862645c2431c89310c522ae0c288aa915f47cc2ef48898b6a18342b54841830a497241ac4c311a6121223ec1850ece01b4080d1f30bc1000e0808f3324be3ccc93a800288f716ec91340ff80ba46ea001d05b1e664024015800306ea04041c39067070241ac457901501ca11ec23c848b20f2166c13c883501fe210441f889311c624d444487350d9241dc2c8907b0f02492a23dc00306ea0404799838120d6416c804838720ce405446d833b0b860dc42cb85bb0b7e41e41439051033a09e442d922b1f5211ec23e84b1095a311462084e50a4231e6234890991ce232e4a588ca915f0cec08087690ece41dc83c925b091616ec1b8453f805e01aa1b9d17b0635000e799810100060dcc23c848b20f2405482d876704f2493c2cd853e907b04840f1815c86930ccc1a4437386e649d47994373a0b60dcc9498f3286e73ccc93a8372904704840af43739046238c430882511262424001833d0202405441e88ab20a201742df837306e241e42cd923e915704842cf928686e70dcc001483d9046238c4448861104a224c484833d02021d843b4876720ee41e483d85bb0d9e49ac93f827120ea48bc2cc905100ba0dc41ca90670ae6177c345868d20e6162c4554003a0d6416c4579051202a3ccc026920304ea4a2c001885f122620f407e48af9e660134080859d066a22bc80a926120b604047f090790ece11fc63c84b318ad3f86930905b1e6601347f08893104a4a4a7f0c5bd025204042ce890924de05d402c8fe107fa41d493f92530bc641cc3459268a4ff04043b0876920ee41ec36787bb0ea94986799804d0202167419a9261115f11e44578368a4fb030403452619e6601349309292a4df07d40fb926ea4d704043b087690eb61b3c83b52619e66416c80a81010b8606740268335104a208c44988e3116e2424444923d20f216f4935921b0ada15c42b9907720ce1ddc36784750eb61c541389260a4d704042e1819d1e66013419a9015104a224c45b923d20f216f482d87610ed241dc83d86cf0eaa1d6c3dd816324d641d2938c58b24fd49ae1fe8fe124af035c05c453f921224d429f524f912620944209244a41b00ac03543738b760cf41b95071a3620a1a7d4d05b067a040480a88db06e216ec2df9079050e1d9c13c8c4891b7040402e925b20a2497483b437380ba0dca469c8d3127a236a68cd1932435222e412920d0bbd0f86906882486df47dc032435b867a0d6a1b5c05324550406838926b02010d6e1ba836e8203222c828905b1e66012c83881010b0a41dc1ad907910b640221adc3e120e20d6c2d8833d06ea489a080d05b1e660d6c80a888b20a209d40c1804b024241c42d8833d07c20dd42ff86a920ea16940af885f122620f41b58479020124360c1804b0b521d94938488ba0e20d6c2d8833d07c20dd402e836e9107143468c485b84a61d943bc4833928a24321adc35b24d641c2400c57d08ce1bca3bcc18304ee220c036435b9e6641ac4459051202a41c41f0837b20ce161c19d905b0306495c02b8121066a0dd4945885d10b625144a18801106620743bc806506b600fc8048fa901ca4a52495c8630de6224c495488ba0e216cc1f08375033218142c3906706f63cca41bc95711160ae241ac27908ea1de483b88370d921d9444989350e691de62308475201241dc072924e87c341c41f0883500ba414402d8fe11e664054022800d003a005c82d927d0ef209d40c181210b62057c42d885f1286244c40e883d00d64914017847920ce0e5c1b5527da0a2416c0c1901504ea4a742d485a520f241d4354927320ce00bc035882311c6218493e907aa4e716c4939529d830609d409085b124ce057c05f80c110b63ea44a1881d00d600bc833858725120e5c2ff8219013120d61f0883520e1) (ReplayFast.packedGroup 6 0x4aba960d137258207ca953c581068d47ce2d2802901824a9a8eac57f026d07ce0f991f287431b0407192ae83e707cc84083a106ea3e1c8d18fcf00524b248e29137018e01a440f91a7161a4b3c87d4b0d8b0247520f9d13703e616c488983f122420e948f941f38b1207cc89086c10c0607cc1d0c3a5224107ce1d090fb258e07cc2c48f8723463f3c01492c9238a101c06383bf07d201a4586881f043e469c30083470afa44f43bf913887434b1c0f9858923463f3c8e291371f0e4b2c1d09121018e4b34967c39707e2444a966c603043e2c2a1d0c6c10742180a965d2c7238a44dc2d885b3222642a41f8912107424aca963c37523e546561d8861483e716240a58149001a465485485b302ea05dc0f992a5847e0a128cac5890296010489b85a521f6468c7e792c9238a3e1c8ca881d0d0e05740ec81e320064a9489083e9018e4af61df80d716194a9636091cb81b608aa8cacf87005201ac032837506f6030488991952005468e7c392bd2346009c01692a52101468e8d192bd0d82038496491c5226e3e1c8e590a90b4a4b2c40e806b06ea49fc88985b104de180c801858903c64204963815ca59744dc2d290d7238a4afa8e5d0d723464af436092c9238a44dc7c385b3202a400c965806b104219bc1fe91130736472c8d280bb0c061d8413890810b0a0a8c1289138a59716cc1ba927f0c0e02ec30191130ec242042b68585234a44e41388251026e221644282a2a5933e1c025804721524054801485590aa03da95ed137033242a42d28f870096066c84090d723461b0407091c5257a4b1e7c3802d10c20a24962c06b06ea4aba93fcf8724fe0dec01f90faa55f14e422351a3a38a44dc7c39121255e066c0cc908121ae42a401685a5258a0dd41c290fb007e161c47a901108c24134072824f253e03dc8d1885ea58b44dc95792c1833242a42d28f870096066c840802d21ae471496048f391e604ca961c1d91e654abe89092af21524054801913707fa444c1ce91f2a55f44dc95783f520054abe89b85a51f0e012c86b91c5255e4acc95d9113072e43ec01792c180d6207495fc687257b4a7c82652bb87e244da8cac05b23294ace0a890d7209a0a1c958c27518794abe7c38375070a0dfc87d9113007e161c47a92b100b6124c81f52ad8b0e43ea954c5a500960314953c1e300d247dc0ae51f3a3e644f28e2d137254e4aa4897800d1f0e4ab480a900307fa471488952a9a5663e1a953d1371f0e4a9c7e792af256a4aa4840837502f63e1c77a8ef121ae060c854927901760174360911306fe4482954d2a91f0d4ac67c39289239643ec1c29120a55f3e1c01492b122264abc80180470182019c40f8829256a3e1c0608071257642040bf90a900ba47161fa91c522414aee2d88f87005205ec2c4814b036e023c1dc92b921f60efc890839b0d82180a95cc39706b14abe7c392b9255e44ba95cc05b02f63e1c0c390a903ea4ade2df8174a5633e1c1fe900325624ad689792b3831e435a958cf87255f4054956d0a92557060c86b52a79f0e4a9c84092a98312435a93fcf8706ea0dfc1bd927ea54f435c0bd8f87031e44bc952c1cf25154a8e1a391930bbd4a8601c824f026d4a7e029827510454a762c9814ca52b1e1489e5293847e0c4c142528f8a9a46ea04ac09507d14a2e2c4814aa50f15cc87d42a7849e410444282a6a4ff448487d85871245481e2d69206a4f316cc2c4927582ee05d40a688d3029549c62ca814ca4df16540a5526d839e052a935c32f2279499e356913ca4c30dac8264855a346215292fc3db089149760fd80b6a36f07ec942507786ea0e541cc90fb22421a448d743ef8b3e061c0ae43e987d213241f74d198ae634648b941fd83fa16e48db506d83fa41da36bd06d22e5117622e86d701d503f607280fca4ab0cbc08e524f8dea15aa926c523111a239a925c23f04c9491e2de8174a47f1cd44708904a47b091c82d523b836215aa350c5ad0b061a843005233877a4762918c5850b5e1dd4300522f862a0b62915c56f0d26176a913c0531155488627d83e4a43f15c43b485e0a2e700d48b952178afa0d228f9c78523e5481e35285fea40716bc3ba88b28bcb135c1f345e38bca14f42f150258ece40928f9c6bf0c0d47761d98076a30b0c4c8c251d5877e0d1a8b8c78308ed41b68c991aea0cb45c4836838320c9471e8d78573007224048d38348a35f15cc2ef51918b6e0dc28c0d25520d545ce1df91d8a2e30df41bb9068a2d317d43be878322971b642b55143a31a477283dd15911d941e60fb90778b7205d2005d1a3001541d62df8370a07f16c41b8503d89d6148a813c5b5249940962cf92329e67012c9184957870248ea4a5c18324cd25163c5902692870bac8a5447d8b3e11f23bcc04b0ef124f6176921e92631e5c8a1492386763cca486c2771219216e025885a9243160c947491b8676491a489c05724f123f619a923c91f7015c9454061823e018247cc78b207923de3c891c68f571eac81248ef8a2240fa051c40b01451e863c587a08273047c09c4133823e04ca09bc11f026d0d2e199834a82c304840b04159824205621b4c33506d10576090815c82b704840ad47b38f1a1eca3dcc78d0f711ed63c687b48f631e343d848ed8f1645ca471c78b23211e763c5879c8f3f1e2c3cf47b78f1a1eda450c77324e1))) (q (q (ReplayFast.packedGroup 6 0x77c8e48687045e08b441181b704e604cc84081cf02763f3c03880c1100604240768837164622541904133849e04ca42ad01123e647142b68f8721ae03fc85481830056400c06a837510aa44bc2d6925f0c06207c40e819b23921a1c84091d7049e0764479485586ea15b42b985750ae243ec8408855227147168088f8721ae03fc85481830056400c02391cb224247cc8e9912f24c6019403580c1070e3f3c87d85392389498e07f90a923a644bc7c390d72006011c40e8687115722ac82651d3a396448480891f31f0e435c07f90a9030600ac801925f103e20748e4868723a607648eb525f9f0e011c96251d781fe42a47c381832006011c8eb51f38d5e03528e5d0111f0e435c07f90a9030600ac801804701aa03140328289120e472c34586a9225e167c1c485dea397472c8978f87202200ac07f90a921ae060c8018047018a019440e8687103e47248e981d923af056413a904ca3a708bc116819b036e477c84051cb9f0e404401580ff2152435c0c19003008e03140328289120e2074343881f2392167c820838907de208c84085e103b208bc1168291052a04ec59151c5873e497a29ac5950a6944f6353912086df0dbc89e41f983f246d277ac03f06ad3bc63b4802b12ad0d762ca804106b92086352913c8c27225c18f40ff81aa3e1c07f86130d524ad2309c0d503ee16e441c80d503ee16e40bd8175001a05cc0bd8f8701aa3bd477890d7031242040a5814d039a072c11f82d9062a1a1207fc0d503ee16e480180ff225e498c0cc86a9001a01740b99113226e4714410866f239647a43b086830d0a184c18a90d704e20a1415282bd047e0c640a68229045e075c07083f32241472e06a86a9107144de7c3837506f64ab430140ff81aa16e48018f87226e47141ba838101fe444a8e2cf87008e0f2c7e791c5210200b403551c59f0e06540e7803d0296165429f90faa26f03540fb85b920063bd47789137210206540ba8173001a017488983f322421abc8eb8683062a153c309814b029a07348fe5137903e472483bd0d71117410480844718abe153c38a40d581aa41321ebc1f523950f2e014804724f907ce002800081ab0f2c7c380d51f9e00a48e2804900d60f5c8408f8700920f2c06a8fcf226e07cc8978599238a207c14491a7120e11c489083f107f645cc889856d0ae243ec89c804120ee11d447a44718512241c1eb908111161a2c238488b879644dc0f9912f0b3247142ef91af0ada15c487d9139073e215623a8535808223d2238c81d0d0e3e1c02483cb01aa3f3c8e2913708e2400c1fe91f3222642a429a91d288e3207c8d380db0a7207cc897844708e20e7c943447187963e1c06a8fcf0052222a1ebcf8700920f2c06a8fcf005244dc0f9912f0b3247142ba83fb22420f5c88984710bbe1a2c89e8855103e469c1fe900301b614dc445c445088e0ee41cf834721f521568e283cb1f0e03547e78049005201aa238c049005248e21fdc0290b32031c348888b00d10f5e0f9912f0aea0f2c7c380d51f9e00a489b8599238a0e641eb80bf07f643ec29c844708821a2c1dc92a287af0e640f9912f0aea3e1c02483cb01aa3f3c01491370b324714034881d05121a1c48385350bbe1a2c89e8537079603547e791c5226e3e1c8dd84470b7e036c85491f320050f2e0f9912f209a0f2c840857508e10f2e7c3904d009203547e7837503e644bc1c491210702444c1c390fb07f600a48e28ef51de21ffc1e583d7091201948e0881d0d0e14d2238c0d51f9e0dd40f9912f1f0e0e24890838122260e1c87d83fb0052471402480651f0e07cc897838721f60e04889838922420dd406a8fcf0052471477a8ef1103e20748e48687026e14d442a847109120f2c8dd854d0aae0d6400783b688e30f5c23883550b22404412a91388a6b07cc89791371f0e017402d853490ab3e1c0f9912f0702444c1ba91c08a6b42a496090028913122424384e087f73e1c77a8ef1017e0304801805b0a72470429a84410912121c1e584e081ab07cc89791c51f0e03541ba838907020e1c890911321f600fc1ed83fb0ffe0d5c2b685912102118489c802d2022413412a80e510aa04da06acf8701aa011c801804b215201140fa928481ab07cc89780d5210215d446491c51f0e01ac40f91c9026e435c127901081ab23248e28f8701aa400c023806b01aa4aec80140d581aa444c02d80d124094b1e7c3804920994aee7c38047007a07cc8979137103a0a243438907257642a4960c1e307dd0fee1c9892281ab44dc1fd83fd07e2400c06a912087f70fec01f803d21f6420480891c51f0e0134960828924194b060f9912f0ae6471442b92a121ad0fee89b83fb07fa400a95dd13703e644bc2cc91c5039e06540a5856d0b26435c2f08769227123267c388a5805640421fdcf8707f600b484081cf24290fee03a83fb21f64aec89083db01350fee7c3804d238a22940f9912f0ae63e1c0268079226e16648e28ef300d620748f1836907ee0fec1f888c8a4f33e1c7e7802900c9248e01f892291930d241a384ed08960f2445e88c8a4c32c3487d51d5832e49e28d1c25123a90dbe2c2877f0bfd07ce8e291371f0e4b248d18fcf005207cc0cc90d7215216949609261200603040f1836f02b949861ba92c72226016c81f847924c24042963c3751f0e0dfc89086c101b6) (ReplayFast.packedGroup 6 0x43cc7b1838921f14b3679b907d030e415238bc55f0e2d4b2e2c9814ea5931cfc28c87c8a58f19041f252c58896231a95fc7dd257719e495652b58ea20a127e7c29b1f9d4ace28b87d9255b0c5c3e55285a29e1ed243ac4fd25091ee633688750f714aae2de8172a547067c49e52a182620a742ea905ca52b0bd48d4528d80b205c212fc2e502620a7412f52878b1e052a942c7ed235149fe279879e8dab1b5422f527d8b1e052293cc7410f9149ae0a981e4a4cf0f2425f851ea4c704c40e182b704b1498633287b2a4bf067c4a3894f10e221b440a81e70386060434b52598292164c2c787ac8d4f14343535249833e071a47cc4f311f1230644f88c0a44b0eac1e4521d8fca485e38087a8a3e71c6c14551d782d648428e9c80911b94136288904ca3971b6c81051c5860a1ed283bc51320ed245e4a98854922b0ba4378879c91ab245434d84bf11aa245a87dc4fd05f6145c3e9831523521f243e5863b21f5420617d9080a36f04ec13247b78cca1eda89ec23f04d144e626883ea919f219c3ce48199032233a89bc31d225f45b43cf512189fa1ea21e2c62507561e7c1b7c36f0789420627e9080a22716e40b950fb8b6a404a86bd1570f6d115e122845701d542a642688ce9283227c4a050818fd23bca83bc6630f6d413639187b4a037175434f501185de13dc30b879ea007205434e4fcf8dda1db27c3c6db04d13cf60a9827c9e470eac2014ef38c8646a26c5c8bf0a3d245648a87b691ab22ec1e448c9a43a070a462c5b50ea922ae2dd922c914b19b43db488f8e4a1cbc6c5488b8f6e23142014885897a11a2439c4ef0dce1e72410c51310412156373902090a3223c4ae446f88de1382414c72f0f69208618486a78e4a1ed22fec3ef078d150e17284ed011a044e07a81128a7b204c4a643ef917a21221cdc8d512b90dbe449895086b7164c0a44273929a204c3b841fd811a2de20f9c5890291077e0a481470a9a00340ba41bd837a077c02b80551e45077e0de8f3d00a63c9a0dec0490096013480d41b98b0e4a3207fd1a304a22212000d2a110a2000206ad0d701fe06e446480d503fa4b1c0de85ad0a7a3e1c035881f2392468c89c81df06dd03fe0dc88c901aa03fc0fe900322264b1c0de85ad0a7a3e1c93f837b06fe43ec89086a7244a1e0c86b91392346215c144827324f106e606a80ff03fa400c88981bd0b5a3e1c0dc837b06fe43ec89086a7252a48920dcc1bd0372420486b80d501fe07f48019113032e42a446492c70a7a07cc40e868706b507f60de83a303f90e5e2d5815c86b723ec82641fd837a06e42fd85fd0bee0dd406a85ad0a7a03fc7c390fb005e07ec0cd90d721021604341855f03fa207c8d391c90692468c09b8461249244e20fed2c703e506f60dc8f87037a42040fe804b072d07f60de908103fa444c89780d50b6e03fc02d835b1f0e404401581f3103a1a1c0dc819521ae22ac85441fd9f0e22940fe4397832a42a20fecf87225e0e040f9881d209a1a1c29e80ff01aa0e5c13881fd215223ec86b41fd80b207f21cbcf87225e0e040f9881d209a150c07e901083e714f40358f86837b44bc29e80ff014a035432d8f871de600b40f99113009a0e041cb8059215201ac030c575005a207c40e91c90d0e018409b83ef05ca067c0de4397a25e07cc88983971f9e3e1c29e8381005a435c0f5881f2392222a1cbc0ff236e03520f9c0ff01aa016c0f991b71f9d07ce06a85b701fe016c1ad8f87005a14f40f98857051207aa0f9d077225d07ae0f9806a837b167c02583ef03d6208a0dcc53d01fe029406a865b1f0e3bcc41490a900962084840802d10aa21cc02d913700d2207c40e91c90d0e44f49428fcf072e44bc2cf857500c20fbc4118137037a06e40f5c235060e07aa1cbc0d501fe21cc89e805b250a3f3c42a8f87105242a4025853d10424204016913700d2207c8d3900307360e5c9309120a27b03540fd80fea26f035407f81fb01fe02fc05c487390aa3e1c4109081005a035407f88292152012c29e92592226035407f8829215216ac29e92bf21ad07ae402887303d541b628b87c890ab03fc06a8f8706ea400c889838110aa44ba801c05b11b5215606a85ad1f0e0dfc89e9136904303547c3882110aa0dd446d911307020dfc89791210b5a1624353860290ab208406a8855222616dc46d8923893e46d2479c467242d208607f805b22263e1c410912f07022152454c595073e248a42ac0d501fe20a485485ab209a3e1c025853d21ae0a1c95988fb04ea252c4308289095e01ac622802f083243ec1cf91209043035407f88292152016c889904d001a14f42c4814d0496435c47d827510be19bc1518761104247a229ec0ff01aa05ec414853d215120a602c906c8a7b4aac7c34273817e4aba084c559115103fe07f90a91f0e400c02390110056435c0c18109017e0194099904c83b700f40a54133903a150c13a80fc821349ac8088f8721ae03fc85481830056400c02391c50a7a042489080c500ca207c40e91c90d0e05740ec81df045a06dc0ed81332101077e93380d483b73e1c808802b01fe42a486b81832006011c0628065103e20a40db81cf1f9e01c404783b9077e43ec3ff83f3072a444a084d1c50a8214f48088f8721ae03fc85481830056048480180471de647cc42a806b1e66207c40e81d903b6)) (q (ReplayFast.packedGroup 6 0x39de38087a69ccb0b8c4394e6189ee044272bc64d202d393604281109c931cf494841d5807a07540a743df87a20f7c2704e4580ba0e5424590749c83162c9824e35805a15d44ab49358ade24d2586c5af161938763068e058b6e19fa700c7a31bfb14dc3f848a189aa0b243e588a10f9937ae1c083871d21372e2cd87630bc122be457815c9b8f09d40804dc38dfe1ea26dec2851fc136e698a8eb106f23a5a6d8c01d240136b62b983469b431d4424643d987260f626ced1b30f3d0f661ec87fe961b1df430244db807a136a498c041026502f605e800087bb016449843d78d4637aa1aec1d307ba027a0cbce1d1b6236746e140bd82f6137c16084cd059e0f5c586858f0266074401e804102920f9c134835d1b4202f40cb435d8d6a0d743c192989b43371c6e18dad030a36c20cbc4df07ae1334586817b0266010401e83e7001a41e40cb8da11b7a36e473b818f1d9136f6742818f1dbd36e61fa8e01031e37f26d0cdbd1b420fd46e5419783a2163c35a81970ca92c360bd8da9161a36c46ce8dc30b061ad42d98db90c012c360bd8da9161a38142c186b50b6618043c28e8c961b05ec6d48189161a160c35a85b30c021e147294da99c6a36a46d6817d1b6116060838580901703741f34801901620026f5c5b903ee49a21ebc0e307ae14e408e832f1ba5252e259844687af1aec0bd894b0b1e04cc0e8800d029205ec11882c1059e09a47208dc707ae41e46f5832f1d1937ae0c78e011dbe14e4223839907fa3ad26e3cdc71bd539061d287830c0d252e0bd8e1d074a252c71ace350312060c7204e359cae05fc7224e1d961a381673e818d1c892c360c78b0c9bd739f40c38e569b8f063c0c18e609b3b062c0c78da8961b370c0c48e4887f70fec764494b8d6a16cc98c4931820e07d4059458183a6026226dc58f03aa052a1fdce9b1d690d7635a85830ca506e616084cd0caa194c2c587a882670744943400180023b340718539023a0cbc77b40df81be0262030c4750e2900067408001067601846f5803f0b020fec7328dc709b606e47028047018a0d74726802d1c6a387409980648b033ae40dc83f31c090fee082810702520174012400186ba393474f858107f602fc6e3838509b638740008e8089b70d7426d8e4c87f7101c74f81b91c0a0d7472680611bd60f2c0db8dc7018a0e1402383fb09b7062474043fb8b0200ec8fa91de83730d7472680611bd6101c08380d3079606dc1fd805b037202cc74f81d903f607d401d85811dd639942d28dc702fe012c8b291de87f701846f580d307f607ec05c43fb9d720fc477541b980c237ac01f833b080e034c1e5835d1c9a0414083805b0166009494181fb03ea081c1008eeb1cca06e476d81810d22285a1e5c4df099a041c04f8099007e0f921aec0611bd600f408381cf01ba0262030c3cb1c0a01841ae80bd1cc901860308dc7080e137c266807907d60dd41c287ff1d3d0d766e3932500c2371c06383cb1c0a101c26f84cd00f20fac082810706ba3b6c1fd91d103364af474f43fb8096054402d894a86bb371c0638029009601a440f91a700c2101c26f84cd00f20fac8b98e9f0ffe0b4e255835c80c3371c01480c70796367472682d31db60e240c6857509b6399402583fb00c201a226dc3cb1c0a02f60fa80bc85a739345868e9f09b60b4c03c82c103ae47da26dc5870676371c20384df099a01e41f584d5059e136c1ba837f25720d640bc8eb91262003400985b1237e11d48a551f79b8e031c1e58e05080e137c266807907d60e8c06b8b1a961b371c01480c7079638141c28b0d115a40544128e65009605fc03443cb9b8e0f2c1fa8eea87973a048fb807925724c9c0bd819503320f2c7268edb103e47248208e1ca64f07dc95b83f31d7147de73291f7264b060c74051f780f20fd477592b9079647dc99252b9880e137c26683eb06ea0dfc1c483851d723b6c74f8587257205e400691910d52124c939532580e2011c7328e35024200a41e5881f264a208c2a2880301ca3872992c2751d014c8e257849b24594c862b781870bbd02f6083805901794c7e2ed919322e54c7627b82ef0f3d4ade02e92b6a637070c436889a9297399471a8eb91d023b342d5837f1295002e00580f6a633160c301531781522e3298ac37d07063a42989c7cf0f513a6e1bb8e9a96372cdc0468b1aa6231bd436c530f87ce194a986d037228d065e16082cf0b66065c30081f30e0209a28b2d16502b94c2e2d6867e9b731e146e94db59b720de46da5309903e01920f5c02903d54c1e0268368a60b18348fc53038c1a1f2a1cfc58d073e0f641ac5301831201aa941c105020e4a0a97fc5570cad4bf62c186b3074a17fa618c27718614bee02680c700cd4be658d808519354bde1e18387068d4bd624582848bf717ec1d34ddfa5ea0f041de8ddea5eb37941e18e9691ef140417c88f6a5e7023408852ef8816139c046811107de4bba978c33b067e0f92977c4e724494bb631e86350ad54bae37d87090ad54ba628686a7125e148a973c5590a9a1c52972c64107d94b8e27592d88d4f0c2435352e189d64b648cf8522a5bf106496ec50b25b713ac96c82ada33e14920e4c83111e107160e482ad03894b66175808302214b5e2868bcea5ab111c1f45101a1d63dbc1bd9100a5a70ddc1c28f48a5a30e141c18f80a59f) (q (ReplayFast.packedGroup 6 0x495c95e87b300b209a4119823f171e2ed49c7830716ba054c6fc8b7705d6067c41b93bea77b0bc49de8b8ea77f020c434c2eb10d24d629dec7b31e764d6c13482331816067c175878d106e210c9008c088f671ecc40d5215801a48529ddd16d20414d961de8fe0a69713fc1f251f3860e0c2c69847b3a6961c2c178935b0f661f548f98bf1180a13c495e9364a4c3185c80b51f3a6be4af45f88be509e2103c4a147b3a6b62e3c0cf870b0e020bc402c8f3b2776498411f830d18164e0460288430cca455c43881e70f6605448f95261980e302c9c08c05176a210c8ab9260a7771fac111935f1e76067c17580832772210c4248871105e21b40e08b5d257a07940bf80c8a7730bac74892e4a29708fc8a54fdb9fb601aa9a1d34324014d2e36d805918124d0c9a553b7a68207029adc05916ed4d269ad8c089e83338c9a193489e770c2c6054f2f9e763cbc0c58f40a76b020c5bb4f17818e3c5a9d9c8490106067c43681c0a763103c9d752918c2e4a4246ac4250616199446a53af8152032a445c5131115240e4878902a4c30c1c93053ad8ab6158433f53ab85ee1c2432487a69e3716cc78d53a98b6618029d3c1d104d50436042810ca74b0bbc726539b85de45ba02cc81b064e016440d49198c2e2462694cd2f0e4634a202cc20300b14e161bc8f64a6ab0bbc27b9354a053455c4144f1b8c021dd617b87749e2b4e147a24197921e18c202cd395103608748148129273608fc5ae832f050a16f40ba801d00b2065a33bcf151e2e062c78d4197847e0bdc0cb86770c021dd60a1858504cd19de0cb823f05ee19dc3ba81ad04ce073c800d3a51c11065e11f82f7032e06b433b939f05b2301460381cb0baa3e04869818920fd19de11f8676832f065c0e79001274b374c0608df2a73f3a3c774818f1ba94e6e9ca902902e64a342d98b5d273e4e6695e90019e4240040c78feea0534e449cd9029273e4e645da53a38c0247a42d787c6a7334e645c753a18b5e1d5a9ccd399211a0a5c603491785de45bc4268916a73f0cbc40d539d8ba61a72857c45f09c140a640d832f27362e3c5da93992052423413c90af1e8a063c3be90a4a7374e545ae539982a62ed29cbc30b20994d4e8468f450312415a33bd3530ced4e5610a881aa7270c341405391847e0a029c7d11325561f1a3bfc77f04d54e3618c881aa71714443db5389864222548ab88a4a70f13cc1e0879ea70b3ce40c08f80a7070b8c3ce47518ea21f329c0cb771d222fc29bfc70126fb0be489e537b8c861f8c73b4845908a225a930c72524c14de618282950e4a0c7c44a91570a261ed29bbc70126eb0be413453738f9e1d0491187a8a6070c543a082848e0709ac134858f058a4c0c329413f8e0604fc13546118c2206d29b8cb8f0cce30129b7c4251acd4db695e8feea6d70b841819369a67639329b3d17720254d9620d8942827b04f41325363995a3a446bd5361852a3b361708ecca6bf190480b535d85c23932452c51311494d6e5bb91f718094d660e09357825e09aa9aac79f2316398289cc4c5227145ae8ac90210db645aa0d6c797035a0b629a9c2f702861c0c1335351833e070a9a7c3211d72225a9a6c7d70e314d2e9008b76a69348046455347846620da13ec2b703ba09f29a2d0a1209209d48665343a31640829a0c86d10914cf69a0933d18f94d0614f82931a5d4cfe3878268a67b0a54622533ba2f60c8299cc34d07d14cde1818b8e9073153441c5335847e3ae28b5d16b04d54cce14a8bb482b71a1c0ad533184861b62400c80111e52b4640a889a947f28f451f856a959f2b3c568856aa65f189c65046f784861bdc7eb532d8f3e49fe93f8952a65716141355329917a4a42993c2ed09e618b43cf8951102e3b6a94cc74f25314c961d883b303690f2e26684df07960faa91dd18324760b62990c30117694c5601e928a997f0c0c1808cbea5e736c42b58021016d4bbe12182d8a5cb39346b151f58aa215343ad426da3ea09b2429c90f10a54b062078d6ea57b02a45c752b9912e45e473052b5856e079a953c67d0ad54a663a5856aa523103c9125287a2f23932941c67b232924f617188f9127a254c159927f913e0c82936c03d24d93ac6218834d1d6149be11f8eb4a4bb189493f520189ee4b628fbc8ed09ee462c96c51f5859a075a8dfc1d7035208ba33bc73b0e8a15aa339c6730cee15aa441c78d110538063c08e00a2cb167c9904dcb85d64bba68cc37d1a311b5e1c186d68f6f0c2c3db49358b3224d26dcc5711b950fee6dc83faa2970c5495a4deb8a064b926dacdeb1b6941d606d925c90f3012c960478f867221e2228c33908a11b363c786cc91bf1e3c46f423d824a08f20d3c123034d419e1758eda90530c244144e7785f239da730c2ef1cc10d76070835c9fc300ec953439780ae0e5a48ac4ef122923ce01c88f288f70cf423d49218b66248247ec05511f91e6e171879a83ab163c0ea4f87808249ba43ac2f510e93bde02e90749dd7010483348898622407c44487c89dbf139c21085249db713d49794ecd89ea0c7c8bd92f29d93254c44f89289d7345647c390209d6b058c90848298a2220a2758c3e509af135c23b4e9f8a2e0c543e44e9b85be0c6a748c4f125b1393627a8e4c9d0b14342914e818fbe407a038c5092079002e0388031001539f6291892f0f69) (ReplayFast.packedGroup 6 0x20ac40d536d851a0a546824d2f853634ba6f5c33b067e0d746f5535b8a064d6a3a2c745249d20ae415820916b94d8e30b929490572ddc05f882b02394d6e32393498dfa1e923a8c3150ea1493e28190170f5218e4323924e905720ac1118b5ca673059c14346e18dc21bac2a5425b81ea1bb412d52c18b6215aa415d2bd010630149b8841b1055364e3338d92a54f3edc652529b8966331a93dc6ff0f493b6e92493411db509362808714838309340e04d2985de34a2902c3031d353d0607680f1101920b64168b5c9a6300f42c4814c905b34c44168203269134c6108882d981220b469888311e822e3c197920524ae4db2902c29d180a301c38c92bd0cb6106c9028fb724e312b45f8520590862124438882f019a07b60c181e983da0acc0f44f419a620cbc7a08b8f180a302c332868521b53d066988831171e0bbc6058c051e8245bc7db825317e240844a39157271641de24a8bfa9e83210c426915712a64e2c48a8bfb092a2fc2698cc09043a34c26c3c13116ed34c641882ef1a6248147a04d3190620bbc5c78d3105de41dc7db8d86a42b10c499c4fe383123f8a902cb771a6334c49004f4199c21ba47a05077909221b45bb8131277d409e14e8c069f7745bc8318fb984aa40827dbc2e709e203d4087482d90360cbc4164e1da74a462c92e482d96ba02fc416811c9af712b46bd482d905a080c10893489be706348694d89808249c26c3c4ad194920b64168bb49a5345e48ac916f04a64082416cd29171e054c8468173251a20b26b6c13120c534c609893b29a5301641478ba2947f43047f783fd21b528562c2871094270b8c9dd831a9243248467482991a192486147829319e122868cc825a906301645d1482d8b664e623d9c01f0026026a3d1c7a31a5234c23d1c7a31b2e1c9c6c447a38e4a1cbc6c347039f723d2c0608fea8d430c1483b44e385be070a1f1c67b254d07162dc867e80b3016440d40a58836103c6b640598f660c3c9e482f90f2202943ea88f70412016411f84e3252a1ea438481c50c2e135405e88a10f92284c50a867b253101669e482f9014a1f549ef80590f4604b41668243105a0f8c3d484c50a061c0a1f1c7b3061e4f243ea882d0412016405f87010e124e8c3508701013e0d7431c92eb0cfa4f441f1482d8f664f243ea830f05f239dc3d392950e12131480f87c913b6409a3d1c7b327920be405287d50f22138c3d4805927920be43d9830f014a1f5410481db27be1c0438493a30d432ed45ae8c07180a4ed414b85d51f75138e18784c5099a4a6c80f40a58f660824052435d8042005404c40a580b21ecc9e482f9061e0294271823f27be0d7413486fb0e121e8c41686391062020c35048318f660c3c9e482f900b208fc13487a30f22138c6f981c4905b4f143298df324f51a8651f816d2721138e11f81da86bb4f2405287b3065e0be411f830f0f224a5426681c5a37a4e42052c32f0149032617c870b0a021eb2052c05916ee020c9e481c505f24f7c06480a5202e138c7de87b306ba136c8669063018a3fbc9eb8b5c89c74f240e282f927be0324052901709c62d740c781831f9a24847db44e3838a4f2417c93df0192029480b864709b62d740c7818303124d4c9d4907e814b016405f809f278a3ef402c93c5017e027c9e488f726b6138c05292c10195138e05f84451f9603147ce40c980b22ddc04180c887c707fc90a920481933c4c02c93df279223dc0e280c9014a138c17c90170c2e191c3d9830f06ba0f8c0ed82cd270207fc32d8e1d0d420e9c9e980cf105a20c48bc891f0d364d8a9c0d1a527520e9c9e98f78819303249adc82d22f24e02271c059017e027c9e28fbd00b24f7c0e280bf013e4f1427193c911ee4ee4424882f019e4b06960841b176a0a5c63d44e39926308c65782971f79071602c93c90fce0be438087a90a064f142718e770c2e4d6c9ab81c510de205c96c53df84221eca415c82b0195135e27f84d707d94f4e20d93d2a7bb06147a253db8c5a35b29ecc30106354f5e0bf81f521194f2640d87b304224f229ead3a32657162499551559f0e0fa22afc55f0aae1d6a415c82b128646ac8aa53d3882a35729e8d2ad0f8e14642de875aa79f14643e653cd84ca333c0a553cb8b1e194293dc79724f54f2602c9348a5df1e5497753c7807a09aa989c2f90e024c4a8e6c4ff23994f16041808519414f0e30b87a6a71b45e496c53298d9e1824387439b8736120293cc2df064147ce38d876a8da309a466786d10e1d2abe5578ab10049076e66781db04c937e618a9278999f09942c982688f73144c3dc48d5a64a0b62434c50310d11ece3d9881a90d319043d647b39bf20be43d98ccf171e23543ea935b05d6020c0cf886904d208cc11f91f3106e1e3425d8d9325b2212443692490c2e18a43d685031ae5235602c8ccf171e37e417c87b311ee1e9c3d48617098a138c2819329195a328446a87031965235604288d4999f37e417c87b30fd623dc3d3935f0c2e333c9ad932985d6020c0cf93b9038f4d040e34ccf8f6637e417c87eb0f52138c3d3861726be23dc02c8c8b199e020c9dc9329109137e69c68df8a7830c14190415582ae05548e948a5861622929dfc083277b067c0e04df98f6601646fc8d4d1986326417692010106067c424886d26b137e602c934905e24ef418887df0446))))) (q (q (q (ReplayFast.packedGroup 6 0x2cdaa2ec0032252094486650aba1b2420c0be90aaa8b7038c06e83e884db0bdc09d826ca8b313dc28f919d2041515e1718e851cfa239c4789159113e4e0c3b2831e927724ec9c1512f85c6189c8979278a8ab1c04a0d54538d36514640a88eaa89f1904a20544d8c821f443d2544b85ea1fac9af5449a6c622729f6c7e727d9511e18b87c6a88b0a6ca0a54438b6248b29c5c527206e4e2aa20c7e324f550fe16e829b12bd465631c9194a87b191c38387aca8770b749c054398a12148a7cfc2e7021d19de33b8f9e9c030c2c73e410d89ea043235bc6b71c0138d60c68e348c930bec324528383624a0aa1bc02d0005498e1729262a2d317bc8b44d9d89d2367265dc309197550ae170942aa86b239c0384ec99d9223e2a0cc50d2832148a660c30506060c04660543385da1e72a18c2eb022150be2868b64a85b0aec142415f8252057aa15c373022150362c3940ca85314342848c02872b0e5425a542788ea09a2a12c50d1605508e00b800d013150862df856aa83f00fc1ac41b3836618527a4cf4706f23d2285ed0b506f642f2a0ec2e12075506e17c87ac9b17362c4ae5419a1ae2392a0bc50d060a40eaa0ac527282740dc1915411860a220aa07c6430191250e2758942a81b00fc47a540b85c20442a04c8f917294f0617193c0a46b163c32b445b8b2248d2075c45b01d5501e3ff83550b2209aaa02c5850b12099aa01c58711e93516392872f1a89500617c92eb0f5939f62868e7c8da342bc36853ff8a060f92857c24105a2090c85753f995d2419c57a53f597824bfe8338b6ca45f08fc18a828081d70904075505d8a9a4bfa059c00f001a02ca237c47308dd414e8bc90669bbf377c000458d8b1a0d525a8d3f527f22d8414a8b509fbf020c0468af49e6b1e4c11f922e9e5f3cd48278fdf03020634797504f9e6a063c0c28f2e9fbf3cc40c3904e9e6b3cd47ef817d03123cba79ad05d20a6060c79a53fda2da0c8a9fdc5590a9a1c3a93fc2e324fe4e0a433ce6505c6219a9fcc29f05262ee29fbcb4d05262e0a9facb5317960a5c5d653eb96d60a545bd53c3860624a493c8b7c9e7b0c1c79e536d84d21b3c99fcccf267d4d8e45f85268903142424052e5a0ce45ec93c495f860a257c82652bd8aca154c38a527b8a0249ea95ac30518153b6e04686291db54a6e0cf81e6a1133e1c93e87138e260fa205ec4cd26c602f2813c5010df21ea2806c6ed114105ae0b58286a01709fc8de50038b06162c3c347118b261c423a2c74526da341a3a2c6e90e893fb69f092f29fcf15ac00a814e9caf163c0a749219242311461c828d18a120b6866824f201d20ae94e814d0b1e1e9a3aec00f001a02d2118c5892745074e28c87ca814b395c11881d3017e02940e681d1023a20ac0bd8059062220b494a87a7098a14042c9875d0f91029605f80a502393f8e14c829d1a953f7e844817f1e9919de33b818f1fc53e7e7ef8fed031a19da72bc0bf023a08c417981d3062220ac0bd80590f2620b472b8649014a07440e5814d252a1e9c00884cd0dea3c6612482d8814b08c4415817b105a080c9f280bf1f3e4af492b8445014a000c0c48f189f3f495c7cf46498c921bf43d34f9f817e4af422280a51fd5395e9f281d3040602fc3a0871924464a5495e9257088a02941eb81d11fd6000c0be8fe69a4b0c4417a93a30b0a160c3d34d018a0246a2089c2e709e2044a43ec153052e4ad479e4831a2da252234cc70504d1074e0e98c0a84bb018c0c941d380b22e8c40d8231040608c443e93e5180a074c5f28b8f084a20ac3328c0705ce39342ea90031091074e11882f310fa30149f28dc30d3220ac41881d30312060c0c7825c90fb4fac416425d9056370c34c806305ce4b9441888431092211c438881510fa097494d4699a5ca3404424882f019e10945f2425d8cca0c2c0f381e9056e031412e93c30d31074e72b882b03a634047cf41d3839e074c80387a7031a1e0c8064d01810a2f92418c0f517e108c611888308e8b1b9c68042318e8a4fac05f823127d62ddc4158059026220b417a93f3204e418a3a2d3eb017e08c45bb93eb10560164098882d05ea370c9f9874520c60a3c69280f520151d16415813100b20bd49f980bf0456020c3a253f386b649f43d3474585ea0c343c88e531f5a460c04f835d0e894f0e36d93c2a7e305b4140474585ea1d14927816d050d4fbe11a88a0a7db0bd46e153eb82f620aa9f4c59f0b4a1a5a9f3c2e30f3d47ae2dd91eaa7b7067c1728804a65f4cbc6b88cb10c523642997d3db0c4a4cba9edd3db19594f9617d8e56a2df0bec37a87a89f733ee48b753c989fe0fb49e483eaa7c7163c32748a185ce22847db53e1803e006c05946618cc24f7e2e2869ca7af1c9c3b653d3851a0c6a9e4c34d088d4db63768d7e9c3b0bbc70e4d2f9a5e33c49b68ce89a5f4f249b68d2ea793352c1488d0c8da70b848a9424d8da60932415c82b16b94f1616e938aa72b3edc5f852e585ce4b92415d39510551e8630b86db0f414efe28991c4a6d30b849b446ff8dfe3ea29ddd1791f6d462e7db918b12294ee68bd8fb6a5cb3edc9724903920618c28b1cd2922c54ed617383209b8714046e14d938756103c2014cdf99be364c67248a181ea228266fc66d0cc6337a9d9c24505094e662e9876ea7170c149c0c29b063d4dc632087a49057) (ReplayFast.packedGroup 6 0xdae0068e1b06da0daa150c06f10be19bc13b87910f261de4150876106323ba436187f2903b05ec0cd8e6300de218414487950f2216541528eeb04961de43b087651dc61ee623a870e854b066c731804b02f6073c10082171bd200a403280c10172380a151c02b01b60b4416582810ece0a9415183db103a38a473382790ade1a343dc8d3306ea0e1c72d84ad0a69207615183db0ece166c06d817b009601bc4308687051223fc65e8779049620740f08ea0903b0f6c0bd8eeb039e085c6f681eb06ea0e249578ece85471d9c2cd80db02f61a2c10c82a30bc617741c48387070215bc3a1881d1d321b0c757481d903a3baa3a1ce5f1cb639741ec8e6685471d9c47f8905120e1a1c337828900de38a40248279054607841258eeb1cb50a9601580db05a20b2c140817b0e860864152875f9cd21ab473842a58ebe1d9c2cd804b00de40943438375070e0e0447f85dd0ada0a9440ec24b0ef10a963cb8795024e0a947758fe70b6e3a8a3a1c75f07b620742b78e370e86399a40ec7670b36177447f86870f7201bc40e8e688f731d9c3dc8841809611f23dcce2904f234cc2598d168ebf1d9c2cd868b07b61d7c7338e291cd215bc40e85e111fe478c47e87b8903b0e043dcc5c11cb91d7e34583db0ece166c025806d0d0e23fc3a18e391c6e494c1c085c11c5d0f6e3cb879107b51d0e025806d0d0e23fc43082890ece166c3bc824b0e8611f403581eb24a615b4013814f03a2073c6f647438ece1de4125804b00da218414481e106ea0e0415285c11d4614d423a8e2110823bea2e0c7970f263812152c71b09a613642468e950a6a118423a892a81b7066c6e28daf1b4e167c3b380db0b8214fc6e685b71b7611fc15245c182f6490c34388ff00a61d9c2cf90250bba0dd42b985711b6e373c23a85348a7f1e5c3c8868b0d1a37241edc1d12795036e0bd92430d0e23fc2cf87970f2a1e4c09394791b6e15cc90d85dd1b761a2c19e856b0b1e3724346867f1b9900ae0cd82d105960a040bd87950f2600ac06d80751ba1036e3ca879301b639b403ac5bb00e9036e02581dd0b763b9471e922710c20a240f08ea901b60dd429a847519cd07861c3853e83bb012c19e87970f2a1e4c09394790ad615b42c981dd03c201d471e8f030ed2371a0f0c7950f2607820eec7950f2607740f0c0751dc907763ca8793070e3aa403ac48b0ebd00ae0cd82d105960a040bd87950f2600aca3c807529023834a3a875f28ee11e4152810187020e1c74a4075837a1e543c981e100ea37146d78dd11b6e09d43ab85730ec2040203ac1e103ba01d20f0c7950f2638cc71e8e2f1c5a51dc3af875708f21d841b492512435077613a81dd11f6489c75b41dd8f2a1e4c42f886124520a24922806b08f200bc3af8ea880eb1e543c98e631cba39b472d87570ae600bc3b08956805706f40cd82d105960a040bd87930b2e01d47318daf1cba39b41c0802b103a0a248f1890706d2487c23c8e6b0eee1d62015c38100d600ac7084075837a066c0bd80750b6a3b946e88e3d1d820e0491388610512036e035802b1c4901d62cb81bd03360b44165828102f61e4c2e081dd04ea369c7198e2f1c720e041fe8df70e861d640f088ff120e1a1c144839707e2199c71880db0f7238b402081eb1bb201d40e783db01391ee61c092388e8738bc1c0854d0b2e1e543c884790e860da445888b5234e241c90f8e3b0e1e11d42308e2d0ae64a020eec597033605ec4118861116a077423c87b91c5e0dac70b47b982f60da415283811c660dac70d42a582f6369c1b58da483bb05ec2cb88230d0e23fc42f866f0a9a066c3cb87910f261d643b0947d03ba0764100820d0ca20a943dc8dc51b9a372465ec56f0d1a1772152c59702f60a946e292531b910a962a685971e660a9415141dd8f261d640bd859710461a1c47f88610512217c3379229033607740f047b982f60e04151947504963baa152c24b004e053a0f0cda71c660e0490f8e3f0ee638ea0eec7930eb212cc3c987590ec21e4465e81dd1b9a3b841c09245054a346c9428d1c83bb1e4c3ac81e303ba07843dc94871a3932f63c98759197a521e3bd8ee907023752a42cec729073abc1bd8dd4a9033744760837b1d5138366d78e5d06f6396a489ce591c5639d44898e8a9a5b1e543c985af0efa1d5a673ce2510823c0a495d477125638a472e8e111cd609e423f825319cd24ae3b382771a5a38ec7068e2f0ae2094c364892b20d534b63b3922710be2384696847f1d7e210470b4d2d84ee1e441b58d2d19ce1cd43728e22a8ff3a3c3b38f06a8fb1dec763547b8ef63ba2a3cc7970f2a049c19d85950ad551de2ce859f1cb951d675b8e9d06f63712a39c5730ae23a9a59cc0f5167151c621086251b39486e2b98379243551be2cf85e0a8db1a3c30581bf0c61179627f85e508ed22be2cf88aea8af0c142749456a8d71994441546985da189c6ce521d85f213f490e457f913a22fc81e4139852a4f6201bc0370afe04e291cc02f031e167491c91aea8cf09c48355353a6a6060c0be8f38a62b073c98a51ff8b5647fa942c3050a224a149e0546589fe0fb2a31c2bb057a518677b8280a7734ee418d545f82fa3cfa845d08b167610745a1508b8852108c6ac5055a0aa3cdc7a7817d1e854156845818903064152845d05f02fe422a59bc427085a)) (q (ReplayFast.packedGroup 6 0x1ffc29f86bd07b2520a35ec6bd06fe0dec74c46bd9b820ddc6db453f86ea0a8c3ff853f020236ec74a83851d661ace76383d98a6e0f6234cc5cd0052137426582a5262a0fb2151c1010a7e0dd415185350b9a14e4a4283d98f221e4c1ec45cd8052137426583e709b60f921ecc7850d7a1fc2151c10106ea00a416182d107b2181c1518d31284e0404014837507b2181c15184db0a7e137426583e50d7a5212151c02909ba132c1518f8707ce1acc1f643d9820200a426584d907b236248b843d985860b4434c42a389ba132c32286c107d50406080853f06ea00a416182d128ea0a8c6c441018a7e0dd401481011b1214d41ec8101820236ec1bc8db68b2b47c46e083811d6514fe29f87791a3a0dd41c485cd0cde053c0c781870b2a46c472d4595824e16544868e588cdf0a8429a80291b120f6616182d1284d0a863b087950f260a8440e8ea885431d9c739414f867a0d7c014879709ba0b5c26984cb024e0a847c385951b1251e43ff8535036e24348f5824b0b2e16dc1dc84610cde053c77e84751df61b2437989250d0e490c71c414fa8f2165c0938595121a0d7c01483d90bba32f4498814f1d050f663ff83b900523e1c0db890111fe20cc34383d90c161a3431843d980520f644988ece87b3134c19e812709961e5c26e82d70b2a47ac1ec80d5248638da337c7431cd2182c346890319790a860148e9905423a9c3828e5b234a017477b827111b611e42458ea31d52166433786c9247d1c162cf804b18823a8c33788ff0d0e208c13880751c5a09ec754466f997a17461528ea085430cf41af80290f2e137416b84d30596132c16881270b2624348f582a1050639cc72d827718921e0475745cd9a3a0d7c1ba87930ade173474c85cfa8e63a8435b8eae8b9b14d423a866e8a7f34741b68375005237146db8f871b121ffc29a853f0ba215bc2b885cd0b9e37246e786450e0a320a29fcd1d1b6e51e42db8dcd09a60cf409384cb0f2e137416b859523d637441ba853508c21ffc1dc80291b12092c7c381b706da371470285470a9214fc6e0869108ea373c3b186f3124e243c3188dd88a7f381468e8db728f216dc6e684d3067a049c265879709ba0b5c2ca91eb1ba224346d783750b2e00a41b68dc50f26369c48588330a7e1a1c4808df7000e208c2ee8725143d38160938d1d1b6e16544868daf28f216dc6e684d3067a132c3cb84dd05ae47ac6e8836d1b8a04841ba853508c251e42cb80291b12092c23a8dcf0ec61b24379892522c2182c6ecc9311b91369ea3c85b71b9a1ffc1dc80291f0e06dc1b68dc507b2372429f92969a3b1de41c381271a3a24341c18daf0f2a1e5c19e856b0b6e373426984cb09ba0b5c8f58dd11b8200a416582d11b4e0a2c13d853f1bb237de0c28db29bb3311c6e3c6c31ba934763bc8383070e0dd46e088638b26163c2a6857306660b2c168826f251e011402e8da71b5e37246e78da30b3e31046e6860b03c605846e8828100e9058609086c904f6152c43181608ef30db43bc8dc486db049c2c4836c9a371b0c7744c418f2e1e4c2db86af0cfd1de61ba836b9cfe00a43ca82cb0f221e4c1688e331a2e398c140818304ea313403a8ee50b520dac3bc87610eca1c8c7718c430b261254387477983061e440148c4b18921de4256824b18824a743788ee280eb1e543c980749a2f469497a8ef699cf1aac763492b80920782489c02f246524363cb8795067a5082482c67f0d563752014c195005122d63ca8793115316f43aa481d8b76122c3aa47118ae60e1c940466f8ade15c47778ed307b23afa1edd19328dd0e7e35183da872746048ff436d8f2e1e5419e92c081a700f40e780d324150a9635d83da85431e5c26e82d709a6132c7548e95067a47aa0f5c767248201ba0a7d4790d160f6c0a78e5d1d76012c2b7868d1d7a16d4760847d06ea14d423a8e1710b63afa0a7d4790b2a0cec3cb84dd05ae134c265812723d616dc0a78efd0d1a03520a7d4790b6e053c7768e690ade012c23e83750a6a11d4710885b1df5053e1a1868d0d221d0c76783930a6a11d470f885b1ddd01063c887930ec237f2015c793275900a60bd82cb05a20a040cd802b1b66396473f804b0b3e00a474582a1008239cc0f585730f2a1e4c8d785e10d161d841ed9189029e3a0a0f5c90705120782020cdb3033639fc150817b0f2e137416b84d30996049c19d859528f247ac2da8e751d0e0104483828907e207ac73d88a91bb90106a3c85b51d0e134c093833b09961e5c26e82d70b2a47ac73a80411b66066c73f82a10b3e05ec3ca879106da3a24152813b03a21c44741876124a50db62cf857107e2177c73d868d073e3a0a152ceeb05861e44168877708ea4db2150c387070239cc73a85bb28f100a60158db31cb2012c715819b1cfe05ec16182d124862184144802905420dd41c38e731dd60a8ea138534854348347094029833600ac73f8e5902f638ac921868711fe21748d3859f1b6608640e881cf1d0637740148e7305420dd41c085351cea11d42e08e891d0e1d8c65e42a18ade396471592430d0e23fc38d859f1226177c2e0814f8d1a3a1a014c0290ade4bda06dc3c3068d00ae0cd817b0056036c1518e631c66012c2d4806f10c20a2440e8e9d005e01ac1ba9475070a3b2c150824b06d60a94965814f1dc6153448684792459) (ReplayFast.packedGroup 6 0x11841a488ad104a19ac6e044918f2a1e443c1870e87b31e5c3ca84cb0f22136423b8ed30b4e119c2f08c75142218942b585e918e50e7e0a6804d0072009c2e681010052132c3c884d9073e164c23b83d90b3a1244769846718ea318c31291c6892348cc8c988b487b33b2c77183bd08ce318a1cfc14d0af2013401c80270b9a0cd408080290f2e1e543c88793024e0f641cf8ecb077a31b45078a0d18de0d1c63486190ad6228c34785970d0e3b848b091f90b6a398c772872b20d50e7e1ec814d004e1734014839f077a1a4c634439f8b3a05342bc804d0072009c2e68335020200a43cb87950f221e4c093926d073e379c34683c301b63b446368a0f141a31bc45191a70c3215ac48091610b6a486c38e8ed487b305340268039004e0404014868b07b249b41cf43d9829a009c2e6835f020200a476583bd074e314a1cfc5790b3a177c48091a72466036c6f3414d809a009c2e681010f2e1e543c8814d1d9e163c327868b0a7a3b2c2ce91c708c2119c769870f0f023b620a6c04d004e17340808029092222dc1cf814d106a119c62a8a110d220f6476e469180521e5c3ca8791024e136c2c78de90ad617a4327414d80520efc6318467029a3b8a1cfc0270b9a124445b804d0052167447e83bf0dae318c34884671df60e7c77748fd809a009c24888b70b860d7c0808029106a119c1d38c54916f1e543c885930e1e1d843c087831dd2346477c802909b637d2248c04d004e173408080290996136423b8593116e124447e892718a612a463549278052040424888fd0816249c62e84a518b1249e25484a318f91246248848f18a6102c62c48fd820200a43c988fd120e249c62b84a3081631da493c7930e463184251840b1901241e637872318c923f62c987970f2223f4481c1d10cad23f63c98edd2406035245bc4610f2e1e443c9859d238e1a2c3278ef90f020cbc3f948b58b3a1a4c8d7483580523bbc26d8df08f1317a43f847798f2e1e4429e864e8bc331b45078c630ad61b9c2f68c6a8b4f1e4462a8c5f0dce31743c28ed881b700d406d453d8d623b621ecc589005249b46f6414d9d1200a450787970f2a0b2c16881270b1215ac2d985af050639ac7818277187d013602680271c3214f42e681010052132c26c84770b260f640a68e1a8a7b00a41de83bf1c3e136c6eb43d98f061e4c6298c6b18de124463292030e4638920a6c7970f2216740a68dd70dae1a2c349864f1c3d0536014926c809b009c2e68e19009a1e543c8814d0e1e1e04713414d804e38641af810100521e5c3ca82c30f220b440938e2304d2169c0a680150ad60e9c1f885ad1c41013601482c309961e4416884d90b1e164c6678e1f1c4611dc1de8c6318da1bc461a40278a7a013401381010ef20f646ea8e8f0ae2167490f890111fe241c8d391e30bc10f663bc83d9273d178675782890f1217823bcc04d0a7a15c401381010f1214dc41a87610ef63aa43bc8dd12436240447f8907234e478c14485e0906b1e443c986c30fe11de6745818f1ba114f601383d91dca51ec29e46b7a342148229ec02707b23b9474e804d0f2a0b2c3c982d10a7a15342c787550eae3b7423c8e330502371435b8ee10e871abc0e246b7805e01542be81010b460da445888b7234e20941a3806707720f0c05f8de90b9f073c04f453d804e0f64772804d1cfe3a7436d80290f2e1e5416184cb05a21364093826908ee386c0a6825308ce005461b856b1b8a16f40c18e62809b009c1ec804d1cfe3b8c772853d0b9e398c0c18dc48b9f1e442c98795120514fe36187428a7b01341ec8ee30f22164c0138ee50eee14fc76e80291d3a1374265926d1bd20fb41e18c6b18da1dac29e90208a7f1e4c35b8ee8809b1e4c02685730ade173a026c02702021e2429f890111fe241c8d391e3051201347448ea711fa373c2f0c59d005e4a044959307068e112c28783ab09da20d2026c027020222d42f08e151b6e013490645e18b2604043ca87910bc21c3c23083490e2200e46d245e18f021ddc783453f8b3a04043ca87910ef2164c45a85df0bc21a2c3b0853f0e1e11847578e2700720d2445688251baa01340f048b58b26167401381010f2a1e444928e8b1ce6384c3bb80390e1e11841a488a323c6249c45a8e2b08f201541b449279cb2061c6d94925831e06146d785930f2a1e446e889038eee1c3c24a88b48ef30404744877911fb063c6e747798bbe178434587610a7e3c122d3cc5f18aa1bc461940278b4e0f6468d80268b4f1de401385a711fa063c6e348fd8d863a3a2d3c68b0b4e04048d788ff23c623f471581010d161b0c6ea804d24711de675786c3004f1de401348db896614fa2e8ce630e360b2c1688e7f0506060c13b8c46838b1e5c3c981c4808315cc2b785d0804f01041ec8ee91e023abc1528ef90f2646340808029004e49b46fa83c31b5a236c45140278052009c01a814b0fff073c6fa40418ffe1de4020868d054a3be2020c3d90ffe1de4014890300824e7c64149038ec21ffc3bc85a702023abc2b985db11fe236e8f188fd1c7d2076741818f1b911ffe1ec8ee90ef31e4c3c886bc8e871e0429f40418e360104a3f470585a209a2379c2a51db91af629b8699865e1fda29fc7910f2637f21ecc3a507b101be0c1806e87b3038c36086990a721122151c5ed0ad504061ba81010546))) (q (q (ReplayFast.packedGroup 6 0xcf4015810100521e5c3ca81271b8a37346db85b70ad6164c6e780e1038a48ac48091a711e636920e2cdc50b3e36bc0cbc05d20f103863b48db2808300ac014868f1b8a36dc2cc80411b3e1b5c1fa8da31bee36bc0fa92b6808300ac20385cd01a60fd46d1402b804e01040158dc5009b0db46dd402b808200ac013804d1d6e009c359404d808200ac1b6839906d501060158027009a010474a8ea30b821aac7574041809a00ac02080271b761e5c3c98dcd0b6e2412020c04d0056009c0708ebd0082009c73a818f1d7a339c76381010052236c62d4041805e01042b7802702021e5c3c9868b0e863974a3b804b1cea11f476085b525861a020a7c187009622ba070c04d005601042b78c410732170c080802905960b44743818f01c2345c1408e391cd230f413c81dc81c316fc2dd8e6910823bf2026c02b032e1664020868d0ade04040148791009a07148d3839901c2063c62f8c5b0d86053c01780db1b5a18b43ff8c1a829f19bc0a740e1808215bc0808e73005e036c6d680e11bb907162cc868d0ade040448085df22ca063c72c839923610136020856f020236cc02689010bbe176c3b48767124a373a026cdb7008215bc0808029234e036c6cf804d24d9065e02080271d2a36ec01785990d1a15bc0808e75031e46bc48091a701b636b46f180e1877203842e7404d8732218a020c02700820a9475d404186da1bcc19e87970f2a1e4c09380410b6e15ac33f858f0d563be2020c10100520b2c16882a500823a847768333009a0e640cb8eef038a0354245946100e907163c98c61141216646dc86c911fe458477c865d0d86316a0cbc2a50a7e3be2026c2a5103900d64958e3680571734015814d1d9d00ae01a8e99004e3acc1b68ecb0ae604040268ed30056065c76881c51269065e73d80271d660db4765804d1da600ac01a8e990ae604043cb87930b6e065c0fd868b0d02073c0fb8de71cbe0f6c06d41fb804e3acc1b68ecb1cf6065c0268ed300563a6408085e31202469c4798e18838b24048d380db03f501360138eb306da3b2c19e8e990f2e13743ca82d709a6132c0938593121a47ac2b585970b6e3b443468ed51cbe15cc73d818503d6370201ace99004e3acc1b68ecb0ae6173408080290f22049c0268de706923b3c1e180db234e240401a8ed30b2607144868c6d183a397c31391651b8100d674c857301b6469c48083c3066600ac73d89351da216dc1af819700690d7e3c8819718d90d263cb8791246901360138eb306da3b2c014803d0296164c769802b0a9a136c7678e990ae60ccc2e681010f22071401a8c5f0966321a01ac7950f263b6401a8ed509161dec3aa40359b721b242cd88ff006a30744fd861d22c100d630f862d141a4582015c7691cf5009e013802b006a01340e28eca83f7073c6f341c59cf6065e0c78dc0809b009c01a85cd0b121de42c48035009a009c2e6810100521e5c3ca81271d9e071476885a30c16065c2b585af0b663b5472f81fb262a379a0fdc1210af20cd43c983c301b6228c8f1916123fe1b2438f87291da61e0c6bc4197806a009c76781c51da2182c02685790b12173408080290f26005494581b724da379c1e180db157a229c3318196838b00d401381c50d4a3b620e2c7970b5a1e4c33f40358f2e1e4c01a81c50b5a1aa433f41c5806a01340e283bd0056009c2e687970f26053424b84911db9071601a83d9038a1e4c1a481fb0d090d261f98e02838b0f6401385cd06be04041a4803507b2071401385cd054600ac34984919cce061c6e443d9806a1ab41ec80350056009c2e687970f26125c77483f30922034c6ed81871b3d12466fd81871b450f6634580350d5a3ba43c98797006a125c026810122e60f6445191e30921125e0fb85b90d1112463b081010f2a1e4c73891ff08f22314a3f43d98b3a15cc98f439f8b9a053201ac03507e200ac1cf86bf1e010e7e6e68ee1031e3a1a01ac3f1004e01342e6839f1dc216241518eed0af20404014926d1bde00d406d88ad104a4bec6e6439f809a0fc401385cd05463bb41de835f0202170c3498349874e3562151c7970f224f8a026c0270b9a1e5c3c8804d1d3a16241518ea10c9e1ac475742a3809a3a740138e990f2e1e4c151868b0d1e4c2c75142a3804e3a641a4804d1d3a16240138e990b9a1e5c3ca81270b5a15ac1518de107821aa455a42a38052013498a8e9c829b1e5c3c8814c809b00ac739818f1b6d00ae013804d0b9a1e5c3c8802b1d4205362c789028057009c0268e990b9a040401487910056317c629862d0782306c0e78de0805700ac013835f074d00ae02680270b9a040401487970f2a1e440938589029a0e7c0158ea90b5e15ac50e8a0f0c4a28620a6ce990f2e1e54505856b0b5a0d22015c589004e013474c80290f2e1e54093839f029a0a8c3478ea30b5a00ac2b5414d824e00a4013804d0b123a642e6814d078249b46f0439f9d323abc352834987e23a8a151c34914320a8c64143498bf217a450d856a829b1d843cb87950f221e4c50789070ad6125c3c48eae809b009c2e68335020200a43cb87950f221e4c093804d007205342bc839f0b120d241de8c5318da283c5068c6f068e15ac45185970bda16b42d785e918d631a434786191dfa1c748b04349873e16240a68579009a00e401385cd020200a409383d90922) (ReplayFast.packedGroup 6 0xb5c042808d06de00dc4c78adb043e291201bc1dd05ae149c0ee81c500fe0234045833b069243cc17784f711ca239c8ac9021263a21cc47186dd077618741b59159263a40842bb9179273607741a482d7138613dc3c583c5067a0cec8708e971d3215842ad85530662159428588c701d200dc00180e1211e048402b85ab23a500de074811f006e213c3fe83650f1d0f1619e833b0bf50dae3cc832f0ff50d260ee81c505ae270c3cc83490922127403c83c5087a10cc3fd836b06de27821b5c1dd0f32149c1b58ab5156e239c47585050a16456440a946922fa11cc51b8a65040609b452a83db141d12760ee82d7092f13dc730917911ce0c921e2c1dd038a0b5c1a48491138601e41e2898f092e25fc1b786c313150dbe17784f728e2497431284bf06dd125e19f843127920f644c143c580f20b5c248808501060f12248c1dd09ee11f630b931d12a222fc19243c5869207740e282d713861e642b485610ab6154c2b2833b06d60f1427f84310e1e1fec23e8adb148a080c9798a5d0d0602a43338ff088fb149c17784f711ce23ac8ac881510e6238c51c8ac514ce080c1368a5914220f6e333917e87b31b9c2859458878b07740e282d706d6270c3cc84ab0a090dae19f833b07da2adc1b583bfa6c625421b5c2ef06760d0481088730db611dc555434981c60cec0ee82d713860e942938f6321f2239c8bc91591cc2408498e83490ed242e21a4c01d067600844c78349018210c47f98adb20ea1a3487e4349931e005419d802101362adc0428fc085af07744e181c505ae0d24169918b09562b0a1a4c2ef09ee15842ad85530046007400a8565004210f42198acf078a2aba16bc9c303ba07142558ad30f32154c2b2833b15861c3c37390ee838b0cec0e2853b21e507764e182d7095e0bbc1a484b3077e101c0ee8ad311860daa1dfc2a506920dac25584af15850dae1a4849f0f32154c2b284610e1e0dac2578ad286d724e4473833b0dce43fc7538ea50a760daa1a4c4f706920a941cf434989ee0d241cfc8e706bd0d26203833b22f24564730931d00f2185c1f4836d05de21cc2598ab685af270c150840706920b5c0ee84f706be239c8ac931d067645e473080790733185c1f4836d89562aaa16bc40709460b5c55541dd95862ac427f81dc86930a844e1827111ce24e425984af08c213dc3cc85530aca1c3c1a4835f15a50d26257840705de0cec4398951102e398403c834903ba4784265849f06d71b9c8c5840709ee0cf400e801506760d7c5368ac9074e170c3b5871b0e461c9c1358ad914ea475418a8fd886bf142c29143498046007400a8021155e01c424f8aac868f0c1418f42d789f60772169c98700b229b2152c2ef22f245649c38e608547102c20b8ab485430efc1de935484e345e48ac939b08ce40820fdc7930a2e45da0e2c5370a5e07120eec33f06764bc41f3861700f24d520e2c33b1d563abc2969176832f119c1a5414f8b6a1a8c934414d8a9a155c3294101809200b498040e1825215ac6d8801524e9036e385913c81a70bb431384e90f3d01a60418b06809b15e406d404180822d7c2e98b608083175c2ec8c0c806b145c223402f805e31f46c785d71abd00be0178c7b0ba63162017c5d50bb23572015ceb911cd00a62118d74804f00bc2598027005e00ac0148d8909ba0b5c16184d309961e4401a834d0da100d601382d3005f0b0c013853508ea00a43828d888057009c24f84950a69009e013802b00ba16fc49191b0805700d4013836d008200ac080804d1d3a398c0178579077a012c1a388ad104a034c03481831cfd034e013836d008200ac20385cd018a031c70180d31bd1013601a80410056101c2e6810100521e5c3c986930ade013472d859f030e012c8b2814f11fe0764343882301c20f046f0926d01a615346ff88790d123a8a070c271004e00ac20385cd020200a43c98c5318de01d41508ea918d61cbc24e8c64809b00ac01a86930082040448991a712024594026818f1cb101360808041006a00ac3498913234e24048b283bd080e17340148c69235e16643af4035804e0db419e80410056101c2e681010f2e1e54093803503ba3a8476e802f077e37b40268eed0b6e15ac2c98eef01c2399c0c3804b01a6381c0628069103e469c4798e1e81c30774013804d1dda00a40cb404d83ba3a840158027009a399c02e8029234a16fc95b8035077e37b401e81cf028e46d42459292809b077401580351d420efc6f6802706da3b74020802f080e173408081872552034c70340358056101c2e681c5004e0db401584070b9a0384020802f00564764456882503ba013401a8040809b010401584070b9a063c0a68e82804f00ac20385cd004e01340a68eba809b009c74a804d1d6e00ac2038041074e17340808029077a314c0c78e74809b01040138e95005e00ac20385cd020200a40938589009a3aec2bc83bd068e229c48782a3036e0a9475e81fb0d1647a43c28ec6854b1a3c94b42a3804e3a54015804d1d760ef4020802f020215e41a388a30d0e162401487970f2a049c94580150ad616bc2d98ec11cba01bc73a41fb8f2e1e542d6856b156a1a94763404d804e0db401584070b9a0a8c3588ec680830104013804c8083009c6dd802b080e1734020814d1b9107760158407073d07160a68ea081c3053476e40418082)) (q (ReplayFast.packedGroup 6 0x27222ced037063d0f1601b82e1009a13ac4f483c50b7e167409c889d117e169a2dfc4eb0b7e17842e745bf8bc61f441e283b9006e0b8427589e90bbe17a480485bf1476414c47345e9806e27a417083c50bc6177c09c84eb14561786833839fa2f20e7a2efc2f90fa2190c8d484c5257617842ef45e389d6227445f835e8bc31f4480489d28bbf04e452785db86060c821e2c03705c213ac4f4943911ce23c48bc88cb113e393483381390b321f442e788f705f20f1410c82070bb6087c4bb45db8ab600740ba922e878b0054515896f147208fc2258269279a1b6c1e28469068a28ca2e7c7d113420bec2bc86431a024af22e6c53f27ca37aa2e4c519067a0d046d045c1852a0c8a2dfd009155a169e28585a3881614922cec33d06822b3453d85191b41166e0268ae4806f00dc08a89bc888729948338a26806f00dc2219023043a08444d089a70b2702a44a14443806e25e4111804d1326008400a944b013625fc17a87df06221e4c4b580bd12d615842ad8553067a007400a8021043a08440a5896f016e25cc0ba81b5011a0b64221815312ee08fc4ba813100063e9c7c886af07fa3eaa221cfb11f263ecc1fe86af1f6900de2c980370b36512c0268442806f164c29f8115006e2a3a2cdc41912f100de20880368b3301344f845938b26102c20c811512fd164e2058a808afb13c437691748af30bec32187a68ad30bec779453f88720d9e28183668a7b3edc854846c892f125c85e8f4c8a6f1034912452f8c2e0fb2282c29b0645136e28087eb0c864a52265c2f1227912fe2819312893b08fc98144979e920e041c390b0887b140423b43c5887a0f12248c2e3119d0f0e87983c31f9511f611f939288e7013455d85610aa6005419d80210142195c524808d20ce3f047e89179077a01fa21fc43f21e5118e54a808d1465110e20c899288630c2ca0c43db860a39f21ddc04d158d0ebe6c991ab10850e66473915912290dbe14c832286db108c2924367867e0cec9634349952a2a7c2b08553067e0d04552864f0c4a000477c84e08663106c206897e85a70b4c55a862d14850b4e3128627146d0a96221844709f607ea138c5a5253d065e4c589930c4e25ba09dc4fb25e1013601b804d0247048c19e833f0682069c29d852b0a660ddc7618ec709c1048e19d853b0a5614cc7578eab22ed013601b83750ab6154c19e82d3009a0e141bb83831eda0cc47b3404d85a60a94026812313b504961c39384824705ec19d852711ce45e48ac827106924e6c7309021263a00c403c857d0c2e0fa40cb8aab115a203c09a8003024a299409d8a372402048c112897e824b1ba409242d38676013416990f3067a438401b83750ab6154c7ab8381066243aa169c037067a0cec169836721c60dae1c48f5486cf0cf419d82d321d200dc1ba855b0aa60cc63c286bf0bfd0b4e01b833b06fe3d8c01b837d06fe0cec7ac803706fe0dd42a9833b0f0a481c1f88f5c854b013401b82a506ea156c2a9833d06760b4c7ab8f791eca0de419842d386ea156c2a9833d06ce0ddc1c18f6d05a63d9a1b3c3750ab6154c19e833b1ec63d541be82d31eb10a96026803706ea156c2a9833d0676276c15288e70a4e0e141bf838921d20b4c87142a5867645e48ac82a51cc24c7403c861707d22722152c03706ea156c2a9833d06760a941a490f321c20e04198d10105a71e14302404d809a276a0eec23f038b0bdc8db404d809a101c19d81c50a4e239c8bc91591cc2408498e80790db6185c26b89ce838b038c01b8375088104962568ab68247408436d87990ac2154c19d81b70ca2419c0698ab509ae2b12053c123024a2012026c03706ea013407191cf088d013627b8407014e149c473917927364564810846511ca1e2c28588c7075e0eb41d586e30dde03bc02680e312c2101c29388e722b24c748bc8e61273600c401b8375067a0cc4011801d002a008422389730d164b843188a23121608643fe91611402057c36085c9212901362038037014e149c473915911ca0bbc43988f1113e455c02683750ad215842ad85530aca0cec45281c5088e4bcc4b489e913f202a43eb8ff2838b045449489bc814f462c07182d2809b101c13888e70a4e276a01bc04d038a029c561918b05a6038c01b80a7009a07145618271127207744e187990aa60cf42b2833b06ce119c259849f074e1c3c5698ac9208a170c883847f0ed50d9e02681c5014e2b0c4e1891709662b4a16bc463118d07160ee81a78a7214ec29585331dae3b648bb40a78956270a026c1dd09ee0c9416b81c5006e07744e18331067e0cec47288e711d623c443891ab22f24564138882f102a4e6c7309021263a01e402686db0afa185c45188ad09ae0fa41f68963086210cc26584cd158a260c8fb861900f6142c51c836b014e1b943658a6704da28440d380a90cce07a406681870d39069e51c82ef0f1629640d3820311a62244542830114e1029e2be880122c23d0432f80a706ce10121b5cac512c60cc436e91610cbe4f7a16bc03705ae239c1a4d17922b239841e1931c85af077427b8324838b077429380371386239c138836c81c302142fe4037806e12cc4e1403783ba0b5c01b849680ff239c293403783ba0b5c1a48079006e01fc19d89c305de13dc285852511ce456498e8873073101fe27b833b156e11f41f4403783ba) (q (ReplayFast.packedGroup 6 0x19b4054888a809b20443cf402386fa0daa010cdb51dcd00764d380a912d10056050813b032e0a8c0268197003a008c4ed80a10ac2154c00a833b004214cc295811b0136087432b8ddf22ee0274046808512dd027619d809d1bda0ef46f0401d937a02dc00e41978046276c29585330a7602843c8917705821a8c8d440b78046045c4ed404d809a2aea00ec1970046276c091801d095e2aa200ec02313b6048c01080150136028400e86790fba02dc29981fb095e40044be41978046276c0cb81a7024612bc4be41a78046276c32d849b095e069c1708305083e393454d88430a22435a0d3c1231529065e011865c813b14e46f28de70a6614ac8bb40238cb6008c04e84eb2822196c0cb8023013a073c0dc81a709d62a0428688830a4a0aa431841a792fe069c4bc41b9813a008c0cb865b0371073e04e80230cb6045427582a482bf22fc815409d832e102c4e44023814200dc0118a93032e2af4151801500421ab4113821d1332293404e8423010e3f2a011c0a10d5a028401b8197157a102c28580a1006e065c55e84e70a4a23c444f88e722f20a8c011801d002a0cec01086a30646448c16983c3040e08640e78a2102be4d4a169cabd20ce2932152d41113790a8e35780a0837304542f141a789ce50420cbc0a1027716641b386ab0b99037e7b1833d1ed9028619f833b0142101c06f89db032e069c28193ff07ce193403c850b0275069e06f89db0142013420b8ade832f037c4ed82a3014104ee275852311ce45e408882eb082e290a06fc0a1080e4eb406f8015067e0cec27d813b03f60f9c169858081bf028408b8331156a103c4c540a1832e06e40d393ad002a0cfc19d802101be0d241528099014210dc910434989fa19bc16091a881bf06e40d389db1342166400a833f067600841ae850301bd0d061a08349226a1d9486943498ec61da486f4341a1ba45043b39132832f06e40cb81a7275a1f043dd87bf068214c44ed843f0ff6140428189db087e149c47388f122f2227c1a4835d148a28e41709145027203d451592a508850d7629388e722f2419c4e44349945e419c54043418f2645dc00083411392278431489a08683005419f833b0042037e1f680df07c906e60d381b90ac2154c329833f06760d044ed8539101617b21a0c1a7037215842a98653032e1474169811c867b0de47c042d3867e0cec071880a832f04540cb41b98ac2154c2f48652832f0b4c0dc81a7275a196c2b08553032e0cf443a83490ca50cf632d93ad034e0b4c18885610ab6154c00a89db087e0cf41a087c9098a1a0434486830bda4bf41eb820902963cbc1fd4341a75a0b4c32d81a70372065c4ed843f05ea1e4c2b0855b002a1f0c1a091770f520b3c95e867f27990d069d681a703720b4c32d8197067a276c2b0855b0aa6140c329867f034e196c2a9801d002a052c83c905507f50cf69d682d30cb6069c0dc81970c2e0bd480b89db06ba0cec29388e722f20cf451b844507850cf6971906712fd065e1ae85530aca0a944ed843f0e1e0eec293859b11ce45e40cb85610aa6194489d86e70c9e2b7a152c7930a2e14cc2b085530ca20cfc19d917707da0a9400042d3a75a1f5416993ad034e06e43f087d50fb6154c2b2870f0ac219444ed87bb0cb604541dd852711ce45e419e8197832e01347488a48867b0354293859b11d6205434a87670ec643520dcd3ad03721f542cc42d3809a2b7a152c2d315be29243148aba83730a940d393ad0f26196c2b0855b067a0d042809295017a185c0dc89db0cfe0fee3278a1883734eb43c983410a024a542b081b902360d2629c85ec867b0a940d393ad0ac2156c2a9833d06761944346835d0d2211cc4ed84f9094a128c1a481fb0bfe14e41fd4691867e0ceca32468d834e15842a986510d1a13e427f847313b51a36346811b13b51a360d3833f0676038c9a58680854b069c9d685610aa6131426a87bf0a2e276c25582a50ca20454344c33f06760d741f68680854b15842a9833f0676045494a835d054a4c3a340c5610aa6194c94a84728cff082434141a7834e15842ad82050d05069e0d385610ab61a0c101811c8cdf13f40fd466b8faa4f9232ec1a713b5193ea29852688df4b44967443d85f2485a1a0c33f06760d04237843c8c634a1c473461f85d63b6a30ec50d13f117f627591468bf718a46e545ed8ac2154c19f833b06ba0f9c1f485e98a0619422f1c4eb0a1a220c29282a911ce25a494389c88bbf0b8c92e45cf85c640e22dfc1b51e31169e1568fb6887f01342df8037096612b4250851d0676173c2d38abf15362b3455684270f9e0d1421f45a78966270c28485cf09d6109c2d345cf806e27822dfc4b30b7e105c01b8411153d16fe25684eb0942142c29088e722f216fc55f8fb714d2013425f8acc8b7f13ac28585a78a42239c8bc88e511a2142c25984ad067a273c4e183610896169c7db8483090226bc24e89b504f243022d3c7cf0b3114fe8458421166d0f161c08f56806f00dc1e284638632408a1e2c3c5095a0f1425984a10b3214fc01b82e108c613ac28584110a42239447391790b4e2ab455f90671f6e28ec9bd8a688b4f14fc2d38aab20ce087c51c45a786c2112c4e4833d06760eac1a28e93118d118e2758a9b15322a54284840b0a42239c8bc81111f6e118c9bd8a62878b0f142cc87d10b9a) (ReplayFast.packedGroup 6 0x540d54169802a47e2080c0150df101d600a87aa80db00548094065802a15aa012c0150049017628c873f0f8900b602e802d0ef605a2016c065005a017412787910f260c940368e5f071236ba036c1690f0205bc3b080750f221e4c2cf81010d16177447f868700da3a2c9138e3c80db01d49218e2b0f261e44080868b0b3e05bc01382d10586099c03a85c303d606740368dcf04a236aa127c02d00ca01d42e1805d004e1e443c9819d18be31841278c59086e0cbc627424f8a760172026c4e90a1a0132032c02705a20b0c132824f00ba1e443c9825300ca33ec67e853b065e33e421b8cee84a71e040b4424f80ba00b48d887910f260c942ca41698a760cbc90441018a761a62050d247050a05c203ac027014201d472340a1804e062c0c28e4280eb062c0c08e5880db37440138dab1b660b2c1688daf050605f4618402d805a017435f832f0141019601380651c8e39441298e0e80cb47bc12882551c2501265ee8b9b23162f4a016c015004e392c73f805d0f2e1e54165879305a237140c4802d00920674731804b00ca01d40808ee5050609dc0368a05189a21748e491a31dc605a42b585b71dc2093c76586c30cc61742127c3851d3a1e0412741698f22312c0138e4b005a15b42c8858b23be3a7476e83850c4e3b2c3618c468203398c0138e4b005a39fc0c4879505961e4c16885bb1c660a0413a87570ec21dcc07f8ee280cb01740248e63004e067473f8e4b1b8a062416582d11c660a049584049802a009c7258dc5005a39fc0c487970f2a1e443c981291c660124080881f234e472419291a31d963b8c032890d23f205a2032c0271c9616442c58e9d26ca3b72024cdc50f221e4c03a80491d3a0e1419f40498252243473f8e330092009c725802d03120b2c16885911dc6468c42b828900ca0cec76580c51c0639140fa8dbc80eb1e443c9832500e90cfe1928eca86771e443c983258d861af216ac0c72571093e3ca87910b221ee20bbd3db112d05be01385750ae239420b4cee107e23ada03ac5951d9637141bf8eb680bb37540b4816f00ba3ba40bb8075004e38d472a4177804e395402e8ee902d205bc6ea8177236238d4763417780ba3c1c7748e8f004e39546ea8e7100de21748e490411c4d01760b4805d1a5a3c1a02ec01502d2017474780271caa37540c4802d0f2e0b4426c824f0f063c148d1884f0d0e01bc73881290b6645a40bb424f9d1e0f9c0b4816f004e0b0c168833f04ce33ac13c8e3e82df3a3c3b0816f06763c1c3b2833f1e0905be3b08e8f004e1e5416187910f260b44774876928fe3c143ab854d064905a621f81691d8e3bdc16582d125e905a600a843f02521e5c3ca81691dd216cc2b5819905a905a674780271caa37540c4802d070215d471f8101103e4724127813680bb0b2c1688169050205a474780271caa37540c487970f2a059402e816f1d8e36c416a8ee907022d5216ace8f004e39546ea818905860b442c28587280a3c14a418251186505a674780271caa37540c487970f2a134c26c82d500ba3b1c71f85611e0e123413c847f1886344c0b49483070236c42c38ee88ac301747638dd5004e39543ca87930b7a1d5c3be87611c6a3ba216ac2d51e0e158403ac0751d8d15867388e8f004e39546ea81890b56158443085988ac339c42d582d51e0e3a3c0138e551baa0624016895b0ac23c148d1884f0d0e166694f8e3e8ac31e443c987772652496c19d84611d5e1c4477442d59d1e009c72a8dd5031200b4738804500da21748e491a31e0a218414482771c7e0404032856105aa3b1a2b0d25b29050b5673882d50596016c70580c51db2310478081ff03c62e0a21fc2cb05a20a0219fc0270f2a0b0c3c882d1067d0f9e0138e550f2a1e4412582511e0a1e0c50a433f84ca285219dc7950f264e82192c2652425093e0138e55049e389a154c4190649048e18893ce81431e443c987850fe500de8328002802b0cec19f812313b6158401b843f13c2172447388eb22f220542f482a90b3213ac08880790bda25a400a80a10a060fb41f38617080e10cc34f85d3138500562f689690bd200541818205134d17b609189db09d617242f482a911ce45e408880790b320cfc19d808525b227248d689a08b9317244e9812300e2276a2f4c0150246276c2e489d30bc714242ad45cf913a173645f8070887f048c4ed8561087e27a22e4c49f0ac2172409189db006e10fc00a89e9138627844da84270b370a54a0a458185ba4e2a2b2c29f0645158600a89f9060a048c4ed861d0ab713ac2a9c2e1207114c69f287811f51048e2578123138514ae17084eb060a40e227cd19f00e111ce44f85c0802b00544de4443885a505221bc30507f714341f2c4e90b9d0f5e3fc93e4878713ac7429037068d0eee28b87c4868f0b841a34379862a1f2a00ac11500290db618692a486d714343db42a5885a0076185946a802b0a9410185610ab6154c2b28fed134e0cbc1b5801d002a199c802436b93c2087415243678a1a0db21aec7d5203d0d2633188ee867b1f9c73b43319e2a05fc0c690a4854b0454152896885a74e3447342a58232276c96f89a08547063c0c58f3883f724bc81541cfa366238a0dcc4eb0a49069e18887c6832f0dec885413b8a1a4b8208dd10b224e0ff47ff40b79ef205fc85040a19392419c4d0409d8616)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c093801f065e0cac09682030d02394c7378651013205f4264476b850204a40938a8b065608240968da9142d159e231856180c2158419785671512261402c87fb095a1daa2b3c53b0ac3158403085668d030cbc74686808f1f0c2c274878e8acf0d1c08c89b8850325942b385550ac615747f6880b065e0c9c19582811c12382c8c1480b80c204741a389b8900f13a41544681865e0c9c1958680900310b4a3447ffa16e43441c190c889470c5c25144c993fa13243138fd08f671ecc743817d1cd10ede3c8832f076d018603089648fe71f9c17a833a8f5b140c3d64391a2264aac3e240638bae018c1c8404f81ca013c3fe47ed8e76091c142457b878215ec09a885328d91f8617693fd0f3d166607a85988f870a6c2ce47c1831e3bc22c9c4190b2515f607a857c824b0e0c09242c78fa20b1a186c30d1fb1036e17c80da8f73140ca1e443f8fb210fa3d9c0271c9d055609081548f571e449b34797860e21f23aac2e71f711c7618b93d08e2b0b3c857427d860e09f2382c519110e06c42e446d185ea0c442e8c7d50ba20d72355c7d126bd1a9618887db259116762ce8522848b091490845738fa615ca096c12b025a1e4c18882d88d4313d4a15445385c2505a140c0a91349018603080bf0f22114c17d8281230604741978215017a266a140c3270501114e05f8013003e0264229469188324eba344c50d25b5185696f8a4a8a5b13c407a829b0b31114e140879105ea0c9c1979183017a114c104899a88a70c9c197879105ea460c05f93e1200110ee8bc88e71dbd10be1738e4c876f0c9c05e91828503206c030c11905021a8405f868900c22a2c1db853908363f2a1dbc083010a28b49f28a7e80c3046484086a1017e1a2435280610d560a0425885550ace2a3453083b70e2a2a0c07a86ed1f410ede21782c105021a8405f86890d4a018453f9081145a419c424882f14c212c454686ab09fa1e442b1855d0ace007c1db86150d2210ec29686af14fa1384828845315221d5454387230e0918562078127000604c450393b1041a2942217c2810d4202fc34486a500c229fc8408a2d20ce212445e84f50d5613f494891a8850302fc3508689085e42041408fbd0d564d7c17c8061896213f42aa85670c8210d41f480610f490a0625882810d4a1b42140c6a1025204b430a82bb0501185635284b109fa15542b387a90e2a123c30a46a585f21a92368c71d14ee0a3453744a38a2e1f2a217c6d1017e1a8434484b10aba15544f289dd05c24da420d8321138a225c9f29179133e020c7488fcb139610bc25185ff0ba63f32350c7e90fda1f4c4dc868d05c20c8444a91570d4227d23cac5d30d651a8635089dc8f1f10b4a35478989d2167a3c2c2e109ea043a3bdc50907c91de609481271e5d0c7e1778293063d1db64f6876d13551dce2bf83208edb462c4e5476b868e2b54535918b15811d5e27885988c2740348bc82b10c251b46094812d05fe0a04368471d85360a5452f434789360d1a355c083010a28d21a3c4b113da0d1c38e876b0e221d7c27b927f0db61d5c355476b868e27b4258871d0e2213dc4cf89a5229a045c4b2475f8606269239ac627133d1c7639a84f705c20c8c44b91590e3a1e7239ac9e5052a0a7c14d875f0e6a06dc18c811704591cd6094876b0e6a26aa3afc75f0eda080439a8a028edb04a43b5ca25245e28a23afc75f13ba47dc4b2475f8416266a3abc12d024e33da3a1c44b0a791cd617b86a4868f12c41a3472b85ee09921a3c55d0ace1d541a38129050d1c7636d812704d61aaa1a3c9f5060a1cac1a3889522ae1c74826882114e51cae3958ae3159629dc39792848e570a5453c8a730e464a1238ecacb105229da388c517257d1c3e27786e712751c161b08fc28df34674a1c46f389d24e0a36bc50328991b4618089b08d9713a429146bd8eda250419144a3894626fa359c31f12821dba358c2ed0c4e109c6ce46ab93ca1ba44d546a5825a049c13246998d32291c520862514691a6634c8add0c522ae234cc62d0c4e2aca34ac28d06451a4e8ac917905d234a47dd46918aba006c21d91ba8d1b0c144fa46898026007c04c93e50f651a0674791828c2b15740948567025a0a0414383150ea913463fc91a88993020c4fe42c78c6a0b1c3e584c509a246a415f8614858f0aec16391a90992185233fc2cb100d16563a685948ce70a349f7466f881a3c8a32ec411082e2cea329c1631fb118c602c8afa8c3b105c20c8afc819b03340e485248137005c006809a8c1b1e2c277888c8bdb0c0c97243af875e39322f4c361080906c60d891948bbb072406645d1891a1f222e4c74d0e9201922dbc4eb1d0916ae04181c725c5167e171932c88db112c290890908d916661708845068d165628c87c48ae7145c27e87c9091a1f2a29ec4f101ea14f22b5d1a30d92213c49687348ac302944c243e18f52131426687c923060b0a0f0c5730096061c0f083e128dd13661358f8709ad134e17d916f0c9246a431d8064891b16d48d4860d00d910fe3a08e9e80b7016c8e043e787d23bac00143e389ca148a005d39b0016398200ac01528010cfe00a9026867700549274325802a0f8a168c01524750b2e00a9298858700547244289802a4c12133c0151c81095600a867284a70054444424f802a4bb20f5c01525d506ae00a90fa82df) (ReplayFast.packedGroup 6 0x13ac19c83370f571e2c285924c878f1de44fb41039176040a1cac59106a900262a384eb00120cd41e383951d891df628083330faa165423a8eac8ef3151c2758339066e1e34286924c8df3179c0d546b78a0204043d243ff8a8e105c4dd86f90a8e13ac35b85210e3623942aa91ab07fd1d1620b85468d6f151c2758339066a1adc24046f98a16151a36cc4110a411b463a08df9099e091c91187190cea19c40d5934900c9091e12393108c6b1e449898e7705f21c0426384c50c7a18d41f08253058a1b643e28675035518be12987c888d7151c7db80f5108e2334235460f8a021ea43d282bd0c8e18e4140833f20b60b0a2cac2f50faa1ea2270c3150e961f3222cc459266109563c987cb05920aec12a84e10c1e46a2148c23505224032163c671058d151e00489d8865b1eec19645418c4e1f82235c3330672139423544fb8cea16521ffc65b07fd122641888f887ff0cd419b841707fd0ec619c83370a460ec447282af118d0f4627486f911c50f1e1998339066e3ab492643b186720cdc2ce82b524990e6e28083b6857f002420589d88013046400489ba82070ccc19b808509ea0f1a070c3b100c9002625789c1001210543bc4009895e00b407089c70efa10d434584fb0da21d841998009000e15042a383350a76442c76b90f308f646c48959049214209ec4d98e9f13ee0c141cd87450206123c244883b139a0f4441982bf0c5e448a3bec6d10ec2277c2e984130a7214ec1998335221643cc939911c8e6b1c2c7d446d18962279a34cc03f22cd0d66006835889e71f7491688ab09e50d5e1ab8355001a4a3a070c7ab0d3212bc55380e10da11a6634c87b321021e6428b853b2576045c39a80e112e217b44b6473589ea1cd4257897b0efa453452947b3894e12c425781170f661fcc07087c08fe72a84070898c8d331cd42578a9d0d32038620f80e089e719d41dd44918dd20a6c27984908f832a8c15f8a968f6726344c082bf13211eae258849b0e8b279c3a289d08eff0d542c685910f491df62578a9d1546420451847358e6a1de608b89668edb0c5c194476b85c6103433389448ebf45f414d93fc8a7b1b6c29e4745860a0e6a39ac42501c11c16376853c87370ce419a85110e460e6c82640e186660cdc9ae84f501c11b4608b89968d33045c4c4467f8c4a4c7215fc33306721b9c27791ed1cc90a2e0548b9083ff0c5c15e82bf05161eec0ff456ba1a63e040c190a4897312e487c837b222112e61c3838121d102762b584b90139180e1b3919f085d1746183926a8b930bbc6ce45738e8a34146be86f11b2915c62b887c08ad70c2c20c866d1105158e181903a86cf139c1b3455d85be505a246c31105ea140c24645558fb6069a269c42d25b5004e00987f2891b004c2e843b780261b421a3c0130e090cfe009867e8677004c2e4432d80261232195c01309a50ca60098572802b004c00a432580260cfa165c01306750b0e00983248503004c165425580261eaa129c0130585093e009825483d7004c12941ab8026093a0c0c01303d505f600981aa825b004c48d41018026040203ac01300e901b6009806c80cb004c032402580260092095c7650ad504a60299276824f0c5c18a817280c3140c9b8401b89d2142c20881ce8027004c00d822500c2266a05bd2cd016e428c0bf8f7a816f06340c08f4280c3006c03086bf0ef1018609381290661006e00985630aba155409481270502083c110821b0d0604b40be8329076e006c03086510c0604ac34c868f086602dc001432982fa04b42b1855d00260a041078683044227fc3338eff1e020caa0bec32f050104b600982810442285c0be8347025905f600982810442285c1078a5b0ac61574341806102fa19b40d38ae0825b004c1408221142e083c52d85630aba1a0c094832d065204b48c18ae10cda1eca1dbc28105ea0eda346c3030cf313ac2b3c2e10a1640e2140c28113b9144e28583e485030a044dc44c98c4e1582140c5130992159c33c899b095a0a022b3c4c913ae132428980130ace1db4170868d04161d7c98683208d1b1324094812713360a04797877f06610a062ae85550c021fec14045138a2604a4093867913361a343e783308d1b15742aa8129024e266c3008f2e8cf3004c264820b05c21d7c4eb86158642227445f85fc8acf13ac2788ac08ac3105c274915c8a2726e43698a910026045c56b841709d6142c170868d2075132608b801285930b2426a87ca86570c9c195918287833ef486683c121b111be967846f223a0e1c7bc43478252049c6d44331a6a64234831817f1ea50a060948127003505f62ae817b0aaa049c094801b0efa1802095c129024e42aa030c129024e42b4842817f1f15007e17688f90c5a232200dc3311e2a415c0c3907e8027006c0be8061003e004c4ca93c10a26227445f8347207a2612009c01f003605f41408013040e01841a384f702564f04182889d109622fc4038a3c8257185456b401f8502004c10889b880370a04009812b025219e418b81ff0036007c05a4013802605f603089ec802725942b389b90ac2159c0be89dd0ed6018414085630aaa04a40098127003e0cbc10186510132132439a90aa8ed70a041008209145a2a4428688008d03142c400417d92ca159c140817d041226e20bec5670ed6158428e811d050201842b185550252)) (q (ReplayFast.packedGroup 6 0x65e2378f7921e617fc2d88196911b0bbc42b488b8a324aea04bc2f7012d12f6182830117790b5e25e83e2855f140c00a410d8dce49fa051c4eb0a16393404283ab021a0abc16b80a291130b0c1a348878a321f3c6fc488388222bca43ec47525a921e65e18fb7173121d63f193e490e734ec7db8cee8c87190ca20485b88462f420b7d129219a4284895900f10b63de2049c16f01260092431c41708162d0a060cfc91eee03047fe48218006047c0239437104118be3178bf4805310b4014486197162e547328b9290af142c19c416f82de0092422c8450ad512e63808fa8878b440409283c521c10726182830b1975033e29381c9019d037e25c80de90933de47ff80c11f9505be0b791dc906b13942738be090230a5c79e4123a2264aac09147e189d2142c3bec6670a3e51448bf462f8de21b9c5d341fb881607ec45246138c26087416a461385aa080c28e877915f2075c9f28613088a18ba3bcc32f05a918be57c931701723ffa1e6c3cd0889184e41a877d1b090b5608e84a703ae0b5430984b121021fa49af82f905b62be45e28bff16ea2e842128bee8c27184c57c8bc510224da45f1461395f2075c08e82d5210220ec04f8711262e02e43098f99095e13cc7848f9706fe103c6aa46138fd213f435786bb20a246a216ac2d517f9109614d86131d210b565e282d505c2454c60142d5978a2be416a811d03ae145c3e993e50c5e08b421292ad0cfa106c47b865b0cf61de43b6c6b71232226a212caf9178a0b540eb811d0fa64f94317822d0eda0be4212877986462e8414d8bfe8c5f1f4c9f28517243a4d6c21f82e10ef21f8418d84251b8649ec15d86390c5d1f865d0828d1765109644b917916ea3a445f742d597fa2f1457c82d510ae1b4c6b542d597c6075c08e87d30a2e2f1457c84250fc21db495682fb0cb64d74424881505aa2dd242bc81126d1214e17d8dc28fc32be45e287e126d1094e3248252908f094ca23484185be40e20e0c86b05ba0c0c0cf81c127b520b68bc88e705511c8641680028dbf0014410444d81de20342a586df089a1c8446f473d8f9e1924195916f05861cf4a2347398e720b0a41fc66724311eae28580a90cdf199c337478f9a8e351468545619b1a223c695446b8f1e32aa027c577009d0b56314869a84bb054c0f4420785ce04420ebcc010353158408c856115f20b5412e846b178a13dc408884b16ea06a40eb820717f911ae258856084bb2be438884b117fa2f148fb8b7503522ffc3af81d70ef22e8411f82f71d723ad444b856516b5075e5ff875f09ee0b8c93f859f06421b6c3738617112e226c8bc915910ca398403c8ba117de12ac17b826d17aa211c0eb8b5116b6174c097825c85ab15842358bc505aa1eac44a9157180622945c642d595f21f8405c931705aa2e349b58be285ab1f7421a82e306423ffc16a8f2088d7158457c8bc5096220fc66d830309ee212c235483f89622be48fb846b85c61f841908bff112e456481086e922f213dca05807917422dd48ac931d0c2e408436d846a90030a544a44561823a0c642b0404f809e4a5a2b0c561023a08441018af917fa47dc5ba47c19002203a399c83f0b450d9e41f83668ac315845e28bfb15f20874399478f99521c94648474589662f522b0c841178a1d145fd8bfd15f2106498b87c100f20bbc2748b8d17fe142c15486670ac20ce4472861717de46ac3c74847a04245f436d913d17411d1657c874515f21f6c05280b908324c5c4a58ffe908b063c9ee41cd8396073416c484189ee2fec57c8be3055220fe4739179274920ee0428083193d1d163a28bfa906b10b49b7483189de4f9a411c41b22fd20461828c02809f243c4084007800e013a005c0070015058600381609043001c7ed46e1800e1b8240ec0071e8105560038154901b001c40647fd800e1ff2408c00711ad203e00388dc9017001c8f3454b800e152a404c00711b1200e00391609003001c40447f3800e200a3f0c30317191f068a48e608f670d0c23447ab92524f0466e44c985da13223c7d3c90752100a3bec42d084635a204ec41901391de61808bb28e8b30045c68bfd0f1e300a399cb8d0b262dd22a4c8ed22da3a6a2a3c2fb06511516213939c88d709b411743ff860a45443db43c78826175c29443b1860a0b7c9c4433990e646741f14337a776239a19ac4170cc65042199c8ed12a222fc27b9146857f15fc93c4103811a492207ec5d3082614a2004c84311ca251c73093870a49001e2a384eb06720cdc00389d102061eac4f74007801226ec170877913ee151c2758549000e0ce42a28335066e1424038924d0762239447388f1056a23448bc889f090612048a2871b04f226cc07e8315254a20fc4d6893327021cca081c495001226ec3bc89f70a8e13ac1998339139a11ac4d682f902061f3c4f382bf0a4e239c47888cb113e11a42e086db227a26ca15fc77913ee040c3e8874513bd040e4e6846b135a0be42a381030a160f8a081c00913761de44fb9009136611ac4d6854709d60ccc19c88e711e2232c44f84690b821b6c4f38269058a4b22004c547078e1ecc4f780090a3212344e382bf0a4e0454473810312cd00261ff83c70f6627bc3ea854709d60ce419b89d10a1249343be800887ff0f1c3d989ef0faa0c6435293ed13a227341ff846b13be18d44d647b38a8e) (ReplayFast.packedGroup 6 0x54414182bd0a7a4dca1a9cb8f05c20c6412980f7065b225c44d8815021745e45c78ba3180e042c7db866717e20cb41a3c407086614a42e98bd6865b01e41968617037e0fa41f3834d08262f5a196c69b08260c962558bd683830fa41f5835307660092085d1792862042c25d81c0859f0b3c31c864711120cec37d8458859f140ca0d9283055e1c2433e834682031ee428187910cf619f419682c3064a040422a905b0f7e1eb423b82cf07bd24be94987091191133e18c84ce9193140c19681b10501211e255802e85970c5c3e7935b108e0b2c15e88c9058606c403248c98f9e1bd47eb48478aae19f442344cf899e24ec68248c18c72191c14048598c8e0aba40ec85918151f0619687c88f4b14dc3b5c21f04a51cf624b8bd68dc30b7c603895f17f514de129821304a614dc3708ce519160c1497245438262311229bcb770a6e32fc2a186351d9a089499e45438e7a3b3229bc2c70fa2402436880e90e9618f43b5853719b2338465c854319a91dae6468caf194e2504652453781d21b4429b463d858e1f4435b81010c7a250c0d5453786062e8c29b8c0689f71f4427d473d844a248227dc4fb11911b862f68b7681d30b1c3e887c124461d3c074425384a62f9212cc5d520360fd434b4237903a152c370823704b11bf6170892e84a72f1c12986d318090dce170837284b70b9c12d41139a86044c854857c848f1f3c123429396ba0a4c5da44cf9fc60a6c63e440da666301a1f7c31525490f2646083c885131fcc9844253978e094c1448c0518121dac37e428987de32b49938d9084a72f1c6058c05099e0b8420687cf10a62fc43248ba31f6e45e444b82530c922e8c5c7828906064f4c5da440d980e103437ec205171d103620682e10cce0c0c190889b102a45fc10b8b5c84a70c5c39e84c5255a1f2433d82528c930f84162937685131f3c32482fb1bf21d0438c84c5021246a4144828687df0fbc5bb44cf980a071c5bb42479bf21d0438c84cf098a19f433d824700ca1bf480187a492b7203411c854a929713dc897494785c20a349dc8bf0928b023464c4943850248f24a0c44b0e0924ee14f8c38926b341407a8d7c92673f4c7d184671f8124c67ac818920d1150e2be90a90a8505060a08024925f0a7c4af492d853e0c72495c50f25890ca617c832890cf0a7c43348518f1a112c428904c8a6f0a6c76643739f6e0a641b944f5811a4edc833417786060a3411a817724090fbe27a8629011a419c1f785368ccb13d4a0545c5861619921b4c5c50ba60da2493c6e90536284a492c2932855248e1808788923713a49f347c18fa20b1c312874b8a9a1f02074c74b050206ac07447c18cea0cfa1b1c36306ca1f02448c42d15e91996332925e847b1e341858e0111221ca4396823c8c77328c96c8b448ad30b1c2b485790c92094c262863a912704c49a8463b8dea1f1433a806487c30bdc3c987cf0e0239dc324863b07c120260d78892856f2dfc07b8b96847b08f4404425785ba04c427182b704ad24666a287231a1d245e4148b83272e2ee2489c7231c01243e213852691b7236c09c490d86022ec2485c7e708790b4e1698526838f18a40e34909a826451a0e3c2df25ca0acc0e34893862647f2004c2ef09ce002243bc8bf10ed132633384c890df1084449886f2491241e18381532535224e27388bf1126499a3d8c50d1b161ec20e3d067011a071a482cb7d0b262c021dfc3bf01a5240e1768338901f256c40749018fbe4022236c50b233e11b247fd40916cd11062208fca91fb419c5bf48638a1611b22d1c663172d018e215806288db139c2d141618a1211b2029c05302c1197620c865c8e77106443142538f9e094a0d4c7990351184e00e86128c6b1f3c31a42478e76091a368c7d10da1194e189865287c31f3c1f0446d89ca11b20b0c5a902c10c7e180831e8b570bac2d542a783160a9a479c303171123be1818b9291bf0c0c1828b9691bb0c0c5c848dba29e1a9a464c7d1058e0be43128181098e1e9c31e81ab06764cc23c4c4eb05c21672312c2f903021ea2244c62527cd11463128788876b512419040f7860649e2074c2f90e121e9a045d021011603a407b86dd23861142179c2e3091107866c588a483670ed40d941d1870e078200ed023040600720e5c2ef0671048e57f92e915dd0076811821d092a0744275812315d6509445b84a1003a4f9429188e511ce455c8ac8afd16021edc8108b490dce2d1a091c8b720460c440e586a503a2048c57342618a3240241c8424d8cca10c200ec863003a139c57a401d95fa2bac00e8b0284633edc57641d1a046080c24f81d082474024091856b04620cc20e8d023043a106428e84470942072c30388b7223a495c7ff828b119217542eb80a91991072e10a9022828b1e4410a82f303a2072c13092950f4e0b640a28141049920ae0548b9284c31e440e881cb04c220aa46cc2a31f01235e2f9806484c309843d348d3810a3efa467d2e9188d23160b688c48ea31bb45fb46098a321d42014c423085a35dc01486e71ac915462a8860891932d842e98b54918b1d4c14348c3813a305a422c003108a3d2c0bf9086908b0624a2f456b8ad621147a981872119098613082d8917b4c7460748b5916a2e4245bc32f204522d604e8c10915f10b42118cd0914f2ccc5958b3105222c8a2d3c4eb0b4d))) (q (q (ReplayFast.packedGroup 6 0x34f211accc31a9a007e0cf801e81eb308c07a8c668383341c6468cff19720bcc67840f598fe18b407a4177996232643af8cae82af2ddc0a88ba28227358464e8cf91a2a331c69e878b02ed02c63b580b081fb0fcc82c40b1816212b40258655044a49f435c86b504261a8c82e861701ea03f40938f2e81fb0b2407e40b18096195410986a3044a4174058934d124205cc089858b0e2e195a089c04b0caa089493e86b50d7612cc2c68f2f18fe30e46388c590de21ffa058c04b0caa089435c865902260c5405841138096185c32a8225042603d435c86a305921ad407ec7c724fa1e4c797938f248e09fc00b82fd0c220b6207acc7f18a230e46178c7d06061e6a058c9210ae6437204ac4cd09aa1f04164404b8096087c02580950a6202c204ac115012a1ebc02583d704a5025604a81c08163045412940958096025411a83190096094c3f185690161025604a804b05f6044c07a804b040a3ea436d82e1176a10346038b8f180a200444d8899102a204c07e8bd727ae127c5fd4095812a012c0ab8235a7ca1f3c60541578632094c36880b18f4a35ca04acc0700961d8404a81131f524f9410f831900961fe4102860922961254058409580960bec08980f5009608147d486db0c9a0b846028bfb171e0c0c19088971136232c40a80fd068e2f5c04a8343069a2fc422591fa82270c643d28be481634b9c238868280972ddc025815728962f1c1758113009602c40ab85030c82515411a8c07046e4de45da4237846e0ec45c7423785f221a437d87090c82093c46281b1055d08d60898305009602c417c815710d21b6c281864128aa032421c8c0717e22fec27885110896413442889590752232c3d993fe822702c417c804b02ae03d63558c0a8163012c058811501ea3264089944f0426089411c4113822a044c07acba3016212b40ab804b0c8204541128bc70872068c5ae813105322fc407a900682af04545e38115046902c608a80b10226012c21c8caf191a326412c8cb3278a08dc44b917902ad09663e886d704ae1b6c65286731282324c8048ca68227326429b8ca081632e8c08a8bc7180e02c4089804b046a34bc172825926420c7444a9157176a1c949df42598872302c12bc6410fa20b1c35586b7057619d43e385af0d8908d629b8be48227044c60341a39dd61c4a089cbc7022602c414d84950dc1044e02580b104ae302a058c11517462f1c05881131a5e068c6be8d97126a1d5a058c2590226301c02587d11a5e2ed45c78bf1046a222c0588bfa84b3044c5e38d2f04b5068e5da829117e104b697382bb0259044e5d18113009609645e38c0703460a6c5f884f10b31068e6cb8d8119ca0a6c37681a3114232041198eb484b31f44109900919c233544a08cd88227044c12c8bc717e214b460342599e760b946a78d971b020a6c9dc411380961f44163831520121d2c12c864108721b5c096807904be352c0898d4084bf096c14d8c06825b44e41f4812d0f91096e902889722f24e5212cc2590f4a352c6a08945022509666b78d631282359a12bc7d1058e1d2c31e4239991a322c6118ca506060dca11bcc8d195e50fc65341ff847e501430093a90b5e0c32025c04b0381079e2098002838304545e341a38dda03d47db919904bd0686775927d28b5012e0258c0482af1254953404b80962dda0a8c13116b9042e17c945509a1040620985e881b30c744a4830519c9034611f937505f224ba058c57d1032096a025c81d0632094c170810b0596301c0259321176a103405882cf17f61c9c35985d501a102c61658c07176a2e8c1488bf120ee10345da9321180e1c9c3ca832480970c64129810b0596301c02582cf092a2e8c1058bf105362d7480682b106e5012e18c825302160b2c603804b01620a7c068c20b16b902c611f82f90596301c1918899102644f466786db11921dc432985d516b9012e08582e117f60c6412982cb180e2e8c14d894106462fc444b889b10d621ec4328815020202c41658c0705362754281820b16ba211c09881910326012c0a8861701a2036422b81c082a304c414d93e909c6498c12b81a303421bac11b41018632094c08582cb180e2e8c14d832311362054432889710f621ac5fd894117e2082c5ae8847026206440a881d902ae079c0ff87b9020223248c241e7a506183c35b87070cfa0cfa0abc1310536185c460927d09c6096493181a31faa3f94375805282170c64129850305c20cb44ea8b8f0606067c085824b2626452c24a8c07081a2ed45f881390cce13c4a15889500fa21c40ab883f00a2079a085c32d047232fc18c825305c22e8c5da828d0636225c44d9179102a3edc5f88493021508e6196888706a5055e1819279112a21c40cf81e702ae241c44d8815112e21ac8bc84f12856043c04480ef0ffa213c1f5861b0c46055411c844c87d7138c34b85cb026d0cb618c82530a060b84196931307d6140c5c78bfb180e2ed4206819f0272225c44c886b10264f5c36d941b0c2e4d5c27143eb8a060be417080db171e2fec5f8819f09e2112c07b889722f221ac465811100f244f492586db025e11a427183430c2e0fb426f93251e690cb618c825305c20fac65f832d095a2e8c4a38bb4865b32fc18c8d2f065a0c6a1f5c315171e2fec5d18303033e0d4c3e787410e3212b432d8bf11f6e112c421887103ce) (ReplayFast.packedGroup 6 0x2d342e08b832296237c93c8b67042e184a085c495171613945c2851d06d2237c5cb810b0a1a21045b34369a2962e0c1adc301052a142c3c4435395d610b45c8434d869a48543d085e486a3105c5c8429185f24d7a11dc503121500162758509085a149447588150cc220bc47291ab117e02a4333866f0d220a448bf869d0d36100c080807b0102001403586df0ade13041d6881f1066202c31986dd0e3e08ec366418783d21a7434d8405010215bc0c38956868f15c434e433b8e461cbc675432d86c6199c202432584d6010c23a845a84fb1c9c13e430d8fa223da02bc4170cce142c1f188e511d621c48d588150cde101432781e922fe1a7420180570b96174c1b483ad072622c41838833107e18ca0f2c30703c903762eb869c814f105c05340998f2647343a4833b0766037438693c701310bf6216852711ce45643408c2510aa307a179c9190f1d0b963938b2e85631424970823484fb220443882970f2e09f42e8425d8cce0972026c30b09d639f4a0c87290e5a19a402642af8b9a2572154c70b274e0322148c41901521774154428d8e461cbc596427f89fe3ac212fc50b0db1096e26e88d484b345648bc82ef1cc21e7c03c861709b1094e3938d38814f199c327404f88464b6a026c50d09d6148c473917925c24e9428684eb0a46239c8ac94190f1a0bbc026879d014e013a11ec42d25b9039e185878d033e0bac27580712832380402688e511ce23c4334872f0c5620dc8bc80a7047a039c08741a3852a068a11cc7230f61079e17c81e6846f10842cd42358ec211ac3938c9683f335ac3938d228217140c326810a83e712ac43e41e78e1623dc43487f883831da420881a083471c9c38741a186c20e2a0c6c7231cf9062e17085da82ef1dec30941698606159a0a8cd831d2232d20a4c4f925c5051e0cf85aa824f0c0c170861482270b84275856281fb0c0c2ad40f590ee1482070c2e10b9e176a06cc2df07fd01763f18503087900de21c9088803f04545e38ba30096302401b801f042e082c02e40d787520d0c297405d85ba4cdc19088971a524cdc602854916ed007e00f8205266e007c01b820505ba0c8444b9159122a226c40a8c0500ba2d7200fc03705ba012c06b8321003e225c267915901b215240bb40d9a2fa363a06bc2dd05662ddc5ae8c0501620dbc313931a803f00dc16e8321112e456448a8d7b05ba0c8444b9159122a007c0588bf10952068407181e717ad01765c78bf109560f1c5eb403797462f1c1128b5d053200dc109804b043e323c06c889522ae01744528c0a80bb084c5c74037974608945ae8bc70532012c10f8c8f0426007c21c8225006e068c0708cb119c604c49028897113221ac40993bd00f244e402e87d70d5a035c6ca84e1062a1f3438d874f1f9e03746bf40e1843e00dc109805d0fae1afc0708c8b195e0c0c49340e1803e10e4112821f03460a64098816881bb0fa480c835101c1035e35f8213003e10e4112821f1e5e4a3406b405d806e087c5bb801f0872089410f81a3053235b201bc2990096087c6478213003e185c35186b90c7e18dc19f8cbf063a225c43580371962224c67140378532012c10f8c8f0426007c31f86b90d4618dc19f8cbf063a225c8ac9010803f00dc00f822116b900de01b801f04362dda00fc01f04a500de00f8037009606dc32a932f04a6083c02e80dd1a0e33fc65c8d031a120bb42e288f881bb012c0db932f0caa04c4197908280bb05ec0a4920f19be05ec0f981df225a3e0c0c390a6803f08945ae821f044a01740f986a90d6a1afc3608213044e00dc02580dd003e06241988f791f1640541fa8f2081bb070486c9063219a049c09892b5194205441e083bd0bf217c4a0f90b880bb084c1128227043e00dc02580f516ba007c097818b0312413c7c092b70fea1ae406e86c30312062c7b38f81025e3dbc259805d06ee24c43c084ad1efa3bd41288f0f037e323200fc1130532341c6468cff003e32e207ac213044a089c10f80370096070407a8127256a323c18e889522ae03f40a386c30ad6077c8314147806e087c11282130096089c0e080f5024e4ad4647831d112a455c07e81691dd605240a381df0a9a15ac3fa804b001a12842598371092e017207ec13101f905a611282131e5e4adc831800320b21ab41f8906082a332c46508491195d049e64c81310227326411a8d3e81fb322c4528cb281eb31fc6118c5118ce0bcc6174037822a00da06ec0dd01ea06240c58f7a81eb3d3c0c690ce81bb417c83e818f1e6d00de06e803681af3cbc33b92b71b0e03f201bc03704a502c60a88b7680bb358464e8cc71aae3b2469e40378162012c10f8225042600dc36086bf03e6017407a80d71fc6418c1e081311941017601b86a9043e08940f986bf0d82084c058804b0bf2179c9a6805d1242044c0b9922d16ba211482a812702d206fc7d7817f1e1905a62048ca0824f3cc41bf9058806f038c1098225043e012c01b8eeb02920d6c0a3854d001a049c07a80d71fc607e41d3873c824f1f5c3c3873f0e8246d449083a7092e044a06bccf1099e070201bc037044a084c025821f01ea3cbc95b80d70cee2ddc5d18fe3026203f607e8002806f084c112821f01621f5c36286710cea035c5ae8ba30cee3cbc5bb92b702e6049c09887410fda000c3c3816901fa164414c8037074e)) (q (ReplayFast.packedGroup 6 0xeb6275834c82d300740b4823d95ea164c5b84169803a05a46088b03047a2dfa0b4c519091a00740e5849502d1072e6078b01047a2df20b4c50b02d22dec0e58b72872700741b9cb0125be2df21a6c50d049a2bf49708b788543303c58082a5182d097e57f809d182907ee574809d16fd079e0698b6282d30bb428584c901b3303419c8bf28013035c06c80090606139c2b3400980122f1206cc00901b22f8a004c4a10011022e60b932716fd002606c80d70012125441a8168801303645e0805701ae079c5e681fb08c22f345e582ef0f16139c28583ab10c6002446388e722f24564088808b021d07ee5e08bcb178621544a688cd0dce0bbc27383d906720a8444241e7978213ec24a8bcf25ae07ec5e140f58a162eb45df8b5316da104407a890681b3015c06b80d903ce2f1402e8c01060613a4171850b207610443a241e780ae035c25080d981b20b545e28303087214741b984eb05c20c8444b889d22f2456445f940b00f2079c600834d04be2f520f3c25703cd0dce5ff8bef09ca142c29188e511ce455c8ac88a51cca300c600836985f21aaa1a9c8c31601036634680d9179a12541778bcb10ae2f0a06cc68d01b10afe57b809d17f1036632080c909f62f0c5e784e5086213ec3368bce80af0afc5fe82bf00ae035c06c8bc517c60c0c1a9845118010d4e21084e70606187ca0e8b750c9250a206cc2bf00ae035c06c8c0109d22f14986892881b32f1425c84bf16ea50a406c8c02866b1434608431f8a4a3b7c44842cd89d213945fb42bf8942015a15ac2eb0c52023443741678ba6109c34f405781ae015c5fe81271789015e06b90230a3a015c3fd82b5024e30346079457182240245db85c1113a22fc0b342b597962f345e481a109921f845b6821716a5015e06b868d00ad07865bd85ed17d1015e06b9023179613ac02b82170569015e24a8bc30f322db41758bc9136e142c0d083e3014e015c0f088e711d6186c31180ab015a2f3c8bc8815229650c40878661175a0224077895b08990ad65e58bc909d6071628581a10efa2d4a0d9c41708222f620d0c4171791035e0498b80812f174c0d04093819e035c0498097043a2e5c0d98097022a143427482f10c260d4c29288e511ce455c4149335170506ce5cb850d172a2e4411d84a117123b7c5c6937f11ca40a45c141a9822a184a04bc11516ce142c57592db085212cc5c3409381ae0bc406781150352087424e81b309d2184c28489a315d62e441a98b831c3a14942e48b8911ca239c30b86210c3223448bc91591d7239849cd9021059a0904018807b012e02e40498045027a070622580ef0dc60d8c40684810e62152a0d9c0cf035219245ca41a981ae033c08a86a5038206a428481b316cd070608a86a5172a2d9c5c68aeb047618d428488af25b5035e0e080d7170a237c1fd8b968383033c06b81c1170a0b8c0e284a1171a01c4478889f043212745c193f727b107165c282f7038a2e3403888e711e2227c8b58217169a4cd418f8b82838b452c5c183010a25070606780d703822e145b38b9711be143415f41c1970a07045b381c5172212845c6807111e2227c112849d27ee0c8a0e2c4e901a644bc4a88301117e2e0c038914b171907065b38aeb0942052416a413d895a2e2a06bc0cf01ae2e5425c84eb26f62e145c88b8905c210843249417172d035e06784eb170a2e5438082f916ce035c43484a117122e3427c906681af2d9c5c881c7171212fc19a8b96819f2e4c067813d01ad06ae1a18062827b04540d5813d0a1606ce9708aea83572bac17884e9172247dc5b386132872239c47488131d72085411f8b4d170605962ea8727052e1dba06bc0cf170a2e4c06b816502cf142c365416589d2515c5cb82e30f32239c47588f102ca45e48ac88b9113e0bdc08886f3123623fc09c80790db6185c5c48b830956135c8a58323170e0d0c0e08b8c82cb0b8c47388f122b2227c37981390db644f45c140d79726515c5cb82e30f322e2c430833912a6142444f8b8d0272452c5c140cf819e035a085c2f1245e065492540cf972a042c5c68509019e0454a258aeb1712108c0dc88e722f24b8c09ec21d16cd033e0858b8d09d62e4ca1c88e522ae033c5cb818d122e0bfc26586fb06da22a49c840cf9722042c5c6850917260bc418887d5012a0454575835325c22d9c3358215275605145c48b4d274602142ea90d320fe0624067410b8216045427d8aeb003a2e5c09d8b66821712545c584e517262e440858b970a1a4ba41f18b8311ca455c1b6871b230d042e5c883110a321f540e9848d022a196c5c48353003a193c3148b6681af035c0858b8517262e545c68509027a0594291818d11e22e5c44f80e90b822e0a0b2c2f90a3a139c2728b8917161aac0f3413d8602237c0748b828217035c0758b8517262e5417c849509f62e2c5cb88df09ca14349748e7d28322e0c38d865b047e0a1c3c4829f169a44f4667813d02ca059c37d8025035606cc03240d782162e145c98b91172a2e3417c8509038a13ac170807111ce23c48bc886b1196227ca0585650b8201e45a68b83227a085c06d86db16ce492c5c59279038e04bc22582b3056a2e240e18469249a140c06b41c58a122e445758443052a0a7c5c18b4d047e07149708b66821711e45c28b9317222e540858b890842149c478889f0aca) (q (ReplayFast.packedGroup 6 0x69c08a806d037a06140ed889711ce3a140388c0302c202420edd15901a610dc60841858352018c0d3806d09d6142c1758115037a148c2bf88e722b20c84180849d030906f61998bc880db06a428584eb0a46467403641a980c613ac6078b01022a2f340d78c170352304c285855b060212745dd41af8a1a14aa0d4c115179a142c8a3855b11e20c0444f8bbb0aca49bc5b141a786662bf20b7c11504120052031c0bf00c5058e25e832082c31d1c94941338602212a031c133204608440e592df04222dcc5bc842d0a4e239c475917922b222e49cd902108ce08245a5806309662dba0a8c163272105365b98b7d111a2dea099c50b09d6148c473917922b204cc0a692e116f50536970885516f904ce5fb920116e5046e8ac91cb04b1022e5e18b6d12062f2a036c1a9011601ae42a8b7a807b02140418b708073140c0a64029805223647a94029805237cc831402983120a8c83f40158052147400a925511ed005628e811d07ae005401c860726560e941ce93a923d20cbc15c875d0c3a046a01cc3d70a3a047400a8039065e00f201cc49f07ae076c014851d023a005401c82f90f22146c19780bd0ad607d48de91a503ee01ac222873b023501ae120824308be0be43c88503202e1c541ef83cd074d00e618782f90faa079c9ea856a802b076c00a942f076e0f8c47288e722ae45e401c83b325c230a43538c18807306bc61240158a3a0474187802905f2076c1eb87d503ce4f5415f8015093e0b3c224940708de4d1461e40158052147408e806b096a142c1db8015007101ae3ea830f034e1f2433e867b098a189200ac37507ae00a43ea82bf061e4f5417c809503b6079c38d91f50abe07c41ae84c50b2a01b494a86db0b2e16ec0a681bd0772005201ccaf925c2308200ac52711ca23440ec844b02c20f2c240803902661d7400a8151114622b4343882502ba01ac7a241519fc236b483f4133947e04cc7998fe907fa42b2099cf8b07fa3c82014c1db07ae147409987f1005212540eb84ab092a197415840298a3a0f5c09987f103b607bc014849f0c0e00f6223865d223a3de40c790cc80530f5c0ed813303de13ac28e87f10eb212d4a14852311ce45e48ac8151265618041d283a32752155c9fd82b9066219440b7803d07d24fe427580290846408431d41518eb2075c0f7851d0fe215ac8d2833509d650a429188e722f223948ab81d702a217541de41ef89d650bc1e0852311ce45640f782fd25c2309a0f7cb0511da2c52099d023061e147448881db07ae22dc9ea81e70ad604cc15f81ff092a075a0f3c1f703de079c16492ee82671424275852311ce456409941ff87aa08f41ec8b1305fa320a0edc3d70a3a08fc1f582f92496076c7c381fe876f2c3c9708c1e83ff08fc17c879126fa1bec6678313023a4a4c90881ff0b7a0b4426684d507ba0edc19788b32002374c7558ee7017a127c8ed43eb8a3a08fc18989112526484489e924b199e4db436785bd004e1254168811d11661354161832f203d041e083880886cf11d41b343d78a3a473a1eacc2725be2c521e7cb0b25c2306a0d7d2e3162505460a88829035d0ac63ac851d0956111c158912b234a097a1e5c4e500e2112c63c43b3962e1a9c58442b18eb244ac85090cd04ee06bc39182b1165d06be64a92df165902be58192d916fd024625e927880ef06bc05783b3012201da0f8c317058607c497743c1990a233c64143bd98222edc9748c0c872715342a7885883cf07dc38e413396be079c5a540158266052c2a6801487230f3c1ea86c486cf3e1c13543538f9e39da19ad135222211fc82542bf882e106458842b98ad64a2c19842ab85d613ac087425fa09211fc88542358e4608d211ecc7518e60ccc60f41f583ea15aa0a8c151169107f627485d50a121c9c14b876f126e24e449f88711102456445f87971e7a147c34782ab0f3d07ee11982b883532fcc0698b72830b2edc0698b6a829f1f5447b40d9982e244c609408b81a60bb406c404f97862f3c5e584e5122500ae2ea91f2801300240d4804f0056002404581150fd6512c57c809f028f20ec92b93171f39013e06b80090056013a045c11503ad013e1788bfd022a2be40eb87790c262dd430f814724c22f8a015c009005607ec06b811503fa00740a7808b0a1a013c574836716f9013e993804f1601053e00e81fd07720c4428c914b1d021f7c11187c90722241435786a9029e027c2059327078244748508185169507f608a84a109f600740fe88e511ce455c8bc88fd20ce143418587b516f61c6c392836d16d507f627385270846509429141fb801200ac06b8115003a07f40fd823d04be2de470e8b7c84bf4a8c30f8c0e83fb07f411ecae90c3e2bf20fec4e703fa2de41528b7e83fb108c96d861f066907ee00e87d50772027c28e840b088a3f2c04281fd0bf62ba2015c0090056035a0e9c95501a5026621488828057026408a801d047a13ac11d801d0d4a0bc4285835303f61e2c0cf82ed03a60c2c29188e5268e00aa0e9c5931605026608a809882d319b43338c108133007411e816901320e4c00e850b04be07ec1768339092a0afa04cc393003a0c443ef89010a32088c3e4938f03a61a8c354874d0ce21abc1e58099077a2bfc5748af70a16240a1dec56b25be2d2a1c9d44b072505a61de8168878f13ac15243bd803a) (ReplayFast.packedGroup 6 0x239c8ac90210db6018c010824b000e2df40048b7b2872239c8ac931d0c2e0bbc8bc811100f2024c47288eb1172220400a82f1099609a45b582330e4e20445a5822316f219fc5b884ab09ae2dbc1a18427012d0086275804f002a032430b824b01b6001c00485090126148c47288eb11e2455c40a889f122e008407b8bcb179e0c342558bc902ce2efa027c01501b6023c09140218496001c00a80db0012142429188e522ae245c4739179029e045405740158496001c0048509012601c447388f122b2227c00a804f01ee00840458bcc809f2df40358b72802b092c003800900e223c444f88e710d645e4472801509d6024c17c8067033e0bac833943101ee01e4044807d0042013c5e58bc317821aac5e48055175a08fc18a937d24961b6c09783cb03860d0c30b806c80ab02fc284841700a901b68cd84df04b5019e125800700121424049811500c703f45b64021822a005612580070012142400a814d05d64b8457f8af706722c0200ac4eb0496001c00485090126005401080e900e2239c8bc80af061606345bd92e115fd008600a82f909d6092c003800900e22394473915722f222ec48b80af0d564fe49718b7301462dc200ac51d023a00541258007001211e423e836d004216f4459937c8043042c115401585f213ac12580070012142404983ad00e2239c8bc80af002a018c9708af115fa4fe43ea90170c2e029a00ac24b000e0024049899d16f62ba40028b78800f001c2568007004213ac033806d0416125400a8c1317fe4c9c5f4811b286900560038021092a082c036806709d6005403f932701a2142c08d91e481a32f8c0688b5680ff30040688b6280db0054275800700422dec1058495169603445ba4067800e036c0338bb900fe0052033c015000e036c04784eb00da005400380db00420c641058b5109560d6c5d78bb7084e5052031c4eb00c62ee40998afe80c71424275943925c223c42398aee8043118c00ac007002a04545b68021179a084c0de4021822a13ac05f80f301b612545d68bc50e4e50e403388e904162f24255881316a24e645df401580c600840eb8509002a04e4970821115e104e628484eb2872072c97088e720f62bf200ac01504122db2010c4eb00c6001c47b80db0ef2142409183d70042187447288e725b6455c8bc80f315de2bc4353814f015d048e06d8b7b16da2dac0a792e916fd03462b290372871018e24a800680574fb408e4021837212ac32e4007800e00840158b7f00c6084431a80e916da023e2858b6b27d6248a031c02100562dfc275800716f2018c5bd816f16da023c5ba943911e2227c2e0856516d649bc5a5408fa2960b3c5b5823716e100ae01084eb000e00ac1088b6d060a023c010802b09d62dec974813916d500ae01084eb000e2de4015937f16d60c245bc8663283100ae286802116e613ac00382f916f60f8c97488e916d6204c89e86db06260544949802b1695008601084eb000e019c036c06d0942017431a807328521c6c29183db11ce414c5f6406d81a201b4091813986260544109801482470bac09185b711ce45e48338be911b62ec2091c4bd182a2ef49b08bec80db034417582f90f2219041c988690df6093c0d8818100da50a4291812311ce08fc18991d7020e492c0b6917905060914a18871b23a201e41ed83e9087202ba036c2f910d20e4c37d824f0362060406882eb0a1601b4091c52311e2227c0b140d185d60be435580e90a16148c47388f122f2227c8338be902722ec2033c21100ce4b5c970821315e1019e10882f90d5617845e04021800e0084068806681f34b945f340eb835e2fb2068d37f00c612f433c4067804213ac003937f00ce2eb45db823b0bf62ec2033c063094250a4970852300ce239411d9157179e20a45e2406780ce17ec5e4811515f9019e5e0811515e90086033831909d6001c17c87910a3a03443fc807f01f244f4083802101d605b4459929281d708fc8eb83130506091438d9203004a0f6c8af856b16c9008617c8791227a1bec11f8ccf2496041c8eb831301d6054494991d12462231438d849f05a2122c1ed802117bd03e60d78bbc81a3019c275800700fe03e48a580d1024630340e38be88247048ca1c852717fa10845f1412391ce23c48bc889f20ce49bc2b28b5681f30c6428592e10a462bbc478889f0646082c5a8407f860219e2033c4eb000e019c07c807f0a1a148c473917920ce0c4c11f82f90a3a048c08a87f91782405c281863927e21892091c31302a2005203fc07f182103e600384eb00ce0ef403f850d25c203cc09192e9022a2eb2079cbcb022a2bfa03fc4eb179e04540578b0322f210b403f406782de2f0c5e48bcb0bf62f041678bc50a1650e497088e511ce45e4a1881a1011201f402a80d1175901564688af1089626dc3938481090a01541b080f9177e1fcc219881f00ce3ddc6df8f790f7624ac1fb8f72811f01cc38d8e7c80e70be43f187010f52131c3d3878726621be2036c7532525018e18b87cf0e024c4c1a986f7098a1f2c161858f04d5001e275806300da2dcc574821316f22df428582ef133a0ce4a388b7b228e105c47288e70b9246ac468917922b2188430c810f0222408407980ef08ca1b8c250860d16ea01cc1b1808f0906209c00388030cbe1012048c4b30a6901b6036821307ae01b603184eb0352))))) (q (q (q (ReplayFast.packedGroup 6 0x45401b40d1974a2e7415a80d6819314243e14097981e2fcc5d2808f873201c2045c15f123902261e88b7a80ff12ac5b7407d86460c8414d88ee80cf02245d24063974a2eac1b580d6809f10ec21740378a3a00dc08e404d800e4b7c5b4403780fa13ac0038b9900c60134033850b0426013c21c8257179a12ac5df84110a4a239c112917922b200dc3aa8002809f2db45c28bc1009e218a031c07d00ce018c5e78b8509d60c2c2568bcb031a025a03ec06300fa019c03f800701160c0c2f68b6910c623c444f943b095a0782045c08b16cd01fe026807d00c6019c5c484eb044a12b424a80d103c101f6026806700fa018c21c825709d601fc1af88e711e2227c9e1808f064501fe34680d680fb019c03184ab019201f4285807f01a6036c07e8b6681b710441d88581172503260318067009a513c06480db09422e341d88b7481b7124c60140c980fa142c46f80c881a72e1c1d88b6e81930b8427580710b3a03f4473808f9a522e5203fc0fd172d01f60038b6901ae0ec45d5406384260136031806700fe01345c284eb17922db400381a100fa029c33388e711d6185c2569179102a2f2ca18869d00f206fc2e983e708662efa026cbc916da17ec0038b9909d606f45e6804d034201f447388eb11d245e443288b9102a204c15580f1011e12ac5df408f892a2f141658bcb136e11841b085d30716023c1058b52809b13ac5e78bc9009a12b45e58723012f12545e2408f8262406c14e869d232e064430d876f0b4a0d2c38f880e811711b483340258e820092035c1271725018e035806301162de446e80f88117001c04b82dd01162dc45b3842106060ed2045c1c711e619e2031c06b00ce13ac0318b7917ce419c8bc88e700e212545fe4063800e025c0318b710842149c47388f122f2456444f84890d2a2df45b581af11fa091ca228b7a80c7001c04b81c701d6071c16e850b20720ccc031890d17d60a6c123808a80d701ac04788dd0cf1023e035806701120b742fe88f1011e227c2ed8b66811f23c444f80f706460a6c039c4ad172501ae0338073011e105c035408f89562f62039c41100d7149c478889f00d6001c5d2836f04162d7a035c52700d623c444f800716d212b42828b7a80d7149c478889f064601ac1b7829b095a082c5b0406b800e01cc035408b97d230342fd8b7a8113049c06b4067800e019c045407f96da2f042fd8bc880cf022403384eb011e001c5b48b9d0bda01fa044c06709d602240038097974a2da40e38b9c80cf001c033808b89d6142c29188e722f221e203ec50b0342147a033c067011601f2047c08f16e602461cf8fb6811f0d7c47388f122f2227c7db836f01ee2d641068b8a811713ac044c35f11ce23c48bc889f1f6e2dcc1b780f716b2082c5c5407d800e2da403e8ba50a1603f403fc21301ad01f60398071121e2e8424f8b9a80e7239c4789159113e034c07b83231752035c1658ba7053e082c5a7406780ce13ac96b852311ce45e403680071731019e033806b09d601cc74283c311ce0a648bc8fb7044a2d62039cbf91f6e45e444b8213056d019e033807300fa13ac96b852311ce45e4036407d835e2fe46088055084e30542598bde80e7001c033806b082e33ca035c007035e2eaa033c52711ce45e4035806700db3edc5e1406780d6149c47384eb00cd01ae0038b99000e13ac2298baa80cf45e47db8b730aba2fe2012c16b06264ecc012406389d6242202acfb722f2239c02a405d905a3eda02ac2d70e09013620b86630f61011e5948b2711da2c62010c429083a2bd200ac2df1259002e2698b02800f13ac02a804d008e00541258007012600840cf800b0012142429188e511ce23c44389159113e03dc5e6878b01a62f242568225178612cc495849d16a603d45d6815307f2079202ac04d002a0084125800b000e00242848093097e148c027c8e711e245e444f80f727e9013600a80210496001c0048093009a1424125852311e2227c07b8bcd01ce2f3a026c24b002a0084005800700121424049852311ce23c48bc889f01ee2f3c97f824d178201745e44047a046005608a824b000e0024005801505e2011c0498021033e1424291802b11ce22fc3c582ed093a4b845778eb9060e07ea023c7db06221bdc989863506a61314115813f03d5005612580070012142429188e722f200540108093015e039c015d2e116010056125800b000e002428480930a46239c8bc80af069a005470040218496001c0498021022a2db418185e30011008628e811d15d2002c28e82f100422dfc3ed831100562df4125800705de1e2c00580090a12024c29188e722f245648108eb9266a39849cd931d0db615dc1198b6b010201ec183826b100a069401e84ad16e61b8c23380ef02aa0244848403d832a4e3a015cae90e0200ac19e823b16e600f404f84b30b1a24ca010c24b0016001c0048093054a2de40268e0116fa005638d80728017013c1258007004213ac00a846100121424049943911ce23ac478917922b222e444f80f700aa2f344db92ff0f160bb40699201263a50cc0888bc117922bc430b86db00f209fc21c84d7177e40641a1836108220ea41c68401249a011c227800a80ab04541258007004213ac004943911ce45e402780150a1204e497082231602046c9fc404f8496001c01084eb001214240498b7d2872) (ReplayFast.packedGroup 6 0x142420b8b01015213ac066852511ca23ac4f58871235620bc40a8667000a061c06540ad981e029e10e800a81332c041e88afe812b16cc143409185ca2d22045cffd1fba11fc7fa407d8a1201f45c18b8917162d3421783ab08960a3c4268e79098501f6173808b015201f47f58085051e2d5a045cbb10152199c1d740898e3237e43a084c5065616e4143407da292081a035c4eb0a122bdc156823080d3334c4a08ccc80cf1b6c3a14057857a50b201bc19f006d00d601a8d510e4e3442004c115001101560b480691721013606b918b19ad00260058205042e087c004804d170a142c5e48b530342015433384ad01ba022c5e1405589662efa026c50b0012013408984b30365013600484eb01ae0d4429288e722f23edc09e4039839233141838d108063237c472804d22ae2e544528c168013002c1028115006200e40048509179623bc2ad4039806200e45d3404d85ce239c8b188f0807300c45e580390a160c0c173877280732e4c018c1150062035c00584eb043e085c01c81c5179100e606b80e10012019a018c115009a00c401c806b00aa127c5e2405580aa12ac03e403980aa0b9c01884eb0072015c2558bc2807313aca1c88f1113e00e45c2407d824e2fca035c4eb170a2e44986803880af0c0c06440318016081408a804d00622efc5ec8127170d00c60058205022a00c45e5804d006201ac6064031809a00c41258057019e01c4478889f03162f2403888eb102a199c2a2403985c201f2018c04d09d602fc0448b85136e2e645e48055084e174c5e18527092a239447388eb178a46ac8bc88b9102a199c1b082071f3e45fc01c838f006203b405580ad05110226170808901ae2e9418184270769022614d8411282901fe28481ce80bb2eac02e8509001101765e78c1711be0f92026c21f0015011e3d782f28073143c080403785d613d201ac4791231009e01381cc80570b0404a400984960022010c2e10849006e277810c802709543e2400b806e0044005800716d22dc4173886311ce45e4726811527f100460088013001601fa009c0110026002c24a8b748027011c005800700262da40448b7c8027011c01b800b2896006c0098b788037004401b82f50f72034ca25841106ea1474223804709fe16543ea8475032d004e03888e522ae2dfc1a48b7a8017004425580d3001600dc048804d00ba004ca25801b06e5004e01b80d30016004c02e87df0a3a027c7ef80210881004e069805d002600dc111800a8027024400380d3006a026427580130a1a00ac471803912a10266069800b006e001c17a87eb28964fcc04f8fdf00423eb40988ae7285e4b6a048c0d3008e4b7c57f405da5be2bca023c4ad002100e62758817117e02bc04c8524806b2eac5cd804715d9004e5d58c1716ca1ba447185d9053a09ca005c0110956034c00592df15f9002e00580d300262f748fb8af28027034c21383bf0395002e00580d3006e00441cd85070c3a004c96d8afc802700dc17a80110a02002c3ea91a90c2e034c30e839b006a141c9f6800701a2004c10480a701b5004e17a860724b202442e9911c801700dc069803900ba109c29388e722f202bc0098209001502be25b850d015d002e069803900ba002c275834d01b7134c575405d95fa3044023c4290d11004e0698039008e017421385d703a6305c0098b00807300e4579404781a600dc008800727da0bd4280860724b2011c06d92a115ce50bc97040db982a1434068c4d315fd02465cd8b5525422f6a02ed42f16c61ac45aa401180222dcc0088037022a2ba40038b6909ca0172008d2df0022034c57b406982d2168a026c007009a2bb2008d2df00d212cc003801101220122008c01109ca034c01b809115e60344a25885b05a503460038af309ca2e6c1698055085a3032048c4e5012210a41694091802201a6069800715da015457f403997be2f64009c50d09a500460698011002600e425081d6808f2bb409d8baa8073034c003850900e2239c8bc92e10461004e25080370422512c3f784e50122027c0038aed0292051a008c0d30022004c8c581ca8027128401b87e705ea00443b080d30632147401c80690026067406d86f50eee011c80b84490a7e0344001404789ca099c2aa804681b714743d480db0a0614fa06dc7a928ba140c22440d1a23a403c15390cc80271f9c28e85ef0f06004c224853f28b901a601b87e705ea08243b080070a3a3bac0ca819b00d2405c224853f1ef243cc85081d1223901a60038eeb0a3a395c0ea80b30cba111c237884915e500e601b87e705ea004406980070a3a4fcc1158039202e112429f8720807300dc17a87e7094201a43c1931900721ea2034c03705ea1f9c069800727e6004428e802900d20b2c224858d0a1611bc1e7406989ca011ea1483370a45004606980110942001c0eb850900e2239c8ac92e1008d0046272803701a6001c034820901a2034c03480370fce0bd428180130f521ddc99c80370fce0bd428187a90eee034c03480130bde155c2ac8327041212843b0802d000e00440ce85b90aaa197406d40119dd60654965800f002206d412482d91dce374c75581d11cdd036ea14851f11ca455c0314069894200dc3f382f5000e14749f9822b01b6112429f809f00063de48668fcb031201a206dc50305961ea4a14878300522c1c2698c3a81a7)) (q (ReplayFast.packedGroup 6 0x3b60028d1e81d7001468640e7800a358a072c00517f503860028d6681bb00146a140db800a2f5a06cc00517c9035e0028bb481a7001460240d1800a2bea067c0051a7d03360028d3c819700146a440c9800a352a057c005192502b60028cb0815700145bb40a7800a3282051c005193102760028c22812f00145ae4093800a3142048c00518fd023e0028c66811300146614081800a338203fc005181101f60028d4e80f700146b94073800a3392038c005022e3532035c7d900d601b618b906c80d71ce49594069800a2e3a033c00524e1018e0028bf080bf25045e9405d8ebe2f7202cc005180d01560028ba2809f001408b804a808301045cf86e7175101063748750807b00140ab40318c5e304a015c005178d0076002805880230014318400b851a0242003c005000d002600287a2800f150c64940058012002c81182030012001c00e801101ae0014005802b006208745c2402b800e2bac00e880717290076005800715d600445cb80d7000a184c00e8b93287e2e1426d944b0c0601a200ec011172e035c43a807c800f007404e8005000e0074005802b043a2bc2015c00b061605da00ec007002200ac5fc84ad0022002c3098799000a30541e8801c80571e640058613000a0044047801d843a0172003c00b0c260014003801d06161424275818d005621d410e855b179900ae275850900220364a25855b1795007600580070616184c00284eb031a007401584ad061613ac0c6801117d20364301940f174d00ae002800b000e0c2c30984eb031a00740158071007a4dec5f5936b043a2f3201ec00b043a00f45ce936b173100f647388f122f2227c9da806c8057001400580070616184c275818d003a2fa49b5821d179500763098b0115fe4dec32187e315da2bdc0338578800f184c284800500222c0c60b84eb000e2fb4a258bcf11be154a003c4eb0a120044211936b0a4a2f3c47288e709b645e445d80a317f10016008805f116a025c0038005003a017c216803d09d60a9406b8b95005601ca01ec00b085a004437f83c7172613ac02a8238800f1424002801d00be10b4008803d1756001c39a8c1709d61724292861711ce23ac8bc91591172398481080790db609b425584d716ca06ac5ef403d8022001402f842d007a305c01584ad182900f600e800509d6017c21685090079001604b801d00be013c0038093000a018c16682a4800b024c00382f70a1210b400889f317f201c447288e711a245e48ac8005182e3ae4a2c8e6127364c7411f86ef010201ec30c80411779001600889f3000e06dc25c80051829013e02f804f00d60b3415280d7172a023c5c5406b80be0074027800b00c73ea436d809d01ae1d0c5c5404f8a1210b40088bf90b4e2eaa00ec06300220074a14805f00fe2fb45cb804f09ce01ac154800a80ff0f1c03e80d6809f00445d5804f17d901ae70e82a080c7004402f8835003a50a418f88e522ae239c8bc806301260a948d587ab17d9018e008806300d61edc03ec603171101ae008842f17d9017e04b8011284a2bf45758b03055e1eda01ec51d0a4a239c8bc800b0c9a00f47d4404d85ee041c11f924b23ae0502020c50b089607041b280fb090500f6103807903e5004600480112045007600e800a805713a403f40118016080c004802b00be035c01e87d5014e0c4400884eb001608541f0850b017201340648aec805700f43ea80a70a3a017c06b801100160854692873b088a02e47ff911d00821f54188802b1ef2403c82490cd01ca05140c780ab1041017e00480970022147401e805f0faa4fb4275824b014e002c10a808924ae1cec222804d00fa01aa02fc00900be025e309800a80bf004402f850909d600f43ea80a70a3a02e439d84451ffe149400588e7042a45e46928fb7223a010404b809990562bfa04bc5d516b212ac5aa405f807a1f54053804d8a3a02e439d84451ffe0a2c57e4011807a1f549f28010807b002c056803d001200740eb809701ae023c04984e90a121ccc04c87db042a013421685250b92239c47586190c4245e48ac8d290d262194730939b20421d546c4808100f603b437290b9095a0d2c6168a571146200c3fe85c700be064a026c099014e12b40264099801200740eb80d707a22e4a04bc0d7011e0f440048b1f095a2c7201ec00b015a026400480b909d200740eb850905de00f421685c90a4a185c47288e710e245e48ac8e61021e408403c86db012e02bc3ed842d0a4a23ac40a88e5235602a433380cd1fde0d1c20240c9885a14944728871169e02a433380cd03da3fba057c1b7015e132c13680c910562ee412e8b60819302a43338005024207a2057c9a9000a2e9a04bc50909d210b429288e722b240841779179021e398403d808111ca46ac2e486210c32002405c83d11a5203b437280970fb602a47f740979056278c196403d801200740eb850909d2026405c80a706220a2c20c852511ca239c8bc91591cc222f481080790c2e1b6c04b8ba504d6132c1368bb716be054c13e8c0d0fb600f47f4409784960f4404b84ad181902662748009003a075c28480a7015e18742e485250cce185c47388eb22f2456440a8e61204201e436d809915da132c1368aef15ce07f406e8aff09662bca04cc009003a075c1258099095a01aa057c00915f902b65ca8009001600740eb81b7015a) (q (ReplayFast.packedGroup 6 0x49e1c3801a824b107c00d4111882a006a087c41300350436215801a82170e1400d41098706006a082c381003503be1bf801a81db0df400d40e986f6006a073c3770035035e1c4801a81870e8c061405180a2035a01cccc1007102be0388b3480bf017c05740df8fba0eea03ac2d500ea075a06ec0d30bbe040441880e681b713dc93f40c58452002411740a5814a0342061c4a702f102f614d8b2080fb1c0c03e8f171f2902ee97391ba80d701ac00d40af80960042053c361003502360058af8810f037c3938723268634e203ec0c501863c32035c07d25a63d1c1bf90b080bf0be402ec7e926bd008e1d38023003501261a2801a804321ac9ac401b8042006c5df40218232036a00dc0db022e021c5ef80ed17b602f4181802105c2006c190889722f2226c40a915900ba2bcc5ee8b9b23ee3984810931d16de01e436d8617011a09b45aa402181b6041406d87d300420bec89086db02fa2ebc18c82950d7a1c9c05740218036008434583190459006e0108b8701b60c0c02480ed17b6129c5ee801b17a501260358bd901760c6416a804901b6029c21a836904ae2e6c076805f17b501ae24d80da809303bc5e88049175e0b840768bdb010e4d748bc889700d602f4181831b05362f7c5ec80e9173502f60108b8680d74d74426895322f2225c0768bdb00424dac665893d22fa15946448cb703ba30aa024c0ed17b60a5418082e101b60c6c44b917926ba2f9c2538d5300363a446ad9081193500b6181801a8043021c5ef80db022e00b406d871117b22bcc01091f717b9008601680db0e222f6418b85170fa60ca43e587c91736196c2da867b038e106c5e882cb17b6008414d8bd30eda0c8a016cb6f237201245ed80db014e0c5c2a38bdd01de1c445ec80bf0632159444b889922b2204c7328bd3091e0b540b2802c8093029c06d83170a8e03bc3888bd917ba38745e8804905ee13dc05f831900d600b40a1864b04020c048df8b5500f22492024cbdd01b62e6c024875f01b9029e5ef808781de0424043830509ee212c5b74087810e2f7417183050642036c05d8319014e2ebc44a915710520b5405e82e326f1029e053810b1735029e17b80a682170c1406d8109124e0412084c08717b904162588bda81df02ec57940af89360b52053c2e3060a08fc9a740878da62f6406d87e9210203bc27e80bb014e0be447b91a90c2e2bcc1828bd116de2f4c1d5840f010e49e427683c8814f036c84080ef015e2f6c05d80a717360c1414d86a117a103be06d80ed17b603bc3f48291093602ec18c82d5287e2e6a077c6d317b103b625880da81bb12945ed40bd89322f6a05dc11701b502be18282e1243a1f943b08799015e214c08b933b060a02f49b48785167202ea05eccf51f6e354a057c4a5060a0b8418c921d022e029c190917b015d02ee59f8b25243a2cf2057c8730222199405d40a781ba4be2026c53504c900b65d780af05c61e640168b9b00ba029a016c02d05c608fc17b8eb9112e24a41908b8705fe041402640af96de47dc08b8af2814f2f6c21f915317bd023633388228033042c067401785c60bb4051400780fe029c0698109021a001c10e881b014d001e04b881b003a1e443f582f50422048c9f980bd064e001c0b88173002e00642ac85570b7d001e04680bf013e001c7d2815301da00dc0574007800e054c7d781891e15001e00380ee821b034c053807f2896206a054c0a900d1042605380d3017e088c08e408d817e0232053c07f00960342046c085011a029a050c0a1245d03c66cc888f1a650396391825281bf08d4235409181220274993808e811b020c04680f081bb06dc0418b1a81af169441e40cb8bd6235a03ed0b321760dec7a5407380e60224185807c80e70c141818072817713c46a9402381760f1409280228013045c00440bb878a02ec1c283771ecd02ee7ac837f21c5009e23d90730775002610f8217040a086c0258009093e12843fd802f0c0e009c130856b012d009e08786852261002600f804b0196087c10b8205043602ec25987fb012e0024013802b00c6039402c807f0346035a066c0fd0055009e17b823f062a03341648027035a00a43ba833e819b08fc17b8109267d002608786851f16002411f90db031e060c8988f1b215900263ac8009227d02ee00f80cb043e085c102821b096a037c06680d301ba025c087868521b63e2c0c48183210a02ec85640df803e032c25a804b043e085c102821b0fee034c06ec0db012e00ac2eb800500d2199c209869d123e227c170831d093a0432066c0db012e00a42b58535256e037a065c21f042e081410d84950956129c256802f0c0e012c00f87fb05ee032c06984a70956036c03486671f0212b425384ab092a44c483980df222211d41bf913d05c21a7407d8ad11291032e0658089019a03743338361226241cc8884047808e00d46a34105820a091480593b2824701a4108812100d2083c0684041a2b64c72018c0410061048619780a4823709ac03c9154819303ac14b80c8822700141719136800b001499b410f800a337a058c0050161007e002801e80970014025410d800a0a4a085c005128900be002802e814b00140524107800a4ad2080c005265d03f6002932081f7001499e40f9800a322a07bc00519c503d60028d7081e700146b740f1800a2d02077c00519d1) (ReplayFast.packedGroup 6 0x92001c19900ce162402c80730006161c2c185850be617dc2a6817b005a4314876911f213200ec8d1884f0d0e01141378f711fee01bc028807101a9011602c80730b0600b42c385f700d100b6033807300b216242c385850be617dc029918d10721eec0ec802d00ee01b40bd807b0036213c13b85a902b500b62f98053107207648c687af00ce1eec2c4805900e6000c2c385850bee15342b6817b288646ec0168479008a0014100808300fe217442f91c911c204d409b8081219240b486585a90d9209ec39b4083a10e427480e909f0eca09e407f407f82b205742d490cb04ea411a029c58900b201cc00185870b0a17dc2a6856d02f601fc1379443237600b423c800500a6020c0288feb1ff209c47ee4083a10e427484d901d08f6427c2d08279025501460288f73218e01bc23d912480a721748e491df036e04dc09a80812192421c8638feb205a182c0f1805308f6432a040c25128463f1a03fc58900b2161c2c285f702f601fc42e91c900f501fe02c85870bee05ec036807700fe44142d2929f206901fe47d8f2901d240c2033c00500b201cc2c385f30bee029403391b100430084879406780e601642f985f70bea05ec033406d80da3cfa03dc003005a00648d18077a16642ec0748f4a80cf162400185870b0a15b487990a128ba00ec09b884f0d0e01dc033807b107207641cb847b221501ee2519127017201447ff40778d0e1614894858322461624001811f0a9a15b48a191270b4a182c02888031ffe1b24137912b2216519c2a840738bee0e82038c7bb2319005e2d4801680d301a4876406da11e03a48494069a20603a47b84067877601b441c40598be601642a680690b0e17cc02c80d30bee019a034d32301a5019e29d803680c7042c29d8f8880b317dc0874055a1e63de4093911c80970154025810b02123d3202ad0b31e96049c861404b9e8e035c85a4043a086042c819404181d240d2002c117000900f602f82570d561b5c32082c7025900de01b80e701de3d8a01bcf6d021643a200cc019220e3dd407490ee805f4cac13593fb0c0900b6001943700763d5a00cc01921ca03bc7af401982160062004c0090ac100ae8658f5101de42fa014c00501a10096002811c80433de4074910a803f1d74a01401d9ec2039c7b5401ba1e244240748f7680333da40738f74801303c400487231a69005e094827b24c9005600688f480233df488c80ef2219002639380f0800f001c0048123002a0ba4008821d01550056111821d01620022008c083277a4d049004009844e004402a4007800e512c03f40078232088c10e80070012048c00a8085044e027c10880b901523e4405480b9013e00440ef8f931e12060c7ca4015806e0272004c119043a088c00e803c800f046406c40058096005c0128029000a03d40038213038e034a003c0170096001407a80250632002400a40058052009400b80070096002400c801f000a006c080862d044a023c43380f28037009400d801f8032009418c801700960024109820b020219543fd80910192436200cc025002e001c230804b0012007c109820b01a6040406e80910966253c40a8018803f00a400b801f0c5a036200fc0250037001400384ef0b3d005e025807f0012006c0698227002e10e41098225000e007c015808901f213bc002859f0642225c8bc80210376502a015c01b01a6089c003802f005600b402c402f8036034c113802b0012007c00384ef0036034c1128439044e005c014819f042600bc020849d00e60082020c19f002e10e40758303004100be01480090036034c1138225000e007c015843909de0c1c0cf80170043167c190927f0c2e225c36d811b004100a600480aa8037006c012c1150055006e00d800709de0024181912f0155006e00384ef0012048c034820b015623b44a88817129e2054436809700ee189c01582ef0b3e1504a0582b301fa041c0648079038600940978043069e0066087801b0d3d001e025807f000e08840158007044a034c10580050012252c0554007800e018a00ac04b00e203dc2f680ac800f0024033802f044e007c02580410122084c00380d900320054055401980e6452c06640078012019c01782270096010404882130d16001c01480730156005407980cf00f61bf40704015809600549728070802b005c47c862d129e254c436889f003200540818080800f001c049801709ee036405588f90c5a253c089886d0033022400c92488053007c004802f00960244014913d04d63e1c25580a12656038ca3180228143002400f82130296003418a823f014100a600f802f04260024255870d062a08fc0148131279a003c00680c507de0a043a786710c0a0dc40578378818b1e4c26a82d9238206d42ab860502ea15ac057c6c3004500a6386831504c602bc95287bd0e9e181401440af87de518c140874f0ce218141bc8f2f0d86491c1ac80228083019c020802f0d72007c004836728b5028e07792890c0a41bc2d9817f212d0106033802f0872089c0208093003e0024255849506ce10e4109945b0d6a008c95b88ab050d010600f8009219a3d4c255810b06ce42e2017c009018a048c255804b01a6025c3fd80bf0c0e00bc86980c9015e028c313810f0081032614f8058812703ec0648092818b076408a80c482633e1c92540c981f6032200dc5d70035)))) (q (q (ReplayFast.packedGroup 5 0x140448091004a0134a2188ab068101be0448007225203bc7c6404d8112019c048807f00da0b52015c08901220334a2188ab00e10096037802500f61d84048809327f622cc044922d0cb21b6c002807f00ce0b5401085350d32459c192804d0e56015c015804fa22e44ac0778f8e80571d84043808c804b0224049809100de01ec3b0944b00ba017c04282bd05760b6c973922d1166013c14280210ec24b9c459922d0d32459c3ae8025005601f40464025a2ce1d7434c82d50ec24b9c4598083004a011c08880c0804b1d8414a829b19da0cec01240838ec2229c14a80bc80df001404480830122009c03a806d814e001a02cc10b02123e02020c05920620104794405980b203bc085902e803b007488d8f7f01de443a031c0670065010e0588043024e035c818405ba886008202cc0591e4900ce02d80c7006603bc7c0405ba23a442c0828f7880a70cd400e825f006703b4063401781ca01b2000c0010052019c029400180ce0004014806322450006066800121ea16c4050400180de3d6c02d809506ae016c04a85351e6e15d4796848b01aa121c047809708f237242e1800107a63c448d880331e8602dc094885d239204dc12580171f0a496c05d40178ec6005a02dc0291ee2016c78e907307ea3e0a037c06f019b02440498015814247042a680148193024c1ab406f81ae00a4876401d80de3dac06b91088037006c00e810b01de439a063d11101ae3db200bc6c9002d03162d6800281871e0c32c40358eb200d403840b19e523c940848f2a805b3e6c7fd80c71e3d001e016800680c7018c00340af8186001a02ec05d000d02b691080068157037c003407580ea001a013c027000d02a61dd8006814b13cc00340a38e22001a050d323000d02768408006812f14540034095891e001a049c4a7000d024624d8006811f12640034089895e001a042c7e9000d020e3ee80068103145c003407f8232001a03dc435000d01de299800680e712c4003407180e201cc7bb81091efd01ce093810b223501c687b8f6101ae43c2037c0ed020a3dda036cd9b0e5e34da034d03f0041019e29d8006805314e400340038c0e000c2ff4007800e00a2029cf89224603bc88a4007800e014a02cc0e71e4d014e090881a8077181c001803a80a314d4010404588f641c201fc605161a025201dc037012a17fa01bc6070006463a010c037004100b67b684b10936129c29c910b01ae00dc88885352806045c01f8fc5018e41bc06b91110b0e2be4016803b0c0a086457481bf0d6a445201dc0d72222161c2f585af0b5a028c88b80df16261c8c58b402d821e2bf2012c511060a45448e24007800e) (ReplayFast.packedGroup 4 0x104011806b003609e435a8d2707d20094690401380ee024400c800b012601cc00880270046004c35480ab23ea157c22e85af00c9009e05f80750146009c05c802d8132044404540278a6a028c05f91f511ea0d54059803d013221fc016826b0061004e040807300461aa405587cb0b5e1b543ad82c50576004c3678269006900660058073012203340338019008a009c02580430eb201c413c8bb8804b049402488d280330244a21401181220014033804d0136508c3228011019a02b4839944307210046002804d2846003404880930016019c03f82d5004a01cc00c801100620144135401980e6496c9fd8023043248da008c01928060042026c0910126002c002806700fe0b54012807300f2013402b86c70a6a1a64362826b2322016e01880118022016c08280ed1ee9016e7b480d7220d015e03980230086012c77b8371232216ec3628071050e185c13c93551a6d0136048809300ce5034034403580e6030c0188018804b01cc04e809f2846018402e805f0db61a6423892e72382008c020923700d6032c367801b00ae09e4693874319d5002e048809301120014014807f00ce009401a804d11560294005404d809a008a01ac0af00b5002e04480c901223bdc16a8761050e01c401a872303f2002c25e9368809b05e4019402580ce)) (q (ReplayFast.packedGroup 3 0x19c044800100e6024c048803b0006001c0468009021a0084a01940d0eba2122003c037018a02a2001c5b1000500060448029000a0004033809115f20064036400180ce00640498011001a1ad43548001000e02fc010801f1091001e033800b0032024c0398011000e008407785350b0e3e2c7898f39007e05ec2bd400d80ce0064019400b80ce024405f80190016024c039801100261d6403f807705aa006c29a80230066500c007800d004a009c135802f0db6013c1068047002e00e406d40278032024c03980c3006201ba012c0bf00e6018402f80b525ce48dc106802c804701cc3bf80af072a501c02d401b8eb2) (q (ReplayFast.packedGroup 2 0xa40338089000201cc0498091000a001c001804e800f00a403880150039001604880890126002400a80010122024c0448067000a00a4003800900aa3bdc1438073002a010c025800d00161d9c02c90f8801b09e400a804a80172cb40868d328013001c03f8091000a0b5401480670112014a003c029000a) (ReplayFast.packedGroup 0 0xa4001871b00560224014800100e6000c01b80628007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31802 : (runProg 6 (evenMask 217) (s31802,get4 s31802 0) p31802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h39 h64 h76 h79 h80 h88 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R Z7162 u64 64),(R u1 Z3 1)⟩,⟨(R u88 Z1228 88),Z4260,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u39 Z1999 39),(R (R Z5301 u15 15) u79 79),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2676,Z6146,Z2676,Z2676⟩⟩,⟨⟨(R u14 Z258 14),Z3572,Z7559,(R u14 Z258 14)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4520,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R Z2210 u44 44),Z5411,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2835,(R Z6514 u92 92),Z2835,Z2835⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z3794,Z7770,(R (R Z537 u12 12) u15 15)⟩,⟨(R u29 Z1554 29),(R (R Z4782 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2361 109),Z5633,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z2985,(R Z6700 u64 64),Z2985,Z2985⟩⟩,⟨⟨Z993,Z4023,Z993,Z993⟩,⟨Z1828,(R (R Z5222 u15 15) u79 79),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z5846,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u108 Z3090 108),(R (R Z6873 u64 64) u68 68),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,(R Z7327 u75 75),(R u65 Z30 65)⟩,⟨(R u88 Z1244 88),Z4312,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2044,Z5321,Z2044,Z2044⟩,⟨Z2745,(R Z6220 u74 74),Z2745,Z2745⟩⟩,⟨⟨(R Z298 u78 78),Z3620,(R Z7611 u64 64),(R Z298 u78 78)⟩,⟨(R Z1434 u12 12),Z4579,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5476,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2867,Z6552,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3835,Z7810,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4826,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5677,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3003,(R (R Z6747 u64 64) u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4196 u15 15) u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1856,(R (R Z5241 u15 15) u79 79),Z1856,Z1856⟩,⟨(R u49 Z2586 49),(R Z5958 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3183,(R Z6914 u74 74),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3430,(R (R Z7369 u64 64) u75 75),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),Z4354,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2078 u103 103),Z5356,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2774,Z6350,Z2774,Z2774⟩⟩,⟨⟨Z354,Z3679,(R (R Z7704 u64 64) u92 92),Z354⟩,⟨(R u93 Z1487 93),Z4654,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),Z5531,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u88 Z2885 88),Z6596,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z926,Z3864,(R Z7852 u64 64),Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4871,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2493 49),Z5733,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3032,(R Z6812 u68 68),Z3032,Z3032⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4215 u15 15) u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,(R (R Z5259 u15 15) u79 79),Z1940,Z1940⟩,⟨Z2626,(R Z6000 u68 68),Z2626,Z2626⟩,⟨Z3246,(R Z7000 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z148,Z3505,(R Z7518 u92 92),Z148⟩,⟨Z1342,Z4426,Z1342,Z1342⟩,⟨Z2136,Z5381,Z2136,Z2136⟩,⟨Z2794,Z6426,Z2794,Z2794⟩⟩,⟨⟨(R u88 Z395 88),Z3741,Z7733,(R u88 Z395 88)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4718,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2328 109),Z5578,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2950,Z6660,Z2950,Z2950⟩⟩,⟨⟨Z962,Z3918,Z962,Z962⟩,⟨(R u39 Z1770 39),(R (R Z5205 u15 15) u79 79),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2516 113),Z5781,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3052,(R Z6846 u68 68),Z3052,Z3052⟩⟩,⟨⟨Z1166,(R (R Z4240 u15 15) u79 79),Z1166,Z1166⟩,⟨Z1968,(R (R Z5278 u15 15) u79 79),Z1968,Z1968⟩,⟨Z2652,Z6064,Z2652,Z2652⟩,⟨Z3300,Z7087,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3325,(R Z7207 u74 74),(R u1 Z16 1)⟩,⟨(R u88 Z1232 88),Z4273,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u39 Z2031 39),(R (R Z5305 u15 15) u79 79),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2680,(R Z6166 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u14 Z264 14),Z3586,(R Z7582 u92 92),(R u14 Z264 14)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4534,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 Z2220 108),Z5421,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2839 u103 103),(R Z6524 u92 92),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z688 14),Z3800,Z7774,(R u14 Z688 14)⟩,⟨(R u29 Z1566 29),Z4787,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z5646,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z2990,(R Z6713 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z1003,Z4035,Z1003,Z1003⟩,⟨Z1837,(R (R Z5226 u15 15) u79 79),Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z5856,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3105,(R (R Z6877 u64 64) u68 68),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R (R Z7331 u64 64) u75 75),(R u1 Z36 1)⟩,⟨(R u88 Z1249 88),Z4322,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2048,Z5326,Z2048,Z2048⟩,⟨Z2750,(R Z6244 u75 75),Z2750,Z2750⟩⟩,⟨⟨(R u39 Z310 39),Z3637,Z7625,(R u39 Z310 39)⟩,⟨(R u29 Z1468 29),Z4588,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2282 108),Z5496,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u88 Z2873 88),Z6564,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3848,(R Z7816 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1641 88),Z4836,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5693,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3011,(R (R Z6771 u68 68) u75 75),Z3011,Z3011⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4201 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R (R Z5245 u15 15) u79 79),Z1871,Z1871⟩,⟨(R u49 Z2590 49),(R Z5974 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3207,Z6951,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3455,(R (R Z7376 u64 64) u75 75),(R u1 Z90 1)⟩,⟨Z1304,Z4364,Z1304,Z1304⟩,⟨Z2082,Z5360,Z2082,Z2082⟩,⟨Z2778,Z6378,Z2778,Z2778⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3706,(R Z7709 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1491 93),Z4676,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z5548,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u49 Z2895 49),Z6606,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z931,Z3874,Z931,Z931⟩,⟨Z1736,Z4902,Z1736,Z1736⟩,⟨(R u49 Z2502 49),Z5743,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3037,(R (R Z6830 u68 68) u92 92),Z3037,Z3037⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4220 u15 15) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1948,(R (R Z5264 u15 15) u79 79),Z1948,Z1948⟩,⟨Z2638,(R Z6012 u68 68),Z2638,Z2638⟩,⟨Z3260,Z7014,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z164,Z3527,Z7525,Z164⟩,⟨(R (R Z1356 u74 74) u92 92),Z4448,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R Z2157 u44 44),Z5386,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2802,Z6436,Z2802,Z2802⟩⟩,⟨⟨(R u1 Z415 1),Z3760,(R Z7740 u64 64),(R u1 Z415 1)⟩,⟨(R u29 Z1507 29),(R (R Z4769 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z5593,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2959,(R Z6672 u64 64),Z2959,Z2959⟩⟩,⟨⟨Z972,(R (R Z3984 u15 15) u79 79),Z972,Z972⟩,⟨Z1789,(R (R Z5209 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u113 Z2520 113),Z5803,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3067,(R Z6853 u68 68),Z3067,Z3067⟩⟩,⟨⟨(R Z1171 u24 24),(R (R Z4244 u15 15) u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1973,(R (R Z5282 u15 15) u79 79),Z1973,Z1973⟩,⟨Z2660,Z6080,Z2660,Z2660⟩,⟨Z3304,(R Z7106 u64 64),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R Z7285 u74 74),(R u65 Z21 65)⟩,⟨(R u88 Z1236 88),Z4288,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u39 Z2035 39),(R (R Z5309 u15 15) u79 79),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2714 113),(R Z6184 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,Z3596,(R Z7596 u64 64),Z277⟩,⟨Z1417,Z4550,Z1417,Z1417⟩,⟨(R u108 Z2270 108),Z5448,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2846,Z6534,Z2846,Z2846⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3818,(R Z7786 u64 64),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1583 93),Z4795,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2394 45),Z5662,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z2994,(R Z6726 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R Z1011 u24 24),Z4043,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1844 u44 44),(R (R Z5231 u15 15) u79 79),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2556 113),Z5864,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6887,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R Z7354 u75 75),(R u1 Z40 1)⟩,⟨(R u88 Z1253 88),Z4331,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2068,Z5340,Z2068,Z2068⟩,⟨Z2757,(R Z6264 u75 75),Z2757,Z2757⟩⟩,⟨⟨Z332,Z3644,(R Z7688 u92 92),Z332⟩,⟨(R u29 Z1473 29),Z4604,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5501,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2877,Z6570,Z2877,Z2877⟩⟩,⟨⟨Z894,Z3855,(R Z7839 u64 64),Z894⟩,⟨Z1659,Z4852,Z1659,Z1659⟩,⟨(R u108 Z2473 108),Z5701,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3019,(R (R Z6795 u68 68) u92 92),Z3019,Z3019⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4206 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z5249 u15 15) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2604 113),(R (R Z5986 u68 68) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R Z3232 u64 64),Z6962,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,Z7493,(R u1 Z100 1)⟩,⟨Z1322,Z4378,Z1322,Z1322⟩,⟨Z2107,Z5368,Z2107,Z2107⟩,⟨Z2782,Z6392,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z381 80),Z3716,(R Z7720 u92 92),(R u80 Z381 80)⟩,⟨(R u93 Z1495 93),Z4696,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),Z5555,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u113 Z2927 113),Z6616,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z936,Z3878,Z936,Z936⟩,⟨Z1755,(R (R Z5196 u15 15) u79 79),Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z5751,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3044,(R (R Z6837 u68 68) u92 92),Z3044,Z3044⟩⟩,⟨⟨(R u88 Z1134 88),(R (R Z4231 u15 15) u79 79),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1956,(R (R Z5268 u15 15) u79 79),Z1956,Z1956⟩,⟨Z2644,(R Z6024 u68 68),Z2644,Z2644⟩,⟨Z3292,(R Z7030 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3536,Z7540,(R u1 Z195 1)⟩,⟨Z1360,Z4488,Z1360,Z1360⟩,⟨(R u108 Z2173 108),Z5398,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2815,(R Z6448 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u14 Z476 14),Z3764,Z7746,(R u14 Z476 14)⟩,⟨(R u93 Z1527 93),(R (R Z4773 u15 15) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5603,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2965,Z6682,Z2965,Z2965⟩⟩,⟨⟨Z983,Z3995,Z983,Z983⟩,⟨Z1815,(R (R Z5213 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z5809,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6858 u68 68),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u88 Z1178 88),(R (R Z4248 u15 15) u79 79),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u39 Z1983 39),(R (R Z5293 u15 15) u79 79),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2665,Z6092,Z2665,Z2665⟩,⟨Z3311,Z7133,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R Z7322 u75 75),(R u65 Z25 65)⟩,⟨(R u88 Z1240 88),Z4300,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u39 Z2039 39),Z5315,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2736,(R Z6204 u74 74),Z2736,Z2736⟩⟩,⟨⟨(R Z294 u78 78),Z3616,Z7607,(R Z294 u78 78)⟩,⟨Z1424,Z4564,Z1424,Z1424⟩,⟨(R u108 Z2274 108),Z5459,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z2863 u24 24),Z6540,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z3829,Z7805,(R u80 (R u76 Z822 76) 80)⟩,⟨Z1606,Z4800,Z1606,Z1606⟩,⟨(R u109 Z2420 109),Z5669,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z2998,(R Z6740 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u88 Z1022 88),Z4048,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u108 Z1849 108),(R (R Z5236 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2576 49),Z5870,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3158,Z6893,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3422,(R Z7365 u75 75),(R u1 Z44 1)⟩,⟨(R u29 Z1267 29),Z4344,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2072,Z5347,Z2072,Z2072⟩,⟨Z2768,(R Z6280 u75 75),Z2768,Z2768⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3656,(R (R Z7696 u64 64) u92 92),(R (R Z350 u79 79) u103 103)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4614,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2299 45),Z5516,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u88 Z2881 88),Z6582,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z908,Z3859,Z7846,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4861,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5707,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3026,(R (R Z6805 u64 64) u68 68),Z3026,Z3026⟩⟩,⟨⟨Z1101,(R (R Z4210 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1924,(R (R Z5255 u15 15) u79 79),Z1924,Z1924⟩,⟨(R u113 Z2614 113),(R Z5994 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3237,(R Z6984 u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R Z7513 u92 92),(R u65 Z126 65)⟩,⟨Z1329,Z4396,Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z5377,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,(R Z6408 u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u80 Z388 80),Z3735,(R (R Z7726 u64 64) u92 92),(R u80 Z388 80)⟩,⟨(R u93 Z1499 93),Z4708,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z5572,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2942,(R Z6628 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z957,Z3882,Z957,Z957⟩,⟨Z1761,(R (R Z5201 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2512 113),Z5757,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3048,(R Z6842 u68 68),Z3048,Z3048⟩⟩,⟨⟨Z1148,(R (R Z4235 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1962,(R (R Z5273 u15 15) u79 79),Z1962,Z1962⟩,⟨Z2648,(R Z6040 u75 75),Z2648,Z2648⟩,⟨Z3296,(R Z7058 u75 75),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z247,Z3559,Z7544,Z247⟩,⟨Z1370,Z4506,Z1370,Z1370⟩,⟨Z2189,Z5405,Z2189,Z2189⟩,⟨Z2822,(R Z6503 u92 92),Z2822,Z2822⟩⟩,⟨⟨Z528,Z3771,(R Z7758 u64 64),Z528⟩,⟨(R u93 Z1533 93),(R (R Z4778 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),Z5612,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z2978,(R Z6688 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z988,Z4008,Z988,Z988⟩,⟨Z1821,(R (R Z5218 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z5815,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3083,(R (R Z6862 u64 64) u68 68),Z3083,Z3083⟩⟩,⟨⟨(R u88 Z1182 88),(R (R Z4252 u15 15) u79 79),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u39 Z1993 39),(R (R Z5297 u15 15) u79 79),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2671,Z6119,Z2671,Z2671⟩,⟨Z3315,Z7148,Z3315,Z3315⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z7165,(R u1 Z5 1)⟩,⟨(R u88 Z1229 88),Z4262,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z2001 39),(R (R Z5302 u15 15) u79 79),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2677,Z6148,Z2677,Z2677⟩⟩,⟨⟨(R u14 Z261 14),Z3581,(R Z7560 u64 64),(R u14 Z261 14)⟩,⟨(R Z1408 u92 92),Z4526,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2211 u44 44),Z5412,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2836 u103 103),(R Z6516 u92 92),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z538 u15 15),Z3795,Z7771,(R Z538 u15 15)⟩,⟨(R u29 Z1555 29),(R (R Z4783 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),Z5643,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z2987,Z6704,Z2987,Z2987⟩⟩,⟨⟨Z997,Z4024,Z997,Z997⟩,⟨Z1830,(R (R Z5223 u15 15) u79 79),Z1830,Z1830⟩,⟨(R u113 Z2549 113),Z5851,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u108 Z3092 108),(R Z6874 u68 68),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,(R Z7328 u75 75),(R u65 Z32 65)⟩,⟨(R u88 Z1245 88),Z4316,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2045,Z5322,Z2045,Z2045⟩,⟨Z2747,(R Z6224 u74 74),Z2747,Z2747⟩⟩,⟨⟨(R Z299 u78 78),Z3632,Z7618,(R Z299 u78 78)⟩,⟨(R Z1437 u12 12),Z4583,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 Z2279 108),Z5479,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u88 Z2870 88),Z6556,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3840,(R Z7811 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4827,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5679,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3005,(R (R Z6766 u68 68) u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4197 u15 15) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u108 Z1858 108),(R (R Z5242 u15 15) u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2587 49),(R Z5960 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3195,(R (R Z6916 u64 64) u74 74),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3451,(R Z7371 u75 75),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1287 93),Z4356,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2079 u103 103),Z5357,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2775,Z6352,Z2775,Z2775⟩⟩,⟨⟨Z357,Z3680,(R Z7706 u92 92),Z357⟩,⟨(R u93 Z1488 93),Z4656,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5537,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u88 Z2886 88),(R Z6598 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z927,Z3866,Z927,Z927⟩,⟨Z1712,Z4872,Z1712,Z1712⟩,⟨(R u49 Z2494 49),Z5738,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3033,(R Z6813 u68 68),Z3033,Z3033⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4216 u15 15) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,(R (R Z5261 u15 15) u79 79),Z1943,Z1943⟩,⟨Z2628,(R Z6006 u68 68),Z2628,Z2628⟩,⟨Z3254,Z7007,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z160,Z3506,(R (R Z7521 u64 64) u92 92),Z160⟩,⟨Z1351,Z4432,Z1351,Z1351⟩,⟨Z2145,Z5383,Z2145,Z2145⟩,⟨(R u39 Z2795 39),Z6428,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3756,Z7735,(R u88 (R u80 Z399 80) 88)⟩,⟨(R u29 Z1504 29),Z4722,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z5579,Z2329,Z2329⟩,⟨Z2952,Z6664,Z2952,Z2952⟩⟩,⟨⟨Z967,Z3946,Z967,Z967⟩,⟨(R u39 Z1782 39),(R (R Z5206 u15 15) u79 79),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2517 113),Z5797,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3054,(R (R Z6847 u64 64) u68 68),Z3054,Z3054⟩⟩,⟨⟨Z1167,(R (R Z4241 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1969,(R (R Z5279 u15 15) u79 79),Z1969,Z1969⟩,⟨Z2653,Z6068,Z2653,Z2653⟩,⟨Z3301,Z7089,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R (R Z7214 u64 64) u74 74),(R u1 Z18 1)⟩,⟨(R u88 Z1233 88),Z4276,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u39 Z2032 39),(R (R Z5306 u15 15) u79 79),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2682 49),(R Z6168 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3589,(R Z7583 u92 92),(R u14 Z265 14)⟩,⟨(R Z1412 u75 75),Z4538,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 Z2223 108),Z5426,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2840,(R Z6528 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3810,(R Z7775 u64 64),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1568 29),Z4789,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5657,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z2991,(R Z6718 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z1004,Z4036,Z1004,Z1004⟩,⟨(R Z1839 u44 44),(R (R Z5228 u15 15) u79 79),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2553 113),Z5857,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6880 u64 64) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3392,(R (R Z7344 u75 75) u92 92),(R u1 Z37 1)⟩,⟨(R u88 Z1250 88),Z4324,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2049,Z5330,Z2049,Z2049⟩,⟨Z2752,(R (R Z6252 u75 75) u92 92),Z2752,Z2752⟩⟩,⟨⟨(R u39 Z316 39),Z3639,(R Z7626 u64 64),(R u39 Z316 39)⟩,⟨(R u29 Z1469 29),Z4596,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5498,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2874,(R Z6566 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3849,(R Z7817 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z4838,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5694,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3012,(R (R Z6773 u68 68) u75 75),Z3012,Z3012⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4202 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5246 u15 15) u79 79),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2591 49),(R Z5976 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3208,Z6955,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3456,(R (R Z7387 u64 64) u75 75),(R u1 Z91 1)⟩,⟨Z1307,Z4366,Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z5361,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,Z6380,Z2779,Z2779⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3708,(R Z7710 u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),Z4682,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z5549,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u49 Z2902 49),Z6608,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z932,Z3875,Z932,Z932⟩,⟨Z1737,(R (R Z5193 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z5744,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3038,(R (R Z6831 u68 68) u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z4226 u15 15) u79 79),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1951,(R (R Z5265 u15 15) u79 79),Z1951,Z1951⟩,⟨Z2639,(R Z6014 u68 68),Z2639,Z2639⟩,⟨Z3261,(R Z7015 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3528,Z7531,(R Z165 u12 12)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4450,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R Z2158 u44 44),Z5387,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u39 Z2803 39),Z6440,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3761,Z7742,(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4770 u15 15) u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5595,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2961,Z6674,Z2961,Z2961⟩⟩,⟨⟨Z979,Z3988,Z979,Z979⟩,⟨(R Z1812 u103 103),(R (R Z5210 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),Z5806,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6854 u68 68),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z4245 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,(R (R Z5283 u15 15) u79 79),Z1974,Z1974⟩,⟨Z2661,Z6082,Z2661,Z2661⟩,⟨Z3305,(R Z7120 u92 92),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R Z7311 u75 75),(R u65 Z22 65)⟩,⟨(R u88 Z1237 88),Z4294,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u39 Z2036 39),(R (R Z5310 u15 15) u79 79),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u113 Z2720 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,Z3613,Z7597,Z283⟩,⟨Z1418,Z4552,Z1418,Z1418⟩,⟨(R u108 Z2271 108),Z5449,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2852,Z6535,Z2852,Z2852⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3823,Z7789,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1590 93),Z4796,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5666,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z2995,(R (R Z6730 u64 64) u68 68),Z2995,Z2995⟩⟩,⟨⟨(R Z1015 u24 24),Z4044,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1845,(R (R Z5232 u15 15) u79 79),Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z5865,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6888,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R Z7356 u75 75),(R u1 Z41 1)⟩,⟨Z1254,Z4332,Z1254,Z1254⟩,⟨Z2069,Z5342,Z2069,Z2069⟩,⟨Z2759,(R Z6272 u75 75),Z2759,Z2759⟩⟩,⟨⟨(R Z347 u79 79),Z3647,(R Z7689 u92 92),(R Z347 u79 79)⟩,⟨(R u29 Z1474 29),Z4606,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5502,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2878,Z6572,Z2878,Z2878⟩⟩,⟨⟨Z904,Z3856,(R Z7841 u64 64),Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4856,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5702,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3021,(R Z6798 u68 68),Z3021,Z3021⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z4207 u15 15) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),(R (R Z5252 u15 15) u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2605 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R Z3233 u64 64),Z6963,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,Z7495,(R u1 Z102 1)⟩,⟨Z1323,Z4383,Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z5373,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2783,(R Z6398 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u88 Z382 88),Z3719,(R (R Z7722 u64 64) u92 92),(R u88 Z382 88)⟩,⟨(R u93 Z1496 93),Z4700,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z5556,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u113 Z2928 113),Z6620,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z941,Z3879,Z941,Z941⟩,⟨Z1756,(R (R Z5197 u15 15) u79 79),Z1756,Z1756⟩,⟨(R u113 Z2509 113),Z5754,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3045,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u88 Z1137 88),(R (R Z4232 u15 15) u79 79),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1957,(R (R Z5270 u15 15) u79 79),Z1957,Z1957⟩,⟨Z2645,(R (R Z6026 u64 64) u68 68),Z2645,Z2645⟩,⟨Z3293,(R Z7035 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3538,Z7541,(R u1 Z201 1)⟩,⟨Z1362,Z4490,Z1362,Z1362⟩,⟨(R u108 Z2174 108),Z5399,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2817,(R Z6496 u92 92),Z2817,Z2817⟩⟩,⟨⟨(R u14 Z477 14),Z3765,(R Z7747 u64 64),(R u14 Z477 14)⟩,⟨(R u93 Z1528 93),(R (R Z4774 u15 15) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z5604,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2970,Z6683,Z2970,Z2970⟩⟩,⟨⟨Z984,Z3996,Z984,Z984⟩,⟨(R Z1817 u103 103),(R (R Z5215 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z5810,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3079,(R Z6859 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R u88 Z1179 88),(R (R Z4249 u15 15) u79 79),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u39 Z1984 39),(R (R Z5294 u15 15) u79 79),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2667,(R Z6098 u64 64),Z2667,Z2667⟩,⟨Z3312,(R Z7136 u64 64),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3341,(R Z7323 u75 75),(R u65 Z26 65)⟩,⟨(R u88 Z1241 88),Z4304,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u39 Z2040 39),Z5317,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2738,(R Z6212 u74 74),Z2738,Z2738⟩⟩,⟨⟨(R Z295 u78 78),Z3617,Z7608,(R Z295 u78 78)⟩,⟨Z1426,Z4568,Z1426,Z1426⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5464,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6546,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z823 80),Z3830,Z7806,(R u80 Z823 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4803,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5670,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z2999,(R Z6742 u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u88 Z1028 88),(R (R Z4190 u15 15) u79 79),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1850,(R (R Z5237 u15 15) u79 79),Z1850,Z1850⟩,⟨(R u49 Z2577 49),Z5872,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3180 u64 64),Z6898,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3424,(R Z7366 u75 75),(R u1 Z45 1)⟩,⟨(R u29 Z1273 29),Z4348,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2073,Z5348,Z2073,Z2073⟩,⟨Z2769,(R Z6284 u75 75),Z2769,Z2769⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3672,(R Z7697 u92 92),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1484 93),Z4616,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2300 45),Z5521,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u88 Z2882 88),Z6584,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z920,Z3860,(R Z7847 u64 64),Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4864,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5710,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3029,(R (R Z6807 u68 68) u92 92),Z3029,Z3029⟩⟩,⟨⟨Z1105,(R (R Z4211 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1934,(R (R Z5256 u15 15) u79 79),Z1934,Z1934⟩,⟨(R u113 Z2615 113),(R Z5996 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3242,(R Z6986 u92 92),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z7514 u92 92),(R u65 Z127 65)⟩,⟨Z1330,Z4406,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z5378,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z6412,Z2787,Z2787⟩⟩,⟨⟨(R u88 Z389 88),Z3737,(R (R Z7729 u64 64) u92 92),(R u88 Z389 88)⟩,⟨Z1500,Z4712,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z5573,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2946,Z6654,Z2946,Z2946⟩⟩,⟨⟨Z958,Z3884,Z958,Z958⟩,⟨Z1762,(R (R Z5202 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2513 113),Z5759,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3049,(R Z6843 u68 68),Z3049,Z3049⟩⟩,⟨⟨Z1160,(R (R Z4236 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1963,(R (R Z5274 u15 15) u79 79),Z1963,Z1963⟩,⟨Z2649,Z6052,Z2649,Z2649⟩,⟨Z3297,(R Z7059 u75 75),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u14 Z249 14),Z3564,(R Z7545 u64 64),(R u14 Z249 14)⟩,⟨Z1380,Z4508,Z1380,Z1380⟩,⟨Z2205,Z5408,Z2205,Z2205⟩,⟨Z2828,(R Z6504 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z532,Z3773,Z7761,Z532⟩,⟨(R u93 Z1535 93),(R (R Z4779 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z5615,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z2979,Z6692,Z2979,Z2979⟩⟩,⟨⟨Z989,Z4011,Z989,Z989⟩,⟨Z1822,(R (R Z5219 u15 15) u79 79),Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z5843,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u108 Z3084 108),(R Z6869 u68 68),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R u88 Z1184 88),Z4253,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1994 39),(R (R Z5298 u15 15) u79 79),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨Z2673,Z6120,Z2673,Z2673⟩,⟨Z3316,Z7149,Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3323,(R Z7169 u64 64),(R u1 Z10 1)⟩,⟨(R u88 Z1230 88),Z4266,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u39 Z2002 39),(R (R Z5303 u15 15) u79 79),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2678,Z6150,Z2678,Z2678⟩⟩,⟨⟨(R u14 Z262 14),Z3582,(R Z7563 u64 64),(R u14 Z262 14)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4528,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R Z2212 u44 44),Z5414,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2837 u103 103),(R Z6518 u92 92),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3797,Z7772,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z4784,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2381 u78 78),Z5644,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z2988,(R Z6708 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z998,Z4030,Z998,Z998⟩,⟨Z1831,(R (R Z5224 u15 15) u79 79),Z1831,Z1831⟩,⟨(R u113 Z2550 113),Z5853,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u108 Z3095 108),(R Z6875 u68 68),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R Z7329 u75 75),(R u65 Z34 65)⟩,⟨(R u88 Z1246 88),Z4318,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2046,Z5324,Z2046,Z2046⟩,⟨Z2748,(R Z6228 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z300,Z3633,(R Z7622 u64 64),Z300⟩,⟨(R Z1438 u12 12),Z4584,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u108 Z2280 108),Z5489,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2871,Z6558,Z2871,Z2871⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3842,Z7813,(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4828,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5688,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3006,(R (R Z6769 u68 68) u75 75),Z3006,Z3006⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4198 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z1861 108),(R (R Z5243 u15 15) u79 79),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u49 Z2588 49),(R (R Z5964 u68 68) u74 74),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3205,Z6946,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z88,Z3452,(R Z7374 u75 75),Z88⟩,⟨(R u93 Z1292 93),Z4360,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2080 u103 103),Z5358,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2776,(R Z6358 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z360,Z3684,(R Z7707 u92 92),Z360⟩,⟨(R u93 Z1489 93),Z4660,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z5541,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2887,(R Z6599 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z928,Z3868,Z928,Z928⟩,⟨Z1723,Z4874,Z1723,Z1723⟩,⟨(R u49 Z2497 49),Z5740,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3034,(R (R Z6817 u64 64) u68 68),Z3034,Z3034⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4218 u15 15) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1945,(R (R Z5262 u15 15) u79 79),Z1945,Z1945⟩,⟨Z2633,(R Z6008 u68 68),Z2633,Z2633⟩,⟨Z3258,(R Z7008 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3512,Z7522,(R Z162 u12 12)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4436,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨Z2146,Z5384,Z2146,Z2146⟩,⟨Z2796,Z6430,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z408 1),Z3758,Z7738,(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),Z4724,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z5580,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2953,Z6668,Z2953,Z2953⟩⟩,⟨⟨Z970,(R (R Z3982 u15 15) u79 79),Z970,Z970⟩,⟨(R u39 Z1783 39),(R (R Z5207 u15 15) u79 79),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2518 113),Z5798,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3056,(R Z6848 u68 68),Z3056,Z3056⟩⟩,⟨⟨(R Z1169 u24 24),(R (R Z4242 u15 15) u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1971,(R (R Z5280 u15 15) u79 79),Z1971,Z1971⟩,⟨Z2654,Z6070,Z2654,Z2654⟩,⟨Z3302,Z7093,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R (R Z7242 u74 74) u92 92),(R u65 Z19 65)⟩,⟨(R u88 Z1234 88),Z4277,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u39 Z2033 39),(R (R Z5307 u15 15) u79 79),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u113 Z2708 113),(R (R Z6172 u74 74) u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3591,(R (R Z7587 u64 64) u92 92),(R u14 Z267 14)⟩,⟨Z1414,Z4542,Z1414,Z1414⟩,⟨(R Z2241 u75 75),Z5438,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2841,(R (R Z6530 u64 64) u92 92),Z2841,Z2841⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3811,Z7784,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1580 93),Z4790,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2385 45),Z5658,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z2992,(R (R Z6720 u68 68) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z1005,Z4039,Z1005,Z1005⟩,⟨(R Z1840 u44 44),(R (R Z5229 u15 15) u79 79),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2554 113),Z5859,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6882 u64 64) u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3393,(R (R Z7345 u75 75) u92 92),(R u1 Z38 1)⟩,⟨(R u88 Z1251 88),Z4326,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2050,Z5333,Z2050,Z2050⟩,⟨Z2754,(R Z6256 u75 75),Z2754,Z2754⟩⟩,⟨⟨(R u39 Z319 39),Z3641,(R Z7629 u64 64),(R u39 Z319 39)⟩,⟨(R u29 Z1470 29),Z4600,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5499,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u88 Z2875 88),(R Z6567 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3850,Z7833,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u88 Z1647 88),Z4846,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u80 Z2470 80),Z5696,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3016,(R (R Z6774 u68 68) u75 75),Z3016,Z3016⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4203 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5247 u15 15) u79 79),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2602 113),(R Z5978 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3209,(R Z6958 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,(R Z7390 u75 75),(R u1 Z92 1)⟩,⟨Z1315,Z4368,Z1315,Z1315⟩,⟨(R u45 Z2089 45),Z5362,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2780,Z6382,Z2780,Z2780⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3710,(R (R Z7711 u64 64) u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),Z4688,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z5552,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2916,Z6610,Z2916,Z2916⟩⟩,⟨⟨Z933,Z3876,Z933,Z933⟩,⟨Z1749,(R (R Z5194 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z5745,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3042,(R (R Z6833 u68 68) u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z4227 u15 15) u79 79),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1953,(R (R Z5266 u15 15) u79 79),Z1953,Z1953⟩,⟨Z2640,(R Z6016 u68 68),Z2640,Z2640⟩,⟨Z3263,(R Z7026 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3531,Z7533,(R Z166 u12 12)⟩,⟨(R Z1358 u74 74),Z4452,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2159 u44 44),Z5388,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u39 Z2807 39),Z6444,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u14 Z465 14),Z3762,Z7743,(R u14 Z465 14)⟩,⟨(R u29 Z1509 29),(R (R Z4771 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z5597,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2962,Z6676,Z2962,Z2962⟩⟩,⟨⟨Z980,Z3991,Z980,Z980⟩,⟨(R Z1813 u103 103),(R (R Z5211 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,Z5807,Z2522,Z2522⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6855 u64 64) u68 68),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R Z1173 u24 24),(R (R Z4246 u15 15) u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,(R (R Z5284 u15 15) u79 79),Z1975,Z1975⟩,⟨Z2662,Z6084,Z2662,Z2662⟩,⟨Z3306,(R Z7122 u92 92),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R Z7312 u75 75),(R u65 Z23 65)⟩,⟨(R u88 Z1238 88),Z4296,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u39 Z2037 39),(R (R Z5311 u15 15) u79 79),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2731,(R Z6196 u74 74),Z2731,Z2731⟩⟩,⟨⟨Z289,Z3614,Z7599,Z289⟩,⟨Z1420,Z4556,Z1420,Z1420⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5451,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z2861 u64 64),Z6536,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z3826,(R Z7790 u64 64),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1592 93),Z4797,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2409 109),Z5667,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z2996,(R Z6734 u68 68),Z2996,Z2996⟩⟩,⟨⟨(R u88 Z1016 88),Z4046,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u108 Z1846 108),(R (R Z5233 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2558 113),Z5866,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6890 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R Z7362 u75 75),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z4334,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2070,Z5343,Z2070,Z2070⟩,⟨Z2762,(R Z6274 u75 75),Z2762,Z2762⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3649,(R Z7691 u92 92),(R (R Z348 u79 79) u103 103)⟩,⟨(R u29 Z1476 29),Z4608,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2289 108),Z5507,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u88 Z2879 88),Z6578,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z906,Z3857,(R Z7842 u64 64),Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4857,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),Z5704,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3023,(R Z6800 u68 68),Z3023,Z3023⟩⟩,⟨⟨Z1091,(R (R Z4208 u15 15) u79 79),Z1091,Z1091⟩,⟨(R u109 Z1917 109),(R (R Z5253 u15 15) u79 79),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2612 113),(R Z5990 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R Z3234 u64 64),Z6967,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,Z7496,(R u1 Z103 1)⟩,⟨Z1327,Z4388,Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z5375,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2784,(R Z6400 u64 64),Z2784,Z2784⟩⟩,⟨⟨Z383,Z3722,(R Z7724 u92 92),Z383⟩,⟨(R u93 Z1497 93),Z4702,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z5567,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u113 Z2933 113),Z6624,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z953,Z3880,Z953,Z953⟩,⟨Z1759,(R (R Z5198 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u113 Z2510 113),Z5755,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3046,(R Z6839 u68 68),Z3046,Z3046⟩⟩,⟨⟨Z1140,(R (R Z4233 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1960,(R (R Z5271 u15 15) u79 79),Z1960,Z1960⟩,⟨Z2646,(R (R Z6028 u64 64) u68 68),Z2646,Z2646⟩,⟨Z3294,(R Z7054 u75 75),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3540,Z7542,(R u65 Z221 65)⟩,⟨Z1368,Z4496,Z1368,Z1368⟩,⟨(R u108 Z2176 108),Z5401,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2818,(R Z6500 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u14 Z478 14),Z3767,Z7754,(R u14 Z478 14)⟩,⟨(R u93 Z1530 93),(R (R Z4775 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5608,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z2973,Z6684,Z2973,Z2973⟩⟩,⟨⟨Z985,Z4000,Z985,Z985⟩,⟨Z1818,(R (R Z5216 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z5811,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3080,(R Z6860 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u88 Z1180 88),(R (R Z4250 u15 15) u79 79),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z1987 39),(R (R Z5295 u15 15) u79 79),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2669,(R Z6100 u64 64),Z2669,Z2669⟩,⟨Z3313,Z7137,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R Z7324 u75 75),(R u65 Z27 65)⟩,⟨(R u88 Z1242 88),Z4308,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2041,Z5318,Z2041,Z2041⟩,⟨Z2742,(R Z6214 u74 74),Z2742,Z2742⟩⟩,⟨⟨Z296,Z3618,Z7609,Z296⟩,⟨Z1428,Z4575,Z1428,Z1428⟩,⟨(R u108 Z2276 108),Z5468,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6548,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z3831,(R Z7807 u64 64),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4819,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2435,Z5671,Z2435,Z2435⟩,⟨Z3000,(R Z6743 u68 68),Z3000,Z3000⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z4193 u15 15) u79 79),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u108 Z1852 108),(R (R Z5238 u15 15) u79 79),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2578 49),Z5935,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3181 u64 64),(R Z6900 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3427,(R Z7367 u75 75),(R u65 Z67 65)⟩,⟨Z1278,Z4350,Z1278,Z1278⟩,⟨Z2075,Z5353,Z2075,Z2075⟩,⟨Z2771,(R Z6288 u75 75),Z2771,Z2771⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3675,(R Z7699 u92 92),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1485 93),Z4620,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2302 45),Z5522,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2883,Z6588,Z2883,Z2883⟩⟩,⟨⟨Z923,Z3861,(R Z7848 u64 64),Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4865,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),Z5712,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3030,(R Z6809 u68 68),Z3030,Z3030⟩⟩,⟨⟨Z1112,(R (R Z4212 u15 15) u79 79),Z1112,Z1112⟩,⟨Z1936,(R (R Z5257 u15 15) u79 79),Z1936,Z1936⟩,⟨(R u113 Z2616 113),(R Z5998 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3243,(R (R Z6991 u64 64) u92 92),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,(R Z7516 u92 92),(R u65 Z130 65)⟩,⟨Z1332,Z4412,Z1332,Z1332⟩,⟨(R u109 Z2128 109),Z5379,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2789,Z6416,Z2789,Z2789⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3738,(R (R Z7731 u64 64) u92 92),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u29 Z1501 29),Z4714,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z5576,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2947,Z6656,Z2947,Z2947⟩⟩,⟨⟨Z959,Z3885,Z959,Z959⟩,⟨Z1763,(R (R Z5203 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u113 Z2514 113),Z5779,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3050,(R Z6844 u68 68),Z3050,Z3050⟩⟩,⟨⟨Z1161,(R (R Z4238 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1966,(R (R Z5275 u15 15) u79 79),Z1966,Z1966⟩,⟨Z2650,(R Z6060 u92 92),Z2650,Z2650⟩,⟨Z3298,(R Z7060 u75 75),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3566,Z7552,(R u14 Z255 14)⟩,⟨Z1382,Z4514,Z1382,Z1382⟩,⟨Z2208,Z5409,Z2208,Z2208⟩,⟨Z2831,(R Z6510 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z3774,(R Z7765 u64 64),(R (R Z533 u12 12) u15 15)⟩,⟨(R Z1552 u78 78),(R (R Z4780 u15 15) u79 79),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2358 109),Z5616,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z2983,Z6696,Z2983,Z2983⟩⟩,⟨⟨Z991,Z4012,Z991,Z991⟩,⟨Z1824,(R (R Z5220 u15 15) u79 79),Z1824,Z1824⟩,⟨(R u49 Z2530 49),Z5844,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u108 Z3086 108),(R Z6871 u68 68),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z1193,Z4254,Z1193,Z1193⟩,⟨(R u39 Z1996 39),(R (R Z5299 u15 15) u79 79),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2674,(R Z6126 u92 92),Z2674,Z2674⟩,⟨Z3317,Z7150,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3324,(R (R Z7204 u74 74) u92 92),(R u1 Z11 1)⟩,⟨(R u88 Z1231 88),Z4270,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2030,(R (R Z5304 u15 15) u79 79),Z2030,Z2030⟩,⟨Z2679,Z6152,Z2679,Z2679⟩⟩,⟨⟨Z263,Z3585,(R Z7580 u92 92),Z263⟩,⟨(R (R Z1410 u75 75) u92 92),Z4530,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 Z2217 108),Z5415,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2838 u103 103),(R Z6520 u92 92),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3799,Z7773,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z4786,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z5645,Z2382,Z2382⟩,⟨Z2989,(R Z6712 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z999,Z4032,Z999,Z999⟩,⟨Z1834,(R (R Z5225 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z5854,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3100 u92 92),(R Z6876 u68 68),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R Z7330 u75 75),Z35⟩,⟨(R u88 Z1247 88),Z4320,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2047,Z5325,Z2047,Z2047⟩,⟨Z2749,(R (R Z6232 u64 64) u74 74),Z2749,Z2749⟩⟩,⟨⟨(R u39 Z307 39),Z3635,Z7623,(R u39 Z307 39)⟩,⟨(R Z1439 u12 12),Z4587,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5494,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2872,Z6560,Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3845,(R Z7814 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z4834,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5690,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3009,(R (R Z6770 u68 68) u75 75),Z3009,Z3009⟩⟩,⟨⟨Z1065,(R (R Z4200 u15 15) u79 79),Z1065,Z1065⟩,⟨(R Z1867 u68 68),(R (R Z5244 u15 15) u79 79),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u49 Z2589 49),(R (R Z5968 u68 68) u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3206,Z6950,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3454,(R Z7375 u75 75),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),Z4362,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2081 u103 103),Z5359,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2777,(R Z6360 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z366,Z3697,(R Z7708 u92 92),Z366⟩,⟨(R u93 Z1490 93),Z4668,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z5546,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2893,(R Z6600 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z930,Z3873,Z930,Z930⟩,⟨Z1735,Z4888,Z1735,Z1735⟩,⟨(R u49 Z2500 49),Z5742,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3035,(R (R Z6829 u68 68) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4219 u15 15) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,(R (R Z5263 u15 15) u79 79),Z1946,Z1946⟩,⟨Z2635,(R Z6010 u68 68),Z2635,Z2635⟩,⟨Z3259,Z7013,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3517,Z7523,(R Z163 u12 12)⟩,⟨(R Z1355 u92 92),Z4444,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2156,Z5385,Z2156,Z2156⟩,⟨(R u39 Z2797 39),Z6432,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,Z7739,(R u1 Z414 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z4768 u15 15) u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2331 45),Z5592,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2958,(R Z6670 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z971,(R (R Z3983 u15 15) u79 79),Z971,Z971⟩,⟨(R u39 Z1784 39),(R (R Z5208 u15 15) u79 79),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2519 113),Z5802,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3061,(R Z6850 u68 68),Z3061,Z3061⟩⟩,⟨⟨(R Z1170 u24 24),(R (R Z4243 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1972,(R (R Z5281 u15 15) u79 79),Z1972,Z1972⟩,⟨Z2659,Z6072,Z2659,Z2659⟩,⟨Z3303,Z7099,Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R (R Z7271 u64 64) u74 74),(R u65 Z20 65)⟩,⟨(R u88 Z1235 88),Z4280,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u39 Z2034 39),(R (R Z5308 u15 15) u79 79),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2713 113),(R Z6180 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z270,Z3595,Z7589,Z270⟩,⟨Z1415,Z4548,Z1415,Z1415⟩,⟨(R u108 Z2269 108),Z5441,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2843,(R (R Z6532 u64 64) u92 92),Z2843,Z2843⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3813,Z7785,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1581 93),Z4792,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5660,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z2993,(R Z6725 u68 68),Z2993,Z2993⟩⟩,⟨⟨Z1009,Z4040,Z1009,Z1009⟩,⟨(R Z1843 u44 44),(R (R Z5230 u15 15) u79 79),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2555 113),Z5863,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6883 u64 64) u68 68),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R Z7353 u75 75),(R u1 Z39 1)⟩,⟨(R u88 Z1252 88),Z4328,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2067,Z5335,Z2067,Z2067⟩,⟨Z2755,(R Z6260 u75 75),Z2755,Z2755⟩⟩,⟨⟨Z329,Z3642,(R Z7632 u64 64),Z329⟩,⟨(R u29 Z1472 29),Z4602,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5500,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u88 Z2876 88),(R Z6568 u64 64),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z883,Z3854,Z7835,Z883⟩,⟨(R u88 (R u80 Z1652 80) 88),Z4848,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u108 Z2472 108),Z5699,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3018,(R Z6793 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4204 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5248 u15 15) u79 79),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2603 113),(R Z5980 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3211,(R Z6960 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,(R Z7490 u92 92),(R u1 Z99 1)⟩,⟨Z1321,Z4376,Z1321,Z1321⟩,⟨(R u45 Z2096 45),Z5363,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2781,Z6388,Z2781,Z2781⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3715,(R Z7718 u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),Z4694,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),Z5554,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u113 Z2921 113),Z6612,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z934,Z3877,Z934,Z934⟩,⟨Z1751,(R (R Z5195 u15 15) u79 79),Z1751,Z1751⟩,⟨(R u113 Z2507 113),Z5746,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3043,(R (R Z6834 u68 68) u92 92),Z3043,Z3043⟩⟩,⟨⟨(R u88 Z1133 88),(R (R Z4228 u15 15) u79 79),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1954,(R (R Z5267 u15 15) u79 79),Z1954,Z1954⟩,⟨Z2642,(R Z6020 u68 68),Z2642,Z2642⟩,⟨Z3291,Z7029,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3533,(R Z7538 u64 64),(R Z167 u12 12)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4458,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 Z2165 108),Z5389,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2809,(R Z6446 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u14 Z466 14),Z3763,Z7745,(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z4772 u15 15) u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2335 45),Z5598,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2963,Z6680,Z2963,Z2963⟩⟩,⟨⟨Z982,Z3992,Z982,Z982⟩,⟨(R Z1814 u103 103),(R (R Z5212 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2523 49),Z5808,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6857 u68 68),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u88 Z1175 88),(R (R Z4247 u15 15) u79 79),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1976,(R (R Z5292 u15 15) u79 79),Z1976,Z1976⟩,⟨Z2663,Z6088,Z2663,Z2663⟩,⟨Z3308,(R (R Z7127 u64 64) u92 92),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z7321 u75 75) u92 92),(R u65 Z24 65)⟩,⟨(R u88 Z1239 88),Z4298,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u39 Z2038 39),(R (R Z5312 u15 15) u79 79),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2734,(R Z6200 u74 74),Z2734,Z2734⟩⟩,⟨⟨Z292,Z3615,(R Z7604 u64 64),Z292⟩,⟨Z1422,Z4563,Z1422,Z1422⟩,⟨(R u108 Z2273 108),Z5453,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6538,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z3827,(R Z7796 u64 64),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1594 93),Z4798,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z5668,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z2997,(R (R Z6737 u68 68) u92 92),Z2997,Z2997⟩⟩,⟨⟨Z1019,Z4047,Z1019,Z1019⟩,⟨Z1847,(R (R Z5234 u15 15) u79 79),Z1847,Z1847⟩,⟨Z2575,Z5867,Z2575,Z2575⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6892,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,(R Z7364 u75 75),(R u1 Z43 1)⟩,⟨(R u29 Z1261 29),Z4336,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2071,Z5345,Z2071,Z2071⟩,⟨Z2763,(R Z6276 u75 75),Z2763,Z2763⟩⟩,⟨⟨(R Z349 u103 103),Z3651,(R Z7694 u92 92),(R Z349 u103 103)⟩,⟨(R u29 Z1477 29),Z4612,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z5511,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2880,Z6580,Z2880,Z2880⟩⟩,⟨⟨Z907,Z3858,Z7844,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4859,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2478 108),Z5705,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3025,(R Z6801 u68 68),Z3025,Z3025⟩⟩,⟨⟨Z1095,(R (R Z4209 u15 15) u79 79),Z1095,Z1095⟩,⟨(R Z1920 u103 103),(R (R Z5254 u15 15) u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),(R Z5992 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R Z3235 u64 64),(R Z6970 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R Z7500 u64 64),(R u1 Z104 1)⟩,⟨Z1328,Z4393,Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z5376,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2785,(R Z6406 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3733,(R Z7725 u92 92),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1498 93),Z4706,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z5568,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u113 Z2934 113),(R Z6626 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z954,Z3881,Z954,Z954⟩,⟨Z1760,(R (R Z5199 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2511 113),Z5756,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3047,(R Z6840 u68 68),Z3047,Z3047⟩⟩,⟨⟨Z1146,(R (R Z4234 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1961,(R (R Z5272 u15 15) u79 79),Z1961,Z1961⟩,⟨Z2647,(R Z6036 u74 74),Z2647,Z2647⟩,⟨Z3295,(R Z7055 u75 75),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z244,Z3542,Z7543,Z244⟩,⟨Z1369,Z4502,Z1369,Z1369⟩,⟨(R Z2187 u74 74),Z5403,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2820,(R Z6502 u92 92),Z2820,Z2820⟩⟩,⟨⟨(R Z483 u12 12),Z3769,Z7757,(R Z483 u12 12)⟩,⟨(R u93 Z1531 93),(R (R Z4777 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5611,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2976,(R Z6686 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z986,Z4004,Z986,Z986⟩,⟨Z1819,(R (R Z5217 u15 15) u79 79),Z1819,Z1819⟩,⟨(R u49 Z2527 49),Z5812,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u108 Z3081 108),(R Z6861 u68 68),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u88 Z1181 88),(R (R Z4251 u15 15) u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z1989 39),(R (R Z5296 u15 15) u79 79),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2670,(R Z6108 u75 75),Z2670,Z2670⟩,⟨Z3314,Z7147,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,(R Z7326 u75 75),(R u65 Z29 65)⟩,⟨(R u88 Z1243 88),Z4311,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2043,Z5320,Z2043,Z2043⟩,⟨Z2743,(R Z6216 u74 74),Z2743,Z2743⟩⟩,⟨⟨(R Z297 u78 78),Z3619,Z7610,(R Z297 u78 78)⟩,⟨Z1431,Z4576,Z1431,Z1431⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5475,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6550,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3832,Z7809,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4823,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5675,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3002,(R Z6745 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4194 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1855 108),(R (R Z5240 u15 15) u79 79),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2579 49),(R Z5956 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3182 u64 64),(R (R Z6906 u74 74) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3428,(R Z7368 u75 75),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),Z4352,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2077 u103 103),Z5354,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2772,(R (R Z6292 u64 64) u75 75),Z2772,Z2772⟩⟩,⟨⟨Z353,Z3677,(R Z7703 u92 92),Z353⟩,⟨(R u93 Z1486 93),Z4652,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2303 45),Z5527,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u88 Z2884 88),Z6592,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z924,Z3863,(R Z7851 u64 64),Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4866,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2492 49),Z5720,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3031,(R Z6810 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z1114,(R (R Z4214 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1937,(R (R Z5258 u15 15) u79 79),Z1937,Z1937⟩,⟨(R u113 Z2617 113),(R Z5999 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3245,Z6993,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z147,Z3503,(R Z7517 u92 92),Z147⟩,⟨Z1333,Z4422,Z1333,Z1333⟩,⟨Z2133,Z5380,Z2133,Z2133⟩,⟨(R u39 Z2793 39),Z6420,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R u80 Z394 80),Z3739,(R (R Z7732 u64 64) u92 92),(R u80 Z394 80)⟩,⟨(R u29 Z1502 29),Z4716,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z5577,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2949,Z6658,Z2949,Z2949⟩⟩,⟨⟨Z960,Z3886,Z960,Z960⟩,⟨Z1765,(R (R Z5204 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z5780,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3051,(R Z6845 u68 68),Z3051,Z3051⟩⟩,⟨⟨Z1165,(R (R Z4239 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1967,(R (R Z5276 u15 15) u79 79),Z1967,Z1967⟩,⟨Z2651,Z6062,Z2651,Z2651⟩,⟨Z3299,(R Z7084 u92 92),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3570,(R Z7556 u64 64),(R u14 Z256 14)⟩,⟨Z1401,Z4518,Z1401,Z1401⟩,⟨Z2209,Z5410,Z2209,Z2209⟩,⟨(R Z2834 u103 103),(R Z6512 u92 92),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z536 u12 12),Z3793,(R Z7767 u64 64),(R Z536 u12 12)⟩,⟨Z1553,(R (R Z4781 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u109 Z2360 109),Z5620,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z2984,(R Z6698 u64 64),Z2984,Z2984⟩⟩,⟨⟨Z992,Z4016,Z992,Z992⟩,⟨Z1825,(R (R Z5221 u15 15) u79 79),Z1825,Z1825⟩,⟨(R u49 Z2531 49),Z5845,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3089,(R Z6872 u68 68),Z3089,Z3089⟩⟩,⟨⟨Z1200,Z4258,Z1200,Z1200⟩,⟨(R u39 Z1998 39),(R (R Z5300 u15 15) u79 79),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2675,Z6132,Z2675,Z2675⟩,⟨Z3318,(R Z7151 u64 64),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31802 ok31802)
