import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s22323 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1144026463994478659) (lf 286725) (lf 286725)) (node (lf 499739) (lf 17181925384) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 891820483728162884) (lf 6510338135) (lf 6510338135)) (lf 141303956299961)) (node (node (lf 5704687637) (lf 12214599734) (lf 5704687637) (lf 5704687637)) (node (lf 125908377247941) (lf 1130537660177088582) (lf 125908377247941) (lf 125908377247941)) (lf 7986798631) (lf 3195139)) (node (node (lf 8486322024707362447522) (lf 9150503887250951602216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062970472097464516) (lf 1044953867785797640) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104127590605) (lf 3424597)) (node (node (lf 12282405043) (lf 1080976068271767616) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 747687703466000420) (lf 122609976533143) (lf 122609976533143)) (lf 136905641320629) (lf 13087719478))) (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (node (lf 2056371) (lf 17181925390) (lf 2056371) (lf 2056371)) (node (lf 827459) (lf 9076861042636729712710) (lf 827459) (lf 827459)) (lf 9187586568371679461560)) (node (node (lf 117657878806662) (lf 13422559304) (lf 117657878806662) (lf 117657878806662)) (node (lf 1035945575395639430) (lf 1130537662727225452) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 57731139051561) (lf 3244303)) (node (node (lf 128105521160357) (lf 810742497369554988) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223437) (lf 17181376524) (lf 6510223437) (lf 6510223437)) (lf 140203907735787) (lf 3195235)) (node (node (lf 103916265447589) (lf 9150539933640156676168) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769429) (lf 1071946878650286116) (lf 66526963769429) (lf 66526963769429)) (lf 9298262528114529304756) (lf 786467))) (node (node (node (lf 4764803079) (lf 11543511084) (lf 4764803079) (lf 4764803079)) (node (lf 4362592303) (lf 1130522264866586662) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 1153055660864077932) (lf 1925283) (lf 1925283)) (lf 9445872513900345131228)) (node (node (lf 1351843) (lf 138552693194836) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 90165322481672) (lf 48933166948361) (lf 48933166948361)) (lf 9150666052579048063144) (lf 3359023)) (node (node (lf 11068532865973856059404) (lf 810743596881182766) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933972254741) (lf 130854232637454) (lf 48933972254741) (lf 48933972254741)) (lf 1657386792662171752) (lf 3178869)) (node (node (lf 11437260579116744491030) (lf 8855401042256591503444) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778333) (lf 1062950678270148646) (lf 778333) (lf 778333)) (lf 136905775538359) (lf 900827139132686376))) (node (node (node (lf 1206988890263601156) (lf 139649654702126) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 581699) (lf 17181376539) (lf 581699) (lf 581699)) (lf 15638241445) (lf 9445881521099734106334)) (node (node (lf 8412526040113757855906) (lf 139654889193596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 134152767569928) (lf 1663051) (lf 1663051)) (lf 68727060930637) (lf 3522881)) (node (node (lf 16040452267) (lf 9150503893848021368884) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 9076861015148939018260) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986913395) (lf 3473789)) (node (node (lf 9076653869361651925142) (lf 16844423176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 140750643200068) (lf 2056395) (lf 2056395)) (lf 9150697582724241866934) (lf 131948912074816)))) (node (node (node (node (lf 1204357) (lf 1117009263874179139) (lf 1204357) (lf 1204357)) (node (lf 516123) (lf 16844980236) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 972885277557784644) (lf 8523604055) (lf 8523604055)) (lf 141303956283625)) (node (node (lf 14295408773) (lf 139650191573046) (lf 14295408773) (lf 14295408773)) (node (lf 8412670170696942895236) (lf 138004279394384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257863) (lf 3449251)) (node (node (lf 1384489) (lf 9150539916047970631720) (lf 1384489) (lf 1384489)) (node (lf 1062970472097464516) (lf 1071986461069115400) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9298240007368016167084) (lf 3359067)) (node (node (lf 16308953267) (lf 1080980466318344256) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 1153012775078117412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104933028053) (lf 1597504))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (node (lf 8389140541) (lf 1130533258775068692) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 140751984590928) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1040507)) (node (node (lf 1543675913) (lf 139651399532616) (lf 1543675913) (lf 1543675913)) (node (lf 57729259987013) (lf 140754334629998) (lf 57729259987013) (lf 57729259987013)) (lf 108807751488355205487820872) (lf 3195173)) (node (node (lf 3154485291) (lf 1144008871808335916) (lf 3154485291) (lf 3154485291)) (node (lf 7584096337) (lf 140751984590860) (lf 7584096337) (lf 7584096337)) (lf 140203773452463) (lf 3211625)) (node (node (lf 134702591025317) (lf 9298239987019668127816) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288969) (lf 8560262117887677497380) (lf 6510288969) (lf 6510288969)) (lf 66528440377399) (lf 16107462768))) (node (node (node (lf 4765048839) (lf 139649520484396) (lf 4765048839) (lf 4765048839)) (node (lf 8523341871) (lf 1130537658029604902) (lf 8523341871) (lf 8523341871)) (lf 7315726437) (lf 9335178535360133824700)) (node (node (lf 1351717) (lf 136353804124246) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 140748494503944) (lf 57729796874249) (lf 57729796874249)) (lf 9150666052578913616040) (lf 3359031)) (node (node (lf 12684992677) (lf 9298077843139431333934) (lf 12684992677) (lf 12684992677)) (node (lf 102762974726248130400632852) (lf 118753162035214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507192107241) (lf 3252619)) (node (node (lf 101717107957911) (lf 1080980466318442580) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 1062940778772955174) (lf 778323) (lf 778323)) (lf 136905775440087) (lf 94568939257900))) (node (node (node (lf 1207006484530044932) (lf 112162266251316) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1630403) (lf 1130522266879852612) (lf 1630403) (lf 1630403)) (lf 16443547845) (lf 9408965512754617893054)) (node (node (lf 1368103) (lf 810740298346299432) (lf 1368103) (lf 1368103)) (node (lf 1053954476615417994) (lf 972885277557686280) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 68726792233005) (lf 3260741)) (node (node (lf 1071961176664260774) (lf 8855392017465150701620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 828753600967917590) (lf 65426915254343) (lf 65426915254343)) (lf 16577880275) (lf 3408255)) (node (node (lf 101717107974313) (lf 107756703145992) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321741) (lf 127555697705040) (lf 6510321741) (lf 6510321741)) (lf 66528440393833) (lf 918844280247222307)))) (node (node (node (node (lf 1204359) (lf 1144030862041055299) (lf 1204359) (lf 1204359)) (node (lf 1564861) (lf 138005084798988) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600517712) (lf 1153040265016705092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905641238713)) (node (node (lf 3691175955) (lf 14362001472) (lf 3691175955) (lf 3691175955)) (node (lf 98531217821732469624815622) (lf 138005219033168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911015) (lf 3211529)) (node (node (lf 57727112224777) (lf 1134999473396383784) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005647) (lf 17179983884) (lf 6376005647) (lf 6376005647)) (lf 9298240007367613317292) (lf 3375457)) (node (node (lf 11363464594523139899412) (lf 1144031961552699456) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53332287348821) (lf 1062950678135930916) (lf 53332287348821) (lf 53332287348821)) (lf 136905641074869) (lf 13691543628))) (node (node (node (lf 4630814725) (lf 139649252048936) (lf 4630814725) (lf 4630814725)) (node (lf 12685058221) (lf 138001058545686) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 1108015258624950352) (lf 1876163) (lf 1876163)) (lf 2056427)) (node (node (lf 153937533632520) (lf 131955086458956) (lf 153937533632520) (lf 153937533632520)) (node (lf 44535120453641) (lf 12348129288) (lf 44535120453641) (lf 44535120453641)) (lf 108807751488355205487591464) (lf 3211559)) (node (node (lf 11745452171) (lf 918828888426643500) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 1071939182068416526) (lf 14430150867) (lf 14430150867)) (lf 1144046262788374702) (lf 3195245)) (node (node (lf 6936804533563976614036) (lf 9298113888429124780108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043093) (lf 8781713118765142343716) (lf 136903762043093) (lf 136903762043093)) (lf 69826975260759) (lf 16643981379))) (node (node (node (lf 108862792450183) (lf 109962840309806) (lf 108862792450183) (lf 108862792450183)) (node (lf 139650796011694) (lf 138001998348358) (lf 139650796011694) (lf 139650796011694)) (lf 7852630117) (lf 14093884496544902529118)) (node (node (lf 88255274378863047984037892) (lf 16643981408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906183) (lf 1062940778772611080) (lf 128107668906183) (lf 128107668906183)) (lf 15906726059) (lf 3391803)) (node (node (lf 1433647) (lf 1144009971320225838) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 1071975465952673806) (lf 134704738771141) (lf 134704738771141)) (lf 16175194345) (lf 3424633)) (node (node (lf 135802102669479) (lf 1135024762163822678) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 1153040263003439142) (lf 1810643) (lf 1810643)) (lf 140204310421687) (lf 109962102112320))) (node (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (node (lf 97926681115943860034904130) (lf 1130537660042870852) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7449944167) (lf 141304224751857)) (node (node (lf 88859811120682653817520134) (lf 7822320299542938452008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 972886377069330440) (lf 44535388872717) (lf 44535388872717)) (lf 132507057873101) (lf 3211591)) (node (node (lf 1417385) (lf 9371909858729212428340) (lf 1417385) (lf 1417385)) (node (lf 65426780905495) (lf 1071957876451164182) (lf 65426780905495) (lf 65426780905495)) (lf 68727597867093) (lf 11275624488)) (node (node (lf 1116994424628740264) (lf 16844980232) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389369933) (lf 135252279214160) (lf 8389369933) (lf 8389369933)) (lf 1693419988264583272) (lf 963880284506996808)))) (node (node (node (node (lf 1597579) (lf 1144031961552699459) (lf 1597579) (lf 1597579)) (node (lf 1564851) (lf 138004279394318) (lf 1564851) (lf 1564851)) (node (lf 1585320401457315920) (lf 1044943972181082182) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141303956054201)) (node (node (lf 5838921751) (lf 16912449600) (lf 5838921751) (lf 5838921751)) (node (lf 127008023044231) (lf 1130534363923857512) (lf 127008023044231) (lf 127008023044231)) (lf 1908841) (lf 3178765)) (node (node (lf 15637749927) (lf 7379508371979579588652) (lf 15637749927) (lf 15637749927)) (node (lf 12322920488879407054918) (lf 90165322481676) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 69826572574767) (lf 3490145)) (node (node (lf 101716973740181) (lf 918844281589432392) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 1153030367264423972) (lf 66526963769431) (lf 66526963769431)) (lf 9298276040563618513108) (lf 14227767363))) (node (node (node (lf 1105927) (lf 11543248940) (lf 1105927) (lf 1105927)) (node (lf 16980091053) (lf 138001058676774) (lf 16980091053) (lf 16980091053)) (node (lf 1892547) (lf 9076861061328427384936) (lf 1892547) (lf 1892547)) (lf 14020088513050675347516)) (node (node (lf 303139) (lf 117661971955796) (lf 303139) (lf 303139)) (node (lf 48933703852101) (lf 17179983880) (lf 48933703852101) (lf 48933703852101)) (lf 136905372803301) (lf 3326247)) (node (node (lf 59926403915789) (lf 1080958476085887020) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929188018558074372242) (lf 140748494503950) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 62129856946281) (lf 3375473)) (node (node (lf 9002857884217955877012) (lf 1135019264605683788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354006221012) (lf 1153055656032239652) (lf 136354006221012) (lf 136354006221012)) (lf 113038991888536552793096246) (lf 16913031292))) (node (node (node (lf 1006739467) (lf 11677728814) (lf 1006739467) (lf 1006739467)) (node (lf 175926223028284) (lf 138004548485228) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549) (lf 141304358953199)) (node (node (lf 125906229469349) (lf 138554572243056) (lf 125906229469349) (lf 125906229469349)) (node (lf 127556839325892) (lf 108863999754248) (lf 127556839325892) (lf 127556839325892)) (lf 1941613) (lf 3408193)) (node (node (lf 11142112669538808283150) (lf 9298059832039456702516) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134704470204565) (lf 140753461166094) (lf 134704470204565) (lf 134704470204565)) (lf 17248952557) (lf 3219847)) (node (node (lf 135802505322663) (lf 1135039055815114848) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 1153051258119880742) (lf 1827019) (lf 1827019)) (lf 135805189939383) (lf 116553870237760))) (node (node (node (lf 12013707411) (lf 12214337590) (lf 12013707411) (lf 12013707411)) (node (lf 97926681115943859833552900) (lf 1130522267014070342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986864231) (lf 141304291852528)) (node (node (lf 127005875364007) (lf 7822338313941447966760) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947140) (lf 127550328799240) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057823949) (lf 3457357)) (node (node (lf 131953073684648) (lf 9298239976024551850036) (lf 131953073684648) (lf 131953073684648)) (node (lf 135804250415303) (lf 972859988790345750) (lf 135804250415303) (lf 135804250415303)) (lf 68727329169461) (lf 11678277678)) (node (node (lf 136351858458792) (lf 138004547862536) (lf 136351858458792) (lf 136351858458792)) (node (lf 16980353229) (lf 140753059119208) (lf 16980353229) (lf 16980353229)) (lf 136905775554793) (lf 954875284275494988))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144026468625399884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1007677) (lf 137998641561612) (lf 1007677) (lf 1007677)) (node (lf 794719) (lf 7969885260326791331908) (lf 794719) (lf 794719)) (lf 136905775456473)) (node (node (lf 12147925139) (lf 131953610063926) (lf 12147925139) (lf 12147925139)) (node (lf 8412670172896167502018) (lf 1130538759688732742) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6912794663) (lf 3219847)) (node (node (lf 8486285992611741450374) (lf 9298077839840896450600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120960038027460) (lf 140751984590856) (lf 120960038027460) (lf 120960038027460)) (lf 139104127590573) (lf 3539285)) (node (node (lf 12148170899) (lf 1135019264605519936) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 7969741127546529169444) (lf 135804116066455) (lf 135804116066455)) (lf 139104664576213) (lf 524323))) (node (node (node (lf 872488965) (lf 11274813480) (lf 872488965) (lf 872488965)) (node (lf 1126004373065187498) (lf 138001058529300) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 827427) (lf 1153052359779008582) (lf 827427) (lf 827427)) (lf 9445854497302006923448)) (node (node (lf 117659959222418) (lf 131954818023496) (lf 117659959222418) (lf 117659959222418)) (node (lf 1646665) (lf 1130538762238869612) (lf 1646665) (lf 1646665)) (lf 66528037642313) (lf 3375385)) (node (node (lf 15637881001) (lf 8855247897879028072492) (lf 15637881001) (lf 15637881001)) (node (lf 7583965261) (lf 140750776483852) (lf 7583965261) (lf 7583965261)) (lf 140203907735783) (lf 3260771)) (node (node (lf 103916265447573) (lf 9150548940839411433544) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288981) (lf 1098968476817162276) (lf 6510288981) (lf 6510288981)) (lf 9298276040562678857908) (lf 1335392))) (node (node (node (lf 1543626759) (lf 131952938975276) (lf 1543626759) (lf 1543626759)) (node (lf 8523358271) (lf 1130531060959739942) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 1153056760375722092) (lf 1990851) (lf 1990851)) (lf 9445872513900345131196)) (node (node (lf 1368227) (lf 139652204838996) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 972867685371379720) (lf 57729259970569) (lf 57729259970569)) (lf 8855486620552901755048) (lf 3391797)) (node (node (lf 11068532865973856010252) (lf 819750796135940142) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327135043605) (lf 17181376526) (lf 64327135043605) (lf 64327135043605)) (lf 1657386792662171728) (lf 3228021)) (node (node (lf 11437512784544503578662) (lf 9150548947436481200212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761939) (lf 140749837746214) (lf 761939) (lf 761939)) (lf 140204444672231) (lf 918841537642201128))) (node (node (node (lf 1207006482449645572) (lf 100067638165556) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 614467) (lf 17181925560) (lf 614467) (lf 614467)) (lf 16443613413) (lf 9445881521099734106302)) (node (node (lf 8412490009117514285188) (lf 7822194198753371848744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 630859) (lf 17181376520) (lf 630859) (lf 630859)) (lf 68727060930605) (lf 3178821)) (node (node (lf 12819226791) (lf 9371864822732938641460) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 828752501456273430) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577896691) (lf 3506557)) (node (node (lf 9076626847213796245654) (lf 16844439560) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967398977738) (lf 108863999836230) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 9372063017957162926262) (lf 131954482479168)))) (node (node (node (node (lf 1335429) (lf 1117009268907638868) (lf 1335429) (lf 1335429)) (node (lf 1007679) (lf 138004279394316) (lf 1007679) (lf 1007679)) (node (lf 1040479) (lf 1044942872669454404) (lf 1040479) (lf 1040479)) (lf 141303956283609)) (node (node (lf 14295670933) (lf 13422362688) (lf 14295670933) (lf 14295670933)) (node (lf 8412670172895966150788) (lf 138004547862608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257831) (lf 3482023)) (node (node (lf 22542605918217) (lf 9298113868637915480104) (lf 22542605918217) (lf 22542605918217)) (node (lf 129757137707204) (lf 1108015258624950280) (lf 129757137707204) (lf 129757137707204)) (lf 8855504637150434525356) (lf 3391835)) (node (node (lf 8929043885775664726162) (lf 1135023662652096576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 891813892295540772) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104933028021) (lf 13423108168))) (node (node (node (lf 2483134469) (lf 11275075624) (lf 2483134469) (lf 2483134469)) (node (lf 4094074925) (lf 1130537656821645332) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1071984262045827152) (lf 1892581) (lf 1892581)) (lf 2072827)) (node (node (lf 5972877321) (lf 116561923440716) (lf 5972877321) (lf 5972877321)) (node (lf 40136939708425) (lf 140753998102555) (lf 40136939708425) (lf 40136939708425)) (lf 108807751488355205487820840) (lf 3227941)) (node (node (lf 11745468587) (lf 900814489917128748) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 1108015258624950284) (lf 62128917192781) (lf 62128917192781)) (lf 1144046262788374758) (lf 3260777)) (node (node (lf 134702591025301) (lf 7896161338824648720460) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967257) (lf 1153040262869221412) (lf 8120967257) (lf 8120967257)) (lf 69827109511255) (lf 16107044931))) (node (node (node (lf 11208417415) (lf 98967723868206) (lf 11208417415) (lf 11208417415)) (node (lf 12819292335) (lf 1130538757541249062) (lf 12819292335) (lf 12819292335)) (lf 7852597349) (lf 2089087)) (node (node (lf 29140078370853) (lf 138552827412566) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745161) (lf 101166210138120) (lf 57730333745161) (lf 57730333745161)) (lf 1925227) (lf 3424567)) (node (node (lf 15906218149) (lf 9150539919346505515054) (lf 15906218149) (lf 15906218149)) (node (lf 102762974708232082422267924) (lf 129749620490254) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 141303419363565) (lf 3277175)) (node (node (lf 105015777091751) (lf 1117009263874277460) (lf 105015777091751) (lf 105015777091751)) (node (lf 778267) (lf 140748629082150) (lf 778267) (lf 778267)) (lf 136905775440055) (lf 95668450885678))) (node (node (node (lf 3154239499) (lf 116560312827956) (lf 3154239499) (lf 3154239499)) (node (lf 1663171) (lf 1130531062973005892) (lf 1663171) (lf 1663171)) (lf 16443547813) (lf 141304359002361)) (node (node (lf 30239724216359) (lf 92365419708456) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 1044942872669356040) (lf 1679437) (lf 1679437)) (lf 110016824881924623630630956) (lf 3293509)) (node (node (lf 1433773) (lf 8855401024664405458996) (lf 1433773) (lf 1433773)) (node (lf 48934106488855) (lf 101165136740374) (lf 48934106488855) (lf 48934106488855)) (lf 9224480056519836713138) (lf 3441023)) (node (node (lf 136901614297269) (lf 138001863180296) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389402717) (lf 129754720993360) (lf 8389402717) (lf 8389402717)) (lf 66528440393817) (lf 918844288233209928)))) (node (node (node (node (lf 1335431) (lf 1080981565829988419) (lf 1335431) (lf 1335431)) (node (lf 1548467) (lf 17181925388) (lf 1548467) (lf 1548467)) (node (lf 12986944728738600517712) (lf 1153049061109858372) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 136905641107641)) (node (node (lf 5838659603) (lf 786496) (lf 5838659603) (lf 5838659603)) (node (lf 127008023060679) (lf 17181925456) (lf 127008023060679) (lf 127008023060679)) (lf 16577781959) (lf 3227913)) (node (node (lf 1333088032240467976) (lf 1144006672785342504) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449747471) (lf 738671705165299724) (lf 7449747471) (lf 7449747471)) (lf 1957999) (lf 3408225)) (node (node (lf 11363716799950764785684) (lf 131948912312384) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 66526426882133) (lf 140749837729828) (lf 66526426882133) (lf 66526426882133)) (lf 139104664461525) (lf 13690830915))) (node (node (node (lf 11074183301) (lf 95669054717996) (lf 11074183301) (lf 11074183301)) (node (lf 1548469) (lf 1130522263792844822) (lf 1548469) (lf 1548469)) (node (lf 1876131) (lf 140753461166160) (lf 1876131) (lf 1876131)) (lf 2072701)) (node (node (lf 1548437) (lf 136353133035596) (lf 1548437) (lf 1548437)) (node (lf 57730333745223) (lf 90162369511432) (lf 57730333745223) (lf 57730333745223)) (lf 136905372803303) (lf 3227943)) (node (node (lf 15772016811) (lf 9150503889449974857772) (lf 15772016811) (lf 15772016811)) (node (lf 16309199059) (lf 101166075904014) (lf 16309199059) (lf 16309199059)) (lf 1144046262788341934) (lf 3244397)) (node (node (lf 9002857885867424759972) (lf 9371900864724097204300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 9003074047650059616292) (lf 136903762043081) (lf 136903762043081)) (lf 65428660084791) (lf 16644595832))) (node (node (node (lf 2751537157) (lf 112161863598126) (lf 2751537157) (lf 2751537157)) (node (lf 175926223028284) (lf 16845832272) (lf 175926223028284) (lf 175926223028284)) (lf 7315693637) (lf 14093884496544902529086)) (node (node (lf 88255274414891845003001860) (lf 16912449632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906181) (lf 1107976775717404680) (lf 128107668906181) (lf 128107668906181)) (lf 16040943819) (lf 3506491)) (node (node (lf 61026049810471) (lf 98962489475124) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307415701) (lf 140751984590862) (lf 119311307415701) (lf 119311307415701)) (lf 17248952559) (lf 3449251)) (node (node (lf 135802102669463) (lf 9372026971011221946454) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 8707908129171172032550) (lf 1810635) (lf 1810635)) (lf 140204310323415) (lf 112161125400640))) (node (node (node (lf 3422724115) (lf 136351522422836) (lf 3422724115) (lf 3422724115)) (node (lf 97926090784102505085681668) (lf 1130538759554515012) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7986815079) (lf 1157564759124410608)) (node (node (lf 88859811120685952352403462) (lf 7896107275837910876200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162573) (lf 1044943972181000200) (lf 59928820162573) (lf 59928820162573)) (lf 139104127639757) (lf 3293511)) (node (node (lf 16174653609) (lf 1080962874132398132) (lf 16174653609) (lf 16174653609)) (node (lf 103367511432038939215151174) (lf 1098979474215436310) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727597867061) (lf 11544059948)) (node (node (lf 136351858475188) (lf 118753161601032) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832804045) (lf 17181376592) (lf 14832804045) (lf 14832804045)) (lf 1693419988264583256) (lf 1080973869248479299)))) (node (node (node (node (lf 1335443) (lf 1144046255204073539) (lf 1335443) (lf 1335443)) (node (lf 1564843) (lf 138004682096654) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098192) (lf 8560262136579375169606) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 136904835801273)) (node (node (lf 118209782145171) (lf 17046683712) (lf 118209782145171) (lf 118209782145171)) (node (lf 1035945575462789314) (lf 1130538761970434152) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 62129454243881) (lf 3195149)) (node (node (lf 128105521160359) (lf 7527082324569524437036) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322848423588385046542) (lf 101166210138124) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 7584210991) (lf 3514795)) (node (node (lf 99517816152213) (lf 8855355999663247949896) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 972867685371740196) (lf 6510288983) (lf 6510288983)) (lf 9298276040563618513076) (lf 14228676692))) (node (node (node (lf 1006706695) (lf 112161729380396) (lf 1006706695) (lf 1006706695)) (node (lf 2072765) (lf 1130511269750145062) (lf 2072765) (lf 2072765)) (node (lf 1892515) (lf 1153052362060709992) (lf 1892515) (lf 1892515)) (lf 14020088513050675216444)) (node (node (lf 319523) (lf 14227865684) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 972859988789870600) (lf 57729796874309) (lf 57729796874309)) (lf 136904835899561) (lf 3457321)) (node (node (lf 11068316684945203691532) (lf 1135001672419639340) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1744981) (lf 140748628738062) (lf 1744981) (lf 1744981)) (lf 62129856946257) (lf 3408241)) (node (node (lf 9002857885867424645268) (lf 9150666036628746534988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117012018962530504) (lf 1153056755543883812) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 113039213249465437307715638) (lf 17046986878))) (node (node (node (lf 13557383307) (lf 131953073193006) (lf 13557383307) (lf 13557383307)) (node (lf 21475369022) (lf 138004682702958) (lf 21475369022) (lf 21475369022)) (lf 15906709733) (lf 141304358953183)) (node (node (lf 125906229502117) (lf 139654083887216) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874296258756) (lf 12348686344) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 62129722712141) (lf 3440961)) (node (node (lf 11142328850567594852390) (lf 9371846808334429126708) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9003002018649834406084) (lf 738671708118220820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248952553) (lf 3391869)) (node (node (lf 135801968320663) (lf 1135043453861691488) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 1153052357631524902) (lf 2056415) (lf 2056415)) (lf 9372063017957968363734) (lf 116561319460928))) (node (node (node (lf 12013723795) (lf 112162400469046) (lf 12013723795) (lf 12013723795)) (node (lf 117111747322053) (lf 1130531063107223622) (lf 117111747322053) (lf 117111747322053)) (lf 7449927751) (lf 141304157634800)) (node (node (lf 127005338427527) (lf 7896125290236420390952) (lf 127005338427527) (lf 127005338427527)) (node (lf 100344827939109294114947084) (lf 129749620490248) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091597) (lf 3359055)) (node (node (lf 1466419) (lf 109957605818432) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1153040261929697302) (lf 119311441649815) (lf 119311441649815)) (lf 112434528969722038816768052) (lf 12080144436)) (node (node (lf 516157) (lf 138004682096648) (lf 516157) (lf 516157)) (node (lf 1810637) (lf 1108015263054217324) (lf 1810637) (lf 1810637)) (lf 136905775554745) (lf 1080976068271767619))))) (node (node (node (node (node (lf 1106053) (lf 963886874261880899) (lf 1106053) (lf 1106053)) (node (lf 516147) (lf 16845832204) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 8560181070686570725444) (lf 8523620447) (lf 8523620447)) (lf 136905775456441)) (node (node (lf 14295408787) (lf 136351656640566) (lf 14295408787) (lf 14295408787)) (node (lf 7822338331541218279556) (lf 140754334302278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040927463) (lf 3227907)) (node (node (lf 8486322021408760414342) (lf 9371864816135868874792) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129756131049668) (lf 1062977062656868360) (lf 129756131049668) (lf 129756131049668)) (lf 139104127393965) (lf 3359063)) (node (node (lf 16308936883) (lf 963886874261880896) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571270) (lf 8707610890496253411364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664576181) (lf 1335360))) (node (node (node (lf 1409359877) (lf 109962437656616) (lf 1409359877) (lf 1409359877)) (node (lf 4362575925) (lf 137998642053140) (lf 4362575925) (lf 4362575925)) (node (lf 876611) (lf 1044953867785797712) (lf 876611) (lf 876611)) (lf 2056315)) (node (node (lf 963870385950048390) (lf 136352864600136) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 44535120453701) (lf 1130537662861443182) (lf 44535120453701) (lf 44535120453701)) (lf 66528037642281) (lf 3424537)) (node (node (lf 1044936279962468516) (lf 9297969755648862617644) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6510223433) (lf 130849266335756) (lf 6510223433) (lf 6510223433)) (lf 140203907735727) (lf 3309923)) (node (node (lf 134702859493557) (lf 1117002666804510792) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973385289) (lf 1107975676206120996) (lf 5973385289) (lf 5973385289)) (lf 2023543) (lf 786499))) (node (node (node (lf 2617434119) (lf 136350985551916) (lf 2617434119) (lf 2617434119)) (node (lf 4228309039) (lf 1130533259983028262) (lf 4228309039) (lf 4228309039)) (lf 8929278100447367282850) (lf 9445872513900345000124)) (node (node (lf 1400995) (lf 14362083414) (lf 1400995) (lf 1400995)) (node (lf 57730333810761) (lf 1062939679260966920) (lf 57730333810761) (lf 57730333810761)) (lf 9150634525732254580904) (lf 3424565)) (node (node (lf 11611234469) (lf 95663954591790) (lf 11611234469) (lf 11611234469)) (node (lf 102762974726248130400632900) (lf 972886377069330446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1657386792662138960) (lf 3309941)) (node (node (lf 11437512784544503578646) (lf 9298122900026426048596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007709) (lf 1153030367398641702) (lf 1007709) (lf 1007709)) (lf 140204444672215) (lf 1080971124227833896))) (node (node (node (lf 9887797121270128132100) (lf 12080119860) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 680003) (lf 1130512371275055172) (lf 680003) (lf 680003)) (lf 15906676933) (lf 9445881521099733975230)) (node (node (lf 8412526037914533249156) (lf 774711501327269928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772262603) (lf 891820483057057800) (lf 15772262603) (lf 15772262603)) (lf 62129722466349) (lf 3195205)) (node (node (lf 16040452263) (lf 7896161325630509187124) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 738672807629848598) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16443662547) (lf 3359103)) (node (node (lf 9076653869361651826838) (lf 137999849668616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1044943977549987910) (lf 1810525) (lf 1810525)) (lf 9372058511608756486326) (lf 138549404860480)))) (node (node (node (node (lf 1597573) (lf 1135023662652096579) (lf 1597573) (lf 1597573)) (node (lf 417835) (lf 138004547862540) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 140750642348100) (lf 17114587351) (lf 17114587351)) (lf 141303956283577)) (node (node (lf 954862087049461892) (lf 13690830912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1630279) (lf 138004682096720) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3547567)) (node (node (lf 57727112241189) (lf 1080956277062631464) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747527) (lf 140753461166088) (lf 7449747527) (lf 7449747527)) (lf 9298240007368015970476) (lf 3490139)) (node (node (lf 1482805) (lf 117654187327552) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 101166076264484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641205973) (lf 13422362691))) (node (node (node (lf 4630618117) (lf 131952670539816) (lf 4630618117) (lf 4630618117)) (node (lf 8389107765) (lf 1130538756333289492) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 140753058463824) (lf 1925349) (lf 1925349)) (lf 2089211)) (node (node (lf 5972860937) (lf 117661435084876) (lf 5972860937) (lf 5972860937)) (node (lf 48933703852103) (lf 140754334695542) (lf 48933703852103) (lf 48933703852103)) (lf 108807456308923179341512744) (lf 3309861)) (node (node (lf 11611234443) (lf 7822338316140471222316) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 101165136265230) (lf 62128917192777) (lf 62128917192777)) (lf 9372026984762366017710) (lf 3309929)) (node (node (lf 103915996881045) (lf 954875277631717452) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 8707908128071660404772) (lf 8120901705) (lf 8120901705)) (lf 69827109511223) (lf 16107724912))) (node (node (node (lf 13355901063) (lf 100067235512366) (lf 13355901063) (lf 13355901063)) (node (lf 17114325175) (lf 140754334040102) (lf 17114325175) (lf 17114325175)) (lf 7047258181) (lf 69826975227999)) (node (node (lf 29140078338053) (lf 139652339056726) (lf 29140078338053) (lf 29140078338053)) (node (lf 119310502125765) (lf 882796790993436680) (lf 119310502125765) (lf 119310502125765)) (lf 7449976939) (lf 3506487)) (node (node (lf 15906349229) (lf 9371909855430677545006) (lf 15906349229) (lf 15906349229)) (node (lf 102762974726248130400518164) (lf 130849266335758) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16175194349) (lf 3309943)) (node (node (lf 105015777091735) (lf 1135023662652194900) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608356753915930) (lf 8560262118987189125158) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775308983) (lf 963869282075574307))) (node (node (node (lf 1215997189164187654) (lf 117659824472116) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1728707) (lf 1130533261996294212) (lf 1728707) (lf 1728707)) (lf 15369543845) (lf 141304359002353)) (node (node (lf 88858040197222780681601030) (lf 1144006672785080360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710789) (lf 140750642249736) (lf 59928551710789) (lf 59928551710789)) (lf 110016382146554406048989228) (lf 3342661)) (node (node (lf 1433769) (lf 9150548929844295155764) (lf 1433769) (lf 1433769)) (node (lf 65426781003847) (lf 972878684648833046) (lf 65426781003847) (lf 65426781003847)) (lf 2007157) (lf 3473791)) (node (node (lf 136901614297257) (lf 108856348991496) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820749) (lf 130854232637520) (lf 6241820749) (lf 6241820749)) (lf 66528440295513) (lf 954873077803057219)))) (node (node (node (node (lf 1597575) (lf 1117010363385823299) (lf 1597575) (lf 1597575)) (node (lf 1548459) (lf 16845832206) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 9076861041537218084932) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141303956185305)) (node (node (lf 3691175943) (lf 16107044928) (lf 3691175943) (lf 3691175943)) (node (lf 118210990497927) (lf 140751984590875) (lf 118210990497927) (lf 118210990497927)) (lf 16577781927) (lf 3293449)) (node (node (lf 11342766245) (lf 9150666016837537234984) (lf 11342766245) (lf 11342766245)) (node (lf 6375923727) (lf 738672804676943884) (lf 6375923727) (lf 6375923727)) (lf 62129856929839) (lf 3440993)) (node (node (lf 11363716799950764670996) (lf 138546787385408) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5973401685) (lf 882795692287361060) (lf 5973401685) (lf 5973401685)) (lf 139104664461493) (lf 13691805772))) (node (node (node (lf 13221666949) (lf 98967589650476) (lf 13221666949) (lf 13221666949)) (node (lf 16980091061) (lf 140747554906134) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 1153049062452035672) (lf 1925351) (lf 1925351)) (lf 68727329366077)) (node (node (lf 1810581) (lf 138552156323916) (lf 1810581) (lf 1810581)) (node (lf 48933166964745) (lf 12348145672) (lf 48933166964745) (lf 48933166964745)) (lf 132506789404873) (lf 3260711)) (node (node (lf 8633859947400709554314) (lf 9298077842039919706156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16309215443) (lf 90165322481678) (lf 16309215443) (lf 16309215443)) (lf 1144045712696983726) (lf 3309933)) (node (node (lf 9002857885867424759956) (lf 9150548943038434689100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762026697) (lf 9076861023945032040484) (lf 136903762026697) (lf 136903762026697)) (lf 69826975031351) (lf 16912769148))) (node (node (node (lf 4899282953) (lf 116559910174766) (lf 4899282953) (lf 4899282953)) (node (lf 175926223028284) (lf 138003206307928) (lf 175926223028284) (lf 175926223028284)) (lf 7852564549) (lf 14093884496544902398014)) (node (node (lf 88255274414894044026257412) (lf 17046683744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044953874296258756) (lf 140748628738056) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16040943787) (lf 3350935)) (node (node (lf 34637770711055) (lf 7896107282434980642868) (lf 34637770711055) (lf 34637770711055)) (node (lf 134704738771093) (lf 140753058463758) (lf 134704738771093) (lf 134704738771093)) (lf 141303419347177) (lf 3539321)) (node (node (lf 100617327796375) (lf 9372062999808240975958) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 1153049059096592422) (lf 2056413) (lf 2056413)) (lf 140204310323383) (lf 112155286855744))) (node (node (node (lf 5570207763) (lf 138550545711156) (lf 5570207763) (lf 5570207763)) (node (lf 97926681079912863791333380) (lf 140754334285892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274567) (lf 141304291885304)) (node (node (lf 100617059377319) (lf 9150485872852442087464) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625468997) (lf 140750776483848) (lf 59929625468997) (lf 59929625468997)) (lf 139104127639725) (lf 3342663)) (node (node (lf 1974445) (lf 1116991671688233012) (lf 1974445) (lf 1974445)) (node (lf 103366625961301253300994070) (lf 140749837615126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 66528305913909) (lf 11543273516)) (node (node (lf 1116994424628740264) (lf 138003205521416) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16980353237) (lf 140751985377368) (lf 16980353237) (lf 16980353237)) (lf 1693419988264484952) (lf 1144024264971190339)))) (node (node (node (node (lf 1597587) (lf 94569274638376) (lf 1597587) (lf 1597587)) (node (lf 2056383) (lf 138005084798990) (lf 2056383) (lf 2056383)) (node (lf 843877) (lf 8781623065464292442182) (lf 843877) (lf 843877)) (lf 9445854497302812360920)) (node (node (lf 118209782145159) (lf 112163608428616) (lf 118209782145159) (lf 118209782145159)) (node (lf 1035937878814244998) (lf 140754334580840) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129454227529) (lf 3244301)) (node (node (lf 12416524453) (lf 7822230229749414133804) (lf 12416524453) (lf 12416524453)) (node (lf 12322920488879407054862) (lf 91264834125836) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 7449960495) (lf 3539297)) (node (node (lf 134702322573477) (lf 9298077857433082495048) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401673) (lf 1044925280483409956) (lf 5973401673) (lf 5973401673)) (lf 9298276040563618382004) (lf 14362001475))) (node (node (node (lf 1543577607) (lf 116559775957036) (lf 1543577607) (lf 1543577607)) (node (lf 1564735) (lf 1130512369261789222) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 9076870070726705397868) (lf 1990891) (lf 1990891)) (lf 14020088513050138345532)) (node (node (lf 352291) (lf 131955623329876) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 101166075904008) (lf 44535120437257) (lf 44535120437257)) (lf 136905372803273) (lf 3391789)) (node (node (lf 11068532865973856059428) (lf 1144008871808598060) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 64327135158341) (lf 12348686350) (lf 64327135158341) (lf 64327135158341)) (lf 62129856913489) (lf 3457393)) (node (node (lf 1499191) (lf 9298276018015710412876) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 101166210482214) (lf 136354006221000) (lf 136354006221000)) (lf 140204444672243) (lf 17046683715))) (node (node (node (lf 42334217674763) (lf 136351119769646) (lf 42334217674763) (lf 42334217674763)) (node (lf 21475369020) (lf 138005085356148) (lf 21475369020) (lf 21475369020)) (lf 16443580645) (lf 141304358887647)) (node (node (lf 125906229436549) (lf 138555109113976) (lf 125906229436549) (lf 125906229436549)) (node (lf 127557845983430) (lf 127555697704968) (lf 127557845983430) (lf 127557845983430)) (lf 68726792478797) (lf 3473729)) (node (node (lf 11142328850567594852366) (lf 7896125296833490157620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8117540287063797563540) (lf 101165002522644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153054011731837160) (lf 3416479)) (node (node (lf 7010591510958326464662) (lf 16844980251) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 891820490707484740) (lf 1728715) (lf 1728715)) (lf 9372063017957968363702) (lf 117653516083264))) (node (node (node (lf 1220629) (lf 116560447045686) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 1130533262130511942) (lf 125907840344261) (lf 125907840344261)) (lf 7449927719) (lf 3162371)) (node (node (lf 127005875298439) (lf 918826689403387944) (lf 127005875298439) (lf 127005875298439)) (node (lf 130305886871749) (lf 130849266335752) (lf 130305886871749) (lf 130305886871749)) (lf 139104396091565) (lf 3457359)) (node (node (lf 3691421747) (lf 1117002666804314176) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 9076861016248450646038) (lf 135804250415255) (lf 135804250415255)) (lf 139104933028083) (lf 13087703092)) (node (node (lf 499763) (lf 138005084798984) (lf 499763) (lf 499763)) (node (lf 2072797) (lf 140753327554668) (lf 2072797) (lf 2072797)) (lf 141303956300009) (lf 1080976073842098252))))) (node (node (node (node (node (lf 1138821) (lf 1080980466318344259) (lf 1138821) (lf 1138821)) (node (lf 516139) (lf 138001863180300) (lf 516139) (lf 516139)) (node (lf 778327) (lf 1153030369411907652) (lf 778327) (lf 778327)) (lf 136905775325369)) (node (node (lf 12147925125) (lf 138550679928886) (lf 12147925125) (lf 12147925125)) (node (lf 8412634141899923931268) (lf 138003205521488) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577798375) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 8855392010868080934952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137707210) (lf 140753058463752) (lf 129757137707210) (lf 129757137707210)) (lf 9298240007368016167116) (lf 3490135)) (node (node (lf 12282388627) (lf 116554675683392) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 9002758795676143108132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104933028069) (lf 548928))) (node (node (node (lf 2483101701) (lf 116559507521576) (lf 2483101701) (lf 2483101701)) (node (lf 4362575917) (lf 1130531059751780372) (lf 4362575917) (lf 4362575917)) (node (lf 942147) (lf 1071975465952673872) (lf 942147) (lf 942147)) (lf 1024123)) (node (node (lf 117659959222406) (lf 138551887888456) (lf 117659959222406) (lf 117659959222406)) (node (lf 48933166964805) (lf 1130538762373087342) (lf 48933166964805) (lf 48933166964805)) (lf 62129453998121) (lf 3490073)) (node (node (lf 1400875) (lf 94564442964012) (lf 1400875) (lf 1400875)) (node (lf 7583965257) (lf 17180524556) (lf 7583965257) (lf 7583965257)) (lf 140203773485231) (lf 3178857)) (node (node (lf 101716973625493) (lf 1135017065582428232) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901717) (lf 140748494864420) (lf 8120901717) (lf 8120901717)) (lf 66528440377431) (lf 1597536))) (node (node (node (lf 4764917767) (lf 138550008840236) (lf 4764917767) (lf 4764917767)) (node (lf 8523341879) (lf 1130534359494672422) (lf 8523341879) (lf 8523341879)) (lf 1876069) (lf 9445872513899808129212)) (node (node (lf 1466531) (lf 131955757547606) (lf 1466531) (lf 1466531)) (node (lf 48933703852041) (lf 1098968476816801800) (lf 48933703852041) (lf 48933703852041)) (lf 9150666052579047833768) (lf 3522869)) (node (node (lf 15906218155) (lf 900815589428756526) (lf 15906218155) (lf 15906218155)) (node (lf 102762089264516544363790356) (lf 140750776483854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1657386792527921232) (lf 3162487)) (node (node (lf 101717107957927) (lf 9371909876321398472788) (lf 101717107957927) (lf 101717107957927)) (node (lf 761883) (lf 972868784883367974) (lf 761883) (lf 761883)) (lf 140204444672183) (lf 1116999921246863400))) (node (node (node (lf 1207006484530044938) (lf 109963242962996) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1614019) (lf 138001863278660) (lf 1614019) (lf 1614019)) (lf 15906676901) (lf 9445881521099197104318)) (node (node (lf 8412526040113556504708) (lf 783718700582027304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 107757508788232) (lf 13758980235) (lf 13758980235)) (lf 68726792429645) (lf 3227973)) (node (node (lf 131403384971431) (lf 954862083492184116) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 1153011674626949142) (lf 1761367) (lf 1761367)) (lf 16443662515) (lf 3383707)) (node (node (lf 9076653868811560468630) (lf 16845832200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1071965575314260038) (lf 6510321749) (lf 6510321749)) (lf 2039929) (lf 139651063988288)))) (node (node (node (node (lf 1138823) (lf 1135023667417153620) (lf 1138823) (lf 1138823)) (node (lf 94905178124558540946620442) (lf 138004682096652) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17047478486) (lf 8560262135479863541828) (lf 17047478486) (lf 17047478486)) (lf 136905641238745)) (node (node (lf 1237015) (lf 14227767360) (lf 1237015) (lf 1237015)) (node (lf 5839069255) (lf 138005084799056) (lf 5839069255) (lf 5839069255)) (lf 16040911047) (lf 3178761)) (node (node (lf 57727112241161) (lf 1116985074618466344) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436399631) (lf 5368823820) (lf 5436399631) (lf 5436399631)) (lf 9298226494919463764140) (lf 3318163)) (node (node (lf 64324987412517) (lf 1117010363385823296) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 1044936279626416164) (lf 1777753) (lf 1777753)) (lf 136905641205941) (lf 13423370312))) (node (node (node (lf 4630683653) (lf 138549740404776) (lf 4630683653) (lf 4630683653)) (node (lf 8389107757) (lf 140754333892628) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1071986461069115472) (lf 1990885) (lf 1990885)) (lf 2056435)) (node (node (lf 153937533648916) (lf 13690994764) (lf 153937533648916) (lf 153937533648916)) (node (lf 57729796874311) (lf 90162369495048) (lf 57729796874311) (lf 57729796874311)) (lf 108807751456828358694338600) (lf 3162407)) (node (node (lf 15772000427) (lf 7896125292435443646508) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 972859988789870606) (lf 5839167571) (lf 5839167571)) (lf 1080995317913796782) (lf 3342697)) (node (node (lf 134702322458773) (lf 8855392030659290234956) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441764553) (lf 1153049058962374692) (lf 119311441764553) (lf 119311441764553)) (lf 66528440148023) (lf 16644333688))) (node (node (node (lf 13356032135) (lf 11677466670) (lf 13356032135) (lf 13356032135)) (node (lf 17114325167) (lf 138001864130628) (lf 17114325167) (lf 17114325167)) (lf 7047258149) (lf 69826975227967)) (node (node (lf 88253503491431971867082756) (lf 16107044960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147973) (lf 972868784883023880) (lf 128106595147973) (lf 128106595147973)) (lf 16040960235) (lf 3359035)) (node (node (lf 1062952877763674276) (lf 1135002771931267118) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 117112149942421) (lf 17180524558) (lf 117112149942421) (lf 117112149942421)) (lf 141303419363561) (lf 3342711)) (node (node (lf 101717107859607) (lf 9298239993616737894484) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 9002983976757023670310) (lf 1827037) (lf 1827037)) (lf 140204310421719) (lf 1080962874132160564))) (node (node (node (lf 1204243) (lf 12080382004) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 1130534361507938372) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 141304358969585)) (node (node (lf 88859811084653856798556166) (lf 7527172394363048755240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 108857020432392) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091627) (lf 3162439)) (node (node (lf 1974447) (lf 9298122882434240004148) (lf 1974447) (lf 1974447)) (node (lf 47834326425623) (lf 1044936278686892054) (lf 47834326425623) (lf 47834326425623)) (lf 68727597867123) (lf 3506559)) (node (node (lf 101717040857256) (lf 138001997414408) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369941) (lf 134152767570000) (lf 8389369941) (lf 8389369941)) (lf 66528306077785) (lf 954873085252239432)))) (node (node (node (node (lf 1204363) (lf 1117010368419266646) (lf 1204363) (lf 1204363)) (node (lf 2056381) (lf 138001863180302) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 972886377069412422) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303956185273)) (node (node (lf 5838659591) (lf 16643981376) (lf 5838659591) (lf 5838659591)) (node (lf 127007083520135) (lf 1130533264412213352) (lf 127007083520135) (lf 127007083520135)) (lf 15503777959) (lf 3326217)) (node (node (lf 12416524455) (lf 783720899605282860) (lf 12416524455) (lf 12416524455)) (node (lf 7449665551) (lf 972859988789870604) (lf 7449665551) (lf 7449665551)) (lf 8523751535) (lf 3473761)) (node (node (lf 101716973740197) (lf 1144046255204073536) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 891802891542118436) (lf 53332287348809) (lf 53332287348809)) (lf 139104664330421) (lf 14228414548))) (node (node (node (lf 13221798021) (lf 100067101294636) (lf 13221798021) (lf 13221798021)) (node (lf 1548461) (lf 137999715794980) (lf 1548461) (lf 1548461)) (node (lf 1990887) (lf 9076861052532334362712) (lf 1990887) (lf 1990887)) (lf 14020088513050675347548)) (node (node (lf 14765490324) (lf 139651667968076) (lf 14765490324) (lf 14765490324)) (node (lf 57729259986953) (lf 129749619949576) (lf 57729259986953) (lf 57729259986953)) (lf 136904835915977) (lf 3309863)) (node (node (lf 1417261) (lf 9371909854331165917228) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1062939679260966926) (lf 14430134419) (lf 14430134419)) (lf 1974385) (lf 3285391)) (node (node (lf 9002839869819446395028) (lf 1080976068271931468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374647496) (lf 1153052357497307172) (lf 119311374647496) (lf 119311374647496)) (lf 113039213253971786519593014) (lf 16912449603))) (node (node (node (lf 9740205152082650513412) (lf 117659421818926) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 175926223028284) (lf 138004280049768) (lf 175926223028284) (lf 175926223028284)) (lf 7852564517) (lf 14093884496544365527102)) (node (node (lf 99517413531813) (lf 136355548954736) (lf 99517413531813) (lf 99517413531813)) (node (lf 118760746303684) (lf 107764488110088) (lf 118760746303684) (lf 118760746303684)) (lf 9224444023324234301610) (lf 3375425)) (node (node (lf 61026049777679) (lf 8855337974269622157364) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 1108015258624950286) (lf 121510330671253) (lf 121510330671253)) (lf 16175177961) (lf 3187075)) (node (node (lf 135801968418983) (lf 9372081014206750490710) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 9076861025044543668262) (lf 1827027) (lf 1827027)) (lf 140204310192311) (lf 116559171977280))) (node (node (node (lf 10134659219) (lf 139650057355316) (lf 10134659219) (lf 10134659219)) (node (lf 97926681115941660810297348) (lf 138001997496390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047274535) (lf 141304291885296)) (node (node (lf 100617059360903) (lf 9298059825442386935848) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551661581) (lf 118753162035208) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091621) (lf 3391821)) (node (node (lf 1974441) (lf 1135006070466150452) (lf 1974441) (lf 1974441)) (node (lf 103367511432038939215151126) (lf 8781541974282720559126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727329300533) (lf 13087637548)) (node (node (lf 136351858475176) (lf 138004279394312) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810645) (lf 1062977067757174888) (lf 1810645) (lf 1810645)) (lf 1693419988130267224) (lf 954875276826345507)))) (node (node (node (node (lf 7158066364012550996100) (lf 95668786282536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466539) (lf 138005219033102) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 1153049061244076102) (lf 942181) (lf 942181)) (lf 9445854497302812360888)) (node (node (lf 100065692762246) (lf 117661166649416) (lf 100065692762246) (lf 100065692762246)) (node (lf 8486466154191170060422) (lf 1130534364192292972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66527500738633) (lf 3293453)) (node (node (lf 15637749925) (lf 7896017206044386557996) (lf 15637749925) (lf 15637749925)) (node (lf 5436448841) (lf 12348686348) (lf 5436448841) (lf 5436448841)) (lf 8523735087) (lf 3162467)) (node (node (lf 134702322573461) (lf 954873078608461896) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901719) (lf 1062939679261327396) (lf 8120901719) (lf 8120901719)) (lf 9150688575524852891828) (lf 14362894422))) (node (node (node (lf 2617319431) (lf 117659287601196) (lf 2617319431) (lf 2617319431)) (node (lf 4362592311) (lf 137999850012710) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 9076897092324469669996) (lf 1925315) (lf 1925315)) (lf 141304224719085)) (node (node (lf 417827) (lf 136353669906516) (lf 417827) (lf 417827)) (node (lf 57730333745221) (lf 891802890870751240) (lf 57730333745221) (lf 57730333745221)) (lf 136905372803241) (lf 3457325)) (node (node (lf 11068532857727317475340) (lf 7896017207143898185774) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327403610181) (lf 127555697704974) (lf 64327403610181) (lf 64327403610181)) (lf 62129722695761) (lf 3482023)) (node (node (lf 65424633159703) (lf 9372062994310682837068) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354006204616) (lf 1044936279760633894) (lf 136354006204616) (lf 136354006204616)) (lf 136905775538391) (lf 17047249022))) (node (node (node (lf 42334217674757) (lf 138550143057966) (lf 42334217674757) (lf 42334217674757)) (node (lf 565315) (lf 138005219573878) (lf 565315) (lf 565315)) (lf 15638241477) (lf 141304358887615)) (node (node (lf 6641602578041397330052) (lf 139654620758136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127557845983428) (lf 129754720993288) (lf 127557845983428) (lf 127557845983428)) (lf 68726792478765) (lf 3506497)) (node (node (lf 11745452199) (lf 918833286473154612) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 1098979474081218580) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1990771) (lf 3441021)) (node (node (lf 9076653869361651925158) (lf 138003205521435) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 1044942878038360132) (lf 2056403) (lf 2056403)) (lf 9372063017957968232630) (lf 10939531328))) (node (node (node (lf 3556941843) (lf 117659958689846) (lf 3556941843) (lf 3556941843)) (node (lf 125908377215173) (lf 1130534361642156102) (lf 125908377215173) (lf 125908377215173)) (lf 7986798663) (lf 3187075)) (node (node (lf 6715398561535624495238) (lf 8855355982071061905448) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306960629957) (lf 17180524552) (lf 130306960629957) (lf 130306960629957)) (lf 132507057627309) (lf 3391829)) (node (node (lf 3557187603) (lf 112156629106752) (lf 3557187603) (lf 3557187603)) (node (lf 118211661586583) (lf 828753601907441700) (lf 118211661586583) (lf 118211661586583)) (lf 136905641320661) (lf 12214362166)) (node (node (lf 499755) (lf 138005219033096) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 140753461772398) (lf 1826911) (lf 1826911)) (lf 141303956299993) (lf 1135019269370642508))))))
set_option maxRecDepth 524288 in
private def p22323 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e745cf806f1a962e0401f8d1d0d221d643728c91059e2e5412f80291a9b09d417b8b189a9734e4698cb9b091234c45c64d498c2e2e9a6a3c13304450a76167829c99db33b43724d39891209a4168829c80df2e7c5ce8b9700de34e26a2cba11a870c5c59a437d806a0df269fc0bb090603c2301c48b196901be020802100ae1a5c36a86f504c201bc5c08603174a1d2469f8b649a8318545d34d3f891632d45c64d3d877234ce19d835304ee2e52301c06f1702180c0e88b8c8d031d7438984128c07122c0618119020901be020802100ae1a5438786b70d2e1b5437a82610176120c0378ba50e9203c45b281bd0c0500860108029004a1a02301c48304c21a5c36a86f505220d9c051406f890602ec020860300de2d9469e86951a661c3c0de86b701e134f602b80a9004200a4340cb5b172a0d4c133845f06fb0b4c144406f890602ec020826106fa2e340e980a500de01dc5ad802500ae1a4434a87590e1e1a0435b800301de01ac59a4d33890e120c05d82610d221a5c34a8d330eb21b5438785510e421bd435b8ba11a7613342af84289a77098405d848301e20a440de83670bc134e65cd8b8d1a5e34dc30281d31a7134ce24180bb04c21a4434b86950eb21b5438787210dea1adc14880ef06ce054469985e09a73048c0fb4d37972e2e6c0208ba51a5a34d637787570d1e3472699c43d0abe14bc21484cd174134c665a8d2f81562d92696c26108fe0da41484cad82ca32b2695c165020517f62fe8ba69a5315842dc4d2788d234961a882889a4702b45ad4d21800a00441aa81ab0119347e38786b69a3b343402b4d1b889212ba68cc63f0a1210f42cc4d1784be115419f8276871719645d3438987120f5c1c5476d809e1db268ac331070d344e2b18469088931561338c549a2306fc0224d0f85460b34257844d17293436013802316311d2623f837105210796387869483c7078c10c81e48087010c02c8002808b02ec02246a18e921a82685c37b053d34260048005013d341e00280a0808b11dc02280f08bf7158c2fd85e0837709a414d41b78376084c0db4c7d809e31f22d1c229044a089c49240a787aa0f3c12686648147029c00880a28b3b171c658451188e6112c2b084a90e4e1d5c3a385b6885f168c217859c8a1b1444216850c9a0b1d8435fc73f0d7d340e23a84ae82bb04a40ae4d0188da039a1a7c34f07c533fe2b184690b3533f612581dc932701dc050476b8daa1cba3a9c9930a3625122f1c62d0c5619d22efc5df086e178a365c1c50ed61d4c3654cfb891a19642ee4333866615aa67cc0c5025a007a009c013088933de1308049052133d60c0822299e7030c248844499e3311c3474cef80ae1aa63548ced8eb21a42675cc470e4d33a616482af13dd339e1a2875f0e031d4c380473b8c4e1cea2b4c4450c5e15a41f146af84c202ec35786ef01e216bc148475b890a1302343c75b0d0e1c4c20a47518482095a344c6890ea118de1f5863699cb097c13a4ce38eae1bba068c0b901a118e6313863899c3189c116863899bf097c22682bb04e9337634e86aa99b7051c1114cd9889a0afc2574cd78b2e191266acccb0829334e1f9827b06053346316840d0bae1992650c2411941160e2c985830889333e11784e90c79333620b8ccb84b2332638c871b0dbd331e31583f50b121922662c3f109c21cea323c3f90c8d330e31586450c8e158c23184448d07000c3418680998318b42de866507ae15aa65fc4170cae32f66278710997702c438a86a58ea61a9265cc24f0cd132de22f8282996b030c0e7811b020932ce22780d0996309343314caf86aa0ee2656c0c309160464081441f8b72107c2574cab8312088a654c3f3060d329e2c88620994b06040ef4ca3806a0232650c22904b1327e01a83590119327603b80a48cd318b43344c9b86620f8a64cc46505fe0a2a64bc46d006e0a1a64ac70f0dd5324e3ac86a8992312246454c8f82c6057c1114c8d98ee09da645c26905391db61348c8a8c6f189c31b46fd8eda1bf2645c497053901ee03d809e991301dc04f4c878112021400f4c8587e60d72150c2690541320e63c84168e6709a424b82a0820f030c24b81068d3b1d2434e46fb8ece1bea363c7490e651a3634686c6990318ac3234c7f8eb21b9263ec497020931ee39987490dcd1c163b387048d7b1d7435e4c7998a21c4a383c71b0e0d1b36383871b0d9931362148c4d0dc5198e316866298ef1b943ac87288e7315cc116863a8d8b1ce42a144c98d8a1d4c3af44c7898e10ac2644765885610b4295473d891a177239cc7650ece1ce2345c68b0e791946314840b0a2e194263ac1e7043e05a2639c0c5018e088a625c6290a2e312a638c6af0eae1b8a637c62b047214143244c6d894a1512635cc5704a931a60c98c678db21b0e3ae86c298cb09ac13683e298c70cbc1bb4c6184d2123c62fc04d053931760c08c5b825608c41114c598c4e15cc12a863918af314436c4c5588d20a22623c7570d5d14ce62381fa8a6314c421a85328e3f1b5c12a46e18d1a1b8233fc67f0e3e10a23b6c73f0ed91b063b386c098a70cc41af473b8a8618f439d8c518eba1d6a627c7670ec931363ab871e9897090c205865718930964623c7650ece1b5a12ec32904b7100c20b41fb84ba07ec12d441b8a36151220cc41b07821062622c23f04b5) (ReplayFast.packedGroup 6 0x1312357cb5b01522d922ddcb9b056a2b021bec351077501be22f835306f9010e3b386cf041d00865ce8043004201345b28ac1171a01bc05ac61b1ab101be5c68ac1009a2d946ac82d1098900865ce8b8d1a922e740218b97016a2e042418ac1171a00e42dd8b35024600845cd86af015a1bcc5ad870f0e9a07e40fb8d39035606f45d28ba306d215842f585b880432e74560802100862e3405a8b81172e120c2dd8123166a02ec1308039146e07e40fb8181037a073404e806f0346088c69980f30d621d646984d33973a05440ab8ba1090a154426a852e80df120c05d826116b634cc07986b10eb21b9418b8ba1090a1544260844708be2e5403782769a6705440ab8ba1090a1544260817908ba08c40dc46af97362e5c6968317174a2e8424385510d5d16ee05a80508237158c2ed406f88be11740378b94816b2b040258b651ab2012c5b28b8d02362e5c01c861b01522d6c69081f71746186c51b81bd03a22e942b085bb0c9602d40598ba70cf219d42aa86489a631b941dc8d1f86d634ca685c43d0a5d010e0218ac099b7030c63e43658b9a078a1b0c36107a20d9265bc5cd071132d61338288989b10b429747478de635942dc436b86a60d541b58b948e8b068c0fc46f5899a13b2377c4cd18991abe26084c708be0b5a262c1231ac1108e244826905a2342a210c261037e1d2469f8d1f0de501be1a18ba280872e740218d5500de0424223842109121cd435784c0884313145d2806f08422e045c6803f021210745cb84231a6212145d08d6302122e342118557098e0b4c5ca84551746356c5d34423974a00fc2238423083a28dc5cf845108a62e8c5ca8d5d086e12145d086ef173634b4379870f0d6e35340de81f68ddf099c1698351098e167c65b85990ab608d432344c580de2e340848447083a121c3a384c5173e114c5ca82d3059e2e6c3778b96884301bc0848447091613042628b8d196a2d9421086af972a114c6a58b9e88430b4c6ac406f9aaa01ba1b5c45517450a7617e83e283b716f4222406f80de354c0ed41d982321d120ebc1d703b2088a0edc06f084610745cb804103b6122c242848717022e845d28d370042015c34a868f0e1e1d5c35b86af01de146c5c681230aae24520edc06f088e2e34091874480df2e7c2298b9504ce01bc244829c80df2e7c2298b9504ce11445d18447172e01bc21b84871a6e0b4c1a8837d196e16642cf83f9046a02da037c041173e114c5ca84511746108420e806f1736347434b86d50dea34b45d285630842107434b86950daa1c3c37a86b7052234ec1b3836b03b62e02037c04100420b4c1a880570d2e1b5437a829106ce0eea021cb9d00de3554021845b0212336c2448d4e99b7010c3a38ba502122e5c020847f1a6210d4245848517022e845c68cdb1ac72e6c69686f30e1e1adc0fb80bb037a353266dc109171a07dc2ab84c705a62e5401080bb174a11fc020826108b628dc0de8d6302a2092c07986b10d721d6436a86e50dea09d43a482eb16ca142c0e4814d19b5358e6b18ba69acf1d6439084288b7711fc130874906e21bcc2dd8d658e1e1d326b1ca3702f207e40a681470302088c12686789ab718fc33d4d3188b604246a7474788b6042424387458aae13022dbc0c30209010e6aa80428a3b1d5c3a34043808612245cf81090a3a2e6c39a8b950052358c5d28d31170200fc5c685b71ab6130422e8ba30bd6158419f8d170dd61c3c3a2857b031a07d22dbcba5090202ec12f8b9b037a356c260842d08ba2e8c2f585611a2e1bac38787250d6e1d3421480f30b6e13340a8864b0a5a2e82698c0430a3a34c26b1c10917362e340558b651a73074c0fb473589120b3c22f84c48a3b34e4021cd55172e01041308b9f02122e3428e8b810176120c0218485090e2e845d284cd00a607dc39a8b9b1a5a02b43788b5b0eb21c840fc8429035615845d147358e6a2e7a6a6c0f302ae2cd239ac4851ab6358c5ca8ba1037a133424180bb04c23534375870f0e6a1adc0798b1902a2146c17b8179026e13b26b1c2d31ac3356c2634d5f86b206ac2cf404382122e7c28e8b810906010c5cd86ef83ee01040de80ab015a2d945ad81d3174a07e4696836903561bcc5d1870f0bd615843a685b8808707dc5cf80210a3a2e0424180bb008209840de8043174a3574216845f08ba2e545d185611abe1bac38787250d6e10a407984cd0ddd357e1308d4d173d1bbe5d081510aa214ba021c021090602ec020826103a62d9458c8d5d08be2e5417b82750dc61d5c33e86ef0522024c0218b349abb13046adc55b174d147602082610186122c65a810516ca07445d287490de21d64372851d1ab302ac5cd451d84c200840548b5b1a6635345ca845f06f901be5ce806f0a3a354c6aacd491719354e5c685570912116c6aa4d51899e142a2fec25f005209da28ec06f173a35445c0851d1a8217f469b45b3899e14ba28ecb971a1a120c05d804104c2015c34886970d2a1d6436a870f0e421bd435b82911a7e03bc0a88d53174a16cc21484cb0a3a2e846abc549090a14ba6a9c483017603bc0a882611aa535465ce848b1aa22e3430d8cb51a5e2e6a6a8cb9d091601bc22d8d5117190df6133837c9aab048c2604d53890e34ec21e855f085214745d085490a5d354608d8d4f8982352e2aa8ba683b717840ed8b6480df)) (q (ReplayFast.packedGroup 6 0x1c6c369407780ee007c1fd82e7060d06660e3822280a7103465c404599d612ba010cac1008a04245c68021008234e45cb4021958200840228b8d146e04240878b8100a6013c24b81051a6e2d940548d1880c318640fb405380422b045cb8045021e2e040618b8d0212014c0e7804b0e9e03fa029cac116ca35640108ac1008a043c5c08275166a00140088b65034a2d6c5cb82b708ea09845c68109146e34845d1844b00a60a6c5d287490bd21bc437987590e1e1b9434d872d1a3e12a404680b30a6e06646478179163204dc02c80608537074430381f68513030c0e88495020109d65b28021158201140878b81146e04245c681a516b62e5c059810509223512082c0c3020a040c0e38c8e834b02a45604045958200840d282c3172a099c1658b9b056e2e5c1518b8d06ae0d4c01a8289088e10cc215846508d22e7c5d1829b06ce0de41bd8ba516ca11cc13a85e90ac216e43a587370d6a1cac02284ab170214e408b804f1a562e821abcb8d158200840d282cb17360adc5cb82a306ae0dec5d3861907790d5e3578ac0853f013c645429d868a09de38981d38eba1bfa0d2cac1053e2e0401f8021053e2e0423b827704d2074c0d28b9b15820d5c1dd8b5b06d62d941bf838106fa2e541b4829c86fb008466c83698e5a1c3c34a8d1c86af00842f68ba5070634ba14fc277171a06945cd8ac1022e350213bcb8d03a60d9c0d28b9b1582008424c8b9705ba098423a804105221bc437987590e1e1b943968d3b015a2e8c5ad82771a0633642238b9504ce00d43a64277815a2d6c01085e70bda2e946988b95089a00a41d38276853b00d40108a37095e346c223844b173e2e8c1ac828b19320a720e9c1a517362b040108b8d06ae0df40e98ba508e6107c03b8369009a0a7c64e8b81037a02ec01f80f10d721b543978c9e86d3107c01081d3174a11cc1be8357171a06945cd8ac109322e5c16e80411a5a0da437987f1134623cc38781ed0e5a327466c84af1a7600145ca84470e9a2e8a20fcac1034a348c5cd429f822e34da0e9c37d06ae2e3456081d307762d6c64e8039009a012c5cb8b81053e34721ddc1a5173602b4560437d96ca0dae0d28b9b01562b021abcb8d034a2e6c56080210bce17b42f78ba517462e9c2b180ab16ca074c2fd8cfb09262e846a18b96869f0d5c1a7429f8176008423a86970d2a1b54387872f0d6e346c25880ef173e14dc0a88d4a834b2b040108c8d053e0d9c1bc837b174a2d9401e8b8d034a09d46a4836a84eb06f40df8b81022e336a0d2c02115820a7c6468379174a0dec5b28b8d146e179c2f48ba7174606945c08d110d621d6437280a916b60d540d583bf085e0b3431f8b95173e2c64686825f089a0bdc13a41a58186013c24b811718fa040c0e38c8f034a07e21b5c473083d0a7e6468ac1171a0a7c01f8d39022e2e0214fcb8d191a2b04010837d16ca0a7c28a84db174a11cc62f804d004232740de81cf170202ec07886b90daa1cbc2578d0f08960dac5d186130775145614f8ac10042179c26d8ba50bd22e8c6578c5e89b70a7c646837d16ca01345c68ac103a6327462f429f991a0df45b2804d171a09a456080210d221a5c34a829f0eb21b543878b810e421b9439786b7017611dc07881bd193a02945ad8009004a14545d284db095e343c223844b089a2e8c6928b9489b709a401085a90bd22e9c5d184db172a0b3469344db8042097c2268275085212b417584cb0a6e136c5cf84630b7514560268c9d16b600842498cbf0bf60b345d18b9508960d0c1c5c25f04ed0df65c68c8d004234d45c0847707162e9468886b90daa1cbc28a84af1a1e112c2268ba3172a184c1be451587162e9456080210bce17a45d180a9195e2d6a1c5cd3517022b045c68c8d01522d6c2498607004211dc1de82cd172a097c226802907161dac1dc438b8c0e008423b80bb1a7a1bac38787250d6e03bc02281bd0bbe17841c5855f174214542144d3d8c0e34f269acac1171a323451b80c3009e125c08b8c7d020602a40e38c8f1a3302cc5ad429f8d2e1b5439786910eb21b945c68c8d04d22b040108a370186013c24b8117053e31f408182cd03a2071c0b28c8f172a2e945d0825f089a00a413b8473095a0cec68785370a72179c2f48b9f174e2e8c231814d1a3134ce05d80f0991b2b040108b9704c211d40208d351919317e62f8b5a991b2e5c6a68b97171a32345d2802109321a5c36a872f1a662e8c30983bd07720d4416c4c8d972e2e343038c8d03a6177c1c58d44991b2e345b286071919353656080411a39352e28d8ba1091a16ca69ac3671a6a0a426a4c6d50d2e34723a7c1651a89107e397874f083d350669b8d2e9a77112c2f78d02993f33642578b9508962e8c0d58c9e9a6f030c69b4d39807e34e40618b809a7300fc01e8b8116ca34de0e78c7c8d031a0437f4d33889617a46814d318ac611a46af4c8d9582008424c80a916b60ef416c83530771317e0128056973b1cb4387869500ad1cce02787328ed7008419d835306d62e54256825f005232322ddc63f0a0d131634b876b095902d63b58696804316ec01082a3173a12241348c5f15822e345ce80b50989108e026842298bf317c5b24cbf84d201341c1829e8e9b0d641444731880a32fa367c7590e6116ee5cb80210b7613146a08b9c898b2e345ce80210546) (q (ReplayFast.packedGroup 6 0x2a8c08c8c3902222fec5da81cb038e1d2a08cc10901de1d6c3a78bfa817303bc0b28491161602e461c8cad023215440258b7d03421d6c5fd861b0dd906860778551189902e6077849116ae2c2c05c81a105460adc14f8c2083432c2c2118b2a817303bc0b2849116ae02e45da81150206013c08bcc21061e30c205cc0b917f5041621e842d0b3d02e63488c931616009c05c8137089e079439680ef02ca124408b8103009e308415b8475095a14dc0bc40ef987a04140d18c390eae03bc5da8723089e11c40d084ac8e471d5c595810516161cb40f28b570847008c01d805681df30f40d18c3901de068629e8c3081df03bc61b842303ca1cb43ab8c3d034630e423881050d7612b460a8447089630c401b8c3f061a0d446108723196903be5858c3d020a06845eb803f0eae2cac0778b568343108c3b58b7d1546012c08a8b19182a00dc0d08bfa88472c2c211875716162cac011810500ad1dae3ab8b0b1656008c082803d00ae2fec4d18bb5034630e43488c7f165630c435c8c15006e2c2c61e81050eae00f43b5844b187e111c5604b198d2231fc3ab8b0b1656008c0d18c39089a0d0468b8b61187e00cc0d78bfb08d604740724ac1823a06a40724a37806e32d24d1cb0b007a1d5c5958c3d034630e4082844f0ed630c2479c02300ad1dae01184710a7a131626280568eaf068c61c874996161cd61648c308ddb02ac61b46d382ae0c2a2fcc0350de10a1e22f828688fb04842308455834e03920d1c1a302462fea077c47d004603ba0d1cc3d1862268c5fd8105034611543a7873488ab30c45958b0b182a0c1415e87488347068c5da8c3105462c2c59580230bf2041461e80570d2231fc22a8a371829115622c86d2834730f43ab8c310ed630540d186ed08c22c2c59580230bf2041417880570d2205d463f84c119ca11546218609187d1dae3768461187a1dac61888f3146f0b3c4d1c30d184123ce0ba84c28ed730f43abc4890ead068e151876b034630da3b3c2e509611d160c081e08ddb1184071803316c200dc60a80e116162cac01185f9020a2fec0e681a9187e11541a1838b0ccf1bb433380568bf32c2c211c03b16ad03be0ab805719e203ba0d1c5f91885041661e81a30ece30e40028109161604145eb810b176a00cc5b083810ead02b60568c3687032c2c05480ad16fa108c61b410589162c2c551838116fa02a40558bfb16c230dc082861b0e890e061c08bfa8ecf2c2c0888bb500662d843ab8b0b17f6043c5eb81091a6e02a45be41a3834630f20e6cb0b0ed630dc30d8767039a30823b5cb0b058e30c23b3cb0b0e6a30543aec2bd18611d6658581cd856230c20d1cb0b02122a8c3ac8c39039a2ed40858bd717f6122c1c08b5716fa02a40558b61186e186c0fc81a3020a013c18b8c20839b042423080e501c608c45fd81450eba2df45858aa3034e065c5b08223015a073461b861b03ed1d7658580a917f6069c5b0475996160424551810f02222f5c5fd8bb50342013c3abcc21062e2d5a0d0c149020a10ac07280e3032e05146478223039603fa0a4c1490342037a143c2cf050d1d3e30b8c428e9b125c081474b81ca038c0d0814504451d2617888ee8e7f060412581e08e730f3c1c3473788c2038a1a0c341071516de2db810301ca09d4071472f88da0392395c46d01c51c960698bb48e470a8c1668c15186214f435d430b88ee043c0774305860a0f4c18546c98d921ae2390c57d08891ba62b08d170b72190c374471b882a17ec389471983120cca387c35905151c3621a85068e170bbc66f47098aa21d6a37fc24d04451be6224853f09511ae601686b88def11541c546f381320a42375c353196917e630a86ea8237121c2fc811a8de30d6462a46eb8ab6131a02dc2e700b51b96192882a8dab092c63a46d385e23392368c60f06c51b2663b86bb889a12b235cc2f119bd1ade23282868d6b05942488102820b045c08246af8c4e3312288c5e90a21076622d81d88d4f099c68944218092108234fc2610e9102e605c8cb28d37189c66746978c56335a06ac0b901a9033e05c80ce81a702e4069427184be09c2139c25f04e509e612f827881e702ec07940ed817603b2148c261052103be05d80ee8ca718a432946558c52195234ac6270e7118ee313863a8c7b189c31e46578c52195a342c71b0e3119f638d86a68ccf1b5434b46658e1e1a7a330c73f0df1192639f86ba8bf71d742fd420f8eba083a323c75d0ded0f363b383cc8c8b1d9c36446438e6e1d2a320c7590d3517863ab85e088531c9421446038e4610a21e6c709079917ee38583cc841f1b4410740038d0a000a2f0c67d000516ee0248d3e8b53030468043338c5e0cca2b5c62b0c8d157e317856a826b031409a45158c5a198226dc62d0cc9135e31686668207030c081410181860402174c26b05d1039e06080e681cb030407240e181820382071c0c101c503fe06180fe850b099c142428b84ce0a2a258c63109ad10ce3158644885f18ac321441f8c5619020c5c0c703150ce6136833881bf030406f43bd8c561922143c267050d0a0e13382828777124c65f43818096180a1bfc24d19a1041e027810686fb099c64b436b87f231ba078c21f0436077a022c4770176011407843698a7212a20d2c3cd041e069438643578bd234a214dc48f191509d61258c5c834b) (ReplayFast.packedGroup 6 0x342e315823b077a140427983e3066a1112682c3e90656105a366c40506521b3267ec089016d30e60c0808b18710a0e07a8cfc83cb10240f241ff85060fec0ff4d01880a105267dc3d5016d33c6194839b0831195620a8cbd0ca933be1c88c628683090c1a04ced9992105a675c58b085d337611481f4869f00d41a786f699b314142b54cd7849e149433141db8b86076a668c5e31525333e17e82ff07c50a7e03c829e8e1f00d4387436988920da2662c099110931d62a68c74997f123c2954cb388e617a42574cad8b1210ca009c01500251bce6238ce30de616ea64fc44d19c9320e641863c98bf116c30b8c5e993b012c0504b35806e2cd264cc55708b6142a64bc48d0a5d2cd60a58b34958311ac560469380c61a743494c9399de0342072cac101ca069c1af4c8f8892043c256474d809e1d32646c13d18fb1afc36e4c75891e16ca637c5c50709317e2aa84c098bb133c6ab4c558cd610ca354c6a9019d310e6768272987f15f42af4c3d99ba019261cc1eb03692e560198b94986f133c67942db84ce09a416d4c31886a143a610c2f70586339234bc3f5046a1a5a60cc1a901c1305627884f908891dae338876a982719c411d83fd173632042be8bfa972b06bc5ca42fb87d20bea5fdc4f709de11125ebc5850b2a11124c8c401080a26425dac4370856167a0d2c24703492e9e05b85f906090e1e14982d483ff17e405b414387ba0f641c3413f828607fc09f4ba5880a226a5d1cc0b15f20aac60c4ba1857a0aec5834aed981a2bb41648c12973f079c0f080f503f12e6e11d8432972f0cbc1ca8348970b0ff43b54ac5958a2eb40878b84972b11ac073469b8b8a103426d431587d20c5434d4b8d89f60c025c0c0f503c52df62928b7c86170c8c1854b7d849e135a5b2c49502012d861f5869496b7032c0c84b57825203ac0ad47498e921d7a0cac22b0196065259ac46701c52cae1f8863c9633119c0704b0b8b8e136a551c46b08ce0ef251bc4d90281069620281a493470e841a44141825205023b5c23b19011d761f8869a8eb308140c942fb85c60bea3abc32f07260dda3aac58b08651d3e2318d508617090c28b840b06151d2e1e483488e931c041a44735811e0dda396c0f719f91076204841c8e4b090c32a443d881610f2391c22d0af218ea0d0c1a106ed1c1e28c86568dfb0f6418346f788ca32d2378c68d0e051bb612a86eb98ae18f2366c51706151b1617182f8850b08b4142863a8d071244080441b8646106a264cc4f0cad11f63708754887b145c32b441d8b5619521c0c5750be50c76171831c8683146418543158ec61a14208430b8d8a195a174cd0502790b461cc8418859f1bf418c42918a3e195a142c4c9032507d61f785710c7507962da8654838b02640e241cd848e06962d6865483431c1c3b7418b88d603820aac75f0d1217da08bc2e907c503be01980de81db118407040d381c2037c2158005020502e619781a4816b01e40c540758342088a039c3430ded009658580b917ae0094039810b00ea00cc5da407397f602d45858b57007601cc60a802900ae0794396868f188e02e45eb80ed1a6606f40698c39089a12bc2f381f317f602d45858b57007601cc60a802900ae1a446498025031a069c39240d381722f5c5858b57007602d40398c150052015c3478c4701da34cc0de8bfb0d22324c63f80250ace03bc0918bb503ea11640c680d281db2fec05a8b0b16ae00ec0398c150052015c3488c9318fe009405c8bd7083a11dc61c8567176a034c0c680ed01de048c0fa40ef961600a430d8611186e345c61f40ed883a2c2c0398c15005202d45ab803b00ae1a446498bfb004a02e45eb84771872159c5da80d1026e1a3c62380ef037a03b40a88551024605e205ac073182a1d74585407380e62caa03ac02501722f5c585810b021e2ed45fd847d187101ce012803501722f5c5ab8b0b00ea30e4087847700e61bc461f844b022e30dc16585ef084602d4257411780ea30e4012803500e602e45eb8b0b021e2d5c02c802300760d4c14282eb022e1a4439a8056822f2c2c011864100c501ce5ab8073186e0b3408b4073854601cc5fd4121886e342a039c0b917ae2c2c5ab803b00ea30e423b810f08461a3c6238d33037a0794396802500e612bc2f385ef03e606ac61f407596ae01d408b40ad809a0e1a03ac025059e01bc61b8b0b192201340558b7c804b2fec5b08b0b015a2c2c054802480e7111c227844b176a30fc01b8ac080e311b451b402596ae048461c8b0b004a00ec05c8bd7021e1d2402b868f188e0c2c05d8477071e34cc0aa8071184203bc2478b7d009a0dec1504071804a00ec02b868f19c61a441308291062a01ac341807100ea01cc0e286cd06ed04865858381184202e45eb8121176a042c0128b570076048c3ac8057039a03bc2a8869118fe2d5c08b8341186e186c16884c686832c2c012843d088e117c1a0443d81de12143ad84c30c220b3c61f8d171829048607784610242154421e4341868230522b3c03308f910f63a7875a853f159c0c541c7806611ac0d780e483470b34375414988da00dc1454119826a088a05cc0ef09222c2c5518165017204240818101001e001408c8551187204445fd8bb50396071c0a48223028a068626a8134823303bc0b28491189a03bc0b284910212040c00281011616)))) (q (q (ReplayFast.packedGroup 6 0x101420088cc9be70d440da4df18096264a5f2c49708892b6656b82a915b12f7e5ef82ab17c9378e6078ae91bc62c026f7c235077937766ee876e899313243884ded880a1c926f5c4191bd333240fd4de787fa0ef26f2c3b505b9378616c826704fa111260dc2430e61172e2e58304981f378460782ab1835378e1548af09bc30adc1618c02901f0fac1f3880e986308a46ba4bcd88ce143a4c5c3eb07ce262a5dfc227108d2ea61218cd4930b0e8c1cd89848b9700dc2e547f987d20f9c3fc4b8f846a2f5c1de4655880a19525c1c42b18612dfe1088668959f343433446ff8c5a060437f4acb959e2dfc086811115952dfe55e810f16fd2b3e5c78bbf02162b72561cba9158604340888ace95872b0c0878b8297532ea4580810b1799172e11880350b9526861d583a3075226826efc3eb07d222d24c1c3eb07d2260a6eec685082d376e62b81fa9bb310dc21585989baf0eac1d188be9bab33741148c6a9ba709046508d81108d37461f583e907ce26c26ccc6850831270e1cd83ab0746270a4c7c39b0756263a2bfc57f1b311076624841c87270fd41c94dcf848623523a7cb9b0e9e2e126e6c4630a15372e02a88a09b9304a40ad4db58e562c641824d8f87ea160c2194b3f81462dd44b3cd8f110115ce235859a830f061c6da8976830f15cc4b34075802e061c03a435d87ee0d72599c40d09ad2ad65998b3f02222ad26e3c5030b0e10ba1a0c4d906812b260658ac89b8b315c3a84dc3846e347203dc04b00f524e648680cb1271259e2b88966832708940c943cb89c631620e6c2290c79054e6278153079607326e0c5bf066a0e122b4c4930ad136fe0408b969a4f04a4115820e831f1af4107818f027926de4db89b9127613944ec49b7936e138469349b7936e24e266cc23919b136f611c857d086536ee11c82229b73119c2834dab8b8a36aa6dbc5c70cd136d62ba89cc9b670e7c69c4db180fa06426c6c2431b190a162bc83ef01020a126d7c2251ae9054e0be81529b5b08b45954cad87ea32b2365c0990d9536ae1d88d1482a718a42d681529b530fe42808da78b0e107a6a9c24d1aa51c861fc856b086613cc28087209b4b15d40c94da3891211121c9c589083d0e061c983808d97091c2da86cb03c936860c4857f0665367e26c83048b1b16342bf89a49b3b2d9434186689b37091c21e472f806e1cba6ccc58d0889365e1ec83029b2b09b4133835a9b27090c21e4d0f844e04f24d2c5271a1d267e11a8d2f0779041e083899f074e26920aac4a503ea0e9c2b88154936f13a44db4d918262016a1cec39d1319363e04c88c4990b01f405b41b7875e0cc413d8c8481bb021c06e81b69b1b312432b4d138466344a6c5c1b11afe038a284c4670a1116060c0858f0b0233aa6a3c6311a8d362619883af07e609ec1ad4d8787e6314a68bc62f1a2d315611a858b18a9326e1f98c9a9b0b162c3358b9a9b0715bc33f4d4187f608cc6a041c58b5e07126c0c22704b135ee2c883f71af52c2e1268b0a9aff06c423581b49afb06cc11180c9024e04f26bdc08b18a534be0d984671a5d35e668d822286130fec1844d7787f213ec1de4d7584860962148c2490521054e1228c4f0c8a054c021413b825204ea629c3b118a535ce2e381e09ae3148c3314d6f87be0f541ae4d6d874e023c0574b07890a2c1a6b5c231035e02da6b4c439087e14aa6b2c4910a59358e24584c09ac30cd42df85811a61357e1548aee9abb1d6c2608b07890e19a256acb0715a9356e36384ec9ab3128c2a24d578336088a6a7c1810b8e077a631c26f068d0eb61ca8c62820f0eb41d289ca81ff2d9408380ff00960e22583cac9021a2c1a6a4c1811a9209d43178d4e9aab08a431d4d538bae19a26a8c58b0ed719c45cd465389fa19c43b5415382a6194a6a7c18104ea092c3188cea9a9b19ac2e380a70865134626881348e6b169439a4d2189f615aa148c40b0521031e0638d208dfb0f3c37e4d4b8c6204bc1114d498462036c2c781b29a8b04a409e4d43814e02da0e1c66f0b39054e10681530385350604380b69a4b012c0814c7b98f613b268fc083010e007a009c24d030212f43378d250b3a171c68f837f0a42148c0ef81e1002633cc00e80a09a7f0f3c05b4d3d84f60c1269dc24110b131362158c4c9a7302640574d3781322dd269ac21f042a06ca698c1850abd34be0d981b51a5700cc0714d29847e096233ec0af0cfa1b7a693c4e3126134960c285811981348e1188d138116344a029c5c500a534860c1801e9a3f163c30f430187e609ec180835a9a3b0fec05b4d0d8baa343268dc2e505ce04d268cc23f1101250e120823f1285345e0c282228b97172c0dc4d1387ee02da687c5290889065e0cb814e9a1b17442224361876a0d82677c23f18d50c061ee830096571384595436184f60d82675c4450b8203e40ef45cb843e053a2e0c5c10b9611125d3c3fb174d1cc63148730991f11dc64749a387ce268a364c2bb0d9130e62c88c3883ff11a40ff470784921c1a659c40119dd0da623883689833112c65942fb86420bea369c03f0da5079612381e48ed708d4675472387fa1daa34fc46b183101ce1f78722805f00bc03941a3806a068a0ecc48b03b1011e023869e98b308a462c4ce198d6338214fc19f053d1c3e234870e8e5700dc3954b9b87fa2e6a2d4c0370b51) (ReplayFast.packedGroup 6 0xb6e25e82da893f06a46b785a0890718642f144558c6218b40b28d64884f043c526437d8066115210ec673140101c625b844480df0a8c037837d00e2087415882ab14cd08764f882a513d501c6151806f06fa08744f78a65057a29da037c2a300de01c4212c3e107aa0c0a037c21d00de384c21280450546109c26386151c2d01be2418425043a01bc24f89ef14ee0b1c53c4483884a0a8c0228483084e131a24fc49f13e20ab44fa449f85620ad45434427808a0f841ea84270e560c0a241c425043a01141ea83df09061cbc3688e128907085c1ea822107be16441af861b0369109e1f083d509fe0c1a212c425043a27dc53d82b11511109610e8ce913e20adc53b421d884a12bc0cd82a3043a29ac210c37d070701141f083d5166a0c1a10ec4af05460b241658421043a109c08783830eda28ea1c1c0c108da045451f421d8bce112c70884830bd208741c18a8e89070f6c13480c107aa18c41f0846d0ad22a42225c5e70c5e18b4534844b090629ca225c5e70bd2293c1c18a70884f299c708848f151a38442378045089612ac213444b86fa0bac022872b026e1ca4367844b093b133429c84ec88970114213cb351515108625782a314ce01143978071084206a41a88a54884b12bc0cd82a3008a27dc4f5872b0e5e0df4038842509421124225849d093e27e44fe84ff0b222452212c4af13d6384424789fb07b609a406083d50c620f84236856913fe0a8c038833b06fa0bac022872f031a1cac09b819b13ee1314212842713e20b1429e89f506a227f42f4857b0e861b1c27684ba898b030425789eb08da04544f28e11091e27ec1ed826907aa18c41f0856913fe066c4fb89f101760a8c038833b1c2211bc022872f031a0b144fa835113fa17a42b0857b0e8219fc26684bb966a27e2257c4af05760b0c4f844af833612bc4fb419b818211840cd44af857a2a22256c62f0c5a124c70c449580521c2a08ac6310c5e09a45f24045822a0112223cc77088d0476317862d0239077622584751a061aec2f3853703b9047624a85da808b047402244898c5e18b43038482870718bc31583828907124c1bc85da888f113416185fc8843112c54743bb8c5e18ac0d486130ae50e0e0d4857283470c1c1be419b8c6218bc1348da282e72e740cd411f861e0c3450d404593ce28e40228a4f1c2205cc5288489091e295c52d81a31c22123c52d848914ae047c3938c470da6285210ec62b0bce17a42f68a5d06a2376208fce110912295c08f82c914a5077670a8a6282e7294c1878a14823f323c06cca590a121564531404594720114528811f14ae11344f382ab090600a401f8109098a14dc2848a590a7e294a055c62d1ad10116318862f018209a40228a5708c2368a022ca39018202ac4f3803f008a297c240826902120b0c06c848f14b605cc35d81a38a6e14e42848a5882e70b0c014803f1739036624089e700520424318862f0182111423380d914b210843948c7f0e16294a022c269021218c41f0862f07b60f5431683bb0706124c2b482a30bca176c22384bb037a179c0228a5681570424317821d0c5a08840ee811f13ce28e452b8a3108ee05cc52f81a3095a293c25786b114a2124c05585e506f22952257c44d0c5e18b435d84af0a6e179c284873d1c3e2962358c477007e1bcc39344ad9c22123452d83db0182099c1ea863107c211b42b48a51061a294a0d1c2c3056e293c52884931c2105ce4f38a391462047c52b8109042e08846888c470e4e05cc25682a305960b0c15b8a55149e29440d185a91be601c2256cc1914ba2e540548a22884318bc315844d058612bc60c85e70ae629720b9c11f14ae28e40848a311a22311c39386b118fe11dc4f38173029629645028c21149e108415182cb056e01c452a8a5106a232fc52e8a5b0bd212aa210c449147228c46888c470e4e169423b8421095a32fc70fc53914b5308601184491841387617b8ce49c37154c52645098c6218ac2844cbf8c6218b465f45098296142270cc3790bc912ae22485390955385e5428a750556280270ac62b0c5a19ca210ca39146229442108a5e9c27384c4fa8a79055629a2709ce1313d60ad45324e13854e0b044f741a388da068a024ca3f009229da2f6c5ed14a93846318862f0182099c236844484e3114419f82ef04e10aa619584e10371066e22682a91a0502d60cd80b49c1f11dc25744c3890a153c2614e0d999234a2705c24307d6332a704c5190e6133de11784e303712b3e1258ace98b708c462d8d4b0a5d1ace34e86b28b7706f42dd4c71890633da13cc27918e203ca06ac03101a9381e0858ae29bbb10146ee8724927324e44b94ce187ba0f4c1ad4b9195be2e440858bc098831384620468187ce10043408b96843f08942718ce0832f08c410f81968d9705f43654ccb8452332c68046eb8452138c3758d809bdf162c6f74e058652145c12e8e038a861a2c38b4e01875610626ccc2571b321b7a6ffc24f0cc537f66da80cb004135d620c8cc91ae90e4e33883928ecf13cc3b342d19bd20b422c9c5010b260ef26fdc22504ad371e200839908291d2603985790e91353e0f58d4e802707ac0094d0b8472371a61cc2331871320e1fe8d0a8dd317ac37441b987d6320a063c2331a3e031c0dc4df987ce132620284c908292c0657482bb160137de20288309beb)) (q (ReplayFast.packedGroup 6 0x118412f80450c6218bc06080ed0e6e00342228071150206a452840b9809202e40cd89ee84e318c43178485088a1ff42a78a84823b01240cd8425023a155454240b9809227bc21280b9015627e208fc2710bde31fc39486f8823729241ea83df06b6290419f8e1b135d02e605c8269000201bc02286310c5e03044fb89fb13d6123c222846b13fa046c4f0853f08921ae463f8729095211dc4f2804f0d69046e2f485ef13fe27d424489e68173000418989e280e311bc2428487091629fc5418a3d099a158405d867e805f0114317862b08d6071c08f4001884a00040558a8a8003294c0248a7703362a241a18a8f00e2046c09b8a6713ba01bc0228625005e28fc66d804f037a074454880010d6a2a32000c4730ac2113412f84cd0a720da428887290e4e193c32686cf18fe359c28e849d09d602f400080bf0b720bb417a863501720e2a017c04914ee066c5448343151e01c408d8a67089a01bc017842b06c62a34139836886c7066c544844d00de0d8c139c72918fe09ca1b1c4770c6218b4254853702d614b2017c19b151211dc05d844d04be09a403780450c620f8431783db07aa03042b4837d088a2a44512848f0ac200bc3778a8c86870114317862b08d6071c529811f8776127a08dc04914ee066c544842500de282408f8a8b0236111c547411b8236294a08fc6310c562f3208dc07114ce18ac17b811b137a047c30c8a92823f15b453383d50c560f7c543835b067e26c208dca67089a13b463f872906d22a3417b856d07aa0f7c549811b0c0218645488a8706b611cc19f84a909c624b208dc93309c6154c4dd40718bd217bc5488a5309122a1a024c11f14121094038811b023e0124544847b01561154545847504c201bc022834301de069c5294343889a13b463f8729192a0bdc54783d50c560f7c5128363068624b43fb89b109be10a4271856f0951115609b811b023e0124544844d00de2a2c22a8a8d099a14e450482f718f613b222ac11f00922a2403886310c5a115223dc44d00de18c431680ab1516282417b84ed0dce1b1c2238137093a2a3422ac4a1147e043c4f84447808a1a7c5294049823e109423084af08c2047c08d8425051a01bc318862f01822a2c2238a8d08f6133422a8445090e122c5488a3f0092282405d845304c218b417b84ed0dc6338c33f8c711a5a15842d385b1150e2a3c30789be88ab047c5458447151a133408d8453084a01bc022862d001a1cdc09b8a0905ee13b440186e70a2e356a223c11f088e153c54944478c621214316852a823f18c4316811f088e12142a8852a888f046c22382ef05e210940558a0c888f111c1878a18888f12ac212828d00de111c08f84ab08aa109408e80710a7e291408789f88957047c2a9830f144112860b284910a69119e21280aa888f0b644cd411d8c6218ac6dc40ab8c6218ac055411b94ce0c3c50b407182361094318862b00e229b4055c467023901c608d8a67084a01bc0228071098a23ba038c4bb023601bc02280c108c201c453386310c5e1f042228485094101c6230811b14ce0114318862f018212ac22380710a7629bc24280ab0889111e0608045023611845338425088e13161798a068957299c53a854f09430c34537407189421f140388914894312f425a87c70889111e2f386310c5e18ac31687c3088a128453a427389da28220eec5990c162a4a08dc11b00fa085c67d4173876a243a08ec14b0a1d046e212806f008a0f5431683df0236071c0b9833b06b6111c0ee802d05e223bc3e1890504e60ed41d786e318fe240447d88fd188e1ca42d584ab098a047423a83290d911316318862f0c5603042308445090e12d42838024895701bc2558509023b18b454d811d0bbe16ec52141dd888e011408d81c707be0f540b9835b084a0a3403784c503ba0bbc16c88ee895711d429f86ba83bb01142558045038e2844262833b00de27840ee8a0a898b1314284c46100de0114318862f0c5618b406082ef11de1f0c48283b5075e111448088fb090e12d42d586731559111e022811b038e0f7c1ea817306b6109403780c1088e2a2423085671516142417b8a088a1318c4317862b0c5a23bc3e183b5088a2a4c250c4b50ce5111e022811b038e0f7c1ea817306b60cec212806f088e2a2c50482f711de0ed46684447808a071c547806f08ce0df44f881dd888e07720b9c0450236071c212828d00de18ac2508a8f13e201040148a090a122a2416c88f111ee15c40b94509808a071c547806f0c6218bc31580c108c2159c54582f70a9214222b3c461095f18c431584af0a0d152648187c311f211142b884b71201142631588f111ee0cfc2b88a8711ea185454944ed805a3872257c5551525128608d84af0941131623086310c5628342838549061a283a257c2f105de12bc50244bb851a0b62257c04509570df42338a0c8943046c212828d00de011447788f90942159c16c44a1884a01143e1862b120601bc477828d0c6218bc06084a10ae2240416c846100e1128608d8045038e297208dc425051a01bc0228a25095623bc08d8a2311f20b5c022862b12060eec515857112021864517411b944a12ac212806f008a0f541ef83631ade11ac08d84a1144d12ae1788a028237183c31688ef120224141d788fb023616ac51644a18c6218ac23a8a030d9214dc29f85071451) (q (ReplayFast.packedGroup 6 0x19ac1b4862d087e10e4218801d002a003400c824d0b8e07ac1568ca50302028408d860b036616dc06b86fe87cb0ffc0f583e487ff0ffc12683e484db09a4136840d0b8a0e321ffc01d002a1a6c05082ad07cb02946c2836986d20f6e19487ac86d3100c3dc83eb082e1c743708781042e1e2217bc2b715cd0b463358cd8843b1fac3f882e306de1c6a0ccc6610e2d029617a82d105ee029411b823b08061e543cf87b90eee0c841cd8314814b0bd4168866f0c5a007400a821d1616319411080a507ca0fdc20187950f3e1ee43c0879b05c6189c197839b033228d438d421d87fe0bd4168866f0f12099c1b4856d17360d8c3ca879f0f720c841cd822908261c4c628821d0c790da61ff82f50f2a1e7c1f483210736104c3898c5106d235543dc436987363544656877d06d21e6a168c78907b619b4110823b081a34843d987950f3e0c8416843db85ea0f6c3ca441d8ec60f7e342811487b70d8c1ed434385460d0a1edc32108061e241eacde9082d0eee11280810aea1d6412b438b8642105a1c1c3ab06f337a420a436981021a021b1c3eb07d21ffa1aecb9b0ab20ef21abc4fd0e450d4e27d872283470fe40d14351874a01540584343877e013a19fc0b10d4a1b6c12b42a7854e2f7c56e42f784d2007400a826d0cde0dfc20685c5013e0e3217ac26b04ce0fec18142ef811a02da139c24304e50bb6133826d06b90ad611d80b685670fe462a42ad830209346b942a795b20adc1618bdc84e7089420e4271845a31ac03942218c560ff4632421d981a0bdc5934217845234a2107c4051751077612484c88397090c32a40d781ae03d409a41b5849a353a0d4ccbd0821068e13582671719066e13b8346833302643cf4173981e0ad416582c11809047615382b315d5013e027811c8237103408d411d84d2099c08e8ae915e20a9457b411d84d2099c08e82b1057a300a08ec26904ce30241558c16809f013c1348267023905261618d5e823f0b24572411d817e2b941568ae6817f0ae41538aee809f0b0402740bd817a02fc107411b84d209b4637411588061052072c26704d20b5a06cc3ab0736205a05cc3a30756202a055c32106521ff2038c3a30fdd01be1cd87f0809f09a413382c7056a3002024c1cb0331011621584350a1500fe01d82c900ad009e0208027192500be11784e307d618f2000c02f14a600fc02280010e5e11b41ea83df03520df41af806e807f00bc024803f151d0126017800108da18bc315835103b900fe01f8001008a1cbc10b82210ada06d41a9806e807f120c0178a92806f07ac653402f808a000401b802f007e2cd453e403f807e00042108383059a01240a4403f805e036201bc02f0002011459a89f914b200bc0008045166a0e0c0a484211c221cac01b8ac100922a8416983b5152e0c3454f8491091a29140ba8025021e17a40b98329122900be01780011c2200fc0cd848513de0c344fd403f80020e0c0a48421005e00fc02782dd0c5618b41da821c807f00041c18149084200bc166804913cd00be00080450e5605d4017800107060524024842100e2384452b819b090a12dc01f407180e21084000407187b6000413380c108da0f5431883e1093200bc16e856909b20114397862b0c5a0c1c0a48049194e19cc5314049800211b401b804507aa0f7c072402f80023844022862b0c5a00bc16982cd0092124402783830292379433980ab00e2109c54e40ab8a7e2a72038c8ff05e6284a037c3830291013e000804502ea1caa024c001005e0b3416984d90c5618b41c181491bca00fc33a855c807f18b4315867315520c34542402f89b200041f083d50345000603780450182000405c8049033601c4017849719b6013c08a81bd08d61ad43b682a105be0d9c1bc803f015629bc1898a16815712543718c7f0a3a1ca40558aa506262872055c0ab06262a9c23983568157286c50f85e906d100be024819b00020304017803f04d218c4317862d091e11143b28553153900fe50c8313153100be03880b9000201bc29f802f147611dc087803f191e1c9c6238d33098a06f4024819b084a01bc022862d11de241416f838f095a112c53989010b6a0ecc47d402f800201c429f80490172109403782ef092a31fc3948c8f147200bc52480ab0df2047c2f48a410912292a055c47308e2292c5238489023501c6000807108ce29b41788a0c80e3109403880ab14d901c6024819b084a01c40558a9680e302e401480490336000403882df084a0114316844d19be1b8c63f8c470e5204744828467089a047402480b900de09c45228477007e383c69981bd0b5a12b40124271889a0474024806f018204542358aa1183200942448a58823b012405c8001084a01bc022810f01562964522802f0912013c35a8aa1004a2a7c23985e90a7a12a2038c049033602e4212806f008a23bc0558a97021e1db45224049884a012403880ab14f901c60248a6500e229ec226800101720b6412f842500de0114318862b0c5a0bbc24a899d0fd223bc3718c7f021e1ca45288a3d005e12845408a7f099a11c46c1836880e302e40248a6500520004212806f008a18c431780c108c2047453e845305de339437386c700e204dc1398a7f090a09c422285370fd61d6c542861505ad09ce29d86f480e301245328001023a29f417780b9005201bc2298ce50dc6) (ReplayFast.packedGroup 6 0xc4c55c810b1675110606180c1055e00820abc0c3018200842208139161e2c940ab8b1c888330bc5e48157169503163d480c50f0910ee27185c0818b03143da87a304520fac2ef85da818b16f4220843b018a14bc12784ba818b16f429580c3018a093c0b4452b8b7a1e8c2d384030652178c3b9852d0a561e422f1c2271b02333436f83e70d0a1e5c700823b0a7e1eba2efc5a70f6a05ac201832919ee1dca2edc50904b1170619483eb0e7516f63c287bb0a66364a2ddc2271895002e0bb835d04760ad40d5800b03f10da65908bf305e62ff2161caed06d230b41618afe8b6f2f0c7038b928b63030c06084388b5b2fe45e1810d1725169e12087788b432f445d5810b16050fc61f884968b37030c0608bdb176e042c58642e9845e1d7427482e8887310e456a8b89021e2eba2ccc7910eba1dca2c9c2310dfd163623383f704d6314a2c1c3f9077916063418b650a2915fe5e7863f17a10cce1fa85890ce20e4c27b84ef0866187410984b3066604fa2bdc5890ed515ce11d8de68adf08bc6ed863c88eb10342e2866b049e136a1e7c66b079e162423a456b8a0a0dac1ac83048ad313ec182444d83d611320a4c2bb029114b611c852c842b19b410a44ab849e12aa156c1eb0559159e1fc859281ab116406a418f8456063a226c24b089910fe0f5843e8aab103465c81330931153e206849909b515260c4855e8a7f19ac656453d8cda3482068c62b1b7500ae0158c3d01a114ee0be81928a5b0314060852c8a7315ac1de86090cf10d7611d83fd06b914d664c855b170914b6282814e8a5737a4682451d87d6125a07ac1e901e9143e29a855c8a170fac1efc21707be1b7a284c6df0d0a097227ac22919de18ea276cc791b8d0a161388205050913ae1d0847289bf0fac20a447d880633521ffc3a308e50ad61fe82b48037095c23e85f48017002c00d83fe899b195c29d841689931b846fd44c5881a36aa25dc62b047631ca1e9c67919010f3e2e185bd05ea0e4a10ac4ef07a6135c1e783d91902085425843d38422086c64083d3096112be2188cb0895b174c244431d86460c72255c5250cd105ce2eb840d0666111465c40f581ea329208ecb6b16ba02a456d40bf82e6378c05f811d15c90b5609f8477090a0b52254c62707de17ea099c1330ecd12861d18de908e5127e1cd8414893b100423944998ba6173c09f449784521bb224ac23b07fa33f2246c2770691122e26c8cc68333066417c4489881a1452241c3fd170a2e6c2418dcc886f01643498422882710d40f58181086e10ac2094483847236f46858c8109ea04fa23dc48d1902133c0d14477899e123c09f4475995a0e4c10982111982198c29182f488e70f9c20a4047808e0dc43a3400d801a2b3a063c00d018d11c60068b8e88db00346c7446b801a347a233c00d0afd114e0068720889b00342c04445801a2692221c00d0b1910fe0068d488863003468641db801a076a210c00d186d104e0068cea881f00346414363801a1702186c00d18250bd60068bfa85db003460a42db801a2f5a135c00d190d01de006807684d3003467c4221801a33ca10ec00d0b05068e0068cc2827f0034222401f801a007a06cc40d0b8a145206bc0d716a20c3c60e40d7861a0c4c5a240b983d63292055c3ef0e91029662782908143349c36c403180621ba2045c0cb027d01be4c2806e80e300a4621805680130024683406f930e0e544c6404f844a35d200eccd90c160daa00ac6711a4100363c480150f4e003403883f70c5a319420680d9014a0bd40558dea802b1e2400a8071003a1e9c1c783af009e106438e86e10f7e090c12b82251a261df2027c2f50841007603882ed01161e9c20187890f7e1df412182f5044a104c3ca825707d233b200ac0710f7e1e7c205801d002a1e9c207839b07ee277c632401d8f4e1e243df838f0486102c20782210f7200661f580d6802b007400a80a100e210c422187a7081e0fdc176826b04423194045859b00320bd41b182db0c4a1e9c027826900de29e410e8a3280e301c43d380b903461e24201880f082a1c74370843f0899068e0d18788884b305c18b8c26834701c43d381a30ff2104c22940b9884a02e2229c40307a9113603887a7014a1efa21fcc310f710d0e12480e58a3e1322038c79b00e210c422187a7001a039433d85990f5a0bd421f84310a0e00343d987b90f2a15c462040e580e21e9c00683430f1e1e9c038800d044210341dc80e4889737a412e426d861e308a038c7a700e21f6c3f383e70746112c13640718f4e11343df87a700e21c44627845280e334041c780e500e111861d18cd488ab0e8c28b84c888a7090c21e87ac889b0bd43fc444b8fc6145c3f34449880a1c1a223c2491c1101c61c7804f00e110e656a810b02222f52157caff02162f2a08fc2af023d109e1f7832f01021d22212c38f009e0b6c038442186420c943f5441386421e521ffc3fd0b120bba1f2c2470e610f6e701841886d32e84576426d84da1322184c2350ea909b6121878884d70fdc6ca426784522caa06bc22919a9003600a801d01ae027c136800d014a1eb43c0877d0f121e7c1128e0d19e1035e052824d01ae1a6c3d687890f3e06e66f48cf0823707b45c040d7880619ac00680a5003309ac13387ad0f721df41ed822d03720aa426c83090f29003611980a507ca))))) (q (q (q (ReplayFast.packedGroup 6 0x6640cd81ff07520e8c1cd87ed100a097c167880684bf097c13083530ce20bd41a38293180d07fe1d187d8815b06640cd80ad07462042056c19b0406066413180ad03fd082e33580d9170a123c16a40ad815a0e8c1cd8804815b082c056829307420b5611d866b01b2111417a84cf08e102b6105838f015a0e8433580d90d36133c16a40ad881a19b427784f71736120c244848f08ee322c2b280ac85ab093c247852e84172e1433583a083ff08ec1c782d5041619ac5cd84b7068e11ec0ff44b784be098460342d585aa12dc276c4ed056912de12f8261074219ac60342d5881a0e3c25b8347074219ac6e08b9b170a03642c384cf05a912de11d838f074219ac23dc445096e0b72132c65908f5098e1d1880c8333080c0cd856f04c61edc11d853f0af61624663881b09b20ea41cd87f51032362440084030331098e2b78203033609943db419984be098c1f4832b03323412132c39b07520e3c2c4857b07ee16c41988d7b06b6099413d878c84cb10143148265059e1e1a2d8c813059e1f72181c27b19c20c0a132c7fb0f9e1f841f48265071515be3d883ab03350e861d183ab10110b36271856e84cb099413183a08407080c1f586270336099413182cd07460eac1cd87b10f321e746bd877b0f0e100c20b83a18e221c741e686e1041237ea166c3ab071e0ea41d1839b0f7a1ec419487ab0cde1e343cc879d097a171406c85df0c3a1484226420b841620541d0880484170e641c888088407066c1cd879d03360ea41d183ab0f0e0b3c1f5824304521ec43c687990f5635ec3bd8dfb0db2314431d856d02ea36243ba875d0f25066e10587a50336382c3c3419b859a1e743db820b0f4a101415a807d0f0e080c6f5819b0f3208ec12f85b11aee362416783250fe513b601a85f90dee15ca101c79307d21014101419b84be09941f3819b08e5082e3d285e30f6217b41f3820b0f310d8e2068d53049a175c11d86ff03021d140f381ab0922059c1b58d1b06c5082e2f785ed07d2082c3db84ed0faa20042fa83750ff517d63368b85173613bc0ab84ad8a4612b2276c20b0f6e1e1c11d837509d917b62f687868bdf0b343ce420b8f4a0fac3c382290806082a2f1c2cd0bc61e1c3db87a507d617b620182028bd337143ae45e38bc619ac3de45e580fa34722f1c7bd0f3a2e6c5c2823b195a0ff4184862b0bc610341a38ccf056a0cdc65145e38afa118c12f826101b211dc601834517b9177e29180d889db1ef429e87aa84070994131841504161c44101820107990b3e19482ce88130fac2768694859b0b343d287990f0e100412f8d130ef6089410583e907d61e4c3db823b056a10246fd86df0d0a16c46bb8cf10f5516c61aa8359060a18fc608440984861ef429f853d0f621eac1bac3290b31082e132826319aa0824105871a868f0ad401a870f051611942b943458c26186421942cd8f4a0d14204825f07ce16c4166834713d10b361a285b107ce102419d8367059a0edc1a389f2859b0d142d883e7081209841668347882a097c13282610e221c4c38281d306ea02a41a342cd93da0b344f945b187ce1024314826504c61c6a1a2c5df0f6e1ef41f7826504c21e9420085b1093a1dec38887130e0a074c1ba8345011e02643d882ad0efd177e3d2840107ce08ec1fe825f04ca11cc38981d3190a0d1a2dec0810b79176e2b6834a868b097c13283448b830b9406245bd8aea0d2a205c59706d50b3e205826104c60b3a2d8c25f04ca01cc2bc8ce686e716941b945a784520c8c28d86ae860315b431e84d90601166e26c8572859f364c28b82ce868b15c41f7834486970d2c1e1834c8b330eac6f5458d89fa19b45c24555897a0b7a055c3a300e602ac3b183c90d0a0ffa2a7c18712ea272c2bc89da828708ec1fe84fb1aee15a437e8307174e0f740a182cd071914ae658852a899b1b7c34286d7189e090c20283eb099a1472296c1ef172514ae24480a28017002c2c6433380160cca1e7c00b079d12ee005854e895f002c2aa4173801605ca24cc00b095d11de00584768907002c24c42d580160b5223dc00b08f511c600584828827002c209400d80160032063c00b018d11b6005847088d7002c6f04467801611b2229c00b08d511360058466888b002c229444380161132220c00b088910fe00584428863002c21f440f801610c20edc00b03b50d8e005840e861b002c1b142f580160c32176c00b05e90b6e00582ec84d7002c16d421d801609aa03bc00b00ed068e00586a682af002c10e413f8016068a062c00b027d007e005801e8187093c126810081830eac66a400b818a05dc3b880c5001615642ab85b08017002c06280c3018211042ad8bd88183002c06281570aa212ec060810b156e0c4c58440c181822cdc1898bb08977030c0608bc90042042c57d44418016055e06180c1158a055c5e9810b1609055e088810d15a1002e2208157018a030c060855b00162b2a0abc0c50882154c26c817502de12ec3da87790ee61ebc0ab8785018a05d40fd86d918a2166466e87971a7a1e8c192878a8977030406284410ab6030c565855302de19bc30c8ac30ef212ec0fd86d7189e0a443dd44bb89b203140ba816f0f961f243ef84bb02ae0c943e883a31a7a1f5a25dc7e509d21f4a220c0c50882166c2a885b08883030422084bb06262ce225dc0c30882) (ReplayFast.packedGroup 6 0x177e33785de831319b40c440f5849603d2209c24b082515961cd868089bb0e8c6fc44ad8482217216ac24104862182027c4dd05aa013c192889c870f0fac2b242d5809e12b426e82d50bda0ca442988b10c9e0e1a2f6c4031166214c6ef88b5048215921c3c4dd0bda22da16ac4dd009e18cc1d98657097a0b541c34657865222c2319c403009e0ca426e84ad1166214c45882410c6622dc327c5bf02ea20ea319c58d1076089c06085f50cc117b625e83b3081a171433785150c3a188c1bf85df0a42163c386459b9bd234022b2c229018103961d180e48a3b0e8c1128cd484b719bc12d80d882b3056c1898158870f0bd41a3838689cf08d4135843289bb0c8402744ad809e0c844464341895a2e6a154c3290642260212dc5df0a421ac2027c25b009e0aa41a0851c815b137427380ac8a3b1b44430885f048610141148ccc87ab08946c643418552013c12d885310c20fa41218405082e1c743708dfb10961c6c6a884b710b50aa6427804f84b6013c15483d51bbe14741f483c10cc20b542c488b1068215ca28ec3e9116d0f56154856507aa0aa412d851d11c222dc38381751091147612088e1116e147446d43d58552013c12d85650c6622dc1ea853705aa230c1d184190e3a1b8437b864f10910f5646d84030716146c2b78717044a1a2c43b85430b16166a052c0a50e21013e12d82a904820f542f683e90cc222cc1d58d13009e21a22f6c3e90cae26fc37c8d13044a258a1eac2a90aca0aa412d859911bd0aa615483e911190aa612d8ba5082e1c4462782911135096e15483d510a617b46ef825b116917b62cc88b30d6a19ac43d869b188a084436f853f0d0a17b4455471b8b3221722a5c6690a96136a383c2410e0d096e12d8cc919411476270851c87ab0aa420183e907a91b162cc8c4511090cf644c84e1112e38043898c510c6e1a9c2b88d13111d0aa638d82019306100c44688990c1620e410081751129080631382e3082e1c4c628864709c22cac15486c50c6e080443285fb1a260cf4447471b8e36213a393c66b01b11c6e38d8727042a19b45c284f7090615342444727911a100c1f484170e2e1a2c390c895072620e238dc88d081a163438d8d530d6a0fa43904087849a175c2068d530c5a060437f80870106316c1348491013a19fa390c403082e1c5c345851302e2225444b8c6d10451c6e446840307d2105c38886fb05c6225428d8319051a08e420683fd0e36225c2e2866b18aa1bc45cd861317e51c6e20183e9082e225428d87170d161514252870f82e2208a386c17703dd1c2e1f582290add1c1e274851c8df30eac6cc43938a360e4a217c2350b2a10ba1c9c4e50a850b561d882d507251bde11387508bd308a42f441a983520a422c7cd610b1e0312073c453056900ce073803305691806300861907111bd62d18cd48de70ebc68a4519881a0dfc2c041dd8a320772378c389070a342419882ee8ddf0eac1d1890888bf10346a942d785ba0b5c22f875a8ddb0a540284695917e1a5446046e980422b6c0858bbc8dcf2fe4571810f17851b8e0108be9021a2ef2369c42b0e190d9607b809d06c91b461f583e912911b3e10a8483018a148c24442bf85960afc57346b1889a1ac2364c40d16f912b610a84ad04d51b1e1988385009a3452358c3b10b8a19bc30e84bd0d611aee121823f111111fe1fc846c8637100c17183210635011e23f80468d73110425746b5881a19ac5854261881a0982358c3b1066210342e284c50cde122463083848d5f0e8c45e412b8cd20344248812b0a5d1a9e43288990d2a225a34fc09d0136007a349c85510be337442e4687844a145c6c643d187a21ce2258c4b1018919fe0c081e68ce7162c1b543498ae20d2219bc0011aad0bde5d1814905ee3002177c3d1066e0bba055c0810155045e25b8978802f005c19b81168caf0f9c32b44fd973615cc27e86788cc30f9c1f488aa8caf0fa44d9464f91c20d5c46d41c181d607022bcc5790ae221ca326c52500a5190e14a82d680230044002808c82330e8c4e04079802e01e408c46358ada14ea2fbc5750bed18c607b86d48c5f089c2304625847619ac5cd8da9088a15f422085c31bfd122e24585428c37020405746158aea02044d1460f8aea02040c945ef848617ba305c3eb082e31e43ae4609894a17da303c3ef0399180e3178caa816b08dc6e18223016a053a2dcc243119902b62b085b90c86180a001c0ad0005178605685e0885302b42144603815a180a2fec24110ad0b8617083068aab09ec1da8554831f08a412082530db2189c37584e30252087c1e3818e8bdf09044a6443b845e10ea154c22d055117b61d1841886030c0431d4547894a151a2f5c32d1ab1178e1218c490e0d172628f8d8c8b7f090c2d8c22718920a422c3c6870d2913362668ca083eb07d463c84ea8adf090466645658a3e306a25bc3290a2e306a23dc32919ed11c606d81b287eb133461843a18b22362219ac3f502ae107a199c44d0c3e12e46d080c48313171c58583d70312029c2ce85230a420bb46d380c48313062461f42d5866613dc27785c90b7e0312167c18908810a4e12685d10cd1098e19a8d30842b148410a42618bae12aa12fc5eb0c75080e03e82b483ff1bc429d40ad815a1e920cdc237016d0666633853a815b0664101819b04c606640cd83a1015a)) (q (ReplayFast.packedGroup 6 0x163415a807d172e15b42b984d9112e2254411832b0a8d036e689888f02e20e6c022824d0c5a08c40c08223025a22640ba80db03c207ac15681b50362349407e845283c30cbc2008003077219ec54a811881b705c4126862d04620604111812d1a96036c20781e10e8a329469280fd0922114c69f866883c307ac0d3867b1a85046617184a8814b05ac0228003112208dc05283e908020e6c20a871303a6219408c853f1a9a15b46df888e823304640efc3e908020e6c20a871318a222546d688988233171c1f484010736105438a86a50e221bec0e1866f0a26029c05b807d015e226431382e306420c641b8836f15560f32052c3e908020e6c20a87150d121a9438b868b0e26191c38886fb014a163415a807d015e02c444a8897109e1e0c04b809306561004171851b18da0c7418c806b06e20a3c2f9856d0ae6136417d80230e86108a052c401073610543898c510d4d022616a8dfa808b01140448003014a04620d0c39b19a904661f488cd08020e6c20a871d0dc2311444440a5808a02241f48003014a046403683e9126e37d411385b90342030436f89d50d0a30e41ff89c6834316e46c041198006022402283e900da04620b9c8490dee218208cc0a5126e25c42dc8df5023237ec36f86851a0a05ca08cc22707d225342f7870719aa03044eb8ccd0746275419589c70af6274a052c3e900da37d408c80a512e2344c25089c682e705bc4e9411982d617ba052c1171bf501b6200839b06f1011604483e902e60e6c680871d0dc2090c05280451b020fa41cd81cb0b6a20da022c08902e60fa41cd8d010e3a1b841218d8100da060404480a502e608cc1f4839b1a021c7437081cb0b56169412181df034207841fe8833049603d46a38119008906861f48d010e3a1b840d041e184ae08a442341df87d2340438e86e10e22313c2248843034306846a88844834330c44234173814a02242028003022e090c6c0883e823319e42c581eb133d0296036808907d2000c05281751a2637a420283e91a02341408c40a58736166a036c089000602940b981a107d20e6c680871d0dc2090c0ef806d07d221c4195844702d6212a0efc3e9073605d41078227106906860b983e9034212dc4b541a187d206840ef83a30af625920efc3e91a021c743708357123e1bdc0b7893e834325b41d5859a82e710146d781178dbe1a141c540a581120fa400180a50736340438e86e11b5e05cc08b83e90486332a0b9c08907d2000c052839b048610140ba86f4814b0c8405240ad844a032c687820d03210296121840507d2377420b8c1b08f21c4c38e8c510dc236bc3e6896f04520e1c10b863d015a18ea04ac5b50341022644d8089000610141f48895065622441cd84110e221c4c62786fb0129027e11580cb027a083439f40958c520b8c28b8651087a0c641b682090bf502260b7800313220fa444d889107361054052884e80a7188c0f081df097e12cc692404f8452090c7058c310e3e1b646278c5104be37b200bc40308c1000e04f80950006013c39e82ab08ea193402983f30a4e100c04481a5002e374412e40178b8a103431683f70762005a044c4750136022445a88ab050a21a2044c5c500a6103419883f70762131421f835f070a1b1c1ad808905360a1c13f8621039205ca155c003116e000c04a873d0e7220ec2dd88b084bb095c66a86df07461a1412e89ae81bb0f9c66a409b8b9a092c11981eb082606046b0873106ca351c062809b088635fc06e801f036604c40d6426186fe098433d4201844e089448d41a5847e21ea04fc09500061ce445986570b310256001888c812308ac0be80811b49017e20282430181017604e80e680af092c67a40038bda000c218804f0e3a1b8439c805d00be11d4190816b0806015a02fc71d0dc21c44627805e80db360441a405f87d2017c694816b044e210c6c9884880bf220c25b888880bb1c74370800308620c84362405780ae085c5df8d2880af20dc30588868007000c3944017898a1b1c00b809e8007000c2188879009e1c44627816f112a0cac02b84750401015e44a8d9b1135000e02784310006225c1d583e90229000e43c88970e22313c0d2889b0e261b2444a8713067a0cac44b87110e2a1a9438b868b0c8e1bec1d5878307d20544171816b107213942a382f905f6017402f82b500fa02bc058809501221784001868f0d42015c03682ab06351b2662886c90cda05d43a08898886310c42f647298e721ca23a4c0f5133d10c66f484308e7f36c415a44318e263144027873f0e9210c444c816b0d6a20e444d84e507d23812218c75d165620e4116843110c91d26027873f06561c5c345889702d620e427285470e8f05b441147438bc21a3a19ec32b07d20cf23a0c75d10711cfe0b788948e7b05ac027404587fa2e1402284e68e7705b4476473982de013a398c1eb0e7d1ca644a84031a090c5644c831510711b466cd88208877146c21d46cf848a2d5a358c51f064a1cc234dc3a30756252a340c3a31185193e1d48850889f0ea445442b787560ea44524027889e0adc013463389223492270c4e109ca211a2f6c403071516f628b886087e7089c114893487270c8c1c9430387e60c0a1c5c3e9071510de0118436866f19b436741ad835a0cda24ec391093911ee201847a884f0e9c2de41d5872a109a03dc1d500f5) (q (ReplayFast.packedGroup 6 0x1bfc45d8131065e039c07b8051080e19fc1468372812f23441cf823b1a3a09344378341173e024e03e822702f6064406582aa80d708ec68e807d11a223141cf81fb0db61a94057808f0d121b5c360824d10b20904094806b1a261bfc0418d1b012619fc074851b02b5024e1fe862b0b4a17442f983390ada0f8c32d8b9a80d723441cf81fb0db61a940578093012e023c05886890f4209344378341025209040fd86dd0d161b6436186d70d82089c28d815d02b601ac07481e303ce07e40bd8109063606442b680cd0b06178426c868f0a8200fc2a143418b4a0e042f988bb0ada159c2c184f3081d0bbe4c9831b02f6079a0b3c22302ce079a003cd1b09aa0f8c64d8135000e0bba19ec1ff115d098e294852708fe09ac28082630d710cce11d83fd0b9e174c13286b902660cae280847e83ff07fc467432182521bdc63e8d0e83ff07fc420430b8616235218dcc691bf507fe18e831b06420c6c33582eb1b0a08ec5cd874f195a15b406c88c5110221bc45d83ed010207fc6df43218cd60bac3a7859c863b16ec46a431b919e210446881fb0dba1a2c27283230726151c42c82ab82da20aa019c23b07fa2a8c019415390b2054c36b82aa84bf19b41a041e5842a19b412f80a70baa079218cc2290bc50c5631f8d2e830b061406242fb830208e42ea840f04d611c217cc24d1b6d0bc62d388d285db20ac252841a85c7093465287450c6619a2160c5b30b390aae69d825684ff2c1c13f84c08427084c0f342a9865e0d2214dcc7d0ded0a3e3378b0a850f001c09a4283811e13144b340a1848205f405086f684ff08e4281845d077909d66058c2505822be20e2c02115fa044461541a597c22c841788bf281eb017c0e281a501ea011400188ad073610046c2827f10f60ad4689807d015e22cc45586a30b5e1c143ab41a581ea011400188ad08020e6c44681a5003222d20e2c27501ea017c0228003014608ec1fe81c50cd622b41cd827f16f60d145ba41c5808a03d400188ad10d222340d28dfb10f622cc36b817d0c8a071213ac0f5000601144568869111a069413a427f813221ea13ac39b080208946ef8cd484070fac0e640f581ea017c02280030406361468988ad111a198445984010705097e336821509ce072e21581ca840703d402f862d008a000c10188ad111a22d46ef88b103121c4c38e8c510dc200bc650883b04ea214a101c0f500be011400180530806223445988b5045207d468988aa81eb011400180f5040622b41cd888d03f61b7c34286570831080e02f82018cda08545c28b9b08c6153424c40f59bbe000c02280f5115a0624389871d18a21b8445a88b1005e223441d8ca102d6214a07ac05f008a000c4568ddf0736100445a82010b8e19bc66b886910a6223411680f48403097c43441e58ba2103c176842e8397148c24c40538cde014a02fc05f008a22da04ac39b080a091c2da80950786195202fc05f0396011444681e51a26198403641e5808a22c40228869080a1a1a0e5c003008a22b202fc045116e072c02f81e50af619820f2c05f000601144568661111a344c459827310d1072e022805f07d622d204ac1e50132025202fc045116e0a0c022827f0402354402f839b039616ac459405f850608046a8827f008a000c4da805f044e05d4497420184fe011400182870af60d5c1008203051d0a1e143839b0312072c38e85ab0dc236bc4b0428f808a000c4d583a3041d0a1e4ae89b5044a017a141c045116e09fc0228003115a0e6c70588b484ff0114446425f916a1024459425d8756161a101c39b08022ea20fec59d036a18cc15641e1813221e2029c181049a171c0e1801303d6335c290852306660edc029411781963512022c045022e07ea0d8cc45110d0626200849e822f100c08b4157871e106208cc523018903d61208cd4814b001c00280e6808b0fa4001804503fa04646c2898f0362100420a87150d4a029443c8897040636ca052c00307d2011408c81fd1b0a0ff40d88157131e100420a87170d161c4438280a50302344c41c8897112a223c19584e5065e151c41181e90e42213c07a87350505055e4c78401082a1c4438282150cda139c34b842b0a4612640f04119814a06c408c815705520fa4200839b082a1c4c38b868b03121b0c35e889510722194272809f0e8d0626390884e82af04640d880a508020e6c1548314823306c402283e9000607f4200839b082a1c54352815703120f3c43c88650232223a0abc66d04760ff42198c8109ee15b410a866d08020e6c20a871303a621946df888f02ae148c24c80a303e6082669b887883fb06c4052840107360c8418a41b18006224208cc0990c35029605281b10006344c4c2804507d2028c08c88910802105438887130c8a31441048d85113205ac43c8099109e225459581fd0e1e070612281c084130fa420084150e221c1468981e190f2223c04c8cb30b5e225a08ccd1307d216344488899080221e4447841501320cbc38887130e0a32cc2d788970cde28d408c41df8c32185c56141b1814a0114001889107d210041cd84150e2a1a9443281e103be06c415a41e190ca10041cd84150e2a1a9411b858d1132075444783f7016e06c603e80db9a7221e2052c0450c5a029413a80a507d2000c44884010736105438987170d16074c02283e902e2344c44780db1b0a) (ReplayFast.packedGroup 6 0xb7430980d1004200941798b15162602a45574025804a2eb42888bb281a3032c42040a58e1a05dc03cc1c303f1007648884e9003901a6337855d0c22181425984b90cc6145410c821b07ae0f642af84b0806301a40038153034a05d40fc816b0da607bc160861918be18b40a6814709b203441268223039205ec02485c7037a052c0ef81c70a26133c283846505be02941b384c507a201e405b81fb00fa1b64628803112ee257c1338972806307ec36e868b0db21b0c1128191032608042a0810d0222126c2538ad300622b32100c9c9050a2762052c0a510de22bc0fd86d90dba314434588cf0a8236b425389a6838f21bc45781c7038a1d4c0ebc1fb119e1b646288dad11a5071e19188ce834b001c0a980690a1a15340fc81c303dd054e0b881770a1901a60348175000e05ac457885911260bc4467412b854e2282068c91111d623f4473824107e101a6003850d170605dc2a6816f0aae156458c80690386036408080a312ce2da45b18b6f021a20aa034c00709b205dc2a6816f0aae156458c801d00d22b2c692874d023a2ad40618841019621ba061c30f171501a600384d9003a2c643168acb0186040c0808663001e02cc26881d6803b244447588e911ce243c1208c58800f001c11c80690a0a0fe466c836b02ea034433c8539003a1834095800700d20fe40cd412b800e05c411c80690a0a05ac1b581c710562e9c16e874d15950346003806919b219ac003806907f2066c003806902e203440fb836b038e0a7c41580f18a0a08e40a7812f04363364336816b07f21bf413f8acb16ca04aa068c00700d21414068836b07f203c40d5819a81e305c40b5819b01ab093411c81c7029e04bc17d82e30e8a03c42068df081a3001c03480d5056a336433682390a0a05ac1b583050dfa1cbc234856b029e167c10d8563024219a2052c39d12f501e64c383a512f501a6003816b00f201a4052858b17350296034866b000e01e4329858b0ae613640a9406980f2034434b80d5014a07dc0c68007026e0ff41a38b9b1ad601a2068c00701a20354336889310b222bc46888cf03f61b7434582ec81ab05c400340a581aa02920a9c893119e0c2c45740d5800e01e40c081eb0b1615cc11c814b03650296052815300f21a5c0c68007026e0ad40b884fd068e06ac0e3806997c22c845c9802d01aa1aac34e81a500d1054e00380a501a305d433c40a580f209340c0800704720ad405280d11a96020c096801f028e0ff42b9846d0356175407e80f080f3001c0b5889310de001c0ba807902a60ad403e89431bf61b6436188810a7615b45cd866b0402235203cc07902ea001a0a9c00702ea224c0a98201919e21bc0f2c2251895054e0a98893000e08e446a853f0d6a353445d88af10de2164462856d07da09046df84c90e05054e449807991a2001c46788af10de21641208dfb0dba1a2c0b882ec800f210400381531aa201e20a9c89302a607942df8079000e080434b8b9b0b2a161446a833712ce1bdc36b870511a2220445d88c5080e16bc1d64201800e19b446a415382a60796003819582de21620a9c00700f207946e785b1000e01e40f288d4827f0fe433884fb083e15f469082111b5208540ed8d710189041e27d866d042a14f419a82110a46198c243855c811b16a41824079800e05bc08380070e4613bc2bd876b04760ff40ca862b027e094405b829f00f2088c143808c827f1dac17a872309de118c33881db0bbe148c295896702ee07bc5b58b7106262cb2083c841000e05bc437810711aa054c4684107800e0d740ca81f3047619b410a853d170a14d42a681070bea2cfa083c23b07fa2ed41a3813f0a5612241dc896705be041c5b6415384560654440815311250656449800706ba098c1008dcf056a210411382530db21b0c03e856d10560654437426382ee001a0ffc3a70bed06fe2c48167876a0c0a0aec3270041001e4498007119d025e0f5809682b7032c41540cd846a37bc1e9409d84aa1d441218950812308d412785950121025e2c58181061a1d22048c58500d61104652813301f209aa035c3f904ca04cc207401b89e61404207400790820c74113823b03fe001c68c833d1a3a01f444082530db21b0c00d866b1b0a2e6c31a886e803708ec68e807d1102346411382530db61a9404b86dd0d161b6436188d100362164049886f00d6024428984ae8037089c12986db0d121a9436e868b0db21b0c35e86d70d8208ec094851b0d9e056c0ae809110de344c45d83a7015e02c40df85f3003615b42518583086e28da048c0910a7622ec2b685831b12136445084a30a81025e4408967118a02bc6d9839511a214fc45d4093849e103419982630cd101ae280857308d20c12003c23b0c56093419e8d1d00fa01ac20686b508be175c46881fb0dae1b6436d86c10d861a9404b886f000e024c11181670262023c04e80af043a0e9c45d40078a262164120812902b603a400340978d6a234403e8d1306c635b445d400790b2090411d8d1d00fa089c1fe862b10de001c301822300b605ec18d860f0ada22ec2c18567043a11dc04e805080d708ec68e807d049a089c03586250cd6361429f85c71a9a21645c2859d1b5221bc008856d0afa090421082ee80d7231411d8d1d00fa0934468839f03f61b5c36c86db0e0a1b0c3528689015e023c03580971a26)))) (q (q (ReplayFast.packedGroup 6 0x34745d38307033e06ac5ca82e705ca02cc073847f04a205dc25a80fd1596207a06fc0df01c30ca442d40df8e36213a069c20d03810346253854481970ca428d83da818702642d78376817b07ac2e382e2816f0ca44c44079873201e2059c3e11af102b6628808a8153147c26e40a787ce12da052c3eb031102762848ca0811b0fe428280cc80b704b402d408b876a0c0203fc403065215ba03cc5ab0ca9019e20183868093089c2f140478b22361a021c67107f20c22018c401047e08a41f581a0805717542e8802585b601e2002c005112500261648436800b21bc00388d3001200140b8816d1082233c0c78858800b00140048225119e312c46a4005806205ac69d8031000a04dc0128627044a0024175800704b21b5c36c86c3008e19ec6e1823700fa07e45718b4316422984011803b00b2019c05e86990bc205fc02181910636049c0648457005604440a785b703b22fe2023c22504b21b646288073000a05ac467882b10b222ec28d804709b20c1437e827b05022c2c17c88a11b96130c253832715f1011e36e868b0db2314431c85430ada0c9c0b388a0806300240188047119e21041e588d0806308941038841119e00c40fd84e31919011e00488cf044a096436c8c5100e61b0c35e8005108220ac01888bb09c6087c056856d00fa0d846da815d11410096002804702d604dc68c822504aa1b64361862700120bac00380490cf607c45908a61017a2b8c5a1802300b200ec03286990bc205fc03f80250636064428c8577019216dc015404982d6346411282550dae1914138888102fa20ac42c88bb05060702023c8411a3200240028007008e19ec0f88db5172624e406583cb121d011e00280091a32089412a86d90d861af4138882b119e00c445d84e3043e02b42b6807d06c207bc6da8dcb157900960f78b3e8013224c004816f000e05d42d1809d0dae313c0ca829111a9002643781771056224c003817502de0014004808d008e24ec4a786f70db61a2437e80250cde154c02489db0526093422f866913a216942ea838100f22732023c00502ea002404680250cde156c2a98049108209340028175011a001c0658047032a090437b82710db61a2437e83050cd20a4c67f85a50baa074403c89cb030e17c45c3810f158d01e61828ca905021702024c55b0cde05bc0bb817503e2029a012c00902ea0094420824d000a05d404680cb17261bf426d84d703a2154421c4025801205d40bb8031000a05dc0ba808d0a59002600381750b4605bc00284d90a9a156427c84f10932250c12a86d90d7a002449d8117129d00260ba84d9032a0024420401d8dfa0a3a004c22d019604a414d813c800b02cc0b7817702ea001c09c817502ee002407685570ab600140b78007016d0026002801d02ea05dc0b78007009204e403c8dcf0b46095436b8c4f014a011c2d48b1901be03bc06980c30dce19d4004808b1081002600381390dce0024012805515b62b7415d8ad680130b7c2ff83b30011022e003804900f2373c2d182550db21af4684811d115e0bcc04540a5819604ea023c17702de2b2c3a680a5156900160b7817702ea007400380050ab603b4024813900f2373c2d182550dae313c0fc8007097a02a4012400582de05dc0ba801d000a011c38640a980aa2b2409d4047800e04e40e780d305121d34074804703f1022e086808a808f001c0248079037a011a03cc927019601e2023c5e70092373c2d182550dae1b7462786490276032c0898055004a0b7430c861317322eec5b3804717710016002816f02ee05d400e81010b520384215842d000e04e405481f880f3249c03c897e8153001c287861905be009402a80d101510406003817502ee05bc09c8049000a00740808103000e01246e785a304aa1b5c36c8c4f18a204ec00380cb0042050409589b882831d74457413b922e0a4449e412b85e60432081c927025625fa002c16f02ee05d40038559170604ec3a68103000a050416c846503f237941454141804a1adc161413b800e05d40bb8b190ab205bc09d408b8282022c4a0413b887204e648888e511d623f42f488e6821b08ac06584e9132a04344a7412b89d22652086c6f718fa04ea080c0311589034606882bf04e9034615c82c5058e2baa00ec01d0167001c05940c397ee2b7c0878bc0816722bc43781d7112502a65808af6808f1584023403182b62102012c9a71256251c4cc85e912f5002600481e2803b00c4003817502ee05bc01280a90ab603b4059801d016f01245c98369019624c2059c0a90aa205d40bb80ed0ab600940b78031097a12cc0e180d9114204040dd882b0dd22e4405980b702722c6c0858ab0816f0c7c49840b3957a0ac45c540a9804a05dc0ba80b30b5203840c580df01de10ac00280c3016e001c1508c8b05be0dec1d7854f15c22d7c0548b72818719bc30f85c5054202de16c812a816700940b7817702ea20ac43780a7956a2b2c420874d01960296061802080f325144ca812905d10076472801d11f901264bb892112be25042f48952804b1c340bb80250aa201e2012c70d02de05dc0ba8031014a154c290852303f221bc457837f049a14dc2e380a7004a037c0778005001202dc0818212804b171c41581bd0c5a192c21c874d039e040c0078135009202cc012884101960084450805515660c3c55f40258546) (q (ReplayFast.packedGroup 6 0x39c11a83f901aa350469580fd0266014404c80fb030901460998d9101ce093c02880f102d209ac69a40fd849e11040b08d1681e30fe42948493052e32e42768d96817f02fc41240db831a000c049c679012619ea06ac42b085a0caa066c30508ee0b6204ec09d1ab903266b1809d85a6116c182407b809601ec6448d8a808720c4368882c801f37dc02183ff0e263144417800f1039026618a8d8b08da03ec22940958302015c000c001036502460c6816f0005023621c8cdb087205940468ab915ea0c5c586408d811a307c5aa8317187502360888b3917320c5c5db4087884a2d2202ec6e70e6e16da024c3f9030202444cf40439216241c23d88e28027100438887130e0a31441d688c1117a00bc41e400f805e08bc02e4003801e000c00980de803708cc68e40139a26004c04380f511320fac0c4871303a6006c0218d23111d010e27f83eb07360cbc6e1807d18c60c1200dc8391a260fac0c4871318a208bc31e84d9073603d4200888f03ea225c04e83fb065e0d9c029866f0146078451a80fc802703d402182351aee165c1b38012801f000c06f800f00360124689808781fe01b2024c39b01ea0d9c6898dc3131601f40c48899111e011c389871503a61a94154889701b60ab46f881b48037003c00180f50ce6102c282836b1b8602340b8819f035606bc06a80f10229003e00180df001e021c0c487130e3a31443708dd3112a20e40178898801f0ff400d800f0b16033426c82350006037c689839b009206040f581b30192011c190883d10920f9c0ee8842808f225444780471135012606f805f0bca10041cd8099012a012433e8c44812b21e404a889a813302640f08049910620dc02488888037000c1b3800f0cf21a5c1dc89c3173608d402f8d1d03562fd2007c0031b0a0ff411a83671a2605e408480f51a3a04540c0824d0dfe07a4059830709e6006c09a8745001e264a08ac0f506ce0ee44e180a3022a0bac58b8b79165e2aec1928436822b331420081e101320e0c1f3887c808b0bac02240ed8a3e146c46d40d9880a0c940d4405d91ae07d445e4003800603d201bc3eb07ce2712009c2351aee0fe427d83b9060e2e9c17382e501ce11fc14b84b505b9000e00180df006e017444880431196328436b86c1189e09041f5849709b208a42018291199a2334192866f113e05dc00984bd105221fc2ae817501d6144c6e4883e80bb037c00180371af6000c06f803701be01740ba80ed071e036408986f70dae313c148868082270e8c41e40d99ac219bc2e285df01b214842c780c509721872076c17500ba010c07f80ed08061054388871d189e1b84148817281db3584021866f0bbe03640ba82db0a4205dc18280c50a321cac25c827d1ba61b7c342843908321b94412405d911e100c1ff8711189e1b04148889b0cde03a406c817510f2144c41c81770d9e208a01bc0371122344c46488b913860f9c20184150e221c4c6278c510522337446688cb046a14f201bcd1300ba00dc0ba8dd701fe09040768845080623741178cd481db03fc12080ed00ce2302076c1150e261c7462886e119ba1bdc423405d806e017444c409d8686226a02ec8971a26223c2b8823307560fac68e840300fa13ac0fa8713045e074c41c834d09fe09bc1824037846a35dc12f83f909f615a40ba8d1d0bf21bf4183819f07ba0b9c17280b301ce11fc12882950bb201741c640038006231c07a800301da00dc06f404787ce077201bc03711960fac04e8890806f224433982b3107e37d402488cc8007000c06f80ed006e22541208d7b117a0f9c02388d904521abc23e40478ce60acc42185bf11b500de07680df008e00dc00140fd85c212a201bc0fd006e100c0438329088e15bc11488e0810f344c07f403781fa00dc07f811304623474043832901fe09042018417199a1c7411486e10361044e2848dd281ff0fac1f388c081fb08d42c582b30b06136407f8d1301f903fe12086cc81fb230c1d180ca808f037c07e80ec806f10342e284c507420cc41d880470d8e0e146448c91006d03f61198d7b0006223c68e83a307ce01f40ee889b1b0a03f420180ef010e11cc38a86a502e221e4411835101d6222c1d980ff178d03b607680de821b100c194870a82070ca419288a281db03b4463889106ea2322076c0ed1a26375c086810303f504366898dd7112e226407780031a26223c2b882331a3a01f420c871303a631441a5863704de367a081c6df0d0a10642018329020311cc26f89ce81fb225441c843b113103b600182331a3a01f46898dd701da03bc0fd86df0d0a03f419488bc81fb100c23940ef86522252076cdd708321c4c38e81d30dc207ec44a888f01961364182857304de176a06ec22701b9037e06f884a81d3103414740df81be03a407a884f01da2184077839b0c9e0e8c42b83a110a903be42780431c16217a076c0f50086217c029884d0062085c42b86df0d0a35ec20183ff10a9014e337837f00a503a607a80df01d203b4427885b10be0fd443040ed9a2619cc427886110aa20cc16a840507ce18ba074c0f501be08cc68e80831a260acc6a0884f10b6217c42a83a30a16213415686ff036a012c134847b1065037e07a884f01be08cc68e8d1300fa1a6c42f885d10aa1a4c1f582290ae21d7c0fa87010e95037e06f8175046a14f46bb84fb07f2) (ReplayFast.packedGroup 6 0x213c6c88051003d01ee44a851b019617ac26c8d3d111500a601280f5075608ec04a8d1d00fa00a403d857501620f2430a87030dc21a341dd40b187ce08941ff8cd50e260814361819280f70dd445e402981ea009411d8d1d00fa02541d58045080601ec389871503a61a9434480af016200f444788950aea109c0ff86090052128c3338c9e80f70ffc05b841880d7334c17380c880a301ac07b86d5059e01ea012c051004a02fc44b80c1047e12b41308884818303d4055822d07d6095c36c8c510c76100c2b68019117e362415b40bf80a2009444b8de907d606244644051817e009646e80cd1132089407a80c104c201446fd86f90db21b7c0e98c510d0a009406a83c10792185434a40d587fe2302012cd91081a032406c84ab0ba6173c01240c18136089406a840301fe030206ac09b044a1be407a840d0c5a326c17380c9064a229a066c8991196003c1ba88d8819306dc1d7827b0c86087205fc3eb075610745b0408d811a20d2051c3f900661bc41a281251596208a048c32910e100c604c823b1a3a01f45cd856d006101d611d8d1d013200444c98b8509e62e6c23181db0afa336401983fd0c5609342ce807518ba11dc2108ca303c603340f68345158602fa018c88f01de1592015c8651116208c41c83251bf900761208018801f0034004886501ea0fec006839b080202441f584150e2631440078009006208a46aa81cd10c615b426c824d003a0c1437e830710d60a041ee82e50056152408c86688123003c06e800d001221d2007c00d001e0244006800910c902461cd80091c1621da007c00d00122194006800901ea003c1a98874801f0034004887701ea00340048243001e0f9c03cc87510d6015e27d85690ae60d6415a400f801201e4439400d873603d42008367031a003c1f5822d00ae1054389871d18a21b8431e84d90dfa00343378177051e07bc05181fb0411003607a83fb001e08b41f5839b080210543898c510c7a136418382e50dfa0c142048057112e0fac1cd8401082a1c74370840903aa06340188dfb110a024425682810a4a003202bc00f07d6015c0b780978736100420a808b8e3a1b84044889a80af0d9c1cd800f03aa0fac20084150e3a1b84116871318a203d42048daf111e225c045816f00ad003e07a800f01ba025c0b7817511320e6c200822510be211c1208cd5078a0f1c07f80a10192221a04bc16f001e037444c800f01ba03d4200822511ba217c0738241012e230437c8dfb07861b5c38280c3110e0934015832501aa34f466983d90a95003e0b7800f01ea0d4c470800f01ea0d4c44c800f01ea0d4c20082251b1a147c42f40e788020ffc1f3857504ee36fa007c00f11c2038e44c827311b9003e07a84fb0ad215cc15a826f0ada0d6400788c3111e09cc45f40c98cde070c14785c70192148437e844d0e320b6a06ec09501e9031e07680c710b5036e194899681b30c9419489a881af230424e88ca80af222c427889b00ae224204bc241012d03564458851114e09046fd8c5716c1003e1c8800e81870e7c06140c9886a072a001c18d0005031e07685bc81731004448409d833234a204bc401012d026e120885e813308ec29f40978732335204ac23b0a79024e11d8b8509e6119a048c8bf081221aa046c87108f621d200ec2030c76136400e8578810f21c443b844901bd020e12486b080f709340f3406390e220d42dd887680af0e5c06c4001800235f2028c23f110d01260778cf7112900be23d88c6802711ec45e400f87ce1274197829c801300240c6816b0005002604880f50466003c004818d0006344c00d80ff00fa00bc46c88950d5e22f411480490806231c08080310e26220c0e9824b030207ac5cb856d012a04c422980f70e5a02e404785a5002501260c6800301360144441402f801e344c07f800900ae018c20180490e261c7462886e1005e07ec41c4063831a000c04d847b1072044c1ef883680af006c041800f1a2603fc0048899108e230411383a300ae100c66a8243047e238444382ad193a06d202bc18d0006026c4438051847e11f2007c0f507f2002406a818d000608d42c5858309e6025c1598d1300a21aec00788db10861abc45e840501b9003e0078849014e20f2007c00f0dbe1a142dd88c308060ffa028c879112a226c447824707ce1152024c3ff031222e2007c6bb1b01002607a8d13009206340018d9105d600241198d411a3a114c07b816d001e0efc4d084c718522c0c02882c91869003e151800f0772270c028cb2916a62c0c21b805d034e1682007c69f0dd90026024818d000600241dc89c302da07dc5fa4009831a000c6c882331a3a114c6a0804905d6003c1278b33081a149c29484db0b9e05b40b281f700ba1bbc02883bf098e2ca45a98c291606002461a4051881a0a54235809d05ad003e6eb818d000605b400740438d66018a007c04903ee003c1df8bf4801f01240c680031b2208cc68e845303ee350414a804302c6057c0b2807b01f6345c0d685dd07120324046846b0266003a021c1f700ba209c6fb84730e22313c02140499a2601240c680030126270a024c18d000605b433d8051031a000c33c824f01b60ee470a823501aa01240358d411a3a015c07181ab0262031c07b867f009a03f406b808680a30634001816d01b6028c33c818d000619ec0fb82b51b22))) (q (ReplayFast.packedGroup 6 0x36006800b00be000c00880151132364411d84950ace0ad42c48cc7043a13cc1868719018a22441d8869f053232da00ac0450016017c0018679002e22646c881bd02a2024c5cd8b85056a11bc07c856d06b20d5410e80390029005e005805f07560ea44c7806b12f900566088b290afe2d4c02c802d008603ca008c003001e10140b58895111e20e404083ff04561c443898c4f0d8610f4102816d16b6208a006c00f0d9621e4006839b0016017c0018011113222542c482b500fa05b4411816711160cb402a8cbb08310046006833b001e1b2c1cd836700120114005805f0006054433c80e317362e1466c8093047600cc2b6846f01f2364468e821d195e0d6401c8b29175615fc608802d08b209e2006c88f06ce0024005805f0006039c006849d112e15b4389889906d615cc35e86c3047620e426c850109e6347404f830d0022208c4c9811a801f003c009c16f0005003e007800b01b5003e004800b00be000c0b5873b125204246fe400d810200c2001c00b0006218420280df01ea213c16a822501121b7c6c6868507fe2154006800f00ae215c42f806b0c9e0062006c00b018d000e0098015000603d40068865002e0fac266804f10e221cc2aa808310cd005e001800d10ca004c19d80f5001601e42998086801b03d40098015080a005c116800d0b920fac44b829101061da4056888a802f004c00a8405003a03d444c8057052203bc3b7868508320e6c1d4889100d6222a009c0150006004c1f58249002e1014055801e802f03944354013802a09240018013015221aa009c249080a03d4005801f07ce0e8c28e8017008e004c44c401f911e007628f83d4802f0924202801711721474448401784921014005800f0736011c0ee851d11790056005801711c20fac20180151186000c43b80f51136025c00e88cd00d6113a00bc00b08060054461800310ee03d411d80571136236c06382d5044a022419486dd0df21a2c24588de802b000c005887701160ffa009c4fb0ad208ec1a982b51aee004401a8bb5020a01dc0d18142801b0fac202825c80170024006816f00260034007800b01be0054120887510da0fac114801f10e6096c00b886a803f002c06f801310ea0054120806680270374006c00900260034005816b0119004e00680f50c4a0054005801310e500560058864801b002c06f800d000621c400a810d10e9005600580df001a000c07a8241002a21cc16888350122089c2018ccd01320f9c435401580160034001801381221662006c00b00062192005c0f5002a007c009800d02de0094015800b0aaa100c2fe80190752227a015c02501560fac313801501ea007c009866f031a05d409f816f001a00dc2e280e910fa20f442a84f50142100c00e856d14c20e3c30e812303dd009600f80f5002604fc0b7800d002a014400588ca8027005401580f5003e004c0058025007a05ac017883e807b100c1f580f50bfa37ec36f8685009a105a012c02b004a0052009c02b015600f40b58013107900f600a802b01560fac11288bd00fe2152015c0f5003e00ac04c800b1196005400f802b013206e446c402b802a00ac01e80ff08962362028c09b1bf61b7c342840301a900de01b8050807b005407a83fb05d6089400f818d0cd608ec31284451b5232041688033056a10d42e1807d002201b41f388b9081a1ad4393820b0976322462e84910de208f41c783b3068a0cfc27685ad17c20a9c5ba803d00e101b60c680f5003e19ac11d84450b8610d46d48625002a0894028840d0d6a082c25d86f1047a0e3c23e4051844a100c2fe8cd5074622e2015c01506ce00ac6f480d680570e6c00a840101ea0fec112801f0cd608ec21982b5005615b403e809d016221f2018c3e7093a0cbc1c8848c8057063407a801f0cd618941b3839b00e900961f5806c802b007c07a8015004a002e2e2840d0c5a0cc464d83b1070a0b9417386c7001608742478b7f1a39009601280ab111d009644c801f002a171420680f5031a19ac11d86b50e4e082c22282d1092212140514015802a00344484015804a005405c8049107100560128015112208b41f581890e261c5c628868b0c7a05ac427889509b203d4194851b060a09ec44580d10e1d009600f80150132226200ac01f00de00544c580b9082a1c4c628889900e6223a00ac0f50cd608ec00a80311121007e07a801f004a025446b8025003e03d411d8d1d00a200ac2b380950c5a06e402688c9081a326c0fd82e505ce1b7c241821d0d0a055c363405181ea009404a801f11ae00ac00f8029117d00ae00f889680530f9c225401f804a03d401481070056007c2cc804d8206334c17380c90652231a00fc18d004a00a411d80f51a3a00ac03d8033010a159c24a810706ce1004059824f1b22007c2cc810304f6334c1ec816d03f60e0c0fc8d5d0dae0f0c16c870501861ccc0268acb00a22082059c40101ea16640fd83830206038436b86d90dbe0f141e183c719a609043828685018633c44218883049a349c0bd80b280f715ac07a402b8052009411d80f51a3a021403e8567092a041c1d5818d0c5a03bc20c87170e2a1a2c35280af011e02dc448840d19360b941738483003e1b1c379835506d601ec015816d109d02de11d80f51a3a01f41d5810701de106438a86a5015e023c38b868b010a159c24a81e100f6) (q (ReplayFast.packedGroup 6 0x1d8435f80170006001400781eb0056004c1138181049608cc6a38000802f001c015801b0016002400a8025007a0fbc0098227008a05b400b8155005100560b7800b0056002400a400188860002007c02b0012013c00d83ef0016003c012816f002b00bc00f85e9006d003e0278007008e00e424b400b800e00340158009000a006c00e802502ee05bc01b824107de350424b84d90dfa005c00783ef0042090424b84d90016014c33780150b02144c03480188017090412c86d7189e002a010c02b005209046ea401d80360fbc004802b059a007a001c0030dd5006e0028d1300650066084805c802b094c36b86c1003e005c01686cf006d004e004801e80230094133803d0c0e00d2005c0370522002a007c229045e0072004c17502d6002401b851b004900260028231000e05d40b8816b001219ec008800f00262c945a68bed15fa018430b804d184e30ac1758d1d0596069c0e28436801f003c002817502d6164c17c81470dfa0132009c17100220024002823102ea05ac026805b000e19ec68e845300261d340258019061e2ddc00a8be680332d0459880158c02010a008c00702ea002433d800f000a08c40b8816b0cba197c05e8d9d0022006402d8d1d08a6004e01581fb0dae00dc0098025011e010c19386ed0061004e00b802d01d60914360864501a60562008c01905d605c4002800702ea002433d816b001e197405e865f1b3a19643168231026e00442d9852f18b6132c0978197029e2ef456d8b3d163e2fc45f5819d01760164011848117de019422885610cca10a2008c009001e197c32e817502d60484003867b0c5a00141188485091e00440a382230306004c018804905fe0bf41a7819a80270b746f282d907660ce4667401182e200140038175001219ec0b5800f0cba02f432f81210c5a00440a280b48023123c2428171000a001c0ba867b02d6003c32e80bd0cbe367409b802100221b8c5f48be3004e2b6a008c305091e12140b88005000e05d433d816b001e197405e8c4d00c2183416e85cb1a2632d2004c00f000a08c40ba816b002231340098019002a060412685931a96051c64b8008802b2bfc5938023169e016409b82eb00ca19943568005031a05c40b5868317e6006c01082af019d004e0b58175009a005455c8b1102d605d4626800f000a05c409b801300762ce400d8b4280772d1c158803b0046063401f86a911e500fe085811116762d5434181fd0e11006e002817106fa006a00ac17502d600640098015061e2bd200cc16b02ea013200ac30f02d605d400780130242313400281711a82344c1fd80150d0608840978592802b2c8c01182eb026e016403286410d2205d40b58bc5002a052c62e8439007e307a00acb23189a0c141838cb505ca0a8c2978423090a043c60f401398ea123c29784d307f60c1a008c005046205d40b8816b18662d64586804d1a3a0c3c611874d17b6004400b400f800a08c4003817502e205ac06385310cee01045ac8b0d001e013468e801117b61d34136401182162ffc0d38bb6801f005400c8013001e00441888318809b00ac026804f800e0032026c037004a169c017404980920bdc0a4811e80930bdc02482bd054a2bca024caeb05623012020c677018e14c4619403b807601045a3404789c220ec27188b4808b125c001c0031a7500160018004800f000c00340438006259a01ec003136d00e60018d18806f000c42c4035800626b2019c003117500c600188a0805f000c457402d80062202015c003112500a600188d0804b000c467401f8006210200ec003124d006600188e6802f000c4154015800623aa009c003122100460018912801f000c486400d8006234a005c00311a9002637e84da80070024006801700260044005805f0012003400b801307360ea400180150756006400f802507d6090c007801d0dd625ac0358956804b25bc0358958803f05ac02b801d003e01ac2dd8956803f25540df896c803b247c0358918803325c4035895a8027004c00a801f003200340048025003a0fac2dd8978804b003c00f8019002a0034004892307ea249200fc0090016003443b4019802e0054005805f00060034004816b00ae018a00bc00d0012005c1d1886a802f000c0b78015001a002400b8019003a0f9c2dd8968803b0054113820e8033000c0b58015001a002448e80a71245005e0058876802b002400688648023002c02f83ab075221cc2aa8866801b004c006800b00be004400a8017080a36bc36f868500320d9c035804d082e10641f583a9114d006600680171b5e1b7c34286d7189e00546c988c7014a236200bc0030016003400a88e111b60fac166816b10910056008800d0016017c00a836700d6013400b8daf0dae1b7c627868508320ea46c988a2802f002c2278dea802b002c02f80031b22004415a821d00fa00341128df5002a36bc6c686d70db6144c62786a50e4a16940f288c707361b2c0578883011e18c200ac00b11b606e44664011802a10140068daf0dbe1a141ff86d7189e004200ac00d0016230c01488da8023364c45e400d800605bc006400f82d6000a006c00d001e1014001804902d620e2006c00302de00440068899001e002411d8015198e136443c8895048e1b3200ac00b056a19e40f9801717360d545fa4011801a003c43c8895111e03bc28b83e707c9) (ReplayFast.packedGroup 0 0x7001a006c1f7802b0026002c19d800700120054012803d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22323 : (runProg 6 (evenMask 217) (s22323,get4 s22323 0) p22323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h39 h64 h72 h76 h78 h80 h88 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s22323 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1471 29),(R (R Z6028 u64 64) u68 68),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),(R Z7733 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3085⟩,⟨⟨(R u12 Z475 12),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1755,Z6592,Z1755,Z1755⟩,(R u49 Z2590 49),Z3319⟩,⟨⟨Z984,Z5387,Z984,Z984⟩,⟨(R Z1971 u104 104),(R Z6863 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2777,Z3710⟩,⟨⟨(R u93 Z1281 93),(R Z5721 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2233,(R Z7493 u104 104),Z2233,Z2233⟩,Z2976,(R (R Z4208 u15 15) u79 79)⟩⟩,⟨⟨⟨Z35,(R (R Z5196 u15 15) u79 79),Z35,Z35⟩,⟨(R u93 Z1495 93),(R (R Z6168 u64 64) u71 71),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2493 49),Z7789,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3102⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R (R Z5272 u15 15) u79 79) u112 112),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1817 u103 103),Z6680,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2644,Z3385⟩,⟨⟨Z1030,(R Z5438 u112 112),Z1030,Z1030⟩,⟨(R u39 Z2032 39),(R (R (R Z6991 u28 28) u64 64) u70 70),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2815,Z3767⟩,⟨⟨Z1344,Z5771,Z1344,Z1344⟩,⟨Z2254,(R Z7542 u104 104),Z2254,Z2254⟩,Z2997,(R (R (R Z4233 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5217 u15 15) u79 79) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1555 29),Z6424,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R Z7847 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3205⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5296 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R (R Z6798 u68 68) u104 104),Z1833,Z1833⟩,Z2676,Z3536⟩,⟨⟨(R Z1119 u24 24),(R Z5516 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2151,(R (R Z7124 u28 28) u71 71),Z2151,Z2151⟩,(R (R Z2862 u24 24) u64 64),Z3842⟩,⟨⟨(R Z1381 u28 28),Z5839,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2297 45),(R Z7583 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3029,Z4276⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z5234 u15 15) u79 79),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6529 u28 28) u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2552 113),Z3258⟩,⟨⟨Z931,(R (R Z5312 u15 15) u79 79),Z931,Z931⟩,⟨Z1871,(R (R Z6836 u28 28) u68 68),Z1871,Z1871⟩,Z2748,Z3619⟩,⟨⟨(R u88 Z1178 88),Z5622,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2186,Z7285,Z2186,Z2186⟩,(R u49 Z2895 49),Z3877⟩,⟨⟨Z1409,(R (R Z5956 u68 68) u70 70),Z1409,Z1409⟩,⟨(R u109 Z2325 109),(R (R Z7696 u28 28) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3049,(R Z4539 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1475 29),(R (R Z6072 u70 70) u104 104),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),(R Z7741 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3089⟩,⟨⟨(R u78 Z503 78),(R (R Z5257 u15 15) u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1762,(R Z6608 u104 104),Z1762,Z1762⟩,(R u113 Z2604 113),Z3333⟩,⟨⟨Z989,Z5400,Z989,Z989⟩,⟨(R Z1975 u70 70),(R Z6874 u68 68),(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z2782,Z3733⟩,⟨⟨(R u93 Z1293 93),(R Z5734 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,(R Z7500 u64 64),Z2239,Z2239⟩,Z2984,(R (R (R Z4212 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5202 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1504 29),Z6216,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R (R Z7802 u64 64) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z567 12),(R (R Z5276 u15 15) u79 79),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1821,(R Z6700 u64 64),Z1821,Z1821⟩,Z2649,Z3489⟩,⟨⟨(R u29 Z1044 29),(R Z5463 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2038 39),(R (R Z7021 u64 64) u70 70),(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2831,Z3794⟩,⟨⟨Z1348,Z5784,Z1348,Z1348⟩,⟨(R u12 Z2260 12),Z7546,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3003,(R (R Z4238 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5221 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1568 29),Z6440,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2523 49),Z3209⟩,⟨⟨Z883,(R (R Z5300 u15 15) u79 79),Z883,Z883⟩,⟨Z1837,(R (R Z6805 u64 64) u68 68),Z1837,Z1837⟩,Z2680,Z3572⟩,⟨⟨(R u88 Z1132 88),Z5557,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2159,(R (R Z7145 u71 71) u104 104),Z2159,Z2159⟩,Z2867,Z3854⟩,⟨⟨Z1389,(R Z5843 u112 112),Z1389,Z1389⟩,⟨(R u45 Z2302 45),(R Z7607 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3033,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5238 u15 15) u79 79),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6544,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2556 113),Z3263⟩,⟨⟨Z936,(R Z5347 u112 112),Z936,Z936⟩,⟨(R Z1920 u103 103),(R Z6841 u68 68),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2754,Z3637⟩,⟨⟨(R Z1200 u71 71),Z5634,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2197,(R Z7321 u28 28),Z2197,Z2197⟩,(R u113 Z2933 113),Z3882⟩,⟨⟨Z1441,(R Z5989 u68 68),Z1441,Z1441⟩,⟨(R u45 Z2331 45),(R (R Z7706 u28 28) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3054,Z4553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4671,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1484 93),(R Z6092 u70 70),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2456 u64 64),(R Z7753 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3093⟩,⟨⟨(R u12 Z515 12),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1789,(R Z6624 u104 104),Z1789,Z1789⟩,(R u113 Z2614 113),Z3352⟩,⟨⟨Z1005,(R Z5410 u112 112),Z1005,Z1005⟩,⟨(R u39 Z1986 39),(R (R (R Z6900 u64 64) u70 70) u71 71),(R u39 Z1986 39),(R u39 Z1986 39)⟩,Z2786,Z3758⟩,⟨⟨(R Z1328 u28 28),(R Z5742 u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2243,(R Z7517 u28 28),Z2243,Z2243⟩,Z2988,(R (R Z4218 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5207 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1531 93),(R Z6252 u28 28),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),(R Z7810 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5281 u15 15) u79 79),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1825,(R (R (R Z6720 u28 28) u68 68) u70 70),Z1825,Z1825⟩,Z2653,Z3500⟩,⟨⟨(R u93 Z1082 93),(R Z5476 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2110 109),(R Z7064 u71 71),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2837 u103 103),Z3811⟩,⟨⟨Z1354,Z5800,Z1354,Z1354⟩,⟨Z2271,Z7557,Z2271,Z2271⟩,Z3011,(R (R Z4243 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z5225 u15 15) u79 79),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6500 u28 28),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u49 Z2527 49),(R Z3232 u64 64)⟩,⟨⟨Z906,(R (R (R Z5304 u15 15) u79 79) u112 112),Z906,Z906⟩,⟨Z1852,(R Z6813 u68 68),Z1852,Z1852⟩,(R u113 Z2714 113),Z3591⟩,⟨⟨Z1148,(R Z5580 u112 112),Z1148,Z1148⟩,⟨Z2176,(R Z7154 u71 71),Z2176,Z2176⟩,(R u88 Z2873 88),Z3860⟩,⟨⟨Z1395,(R Z5855 u112 112),Z1395,Z1395⟩,⟨(R u109 Z2314 109),(R Z7617 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3038,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5243 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1733,Z6560,Z1733,Z1733⟩,(R u49 Z2576 49),Z3301⟩,⟨⟨Z960,Z5375,Z960,Z960⟩,⟨Z1937,(R Z6849 u68 68),Z1937,Z1937⟩,Z2763,Z3644⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5642,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2209,(R Z7349 u28 28),Z2209,Z2209⟩,Z2958,(R (R Z4190 u15 15) u79 79)⟩,⟨⟨(R Z1461 u96 96),(R (R Z6000 u68 68) u104 104),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u45 Z2337 45),(R (R Z7710 u28 28) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3074 u28 28) u64 64),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1489 93),(R Z6148 u71 71),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7770 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3097⟩,⟨⟨(R u12 Z522 12),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1811,Z6660,Z1811,Z1811⟩,Z2628,Z3372⟩,⟨⟨(R u88 Z1022 88),Z5433,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u39 Z1998 39),(R (R Z6951 u70 70) u104 104),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2796,Z3762⟩,⟨⟨Z1336,(R Z5756 u112 112),Z1336,Z1336⟩,⟨Z2248,(R Z7538 u64 64),Z2248,Z2248⟩,Z2993,(R (R Z4227 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5211 u15 15) u79 79) u96 96),Z88,Z88⟩,⟨(R u93 Z1535 93),(R Z6408 u28 28),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2513 113),Z7835,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5292 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1829,(R (R (R Z6747 u64 64) u68 68) u71 71),Z1829,Z1829⟩,Z2665,Z3506⟩,⟨⟨Z1114,(R Z5499 u112 112),Z1114,Z1114⟩,⟨Z2133,(R (R Z7094 u64 64) u71 71),Z2133,Z2133⟩,Z2841,Z3826⟩,⟨⟨Z1358,(R Z5809 u112 112),Z1358,Z1358⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7565 u64 64),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3023,(R (R Z4248 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5230 u15 15) u79 79) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6516 u28 28),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49),Z3242⟩,⟨⟨Z924,(R (R Z5308 u15 15) u79 79),Z924,Z924⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6830 u28 28) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2734,Z3615⟩,⟨⟨(R Z1169 u24 24),Z5615,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2182,(R (R Z7169 u64 64) u71 71),Z2182,Z2182⟩,(R u88 Z2881 88),Z3868⟩,⟨⟨Z1404,(R Z5864 u112 112),Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R Z7626 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3045,(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1737,Z6576,Z1737,Z1737⟩,(R u49 Z2586 49),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z980,Z5383,Z980,Z980⟩,⟨Z1945,(R (R Z6857 u68 68) u104 104),Z1945,Z1945⟩,Z2772,Z3675⟩,⟨⟨(R (R u88 Z1249 88) u96 96),Z5648,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2223,(R Z7370 u104 104),Z2223,Z2223⟩,Z2965,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R (R Z1465 u76 76) u96 96),(R Z6012 u68 68),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u109 Z2363 109),(R (R Z7722 u28 28) u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3080,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1472 29),(R Z6036 u70 70),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7734,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3086⟩,⟨⟨(R u78 Z491 78),(R (R Z5254 u15 15) u79 79),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1759,Z6596,Z1759,Z1759⟩,(R u49 Z2591 49),Z3320⟩,⟨⟨Z985,Z5388,Z985,Z985⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z6868 u64 64) u68 68),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z2778,Z3715⟩,⟨⟨(R u93 Z1286 93),(R Z5723 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2235,Z7494,Z2235,Z2235⟩,Z2978,(R (R (R Z4209 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5197 u15 15) u79 79) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6192 u28 28),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2494 49),(R Z7793 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3103⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5273 u15 15) u79 79),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1818,Z6684,Z1818,Z1818⟩,Z2645,Z3432⟩,⟨⟨(R u88 Z1033 88),Z5439,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u39 Z2033 39),(R (R Z7008 u64 64) u70 70),(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2818,Z3771⟩,⟨⟨Z1345,Z5776,Z1345,Z1345⟩,⟨(R u12 Z2255 12),(R Z7543 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z2998,(R (R (R Z4234 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5218 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1557 29),Z6428,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),(R Z7848 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3206⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5297 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,(R Z6799 u68 68),Z1834,Z1834⟩,Z2677,Z3564⟩,⟨⟨(R Z1121 u24 24),(R Z5527 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2156,(R (R (R Z7127 u28 28) u64 64) u71 71),Z2156,Z2156⟩,(R (R Z2864 u24 24) u64 64),Z3845⟩,⟨⟨(R Z1382 u28 28),Z5840,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2298 45),(R (R Z7587 u28 28) u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3030,Z4280⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5235 u15 15) u79 79),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6532 u28 28) u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2553 113),Z3259⟩,⟨⟨Z932,Z5320,Z932,Z932⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z6838 u28 28) u64 64) u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2749,Z3632⟩,⟨⟨(R u88 Z1179 88),Z5624,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2187,(R Z7309 u28 28),Z2187,Z2187⟩,(R u113 Z2921 113),Z3878⟩,⟨⟨Z1410,(R (R Z5960 u68 68) u71 71),Z1410,Z1410⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z7697 u28 28) u104 104),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3050,(R Z4540 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4664,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1476 29),(R Z6080 u70 70),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7742 u104 104),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3090⟩,⟨⟨(R u78 Z504 78),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1763,(R Z6612 u104 104),Z1763,Z1763⟩,(R u113 Z2605 113),Z3335⟩,⟨⟨Z992,Z5401,Z992,Z992⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6876 u68 68),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,Z2783,Z3735⟩,⟨⟨Z1304,(R Z5736 u96 96),Z1304,Z1304⟩,⟨Z2240,(R Z7513 u28 28),Z2240,Z2240⟩,Z2985,(R (R Z4214 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5203 u15 15) u79 79) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1505 29),Z6224,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R Z7804 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z574 12),(R (R Z5278 u15 15) u79 79),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1822,(R Z6709 u64 64),Z1822,Z1822⟩,Z2650,Z3491⟩,⟨⟨(R u93 Z1070 93),(R Z5468 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2044,(R Z7029 u70 70),Z2044,Z2044⟩,(R Z2834 u103 103),Z3797⟩,⟨⟨Z1349,Z5796,Z1349,Z1349⟩,⟨(R u12 Z2261 12),(R Z7551 u64 64),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3005,(R (R Z4239 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5222 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1590 93),Z6444,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2524 49),Z3211⟩,⟨⟨Z894,(R (R Z5301 u15 15) u79 79),Z894,Z894⟩,⟨Z1838,(R (R Z6807 u28 28) u68 68),Z1838,Z1838⟩,Z2681,Z3575⟩,⟨⟨(R u88 Z1134 88),Z5569,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2160,(R (R Z7147 u71 71) u104 104),Z2160,Z2160⟩,Z2868,Z3855⟩,⟨⟨Z1391,(R Z5844 u112 112),Z1391,Z1391⟩,⟨(R u45 Z2305 45),(R (R Z7611 u64 64) u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3034,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u39 Z316 39),(R (R Z5240 u15 15) u79 79),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6548,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2557 113),Z3291⟩,⟨⟨Z941,(R (R Z5368 u96 96) u112 112),Z941,Z941⟩,⟨Z1924,(R Z6842 u68 68),Z1924,Z1924⟩,Z2756,Z3639⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5639,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2198,(R (R Z7345 u28 28) u104 104),Z2198,Z2198⟩,Z2942,Z3883⟩,⟨⟨Z1443,(R Z5992 u68 68),Z1443,Z1443⟩,⟨(R u45 Z2332 45),(R (R Z7707 u28 28) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3055,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4679,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1485 93),(R (R Z6100 u64 64) u70 70),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2457 u16 16),(R Z7758 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3094⟩,⟨⟨(R u12 Z516 12),(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1799,(R (R Z6628 u64 64) u104 104),Z1799,Z1799⟩,(R u113 Z2615 113),Z3353⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z5411 u112 112),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R u39 Z1987 39),(R Z6903 u70 70),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2787,Z3759⟩,⟨⟨(R Z1330 u28 28),(R (R Z5743 u96 96) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2245,(R (R Z7521 u28 28) u64 64),Z2245,Z2245⟩,Z2989,(R (R Z4219 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5208 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6268,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2510 113),(R (R Z7814 u64 64) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3158⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5282 u15 15) u79 79),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1826,(R (R Z6734 u68 68) u71 71),Z1826,Z1826⟩,Z2659,Z3501⟩,⟨⟨(R u93 Z1083 93),Z5478,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2115 109),(R (R Z7084 u28 28) u71 71),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2838 u103 103),Z3813⟩,⟨⟨Z1355,Z5801,Z1355,Z1355⟩,⟨Z2276,Z7558,Z2276,Z2276⟩,Z3015,(R (R Z4244 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z5226 u15 15) u79 79),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z6504 u28 28) u104 104),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u49 Z2528 49),(R Z3233 u64 64)⟩,⟨⟨Z907,(R (R (R Z5305 u15 15) u79 79) u112 112),Z907,Z907⟩,⟨Z1858,(R Z6816 u68 68),Z1858,Z1858⟩,(R u113 Z2719 113),Z3595⟩,⟨⟨Z1161,(R (R Z5603 u96 96) u112 112),Z1161,Z1161⟩,⟨Z2177,(R (R Z7157 u64 64) u71 71),Z2177,Z2177⟩,(R u88 Z2875 88),Z3861⟩,⟨⟨Z1396,Z5859,Z1396,Z1396⟩,⟨(R u109 Z2315 109),Z7618,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3042,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z5244 u15 15) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1734,Z6564,Z1734,Z1734⟩,(R u49 Z2577 49),(R Z3311 u112 112)⟩,⟨⟨Z962,Z5376,Z962,Z962⟩,⟨Z1940,(R Z6850 u68 68),Z1940,Z1940⟩,Z2768,Z3649⟩,⟨⟨(R u88 Z1240 88),(R Z5643 u112 112),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2210,(R Z7350 u28 28),Z2210,Z2210⟩,Z2959,(R (R Z4194 u15 15) u79 79)⟩,⟨⟨(R (R Z1462 u76 76) u96 96),(R Z6001 u68 68),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2360 109),(R (R (R Z7711 u28 28) u64 64) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3075 u28 28) u64 64),Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1490 93),(R Z6156 u71 71),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7776,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3098⟩,⟨⟨Z554,(R (R (R Z5267 u15 15) u79 79) u96 96),Z554,Z554⟩,⟨(R Z1812 u103 103),Z6668,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2635,Z3373⟩,⟨⟨Z1024,Z5434,Z1024,Z1024⟩,⟨(R u39 Z1999 39),(R (R Z6960 u28 28) u70 70),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u39 Z2797 39),Z3763⟩,⟨⟨Z1341,Z5757,Z1341,Z1341⟩,⟨(R u12 Z2249 12),(R Z7539 u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2994,(R (R Z4228 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5213 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6412,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2514 113),(R Z7839 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5293 u15 15) u79 79) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,(R Z6772 u68 68),Z1830,Z1830⟩,Z2669,Z3512⟩,⟨⟨(R Z1116 u24 24),(R Z5501 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2136,(R (R Z7106 u64 64) u71 71),Z2136,Z2136⟩,Z2843,Z3827⟩,⟨⟨Z1359,Z5811,Z1359,Z1359⟩,⟨(R Z2292 u76 76),(R Z7566 u64 64),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3025,(R (R Z4250 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u71 71) u77 77),(R (R Z5231 u15 15) u79 79),(R (R (R Z244 u70 70) u71 71) u77 77),(R (R (R Z244 u70 70) u71 71) u77 77)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z6520 u28 28),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2549 113),Z3243⟩,⟨⟨Z927,(R (R Z5309 u15 15) u79 79),Z927,Z927⟩,⟨(R Z1868 u68 68),(R (R (R Z6831 u28 28) u68 68) u104 104),(R Z1868 u68 68),(R Z1868 u68 68)⟩,Z2737,Z3616⟩,⟨⟨(R Z1170 u24 24),Z5616,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2183,(R Z7207 u104 104),Z2183,Z2183⟩,(R u88 Z2884 88),Z3874⟩,⟨⟨Z1406,(R Z5866 u112 112),Z1406,Z1406⟩,⟨(R u109 Z2320 109),(R Z7629 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3046,(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z5249 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1749,Z6580,Z1749,Z1749⟩,(R u49 Z2587 49),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z981,Z5384,Z981,Z981⟩,⟨Z1948,(R (R Z6858 u68 68) u104 104),Z1948,Z1948⟩,Z2774,Z3680⟩,⟨⟨Z1254,(R (R Z5712 u96 96) u112 112),Z1254,Z1254⟩,⟨Z2224,(R Z7382 u64 64),Z2224,Z2224⟩,Z2970,(R (R Z4203 u15 15) u79 79)⟩,⟨⟨(R u29 Z1468 29),(R Z6016 u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7725 u28 28),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3082,Z4607⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1473 29),(R (R Z6060 u28 28) u70 70),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z7735,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3087⟩,⟨⟨(R u78 Z492 78),(R (R Z5255 u15 15) u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1760,(R Z6600 u64 64),Z1760,Z1760⟩,(R u113 Z2602 113),Z3321⟩,⟨⟨Z986,Z5389,Z986,Z986⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z6869 u68 68),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,Z2780,Z3716⟩,⟨⟨(R u93 Z1287 93),(R Z5732 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2236,Z7496,Z2236,Z2236⟩,Z2979,(R (R (R Z4210 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5198 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1501 29),(R Z6204 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2500 49),(R Z7797 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3105⟩,⟨⟨(R Z562 u76 76),(R (R Z5274 u15 15) u79 79),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1819,Z6692,Z1819,Z1819⟩,Z2646,Z3434⟩,⟨⟨(R Z1039 u68 68),Z5441,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u39 Z2035 39),(R (R Z7012 u70 70) u104 104),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2822,Z3773⟩,⟨⟨Z1346,(R Z5780 u112 112),Z1346,Z1346⟩,⟨(R u12 Z2257 12),(R Z7544 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z2999,(R (R (R Z4235 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5219 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1564 29),Z6432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2521 113),Z3207⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5298 u15 15) u79 79) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1835,(R Z6801 u68 68),Z1835,Z1835⟩,Z2678,Z3566⟩,⟨⟨(R u88 Z1122 88),(R (R Z5537 u96 96) u112 112),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2157,(R Z7138 u71 71),Z2157,Z2157⟩,(R (R Z2865 u24 24) u64 64),Z3848⟩,⟨⟨(R Z1383 u28 28),Z5841,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2300 45),(R Z7604 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3031,Z4300⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z5236 u15 15) u79 79) u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6536,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2554 113),Z3260⟩,⟨⟨Z933,(R Z5322 u112 112),Z933,Z933⟩,⟨(R u109 Z1905 109),(R Z6839 u68 68),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2750,Z3633⟩,⟨⟨(R u88 Z1181 88),Z5632,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2188,(R Z7312 u104 104),Z2188,Z2188⟩,(R u113 Z2927 113),Z3880⟩,⟨⟨Z1411,(R Z5980 u68 68),Z1411,Z1411⟩,⟨Z2329,(R Z7699 u28 28),Z2329,Z2329⟩,Z3051,(R Z4546 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4667,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1477 29),(R Z6084 u70 70),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),(R (R Z7747 u64 64) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3091⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5259 u15 15) u79 79) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1765,(R Z6616 u104 104),Z1765,Z1765⟩,(R u113 Z2612 113),Z3339⟩,⟨⟨Z993,(R Z5408 u112 112),Z993,Z993⟩,⟨(R u39 Z1983 39),(R (R Z6880 u64 64) u68 68),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2784,Z3739⟩,⟨⟨Z1307,(R (R Z5738 u96 96) u112 112),Z1307,Z1307⟩,⟨Z2241,(R (R Z7514 u28 28) u104 104),Z2241,Z2241⟩,Z2986,(R (R Z4215 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5204 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1507 29),Z6228,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R (R Z7807 u64 64) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z580 12),(R (R Z5279 u15 15) u79 79),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1823,(R Z6712 u64 64),Z1823,Z1823⟩,Z2651,Z3495⟩,⟨⟨(R u93 Z1076 93),Z5474,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,(R (R Z7057 u28 28) u71 71),Z2047,Z2047⟩,Z2835,Z3799⟩,⟨⟨Z1350,(R Z5797 u112 112),Z1350,Z1350⟩,⟨(R u12 Z2262 12),Z7552,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3006,(R (R Z4240 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5223 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1592 93),(R Z6448 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2525 49),Z3228⟩,⟨⟨Z900,(R (R Z5302 u15 15) u79 79),Z900,Z900⟩,⟨Z1846,(R Z6808 u68 68),Z1846,Z1846⟩,(R u49 Z2682 49),Z3578⟩,⟨⟨(R u88 Z1136 88),Z5576,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2162,(R (R Z7148 u71 71) u104 104),Z2162,Z2162⟩,(R u88 Z2870 88),Z3856⟩,⟨⟨Z1392,(R Z5845 u112 112),Z1392,Z1392⟩,⟨(R u45 Z2312 45),Z7612,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3035,Z4445⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z5241 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6552,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2558 113),Z3292⟩,⟨⟨Z957,(R Z5372 u96 96),Z957,Z957⟩,⟨Z1930,(R (R Z6847 u64 64) u68 68),Z1930,Z1930⟩,Z2757,Z3641⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5640,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2203,(R Z7346 u28 28),Z2203,Z2203⟩,Z2946,Z3884⟩,⟨⟨Z1448,(R Z5993 u68 68),Z1448,Z1448⟩,⟨(R u45 Z2334 45),(R (R Z7708 u28 28) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3060,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1486 93),(R (R Z6128 u28 28) u71 71),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7761,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3095⟩,⟨⟨(R u12 Z520 12),(R (R (R Z5264 u15 15) u79 79) u96 96),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1800,(R Z6649 u64 64),Z1800,Z1800⟩,(R u113 Z2616 113),Z3357⟩,⟨⟨(R u88 Z1016 88),Z5412,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u39 Z1995 39),(R Z6918 u70 70),(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z2791,Z3760⟩,⟨⟨(R Z1333 u28 28),(R (R Z5745 u96 96) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u12 Z2246 12),(R Z7523 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z2990,(R (R Z4220 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5209 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1533 93),(R Z6289 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),(R Z7822 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3176⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5283 u15 15) u79 79),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1827,(R (R (R Z6737 u28 28) u68 68) u71 71),Z1827,Z1827⟩,Z2660,Z3503⟩,⟨⟨Z1091,Z5479,Z1091,Z1091⟩,⟨(R u109 Z2121 109),(R (R Z7087 u71 71) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2839 u103 103),Z3816⟩,⟨⟨Z1356,Z5804,Z1356,Z1356⟩,⟨Z2282,Z7559,Z2282,Z2282⟩,Z3018,(R (R Z4246 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5228 u15 15) u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z6508 u28 28),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u49 Z2530 49),(R Z3234 u64 64)⟩,⟨⟨Z908,(R (R (R Z5306 u15 15) u79 79) u112 112),Z908,Z908⟩,⟨(R Z1865 u104 104),(R (R Z6817 u64 64) u68 68),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2720 113),Z3613⟩,⟨⟨Z1165,Z5611,Z1165,Z1165⟩,⟨Z2178,(R (R Z7162 u64 64) u71 71),Z2178,Z2178⟩,Z2877,Z3864⟩,⟨⟨Z1400,Z5861,Z1400,Z1400⟩,⟨(R u109 Z2316 109),(R Z7622 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3043,(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z5245 u15 15) u79 79),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1735,(R Z6568 u64 64),Z1735,Z1735⟩,(R u49 Z2578 49),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z967,Z5379,Z967,Z967⟩,⟨Z1941,(R (R Z6855 u64 64) u68 68),Z1941,Z1941⟩,Z2769,Z3651⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z5644 u112 112),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2211,(R (R Z7352 u28 28) u64 64),Z2211,Z2211⟩,Z2962,(R (R Z4195 u15 15) u79 79)⟩,⟨⟨(R Z1463 u76 76),(R Z6004 u68 68),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2361 109),(R (R Z7717 u28 28) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3077 u28 28) u64 64),Z4587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5193 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1492 93),(R Z6160 u71 71),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2490 49),Z7778,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3099⟩,⟨⟨Z558,(R (R Z5268 u15 15) u79 79),Z558,Z558⟩,⟨(R Z1814 u103 103),(R Z6672 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2640,Z3375⟩,⟨⟨(R u88 Z1026 88),Z5436,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u39 Z2001 39),(R (R Z6963 u70 70) u104 104),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u39 Z2803 39),Z3764⟩,⟨⟨Z1342,Z5759,Z1342,Z1342⟩,⟨(R u12 Z2251 12),(R Z7540 u104 104),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2995,(R (R Z4231 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5215 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1553,Z6416,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z7844,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5294 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,(R (R Z6795 u28 28) u68 68),Z1831,Z1831⟩,Z2671,Z3528⟩,⟨⟨(R Z1117 u24 24),(R Z5502 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2144,(R (R (R Z7120 u28 28) u71 71) u104 104),Z2144,Z2144⟩,Z2846,Z3829⟩,⟨⟨Z1360,Z5814,Z1360,Z1360⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7580 u28 28) u104 104),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3026,(R (R Z4251 u15 15) u79 79)⟩⟩,⟨⟨⟨Z257,(R (R Z5232 u15 15) u79 79),Z257,Z257⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z6524 u28 28),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2550 113),Z3245⟩,⟨⟨Z929,(R (R Z5310 u15 15) u79 79),Z929,Z929⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z6833 u28 28) u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,Z2742,Z3617⟩,⟨⟨(R Z1172 u24 24),Z5619,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2184,(R (R Z7240 u28 28) u104 104),Z2184,Z2184⟩,(R Z2887 u104 104),Z3875⟩,⟨⟨Z1407,(R Z5922 u104 104),Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R Z7688 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3047,(R Z4531 u96 96)⟩⟩,⟨⟨⟨Z459,(R (R Z5251 u15 15) u79 79),Z459,Z459⟩,⟨Z1750,Z6584,Z1750,Z1750⟩,(R u49 Z2588 49),Z3317⟩,⟨⟨Z982,(R Z5385 u112 112),Z982,Z982⟩,⟨Z1956,(R (R Z6859 u68 68) u104 104),Z1956,Z1956⟩,Z2775,Z3684⟩,⟨⟨(R u29 Z1255 29),(R Z5714 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,Z7390,Z2225,Z2225⟩,Z2973,(R (R Z4204 u15 15) u79 79)⟩,⟨⟨(R u29 Z1469 29),(R Z6020 u68 68),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7726 u28 28) u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3083,Z4608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4659,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1474 29),(R Z6064 u70 70),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7740 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3088⟩,⟨⟨(R u78 Z502 78),(R (R Z5256 u15 15) u79 79),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1761,(R Z6604 u104 104),Z1761,Z1761⟩,(R u113 Z2603 113),Z3331⟩,⟨⟨Z988,Z5399,Z988,Z988⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z6873 u64 64) u68 68),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,Z2781,Z3722⟩,⟨⟨(R u93 Z1292 93),(R (R Z5733 u96 96) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,Z7498,Z2238,Z2238⟩,Z2983,(R (R (R Z4211 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5201 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1502 29),Z6212,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2502 49),(R Z7799 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5275 u15 15) u79 79),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1820,Z6696,Z1820,Z1820⟩,Z2647,Z3437⟩,⟨⟨Z1042,(R (R Z5459 u96 96) u112 112),Z1042,Z1042⟩,⟨(R u39 Z2036 39),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2828,Z3793⟩,⟨⟨Z1347,(R Z5781 u112 112),Z1347,Z1347⟩,⟨(R u12 Z2258 12),(R (R Z7545 u64 64) u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3002,(R (R (R Z4236 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5220 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1566 29),Z6436,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2522,Z3208⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5299 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1836,(R Z6803 u68 68),Z1836,Z1836⟩,Z2679,Z3570⟩,⟨⟨(R u88 Z1125 88),(R Z5546 u112 112),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2158,(R (R Z7144 u64 64) u71 71),Z2158,Z2158⟩,(R (R Z2866 u24 24) u64 64),Z3850⟩,⟨⟨Z1388,Z5842,Z1388,Z1388⟩,⟨(R u45 Z2301 45),(R Z7605 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3032,Z4304⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z5237 u15 15) u79 79),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6540 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2555 113),Z3261⟩,⟨⟨Z934,(R Z5335 u112 112),Z934,Z934⟩,⟨(R u109 Z1906 109),(R (R Z6840 u68 68) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2751,Z3635⟩,⟨⟨Z1187,(R Z5633 u112 112),Z1187,Z1187⟩,⟨Z2189,(R Z7319 u64 64),Z2189,Z2189⟩,(R u113 Z2928 113),Z3881⟩,⟨⟨Z1412,(R (R Z5988 u28 28) u68 68),Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z7701 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3052,(R Z4552 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1483 29),(R Z6088 u70 70),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z7748,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3092⟩,⟨⟨Z512,(R (R (R Z5261 u15 15) u79 79) u96 96),Z512,Z512⟩,⟨(R u39 Z1770 39),(R Z6620 u104 104),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2613 113),Z3351⟩,⟨⟨Z999,(R Z5409 u112 112),Z999,Z999⟩,⟨(R u39 Z1984 39),(R (R (R Z6893 u70 70) u71 71) u104 104),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2785,Z3756⟩,⟨⟨Z1316,(R Z5740 u96 96),Z1316,Z1316⟩,⟨Z2242,(R Z7516 u28 28),Z2242,Z2242⟩,Z2987,(R (R Z4216 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5206 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1509 29),(R Z6232 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),(R Z7808 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R Z5280 u15 15) u79 79) u112 112),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1824,(R (R Z6717 u68 68) u70 70),Z1824,Z1824⟩,Z2652,Z3498⟩,⟨⟨(R u93 Z1077 93),Z5475,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),(R Z7061 u71 71),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2836 u103 103),Z3800⟩,⟨⟨Z1353,Z5798,Z1353,Z1353⟩,⟨Z2270,(R Z7556 u64 64),Z2270,Z2270⟩,Z3009,(R (R Z4242 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5224 u15 15) u79 79) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1594 93),(R Z6496 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2526 49),Z3229⟩,⟨⟨Z904,(R (R (R Z5303 u15 15) u79 79) u112 112),Z904,Z904⟩,⟨Z1847,(R Z6811 u68 68),Z1847,Z1847⟩,(R u113 Z2708 113),Z3589⟩,⟨⟨(R Z1146 u70 70),(R Z5579 u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2171,(R (R (R Z7151 u64 64) u71 71) u104 104),Z2171,Z2171⟩,Z2871,Z3857⟩,⟨⟨Z1394,Z5848,Z1394,Z1394⟩,⟨(R u109 Z2313 109),Z7615,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3037,Z4455⟩⟩,⟨⟨⟨Z406,(R (R (R Z5242 u15 15) u79 79) u112 112),Z406,Z406⟩,⟨Z1712,Z6556,Z1712,Z1712⟩,Z2575,Z3295⟩,⟨⟨Z959,Z5373,Z959,Z959⟩,⟨Z1936,(R (R Z6848 u68 68) u104 104),Z1936,Z1936⟩,Z2762,Z3642⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5641,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2204,(R Z7347 u28 28),Z2204,Z2204⟩,Z2947,Z3885⟩,⟨⟨(R (R Z1460 u76 76) u96 96),(R Z5996 u68 68),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2335 45),(R (R Z7709 u28 28) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3066,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1488 93),(R Z6132 u71 71),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7769 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3096⟩,⟨⟨(R u12 Z521 12),(R (R (R Z5265 u15 15) u79 79) u96 96),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1801,Z6656,Z1801,Z1801⟩,(R u113 Z2617 113),Z3359⟩,⟨⟨(R u88 Z1020 88),(R Z5426 u112 112),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u39 Z1996 39),(R Z6925 u70 70),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u39 Z2795 39),Z3761⟩,⟨⟨Z1335,(R Z5749 u96 96),Z1335,Z1335⟩,⟨Z2247,(R Z7531 u104 104),Z2247,Z2247⟩,Z2991,(R (R Z4226 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5210 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6372 u104 104),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2512 113),Z7825,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R (R Z5284 u15 15) u79 79),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1828,(R (R Z6743 u68 68) u71 71),Z1828,Z1828⟩,Z2662,Z3505⟩,⟨⟨Z1095,Z5498,Z1095,Z1095⟩,⟨(R u109 Z2122 109),(R Z7090 u71 71),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2840,Z3823⟩,⟨⟨Z1357,(R Z5807 u112 112),Z1357,Z1357⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7563 u64 64),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3021,(R (R Z4247 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5229 u15 15) u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6512 u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u49 Z2531 49),(R Z3235 u64 64)⟩,⟨⟨Z920,(R (R Z5307 u15 15) u79 79),Z920,Z920⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6829 u28 28) u68 68),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,Z2731,Z3614⟩,⟨⟨Z1167,Z5613,Z1167,Z1167⟩,⟨Z2180,(R Z7165 u71 71),Z2180,Z2180⟩,(R u88 Z2879 88),Z3866⟩,⟨⟨Z1401,Z5862,Z1401,Z1401⟩,⟨(R u109 Z2318 109),Z7625,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3044,(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5246 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1736,(R Z6572 u104 104),Z1736,Z1736⟩,(R u49 Z2579 49),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z979,Z5380,Z979,Z979⟩,⟨Z1943,(R (R Z6856 u68 68) u104 104),Z1943,Z1943⟩,Z2771,Z3672⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z5645 u112 112),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2212,Z7366,Z2212,Z2212⟩,Z2964,(R (R Z4196 u15 15) u79 79)⟩,⟨⟨(R (R Z1464 u76 76) u96 96),(R Z6008 u68 68),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7718 u28 28),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R (R Z3078 u28 28) u64 64),Z4593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5194 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1493 93),(R Z6164 u71 71),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),(R Z7786 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3100⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5271 u15 15) u79 79),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1815,Z6676,Z1815,Z1815⟩,Z2642,Z3378⟩,⟨⟨(R u88 Z1028 88),Z5437,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u39 Z2031 39),(R (R (R Z6984 u28 28) u70 70) u104 104),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u39 Z2807 39),Z3765⟩,⟨⟨Z1343,(R Z5769 u112 112),Z1343,Z1343⟩,⟨(R u12 Z2252 12),(R Z7541 u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z2996,(R (R Z4232 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5216 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1554 29),(R Z6420 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z7846,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3195⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5295 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1832,(R Z6797 u68 68),Z1832,Z1832⟩,Z2672,Z3531⟩,⟨⟨(R Z1118 u24 24),Z5515,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2150,(R (R Z7122 u28 28) u71 71),Z2150,Z2150⟩,Z2852,Z3830⟩,⟨⟨Z1380,Z5815,Z1380,Z1380⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7582 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3028,(R (R Z4252 u15 15) u79 79)⟩⟩,⟨⟨⟨Z266,(R (R Z5233 u15 15) u79 79),Z266,Z266⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6528 u28 28),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2551 113),Z3246⟩,⟨⟨Z930,(R (R Z5311 u15 15) u79 79),Z930,Z930⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z6834 u28 28) u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,Z2743,Z3618⟩,⟨⟨(R u88 Z1175 88),(R Z5620 u112 112),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2185,(R Z7245 u28 28),Z2185,Z2185⟩,Z2893,Z3876⟩,⟨⟨Z1408,Z5926,Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R Z7691 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3048,(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u12 Z462 12),(R (R Z5252 u15 15) u79 79),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1752,Z6588,Z1752,Z1752⟩,(R u49 Z2589 49),Z3318⟩,⟨⟨Z983,Z5386,Z983,Z983⟩,⟨Z1967,(R (R (R Z6862 u64 64) u68 68) u104 104),Z1967,Z1967⟩,Z2776,Z3708⟩,⟨⟨(R u29 Z1260 29),(R (R Z5720 u96 96) u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2230,(R Z7490 u28 28),Z2230,Z2230⟩,Z2975,(R (R Z4207 u15 15) u79 79)⟩,⟨⟨(R u29 Z1470 29),(R Z6024 u68 68),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,(R (R Z7729 u28 28) u64 64),Z2382,Z2382⟩,Z3084,Z4616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22323 ok22323)
