import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s29043 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 98960543219728) (lf 7305586271203111387150) (lf 90119)) (node (lf 59926672416781) (lf 774706000279355408) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 9298023798844391161900) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 738671705165357076) (lf 2007157) (lf 2007157))) (node (node (lf 9740205138888510980100) (lf 138551552344092) (lf 8781623037976501747732) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 5637734416) (lf 12953460909) (lf 12953460909)) (node (lf 64327403610133) (lf 9298122879135705120814) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523849825) (lf 882806692436803640) (lf 8523849825) (lf 8523849825))) (node (node (lf 3556941829) (lf 107214463893556) (lf 7969822192339821985828) (lf 3556941829)) (node (lf 12416639157) (lf 98961684070428) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1008906379606097974) (lf 1827019) (lf 1827019)) (node (lf 3309863) (lf 6789041405042750504968) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140077751713934) (lf 112161125466188) (lf 8781623057767711047736) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 810734801861902366) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 1144052852273938516) (lf 7315693605) (lf 7315693605)) (node (lf 3539287) (lf 7969930263337716285448) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7158066364012550996100) (lf 117660831105040) (lf 9076689875064563744782) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 864785690750451728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 8265105209906579554348) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114783987) (lf 1098963531162615828) (lf 17114783987) (lf 17114783987))) (node (node (lf 112711552835717) (lf 89620801552414) (lf 7969741119849947774998) (lf 112711552835717)) (node (lf 31339638464533) (lf 1008923970718318608) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 7896071253637961613364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326211) (lf 1130517868833275972) (lf 3326211) (lf 3326211))) (node (node (lf 47832447049751) (lf 918841538581725238) (lf 7969786164642314584102) (lf 47832447049751)) (node (lf 417835) (lf 105558753935388) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 9298077853035035983936) (lf 8389369933) (lf 8389369933)) (node (lf 3506485) (lf 9076464691784659927048) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 10939662420) (lf 8781713136357328388164) (lf 1351717)) (node (lf 565315) (lf 918821190503039006) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 792718755695558664) (lf 16040943819) (lf 16040943819)) (node (lf 3539307) (lf 6051198665889813790732) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000375941) (lf 94562496643100) (lf 7231862348601457147924) (lf 10000375941)) (node (lf 91276186993368266130636814) (lf 1008901980485435408) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040648847) (lf 9371756733043346669614) (lf 16040648847) (lf 16040648847)) (node (lf 16577667257) (lf 891802896575283236) (lf 16577667257) (lf 16577667257))) (node (node (lf 10671480971) (lf 864785690951942188) (lf 8781478923887937257494) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 86867055984668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 1135006070466052148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 1098987171132375110) (lf 3244303) (lf 3244303))) (node (node (lf 5973155863) (lf 918839888039215168) (lf 7305793455477668479024) (lf 5973155863)) (node (lf 9224227824150015983770) (lf 1135019264605519900) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 7516880968) (lf 17114603743) (lf 17114603743)) (node (lf 3473729) (lf 6789149491433807593480) (lf 3473729) (lf 3473729))) (node (node (lf 10847144912192639614982) (lf 1144031961552699459) (lf 8781713142954398154832) (lf 10847144912192639614982)) (node (lf 112163408068740) (lf 963857189192777758) (lf 112163408068740) (lf 112163408068740)) (node (lf 138554371817676) (lf 1107970729612066824) (lf 138554371817676) (lf 138554371817676)) (node (lf 3211639) (lf 9076473701182937939980) (lf 3211639) (lf 3211639)))) (node (node (node (lf 4764917767) (lf 112163272884252) (lf 7305739396888977145876) (lf 4764917767)) (node (lf 26941189365777) (lf 918834384642424848) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843385361) (lf 1008901980485648430) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104664527069) (lf 1130512369261789222) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10035389090457605750792) (lf 810743601377476654) (lf 9076770944255903072278) (lf 10035389090457605750792)) (node (lf 101717107859607) (lf 1135001672419213340) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 9298023804341949300790) (lf 761931) (lf 761931)) (node (lf 3490077) (lf 1130538762238869612) (lf 3490077) (lf 3490077))) (node (node (lf 1269907) (lf 1144021520621748288) (lf 8707836077074692112432) (lf 1269907)) (node (lf 16980091061) (lf 6420241643651337650206) (lf 16980091061) (lf 16980091061)) (node (lf 15101272273) (lf 1144026463994544204) (lf 15101272273) (lf 15101272273)) (node (lf 3457353) (lf 8707691939896383438856) (lf 3457353) (lf 3457353))) (node (node (lf 1450121) (lf 1144052854756982908) (lf 1450121) (lf 1450121)) (node (lf 48933166964745) (lf 810742495758942252) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211025) (lf 1071941932861472780) (lf 7584211025) (lf 7584211025)) (node (lf 3408255) (lf 9076680866765797359628) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 105557613084688) (lf 6125057700878335901710) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 864777994168942608) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 94565516771372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13724936101522781798452) (lf 1130494775867523092) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9597722763) (lf 774708756708950046) (lf 6125057705276382412822) (lf 9597722763)) (node (lf 3691405331) (lf 138546787188752) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632852) (lf 9371954891426951331886) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523620417) (lf 972878684984377400) (lf 8523620417) (lf 8523620417))) (node (node (lf 10000416900) (lf 963869282075697204) (lf 7674737337554715590692) (lf 10000416900)) (node (lf 1515703) (lf 1135006070465789980) (lf 1515703) (lf 1515703)) (node (lf 2056403) (lf 1144014369366868022) (lf 2056403) (lf 2056403)) (node (lf 3457325) (lf 7969633025762309292040) (lf 3457325) (lf 3457325))) (node (node (lf 15033958558) (lf 963882483530252364) (lf 8707755023276515573828) (lf 15033958558)) (node (lf 17114325175) (lf 7527091324072197799966) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 1144031961552912470) (lf 7986864231) (lf 7986864231)) (node (lf 3473755) (lf 9076734907762302648328) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 10939662352) (lf 6124994653782087483412) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 963864884028997648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 1008900882047959084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783927) (lf 828747553654112278) (lf 17114783927) (lf 17114783927))) (node (node (lf 112161729912970) (lf 1008895937332641822) (lf 7305703369191469744150) (lf 112161729912970)) (node (lf 64324987297813) (lf 123152819290128) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 98961684234292) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 1062957274601717828) (lf 3383707) (lf 3383707))) (node (node (lf 118208171532423) (lf 963870381587324982) (lf 7674728331454972461094) (lf 118208171532423)) (node (lf 1548459) (lf 1144019866924613660) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1135012667535818816) (lf 16980386013) (lf 16980386013)) (node (lf 3506487) (lf 6789077433839769534472) (lf 3506487) (lf 3506487))) (node (node (lf 10773348923200854310916) (lf 138546787287107) (lf 8707800060372300988486) (lf 10773348923200854310916)) (node (lf 1614019) (lf 1134993975838048286) (lf 1614019) (lf 1614019)) (node (lf 62129722662957) (lf 882790748243132424) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309933) (lf 7231790286609372577804) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221666949) (lf 107214061027356) (lf 8707601874500905631764) (lf 13221666949)) (node (lf 97318524510375) (lf 819754091852234768) (lf 97318524510375) (lf 97318524510375)) (node (lf 1071978771065159822) (lf 7896026214343152943150) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1777849) (lf 972867689868099620) (lf 1777849) (lf 1777849))) (node (node (lf 9346855575561) (lf 918828892922937388) (lf 8707745990788493377558) (lf 9346855575561)) (node (lf 31339772796967) (lf 1134993975837704220) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 9371909858729212428340) (lf 5973401685) (lf 5973401685)) (node (lf 3457297) (lf 1098992668690514000) (lf 3457297) (lf 3457297))) (node (node (lf 5973155849) (lf 963875884313002048) (lf 8781532981377116962864) (lf 5973155849)) (node (lf 4362575901) (lf 138546787287068) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 1135024762163740744) (lf 14967038111) (lf 14967038111)) (node (lf 3195205) (lf 7231916385199915925512) (lf 3195205) (lf 3195205))) (node (node (lf 819750800901554310) (lf 123152819290179) (lf 9076870059731589120088) (lf 819750800901554310)) (node (lf 56630687899719) (lf 1144001175227334686) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 666609718919331852) (lf 1957999) (lf 1957999)) (node (lf 3309943) (lf 7674584201973245181964) (lf 3309943) (lf 3309943)))) (node (node (node (lf 11208302727) (lf 117658683621404) (lf 8781478922788425629716) (lf 11208302727)) (node (lf 62125695688721) (lf 100063074762768) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206733) (lf 918829987132964910) (lf 15101206733) (lf 15101206733)) (node (lf 1139548161054572732) (lf 828759098861748272) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 82814444134824463330082835) (lf 963865983540813870) (lf 7231871364596804927524) (lf 82814444134824463330082835)) (node (lf 9076653869361651925158) (lf 864786790262095900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 1135007169977581622) (lf 778315) (lf 778315)) (node (lf 3440927) (lf 6051162634893771505672) (lf 3440927) (lf 3440927))) (node (node (lf 10478164998020038606868) (lf 5637734467) (lf 7305793459875714990136) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 7895981169550786134046) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 1008918474234003532) (lf 827427) (lf 827427)) (node (lf 3440973) (lf 7674728314962298044424) (lf 3440973) (lf 3440973))) (node (node (lf 3154485291) (lf 94560953008144) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 810742498443296812) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194609) (lf 738675560569667598) (lf 7584194609) (lf 7584194609)) (node (lf 10938974224) (lf 8707800028486463782924) (lf 10938974224) (lf 10938974224))))) (node (node (node (node (lf 1204359) (lf 13086818320) (lf 7674584203072756809742) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 963857187447488528) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 7896125292435443646508) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980549813) (lf 828743703551475732) (lf 16980549813) (lf 16980549813))) (node (node (lf 1155085) (lf 819744752982736926) (lf 7674584207470803320854) (lf 1155085)) (node (lf 12282388627) (lf 112157702848528) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 819754093060210740) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584096321) (lf 1071957876786708536) (lf 7584096321) (lf 7584096321))) (node (node (lf 12080816260) (lf 107214464221236) (lf 8707800041680603316260) (lf 12080816260)) (node (lf 1581241) (lf 918834384642424860) (lf 1581241) (lf 1581241)) (node (lf 9224371956932425629850) (lf 963875879145504832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506479) (lf 6493920521460625080328) (lf 3506479) (lf 3506479))) (node (node (lf 303139) (lf 1135019264605519939) (lf 7969930296323065118788) (lf 303139)) (node (lf 1581121) (lf 9371765731446508404766) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 9372081019704308629600) (lf 7986798631) (lf 7986798631)) (node (lf 3408225) (lf 9076770936559321677832) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 138546787147792) (lf 7305586274501646270484) (lf 4630618117)) (node (lf 26941189316623) (lf 1144008871808172048) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415695) (lf 1144008871808729132) (lf 14027415695) (lf 14027415695)) (node (lf 135805995245751) (lf 1062934734277804054) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 25839664226315) (lf 1134996726899245086) (lf 8781442895090918227990) (lf 25839664226315)) (node (lf 99517816152213) (lf 139646433361936) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1144013269854912564) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 1130538759554515012) (lf 3293449) (lf 3293449))) (node (node (lf 963870386419851410) (lf 1135007172595253302) (lf 8707836071577133973542) (lf 963870386419851410)) (node (lf 1564843) (lf 123151745351708) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 9371909865326282195008) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 7969669054559328321544) (lf 3359035) (lf 3359035))) (node (node (lf 11611185285) (lf 139651063988308) (lf 8707836089169320017990) (lf 11611185285)) (node (lf 1613893) (lf 918821192918990878) (lf 1613893) (lf 1613893)) (node (lf 68726792429613) (lf 936833943771676680) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375473) (lf 8707529812508821061644) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1006706695) (lf 100060054863900) (lf 6789194534027151147028) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 98961684070416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 7527136368864564609070) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007723) (lf 1130537657895387172) (lf 1007723) (lf 1007723))) (node (node (lf 44531361898505) (lf 1008900885470511148) (lf 8781541974282720559126) (lf 44531361898505)) (node (lf 65424633258023) (lf 819749693805658140) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332425) (lf 1135006070466281524) (lf 53332287332425) (lf 53332287332425)) (node (lf 3408153) (lf 1108004265991782488) (lf 3408153) (lf 3408153))) (node (node (lf 1261056277933637640) (lf 105564055928896) (lf 7969885249331675054128) (lf 1261056277933637640)) (node (lf 8389107765) (lf 1135024762163740700) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1144037459110920264) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 8707655911099364409352) (lf 3342661) (lf 3342661))) (node (node (lf 11879637129) (lf 1135030259721961539) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504384708614) (lf 783720897994670124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 17114718443) (lf 792710508485935116) (lf 17114718443) (lf 17114718443)) (node (lf 3219847) (lf 7674638245168773726220) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 123156241842204) (lf 7674728321559367811092) (lf 13355835527)) (node (lf 62126769446929) (lf 918839882200645648) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933395) (lf 9298077843139431333934) (lf 5704933395) (lf 5704933395)) (node (lf 8523800687) (lf 891809493645049904) (lf 8523800687) (lf 8523800687))) (node (node (lf 14161207443) (lf 95668451278894) (lf 6789194542823244169252) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 963865983540641820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 918834387058524214) (lf 679963) (lf 679963)) (node (lf 3178789) (lf 7231754255613330292744) (lf 3178789) (lf 3178789))) (node (node (lf 10551816850382935736334) (lf 10939662408) (lf 9076680890955053170744) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 783713201413275678) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 9372081008709192351820) (lf 1990891) (lf 1990891)) (node (lf 3375445) (lf 9002893888271801679880) (lf 3375445) (lf 3375445))) (node (node (lf 15772000427) (lf 4832067600) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 8264961094718503436332) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1990771) (lf 882790748645785614) (lf 1990771) (lf 1990771)) (node (lf 86865915133968) (lf 6051198666989325418510) (lf 86865915133968) (lf 86865915133968))))) (node (node (node (node (lf 1335435) (lf 10939432976) (lf 7969786151448175050766) (lf 1335435)) (node (lf 97318390243469) (lf 1144001175226662928) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 9371864818334892130348) (lf 130306155323533) (lf 130306155323533)) (node (lf 13798732086116386390102) (lf 936833944576983060) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 42334217707533) (lf 89620801454110) (lf 6789149499130388987926) (lf 42334217707533)) (node (lf 1482805) (lf 123151745450000) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 9371765743541136310324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 1107986673805738040) (lf 3187075) (lf 3187075))) (node (node (lf 3691241495) (lf 1144021519816441908) (lf 8707836070477622345764) (lf 3691241495)) (node (lf 1007677) (lf 100063074762780) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 1144019866924679232) (lf 6510321693) (lf 6510321693)) (node (lf 3309873) (lf 7674512142180183867400) (lf 3309873) (lf 3309873))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 9076734940747651481668) (lf 1351843)) (node (lf 12953575601) (lf 7896071241543333707806) (lf 12953575601) (lf 12953575601)) (node (lf 109412288176133265261412394) (lf 698136016694919176) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539297) (lf 7305550241306580729868) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 139651063988240) (lf 9002686729286012026900) (lf 9463472261)) (node (lf 61026049810471) (lf 95662343831568) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040845521) (lf 7896017207143898185774) (lf 16040845521) (lf 16040845521)) (node (lf 16577896665) (lf 1130500274499485732) (lf 16577896665) (lf 16577896665))) (node (node (lf 81604190059559036492267526) (lf 783720904101576748) (lf 7305739397988488773654) (lf 81604190059559036492267526)) (node (lf 103915996881045) (lf 819741997224149020) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 918833287546896436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3244301) (lf 972886381565771846) (lf 3244301) (lf 3244301))) (node (node (lf 3825393685) (lf 1144021519950659638) (lf 7231952435987167510576) (lf 3825393685)) (node (lf 1466523) (lf 112155823800348) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 112155823800392) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 6789140484234552836104) (lf 3350935) (lf 3350935))) (node (node (lf 30239724199943) (lf 117660831318102) (lf 9076861042636729712710) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 1008893184392724510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127639757) (lf 1130522262853320712) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178869) (lf 7305586270103599759372) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1543626759) (lf 10939334684) (lf 7969786154746709934100) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 1135006070465789968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 9371810776238875213870) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056427) (lf 828753601303609382) (lf 2056427) (lf 2056427))) (node (node (lf 44533509398541) (lf 1135001675037114412) (lf 9076734915458884042774) (lf 44533509398541)) (node (lf 93696104730989123407855638) (lf 94563637493788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 7527136373262611120182) (lf 15101272279) (lf 15101272279)) (node (lf 3375389) (lf 1099008061853302892) (lf 3375389) (lf 3375389))) (node (node (lf 253979) (lf 1135012667535679552) (lf 9076689893756261417008) (lf 253979)) (node (lf 12953559221) (lf 1144037459110920220) (lf 12953559221) (lf 12953559221)) (node (lf 15101321433) (lf 963882476215369804) (lf 15101321433) (lf 15101321433)) (node (lf 3293511) (lf 7231952413996934955016) (lf 3293511) (lf 3293511))) (node (node (lf 1450149) (lf 138551552344176) (lf 1450149) (lf 1450149)) (node (lf 48933166964805) (lf 8264925065921484406828) (lf 48933166964805) (lf 48933166964805)) (node (lf 139654017663150) (lf 891797947766325260) (lf 139654017663150) (lf 139654017663150)) (node (lf 3506557) (lf 7969822179145682452492) (lf 3506557) (lf 3506557)))) (node (node (node (lf 7305658333200028598407) (lf 7516741660) (lf 7969885233938512265236) (lf 7305658333200028598407)) (node (lf 11216124835161333661712) (lf 105560632983568) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16309182611) (lf 1135002771931168814) (lf 16309182611) (lf 16309182611)) (node (lf 1148555360443547838) (lf 1062946279485440048) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 46731190509587) (lf 1144009973803499566) (lf 7969786163542802956324) (lf 46731190509587)) (node (lf 4362543159) (lf 1144009971319816220) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1135007169977679926) (lf 1810643) (lf 1810643)) (node (lf 3309861) (lf 8707493781512778776584) (lf 3309861) (lf 3309861))) (node (node (lf 10671546511) (lf 138546787188803) (lf 9076689898154307928120) (lf 10671546511)) (node (lf 8523341871) (lf 783713204097630238) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 123152819290196) (lf 1990819) (lf 1990819)) (node (lf 3359063) (lf 8707754990291166740488) (lf 3359063) (lf 3359063))) (node (node (lf 26941055131685) (lf 123151744991248) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663115) (lf 7527136367765052981292) (lf 1663115) (lf 1663115)) (node (lf 16443662515) (lf 1071941932995690510) (lf 16443662515) (lf 16443662515)) (node (lf 107213926793232) (lf 6051207674188580175886) (lf 107213926793232) (lf 107213926793232)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100060054863888) (lf 7969669057857863204878) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 783713199668314128) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 918828887084433452) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329415221) (lf 738675560972320788) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9195012228) (lf 139648916504604) (lf 9076770943156391444500) (lf 9195012228)) (node (lf 105564995961004) (lf 117653516124176) (lf 105564995961004) (lf 105564995961004)) (node (lf 64327135043605) (lf 9371909855430677545006) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523849793) (lf 1130511270958104632) (lf 8523849793) (lf 8523849793))) (node (node (lf 5704687637) (lf 918833290969448500) (lf 7305793448880598712356) (lf 5704687637)) (node (lf 12416639157) (lf 963869282075574300) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 9298167919530025418806) (lf 2056415) (lf 2056415)) (node (lf 3326247) (lf 7231763262812585050120) (lf 3326247) (lf 3326247))) (node (node (lf 15101075615) (lf 112155823800387) (lf 9076861034940148318264) (lf 15101075615)) (node (lf 17114341567) (lf 9297969747952281223198) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 1008923971792142422) (lf 7852564549) (lf 7852564549)) (node (lf 3359067) (lf 8707800026287440527368) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 123156241842192) (lf 8707836058382994440206) (lf 1089541)) (node (lf 8707655931444491223180) (lf 94562832187408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 963864885774172204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880279) (lf 1130537656821645332) (lf 16577880279) (lf 16577880279))) (node (node (lf 94567463469188) (lf 86867056287774) (lf 8781397859094644441110) (lf 94567463469188)) (node (lf 64325255864357) (lf 117655261069328) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 864790092018352180) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3449251) (lf 972885277557686299) (lf 3449251) (lf 3449251))) (node (node (lf 100615985488019) (lf 100061195821110) (lf 7231952430489609371686) (lf 100615985488019)) (node (lf 94905178124558540946620442) (lf 963875879145439260) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 9371864829330008408128) (lf 6241755165) (lf 6241755165)) (node (lf 3359031) (lf 6051207670890045292552) (lf 3359031) (lf 3359031))) (node (node (lf 29140078338053) (lf 7516880963) (lf 9076861041537218084932) (lf 29140078338053)) (node (lf 581699) (lf 86867056328734) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1130500272620437512) (lf 16040943787) (lf 16040943787)) (node (lf 3178861) (lf 6124985642184786214924) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11074117765) (lf 107213926793244) (lf 7305649324896429572116) (lf 11074117765)) (node (lf 91277957943850287122169894) (lf 95665028186128) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065159878) (lf 819750794525327406) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2007257) (lf 1130512369127571492) (lf 2007257) (lf 2007257))) (node (node (lf 10671480967) (lf 94568939323436) (lf 7305793441184017317910) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 963857187447488540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1144013269855010868) (lf 1777753) (lf 1777753)) (node (lf 3375377) (lf 1130538759688732742) (lf 3375377) (lf 3375377))) (node (node (lf 3825377289) (lf 918839882200670272) (lf 7674728336952530599984) (lf 3825377289)) (node (lf 1548349) (lf 1144026463994478620) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 138546787287112) (lf 15101321375) (lf 15101321375)) (node (lf 3506497) (lf 7305658325498614562824) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120685952352403462) (lf 1144031966183538774) (lf 9076861048134287851600) (lf 88859811120685952352403462)) (node (lf 112163408068740) (lf 9298122870339612098590) (lf 112163408068740) (lf 112163408068740)) (node (lf 138554371817644) (lf 1130538755527983112) (lf 138554371817644) (lf 138554371817644)) (node (lf 3228023) (lf 6125057699778824273932) (lf 3228023) (lf 3228023)))) (node (node (node (lf 4765048839) (lf 10939432988) (lf 7674674278363839266836) (lf 4765048839)) (node (lf 62125695688749) (lf 100061195714576) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 95665028399150) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664395965) (lf 1130517866820010022) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10035389090457605734408) (lf 864786796906020910) (lf 9076861016248450646038) (lf 10035389090457605734408)) (node (lf 135802102669479) (lf 1144008871808172060) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 918834384642572342) (lf 1007709) (lf 1007709)) (node (lf 3522845) (lf 5239505895649074839560) (lf 3522845) (lf 3522845))) (node (node (lf 1269899) (lf 112155286896707) (lf 8781623053369664536624) (lf 1269899)) (node (lf 16980091053) (lf 774706002158518302) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976714764496) (lf 963882477960216652) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162443) (lf 8781478916191355863048) (lf 3162443) (lf 3162443))) (node (node (lf 1515657) (lf 1144052852273938499) (lf 1515657) (lf 1515657)) (node (lf 48933703852101) (lf 7527082324569524437036) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584210993) (lf 1130534357749841932) (lf 7584210993) (lf 7584210993)) (node (lf 3506559) (lf 7969885229540465754124) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 4832124944) (lf 6789140487533087719438) (lf 1335429)) (node (lf 90673421184014633310388236) (lf 86866250678288) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827885064449117683724) (lf 1135001672419442732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13724904574675183108148) (lf 792718756500865044) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11476770955) (lf 783715955963707422) (lf 6493992586751244533782) (lf 11476770955)) (node (lf 12282405043) (lf 139646433034256) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 1135002771931398190) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389533793) (lf 1062950674377408539) (lf 8389533793) (lf 8389533793))) (node (node (lf 12080816274) (lf 1008905283517022260) (lf 7969885242734605287460) (lf 12080816274)) (node (lf 12953526453) (lf 1144013269854748700) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 9372080996614564446262) (lf 1728667) (lf 1728667)) (node (lf 3506477) (lf 5534689829625983565832) (lf 3506477) (lf 3506477))) (node (node (lf 15033958558) (lf 1008918479804039244) (lf 8781541999571487998020) (lf 15033958558)) (node (lf 12819226783) (lf 819741999237611550) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 9372081014206750490710) (lf 7449927751) (lf 7449927751)) (node (lf 3539291) (lf 8707836055084459556872) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 7516741648) (lf 6493929535256949604372) (lf 4630585349)) (node (lf 1433647) (lf 1008900880973791248) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 9298167914032467279916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577650871) (lf 828744803063103510) (lf 16577650871) (lf 16577650871))) (node (node (lf 918828891447050372) (lf 89620801781790) (lf 7674638250666331865110) (lf 918828891447050372)) (node (lf 93089501971846011145191444) (lf 1135030259721961488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415303) (lf 963869282075738164) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 1071964473856475204) (lf 3178761) (lf 3178761))) (node (node (lf 118209782210711) (lf 100066497790006) (lf 7674737338654227218470) (lf 118209782210711)) (node (lf 1548443) (lf 112155286896668) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 1144019866924777536) (lf 16980353229) (lf 16980353229)) (node (lf 3522871) (lf 7231799291609604079624) (lf 3522871) (lf 3522871))) (node (node (lf 10773348927598900822020) (lf 138551552344148) (lf 8781587036667273412678) (lf 10773348927598900822020)) (node (lf 1630403) (lf 1144001175227007006) (lf 1630403) (lf 1630403)) (node (lf 68727060930637) (lf 1130511267736879112) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162479) (lf 7305577262904345001996) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221798021) (lf 98966985670684) (lf 6789149498030877360148) (lf 13221798021)) (node (lf 131403519221927) (lf 864790088797028368) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065127054) (lf 8264961095818015064110) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 135256306548920) (lf 1062939682415673380) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 26939175854093) (lf 918828887084392492) (lf 9076680872263355498518) (lf 26939175854093)) (node (lf 31339772698647) (lf 1144001175226662940) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1008905280094470196) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522833) (lf 1062968269717995608) (lf 3522833) (lf 3522833))) (node (node (lf 1261038683465875464) (lf 963875879145463872) (lf 9002893910262034235440) (lf 1261038683465875464)) (node (lf 8389140541) (lf 139646433132572) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 1144031961552699464) (lf 2089183) (lf 2089183)) (node (lf 3227973) (lf 7305703361494888349704) (lf 3227973) (lf 3227973))) (node (node (lf 12416508069) (lf 123158389456992) (lf 9076870070726705397868) (lf 12416508069)) (node (lf 47833655336967) (lf 9372080983420424912926) (lf 47833655336967) (lf 47833655336967)) (node (lf 69826572574767) (lf 738675560435449868) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342711) (lf 7969732107153134878732) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13355786375) (lf 117653516083228) (lf 9002839851673342902292) (lf 13355786375)) (node (lf 35737416605713) (lf 1135007169977434128) (lf 35737416605713) (lf 35737416605713)) (node (lf 15034097868) (lf 7896125293534955274286) (lf 15034097868) (lf 15034097868)) (node (lf 1139548160517701820) (lf 1130504673351368752) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10134659219) (lf 1008901980485435427) (lf 7305658340891777351716) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 95662343831580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007711) (lf 1144014369366540342) (lf 1007711) (lf 1007711)) (node (lf 3473695) (lf 6124949611188743929864) (lf 3473695) (lf 3473695))) (node (node (lf 10478164998020038606860) (lf 13086916680) (lf 7674728341350577111096) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 774706004842872862) (lf 4362592303) (lf 4362592303)) (node (lf 942183) (lf 9371954907919625748556) (lf 942183) (lf 942183)) (node (lf 3457357) (lf 7969876220142187741192) (lf 3457357) (lf 3457357))) (node (node (lf 3020251147) (lf 95660598853648) (lf 3020251147) (lf 3020251147)) (node (lf 99135164195684672269221896) (lf 9297969755648862617644) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129722499121) (lf 747682759824424974) (lf 62129722499121) (lf 62129722499121)) (node (lf 4496523280) (lf 8707836057283482812428) (lf 4496523280) (lf 4496523280))))) (node (node (node (node (lf 1335431) (lf 112161125400592) (lf 7969732108252646506510) (lf 1335431)) (node (lf 97318390292645) (lf 1008893184392282128) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8265060173910305767468) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554908754100) (lf 1130504671472320532) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 42333143932939) (lf 819741998096760862) (lf 7969732112650693017622) (lf 42333143932939)) (node (lf 16308953267) (lf 1135019264605519888) (lf 16308953267) (lf 16308953267)) (node (lf 48934106488855) (lf 8264961099116549947444) (lf 48934106488855) (lf 48934106488855)) (node (lf 1729451534465237056) (lf 1130534360702631992) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 1237015) (lf 1135006073083625524) (lf 8781587017975575740452) (lf 1237015)) (node (lf 516157) (lf 100061195714588) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1008911876090298432) (lf 1810525) (lf 1810525)) (node (lf 3178801) (lf 6789068426640514777096) (lf 3178801) (lf 3178801))) (node (node (lf 319523) (lf 1135019269370642508) (lf 8707800059272789360708) (lf 319523)) (node (lf 4362543153) (lf 864777994706092062) (lf 4362543153) (lf 4362543153)) (node (lf 6912794663) (lf 1144052852273938544) (lf 6912794663) (lf 6912794663)) (node (lf 3440993) (lf 8781713103371979554824) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 138551552344080) (lf 7674521155976508391444) (lf 2483200005)) (node (lf 61026184060967) (lf 810743593928343568) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966988999) (lf 9372080991117006307372) (lf 14966988999) (lf 14966988999)) (node (lf 140204310192311) (lf 1071941933532561430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 25839664226311) (lf 1134993975838007326) (lf 9002803823975835500566) (lf 25839664226311)) (node (lf 103916265447573) (lf 1144052852273938448) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068487) (lf 918833285667848244) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 936857584546742342) (lf 3326217) (lf 3326217))) (node (node (lf 963870385950048390) (lf 1135007169977540662) (lf 8781623047872106397734) (lf 963870385950048390)) (node (lf 1564827) (lf 7516782620) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 1135012667536048192) (lf 8523620447) (lf 8523620447)) (node (lf 3391803) (lf 8707538817509052563464) (lf 3391803) (lf 3391803))) (node (node (lf 12148056197) (lf 1008923977362178134) (lf 8781623065464292442182) (lf 12148056197)) (node (lf 46734412161093) (lf 9298077834343338311710) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792233005) (lf 1130517864806744072) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408241) (lf 8781316788803793485836) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1543577607) (lf 107214597963804) (lf 7231916391796985692180) (lf 1543577607)) (node (lf 8781505959783715651750) (lf 963869282075574288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 864786791604420654) (lf 62127843418185) (lf 62127843418185)) (node (lf 2072827) (lf 792724804284579878) (lf 2072827) (lf 2072827))) (node (node (lf 44533509398543) (lf 1008913530458210348) (lf 9076689879462610255894) (lf 44533509398543)) (node (lf 65424633159703) (lf 864785690750451740) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 1144013269855240244) (lf 6510288981) (lf 6510288981)) (node (lf 3424537) (lf 1130538760896692312) (lf 3424537) (lf 3424537))) (node (node (lf 1261056277933621256) (lf 105560633008192) (lf 8707755012281399296048) (lf 1261056277933621256)) (node (lf 4094009373) (lf 1144031961552699420) (lf 4094009373) (lf 4094009373)) (node (lf 6510338137) (lf 138546787516488) (lf 6510338137) (lf 6510338137)) (node (lf 3162439) (lf 8781442887394336833544) (lf 3162439) (lf 3162439))) (node (node (lf 1450151) (lf 1135030264486920288) (lf 1450151) (lf 1450151)) (node (lf 14430036103) (lf 7527055302971760164908) (lf 14430036103) (lf 14430036103)) (node (lf 140203773485231) (lf 828747552983023628) (lf 140203773485231) (lf 140203773485231)) (node (lf 3391869) (lf 7969786150348663422988) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208417415) (lf 123151745310748) (lf 7969876226739257507860) (lf 11208417415)) (node (lf 11216124835161333678124) (lf 105558753935376) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7718232147) (lf 9371864819434403758126) (lf 7718232147) (lf 7718232147)) (node (lf 115457101795695841518534718) (lf 1130512369932877872) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14161436819) (lf 107214061568046) (lf 7231916400593078714404) (lf 14161436819)) (node (lf 1515577) (lf 1008901980485435420) (lf 1515577) (lf 1515577)) (node (lf 614427) (lf 9298077847537477845046) (lf 614427) (lf 614427)) (node (lf 3195173) (lf 7305541231908302716936) (lf 3195173) (lf 3195173))) (node (node (lf 10551960965571011592206) (lf 7516782659) (lf 7674737348549831868472) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 7527055295275178770462) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 117655261069396) (lf 1925315) (lf 1925315)) (node (lf 3391829) (lf 9076680864566774104072) (lf 3391829) (lf 3391829))) (node (node (lf 15772016811) (lf 112155286536208) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 819749697698054188) (lf 1679563) (lf 1679563)) (node (lf 7986913395) (lf 891797947900542990) (lf 7986913395) (lf 7986913395)) (node (lf 107212987154448) (lf 6493920524759159963662) (lf 107212987154448) (lf 107212987154448))))) (node (node (node (node (lf 1597579) (lf 5637693456) (lf 7231952417295469838350) (lf 1597579)) (node (lf 130304812916909) (lf 783720896249823248) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629957) (lf 1008900880974118956) (lf 130306960629957) (lf 130306960629957)) (node (lf 13798732086116386258998) (lf 972862741596012564) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 42334217805837) (lf 86866250981406) (lf 7231871356900223533078) (lf 42334217805837)) (node (lf 31339638579237) (lf 7516880912) (lf 31339638579237) (lf 31339638579237)) (node (lf 103366625961301253300994070) (lf 864790089333997620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3195139) (lf 891820488761327684) (lf 3195139) (lf 3195139))) (node (node (lf 5838725143) (lf 864791194952532022) (lf 9076770951952484466724) (lf 5838725143)) (node (lf 516147) (lf 1135007169977434140) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 918839882737614912) (lf 6241820749) (lf 6241820749)) (node (lf 3375413) (lf 7969660047360073564168) (lf 3375413) (lf 3375413))) (node (node (lf 1368227) (lf 117653516222531) (lf 8707836088069808390212) (lf 1368227)) (node (lf 12953559217) (lf 864777997390446622) (lf 12953559217) (lf 12953559217)) (node (lf 16040960235) (lf 698139315229851656) (lf 16040960235) (lf 16040960235)) (node (lf 3162467) (lf 7674485122781442850828) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000343173) (lf 89620801110044) (lf 6125057704176870785044) (lf 10000343173)) (node (lf 34637770711055) (lf 918829986595848208) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730767) (lf 8264952088618760306734) (lf 16040730767) (lf 16040730767)) (node (lf 16577896633) (lf 828752501791981604) (lf 16577896633) (lf 16577896633))) (node (node (lf 9961448974183116652550) (lf 878297596391964716) (lf 7674674279463350894614) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 864777994168942620) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 9298077846437966217268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293453) (lf 1130522267014070342) (lf 3293453) (lf 3293453))) (node (node (lf 5972877333) (lf 105564055601216) (lf 7305739412282139934768) (lf 5972877333)) (node (lf 2056371) (lf 963882476215304220) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 112157702848584) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 7674584199774221926408) (lf 3375425) (lf 3375425))) (node (node (lf 56628540203047) (lf 1135024764781297750) (lf 9076870049835984470086) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 86868935475230) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127639725) (lf 1062934733338279944) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195253) (lf 7674521151578461880332) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2617368583) (lf 4832387100) (lf 8707655917696434176020) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 1144013269854748688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418129) (lf 918829986596061230) (lf 62127843418129) (lf 62127843418129)) (node (lf 2072701) (lf 1130504672680280102) (lf 2072701) (lf 2072701))) (node (node (lf 44533509398537) (lf 1135014320024813612) (lf 8707836062781040951318) (lf 44533509398537)) (node (lf 93696104703966975552176150) (lf 963864884028997660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15034163414) (lf 864791189650931766) (lf 15034163414) (lf 15034163414)) (node (lf 3391773) (lf 1108015258624950299) (lf 3391773) (lf 3391773))) (node (node (lf 221203) (lf 1135014321366990912) (lf 7969930285327948841008) (lf 221203)) (node (lf 12953559213) (lf 138546787516444) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 1008918473160163404) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 7305739390291907379208) (lf 3342663) (lf 3342663))) (node (node (lf 1515685) (lf 139648916504688) (lf 1515685) (lf 1515685)) (node (lf 40136939708425) (lf 783720900679024684) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211053) (lf 936833944040112140) (lf 7584211053) (lf 7584211053)) (node (lf 3539325) (lf 8707691942095406694412) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1122313) (lf 13087146012) (lf 9076689878363098628116) (lf 1122313)) (node (lf 11879702701) (lf 1135012667535654928) (lf 11879702701) (lf 11879702701)) (node (lf 1089988771729391762) (lf 1144009971320127534) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1148555359906676926) (lf 1071953478740197424) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1946329093) (lf 819754099167117364) (lf 7231952429390097743908) (lf 1946329093)) (node (lf 4362543157) (lf 864790088797028380) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 963870383332311094) (lf 1810635) (lf 1810635)) (node (lf 3162407) (lf 8781280757807751200776) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 138551552344136) (lf 7969930289725995352120) (lf 12819095703)) (node (lf 8523341855) (lf 9297942726354516951070) (lf 8523341855) (lf 8523341855)) (node (lf 133056612024482) (lf 1135030259721961556) (lf 133056612024482) (lf 133056612024482)) (node (lf 3408215) (lf 8781541966586139164680) (lf 3408215) (lf 3408215))) (node (node (lf 24741897609229) (lf 7516422160) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 864785692092792876) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 1130534357884059662) (lf 16577880275) (lf 16577880275)) (node (lf 95660598910992) (lf 6124994650483552600078) (lf 95660598910992) (lf 95660598910992)))))) (node (node (node (node (node (lf 1106053) (lf 107214597963792) (lf 8781325797102559870990) (lf 1106053)) (node (lf 59926403915789) (lf 810734797835190288) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 94563637723180) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727329169461) (lf 1130493676355878932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1006739467) (lf 139646432993308) (lf 9003074038853966594068) (lf 1006739467)) (node (lf 1466419) (lf 123151745351696) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1008901981559586862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523751521) (lf 891813891691561016) (lf 8523751521) (lf 8523751521))) (node (node (lf 46732801187861) (lf 98966985932852) (lf 7674728330355460833316) (lf 46732801187861)) (node (lf 12953526455) (lf 1008905279020367900) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 9371954895824997842998) (lf 1826971) (lf 1826971)) (node (lf 3375405) (lf 7305550239107557474312) (lf 3375405) (lf 3375405))) (node (node (lf 1573022) (lf 112163272949836) (lf 7674737355146901635140) (lf 1573022)) (node (lf 12819292335) (lf 7084369466302363254814) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 9298167937122211463254) (lf 7852564517) (lf 7852564517)) (node (lf 3391835) (lf 8781587002582412951560) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 123151745310736) (lf 9076770939857856561166) (lf 872488965)) (node (lf 8707709976289488486540) (lf 918828887084204048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 9298122878036193493036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880247) (lf 738675561106538518) (lf 16577880247) (lf 16577880247))) (node (node (lf 112159649513604) (lf 963859941058854942) (lf 6789194535126662774806) (lf 112159649513604)) (node (lf 64325255864341) (lf 1135024762163740688) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 9371810779537410097204) (lf 119311441748167) (lf 119311441748167)) (node (lf 3482023) (lf 972885282054144068) (lf 3482023) (lf 3482023))) (node (node (lf 118208171532435) (lf 107214598209590) (lf 7305739406784581795878) (lf 118208171532435)) (node (lf 1564861) (lf 105560632983580) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1008911876090396736) (lf 8389369885) (lf 8389369885)) (node (lf 3408183) (lf 6124994647185017716744) (lf 3408183) (lf 3408183))) (node (node (lf 55528894341157) (lf 13087146068) (lf 9076870048736472842308) (lf 55528894341157)) (node (lf 614467) (lf 963857187447832606) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 828747552714588168) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195245) (lf 6493920523659648335884) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221601413) (lf 95668450738204) (lf 7674584206371291693076) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 1135002771930857488) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 999913480043151502) (lf 7527091332868290822190) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007225) (lf 936838892849070116) (lf 2007225) (lf 2007225))) (node (node (lf 11745353871) (lf 107213927022636) (lf 7674728322658879438870) (lf 11745353871)) (node (lf 9002857885867424645268) (lf 1008893184392282140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 963869283820683316) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408145) (lf 1062963871671484496) (lf 3408145) (lf 3408145))) (node (node (lf 5972860937) (lf 105564055699520) (lf 7969876242132420296752) (lf 5972860937)) (node (lf 4362575925) (lf 123151745450012) (lf 4362575925) (lf 4362575925)) (node (lf 1827031) (lf 139646433132616) (lf 1827031) (lf 1827031)) (node (lf 3547567) (lf 7674593206973476683784) (lf 3547567) (lf 3547567))) (node (node (lf 12282355879) (lf 123152819290147) (lf 8781713147352444665944) (lf 12282355879)) (node (lf 13222035588) (lf 9371909846634584522782) (lf 13222035588) (lf 13222035588)) (node (lf 130307833036972) (lf 698136016963354636) (lf 130307833036972) (lf 130307833036972)) (node (lf 3252619) (lf 6493992581253686394892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 5637693468) (lf 7969822183543728963604) (lf 9597689991)) (node (lf 35737416622097) (lf 963870381587218448) (lf 35737416622097) (lf 35737416622097)) (node (lf 12396716465226405969936) (lf 1135002771931070510) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1139548161054703836) (lf 1062940781927301158) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1204243) (lf 864786790463569966) (lf 6494001601647080685604) (lf 1204243)) (node (lf 135801968320663) (lf 810743593928343580) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 1008906378532159542) (lf 761883) (lf 761883)) (node (lf 3359007) (lf 5460866824533992112136) (lf 3359007) (lf 3359007))) (node (node (lf 10478020865789331144716) (lf 112163272884296) (lf 9076770958549554233392) (lf 10478020865789331144716)) (node (lf 1135012671898681516) (lf 7527046288075924013086) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 843877) (lf 9298122895628379537484) (lf 843877) (lf 843877)) (node (lf 3375437) (lf 9076626821371245559816) (lf 3375437) (lf 3375437))) (node (node (lf 828759099600830600) (lf 1144052856904466556) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 810742496564248620) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856716849) (lf 1098963530625744908) (lf 62129856716849) (lf 62129856716849)) (node (lf 3244417) (lf 9076689873965052117004) (lf 3244417) (lf 3244417))))) (node (node (node (node (lf 1597573) (lf 10939334672) (lf 7231862345302922264590) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 918821190502694928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 1144008871808401452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980549875) (lf 828743699054944276) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624254603) (lf 810737553727979550) (lf 6789140491931134230550) (lf 13624254603)) (node (lf 12148170899) (lf 112155823800336) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 1144009971320356910) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389533761) (lf 1062950677531951160) (lf 8389533761) (lf 8389533761))) (node (node (lf 98966046916740) (lf 1008913530995081268) (lf 9076689887159191650340) (lf 98966046916740)) (node (lf 12953526453) (lf 864791188308672540) (lf 12953526453) (lf 12953526453)) (node (lf 2056395) (lf 918839882200711232) (lf 2056395) (lf 2056395)) (node (lf 3359023) (lf 6051198663690790535176) (lf 3359023) (lf 3359023))) (node (node (lf 15033958558) (lf 112161125695564) (lf 9002902928456405270596) (lf 15033958558)) (node (lf 17114325167) (lf 819742001116659742) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 1135030259722092640) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 8781623031379431981064) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 13087146000) (lf 6789077440436839301140) (lf 1409392645)) (node (lf 26941189349415) (lf 94565516541968) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027415751) (lf 9371954890327439704108) (lf 14027415751) (lf 14027415751)) (node (lf 140204310421719) (lf 1130504671606538262) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112161729912964) (lf 86868935335966) (lf 7969786155846221561878) (lf 112161729912964)) (node (lf 93091568025198314593337364) (lf 1144037459110920208) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 98963563282484) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 1098986071620747332) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 100063074869302) (lf 7969885243834116915238) (lf 819742003734659206)) (node (lf 2056381) (lf 5637734428) (lf 2056381) (lf 2056381)) (node (lf 138553499295948) (lf 963875880890449984) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178809) (lf 7305586267904576503816) (lf 3178809) (lf 3178809))) (node (node (lf 88255274414894044026257412) (lf 139648916504660) (lf 9002947965552190685254) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 918821191039942686) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 891797947497889800) (lf 68727060930605) (lf 68727060930605)) (node (lf 3285391) (lf 7674512144379207122956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 98960543219740) (lf 7674593213570546450452) (lf 7231862348606289805445)) (node (lf 131403519221903) (lf 98960878764048) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978770662473870) (lf 819750797209681966) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1024123) (lf 1071946881670430756) (lf 1024123) (lf 1024123))) (node (node (lf 44531361898509) (lf 918841537910636588) (lf 7674737329858134196246) (lf 44531361898509)) (node (lf 65424767508519) (lf 783720896249823260) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288983) (lf 9298167918430513791028) (lf 6510288983) (lf 6510288983)) (node (lf 3358995) (lf 1071975468972752984) (lf 3358995) (lf 3358995))) (node (node (lf 1261056275651919880) (lf 963877535526600768) (lf 9076680886557006659632) (lf 1261056275651919880)) (node (lf 4094074925) (lf 1008923970718318620) (lf 4094074925) (lf 4094074925)) (node (lf 1826975) (lf 123152819290184) (lf 1826975) (lf 1826975)) (node (lf 3260741) (lf 7674638242969750470664) (lf 3260741) (lf 3260741))) (node (node (lf 11208532105) (lf 1135030259721961507) (lf 9076897092324469669996) (lf 11208532105)) (node (lf 12027736542807803314182) (lf 6641611587432091074604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438291503) (lf 747682759690207244) (lf 69826438291503) (lf 69826438291503)) (node (lf 3449251) (lf 6789194529629104635916) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 117660831105052) (lf 9076626827968315326484) (lf 10134610055)) (node (lf 62126769446957) (lf 1144014369366392848) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 8265060175009817395246) (lf 1728595) (lf 1728595)) (node (lf 9335178535360133824700) (lf 882802294390292528) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 7674593222366639472676) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 918829986595848220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 918834385179476022) (lf 680011) (lf 680011)) (node (lf 3490079) (lf 6493884492663606050824) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663780156267462668) (lf 117658683621448) (lf 7969876246530466807864) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 9297933719155262193694) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 1135019264605814860) (lf 843843) (lf 843843)) (node (lf 3539277) (lf 8707745983091911983112) (lf 3539277) (lf 3539277))) (node (node (lf 11745468587) (lf 98959536390160) (lf 11745468587) (lf 11745468587)) (node (lf 12101424440460528091144) (lf 9371756731943835041836) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7583965233) (lf 792718756098211854) (lf 7583965233) (lf 7583965233)) (node (lf 13086457872) (lf 9076770938758344933388) (lf 13086457872) (lf 13086457872))))) (node (node (node (node (lf 1597575) (lf 112155286855696) (lf 7231916388498450808846) (lf 1597575)) (node (lf 97318390292621) (lf 86868935032848) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 918828889500385324) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023543) (lf 882790749048438804) (lf 2023543) (lf 2023543))) (node (node (lf 24740957921293) (lf 864780749256523806) (lf 9076536757075279380502) (lf 24740957921293)) (node (lf 16308920467) (lf 1144026463994478608) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254295) (lf 819754095744565300) (lf 65426915254295) (lf 65426915254295)) (node (lf 1729451534465105984) (lf 1098979474550980664) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 2080563219) (lf 1144013272338382900) (lf 9002947946860493013028) (lf 2080563219)) (node (lf 499763) (lf 963870381587218460) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 105560633049152) (lf 6510321749) (lf 6510321749)) (node (lf 3211569) (lf 7231790284410349322248) (lf 3211569) (lf 3211569))) (node (node (lf 352291) (lf 1144026466477916236) (lf 8781587035567761784900) (lf 352291)) (node (lf 11806208975238779568176) (lf 7527136360068471586846) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449976939) (lf 85221278965768) (lf 7449976939) (lf 7449976939)) (node (lf 3473761) (lf 9076861008551869251592) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630683653) (lf 139648916504592) (lf 7969669061156398088212) (lf 4630683653)) (node (lf 61026184060943) (lf 819750793317302288) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730823) (lf 810743595270570030) (lf 16040730823) (lf 16040730823)) (node (lf 1144050111280234678) (lf 747687708499165220) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 25840603766799) (lf 1144003926154002462) (lf 9076590800270807924758) (lf 25840603766799)) (node (lf 134702591025317) (lf 774706000279355420) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 7896125296833490157620) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 1130517868967493702) (lf 3178765) (lf 3178765))) (node (node (lf 963870386419851398) (lf 1135014320695902262) (lf 9076770953051996094502) (lf 963870386419851398)) (node (lf 2056383) (lf 138546787188764) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 1144019866925006912) (lf 6510338079) (lf 6510338079)) (node (lf 3506491) (lf 9076473698983914684424) (lf 3506491) (lf 3506491))) (node (node (lf 810742502000967812) (lf 117658683834454) (lf 9076770970644182138950) (lf 810742502000967812)) (node (lf 55531042086981) (lf 9371864810638310735902) (lf 55531042086981) (lf 55531042086981)) (node (lf 110016824881924623630630956) (lf 972852292208517128) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457393) (lf 6493929530858903093260) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2617319431) (lf 105564055535644) (lf 7305703368091958116372) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 1008905279020367888) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388905489) (lf 7896071250339426730030) (lf 44535388905489) (lf 44535388905489)) (node (lf 2089211) (lf 1130500274633703462) (lf 2089211) (lf 2089211))) (node (node (lf 26939175837705) (lf 94568939651116) (lf 7969930271034297679894) (lf 26939175837705)) (node (lf 93694038668630720082395158) (lf 94562832187420) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 9372080995515052818484) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 1071986464089030764) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 107215269527616) (lf 8781541988576371720240) (lf 1269787)) (node (lf 8389107757) (lf 123152819290140) (lf 8389107757) (lf 8389107757)) (node (lf 6510288977) (lf 139646433361992) (lf 6510288977) (lf 6510288977)) (node (lf 3211591) (lf 9002803816279254106120) (lf 3211591) (lf 3211591))) (node (node (lf 1515687) (lf 1144037463741677664) (lf 1515687) (lf 1515687)) (node (lf 117661100425350) (lf 783720898799976492) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040943791) (lf 828739305504964620) (lf 16040943791) (lf 16040943791)) (node (lf 3416479) (lf 8707655913298387664908) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 123158389325852) (lf 9076680871163843870740) (lf 13355901063)) (node (lf 11216124826914795126800) (lf 963875879145439248) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16309215443) (lf 1008901980485746734) (lf 16309215443) (lf 16309215443)) (node (lf 1148555360443678942) (lf 936845489918836784) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1220629) (lf 1135002774548742190) (lf 7305703376888051138596) (lf 1220629)) (node (lf 35737953558581) (lf 95665028186140) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608356753915930) (lf 9371864823832450269238) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227941) (lf 7674476113383164837896) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777399830) (lf 13087146056) (lf 7969885253729721565240) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 783713202218582046) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 1135024762163740756) (lf 1925283) (lf 1925283)) (node (lf 3424597) (lf 7674737322161552801800) (lf 3424597) (lf 3424597))) (node (node (lf 8633859947400709554314) (lf 5637373968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 9297978762848117375020) (lf 15772262603) (lf 15772262603)) (node (lf 16577896691) (lf 936833944174329870) (lf 16577896691) (lf 16577896691)) (node (lf 94568939094032) (lf 6789068429939049660430) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 1335443) (lf 13086916624) (lf 7969822180245194080270) (lf 1335443)) (node (lf 130304007577741) (lf 810742494416699408) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 94565516869676) (lf 121509793800333) (lf 121509793800333)) (node (lf 13798700558169410289718) (lf 1062934734143586324) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 80999653353768227677749252) (lf 918823944785068062) (lf 7305658333195195957270) (lf 80999653353768227677749252)) (node (lf 29140480991253) (lf 138546787287056) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 7527136372163099492404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 1130512371275055172) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 100066497462326) (lf 9076861023945032040484) (lf 5838921751)) (node (lf 516139) (lf 105557948629020) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 7896125303430559924288) (lf 8389369941) (lf 8389369941)) (node (lf 3391797) (lf 8707529810309797806088) (lf 3391797) (lf 3391797))) (node (node (lf 1400995) (lf 117660831105108) (lf 8781623064364780814404) (lf 1400995)) (node (lf 12953526449) (lf 9298023791147809767454) (lf 12953526449) (lf 12953526449)) (node (lf 15906726091) (lf 738675560167014408) (lf 15906726091) (lf 15906726091)) (node (lf 3195235) (lf 7969633027961332547596) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074084997) (lf 86865915133980) (lf 6493992585651732906004) (lf 11074084997)) (node (lf 61027123585063) (lf 95663149137936) (lf 61027123585063) (lf 61027123585063)) (node (lf 13624729743) (lf 810743597954924590) (lf 13624729743) (lf 13624729743)) (node (lf 2023641) (lf 1130504672546062372) (lf 2023641) (lf 2023641))) (node (node (lf 9961448981879765196806) (lf 810742501865848876) (lf 7969822184643240591382) (lf 9961448981879765196806)) (node (lf 9002857885867424759972) (lf 86866250678300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 9371864822732938641460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 1062958374113345606) (lf 3162383) (lf 3162383))) (node (node (lf 3825393673) (lf 105557948653632) (lf 7674674293757002055728) (lf 3825393673)) (node (lf 1400987) (lf 1008918473160097820) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 1135019264605519944) (lf 15101321431) (lf 15101321431)) (node (lf 3408193) (lf 7969732104954111623176) (lf 3408193) (lf 3408193))) (node (node (lf 10846928735012479320070) (lf 1135024762163740739) (lf 8707836094666878156880) (lf 10846928735012479320070)) (node (lf 97926681115943859833552900) (lf 1134993975838146590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307900154029) (lf 1130533257969762312) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277173) (lf 7969669056758351577100) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4764852231) (lf 13086818332) (lf 9002803822876323872788) (lf 4764852231)) (node (lf 1450033) (lf 864791188308672528) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 95663149350958) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566573) (lf 882796796832153638) (lf 8389566573) (lf 8389566573))) (node (node (lf 10035244958226898321416) (lf 1144008871808360492) (lf 8781623039076013375510) (lf 10035244958226898321416)) (node (lf 93696104730989123407757334) (lf 1008900880973791260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778333) (lf 7896071254737473241142) (lf 778333) (lf 778333)) (node (lf 3440925) (lf 1108015261108060268) (lf 3440925) (lf 3440925))) (node (node (lf 221195) (lf 1144019869408149568) (lf 8707800048277673082928) (lf 221195)) (node (lf 16980123837) (lf 139646433361948) (lf 16980123837) (lf 16980123837)) (node (lf 15101305049) (lf 112157702914124) (lf 15101305049) (lf 15101305049)) (node (lf 3375433) (lf 7674674271766769500168) (lf 3375433) (lf 3375433))) (node (node (lf 1351817) (lf 139646433361987) (lf 1351817) (lf 1351817)) (node (lf 48933703852103) (lf 9297942734051098345516) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856946257) (lf 972862741059141644) (lf 62129856946257) (lf 62129856946257)) (node (lf 3359103) (lf 8781478918390379118604) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4899020807) (lf 138549404860444) (lf 7969930269934786052116) (lf 4899020807)) (node (lf 106114751783085) (lf 1144019866924613648) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610181) (lf 8265105211006091182126) (lf 64327403610181) (lf 64327403610181)) (node (lf 9408965512754617893054) (lf 1098975076504469552) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3557007381) (lf 864790095440904244) (lf 7305739405685070168100) (lf 3557007381)) (node (lf 1405158271937331252) (lf 98960878764060) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810587) (lf 9298122883533751631926) (lf 1810587) (lf 1810587)) (node (lf 3211559) (lf 5460875831733246869512) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 139646433034307) (lf 8707800052675719594040) (lf 14966579351)) (node (lf 12953575607) (lf 810734799177547806) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 138546787516500) (lf 7852630117) (lf 7852630117)) (node (lf 3424599) (lf 9002902895471056437256) (lf 3424599) (lf 3424599))) (node (node (lf 26941055082509) (lf 138546786828304) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 7896071249239915102252) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577880243) (lf 698140415546802196) (lf 16577880243) (lf 16577880243)) (node (lf 95668450738192) (lf 6493929531958414721038) (lf 95668450738192) (lf 95668450738192)))))) (node (node (node (node (node (lf 1138821) (lf 105564055535632) (lf 9076473702282449567758) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 819741997224149008) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947140) (lf 1008900880974020652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13724936101522781798484) (lf 747682760227078164) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5033287691) (lf 139651063988252) (lf 9076861015148939018260) (lf 5033287691)) (node (lf 3691421747) (lf 7516782608) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 9298167915131978907694) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523751489) (lf 1130512370469748792) (lf 8523751489) (lf 8523751489))) (node (node (lf 98966046916740) (lf 963869287243235380) (lf 7969876235535350530084) (lf 98966046916740)) (node (lf 12953526455) (lf 98963563118620) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1135007169977909302) (lf 1728715) (lf 1728715)) (node (lf 3391789) (lf 7674485120582419595272) (lf 3391789) (lf 3391789))) (node (node (lf 1835166) (lf 963882476215304259) (lf 7969885260326791331908) (lf 1835166)) (node (lf 12819292319) (lf 819741998432305182) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 1135024762163953750) (lf 6778560549) (lf 6778560549)) (node (lf 3440987) (lf 9002947931467330224136) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 123158389325840) (lf 9076861011850404134926) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 94563637493776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 9371909854331165917228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783959) (lf 792718756635082774) (lf 17114783959) (lf 17114783959))) (node (node (lf 918828891447050372) (lf 963857187447791646) (lf 7231916392896497319958) (lf 918828891447050372)) (node (lf 33538661720085) (lf 1144031961552699408) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 918833285130944564) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 1130522266879852612) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488007) (lf 963870386754863158) (lf 8781478932684030279718) (lf 100615985488007)) (node (lf 1548467) (lf 1135012667535654940) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 105560633147456) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 6493929528659879837704) (lf 3424567) (lf 3424567))) (node (node (lf 10773132750418740527108) (lf 138549404860500) (lf 7969930297422576746566) (lf 10773132750418740527108)) (node (lf 680003) (lf 86868935376926) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 1130504670667014152) (lf 1941613) (lf 1941613)) (node (lf 3244397) (lf 6789068428839538032652) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11074183301) (lf 95662008287260) (lf 7969732111551181389844) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 1144009971319816208) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071971074081079438) (lf 819750795330633774) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443449529) (lf 1130517866685792292) (lf 16443449529) (lf 16443449529))) (node (node (lf 783713206178758790) (lf 918828887084204067) (lf 7969876227838769135638) (lf 783713206178758790)) (node (lf 1499191) (lf 86868935032860) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 9298122882434240004148) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440913) (lf 1071971070926241872) (lf 3440913) (lf 3440913))) (node (node (lf 5973155861) (lf 105558753960000) (lf 8707746005082144538672) (lf 5973155861)) (node (lf 4362575917) (lf 7516880924) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 117655261069384) (lf 17114587351) (lf 17114587351)) (node (lf 3178821) (lf 6789194527430081380360) (lf 3178821) (lf 3178821))) (node (node (lf 12282290311) (lf 123156241973344) (lf 9076861052532334362712) (lf 12282290311)) (node (lf 1630279) (lf 1134993975838375966) (lf 1630279) (lf 1630279)) (node (lf 138554371571884) (lf 698139315498287116) (lf 138554371571884) (lf 138554371571884)) (node (lf 3277175) (lf 7305649320498383061004) (lf 3277175) (lf 3277175)))) (node (node (node (lf 10134560903) (lf 13086916636) (lf 8707691946493453205524) (lf 10134560903)) (node (lf 62126769446959) (lf 1008906378532012048) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473473078755344) (lf 1144009971320029230) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1139548161054703804) (lf 1071947981182058534) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1543675923) (lf 918841538044854318) (lf 6789149506826970382372) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 819750793317302300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 100063074910262) (lf 778323) (lf 778323)) (node (lf 3408159) (lf 5534653800828964536328) (lf 3408159) (lf 3408159))) (node (node (lf 10478164980977407000588) (lf 10939433032) (lf 9076861030542101807152) (lf 10478164980977407000588)) (node (lf 1564735) (lf 774706002963824670) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 9371909871923351961676) (lf 942181) (lf 942181)) (node (lf 3391821) (lf 7305793433487435923464) (lf 3391821) (lf 3391821))) (node (node (lf 1400875) (lf 86863432089616) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 8264952087519248678956) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584194641) (lf 1107970729880502284) (lf 7584194641) (lf 7584194641)) (node (lf 3277185) (lf 7969930265536739541004) (lf 3277185) (lf 3277185))))) (node (node (node (node (lf 1138823) (lf 4832387088) (lf 7305649321597894688782) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 86867055984656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114897932) (lf 918828887621337132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662517) (lf 828747553519894548) (lf 16443662517) (lf 16443662517))) (node (node (lf 7453250302387237781643) (lf 810734798842003486) (lf 7305649325995941199894) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 1008918473160097808) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 9372080992216517935150) (lf 1761367) (lf 1761367)) (node (lf 8389402689) (lf 1071957873766367259) (lf 8389402689) (lf 8389402689))) (node (node (lf 98966046916740) (lf 98966986162228) (lf 7969930278730879074340) (lf 98966046916740)) (node (lf 1515701) (lf 100060390408220) (lf 1515701) (lf 1515701)) (node (lf 1663131) (lf 105558754000960) (lf 1663131) (lf 1663131)) (node (lf 3408175) (lf 6124985639985762959368) (lf 3408175) (lf 3408175))) (node (node (lf 1835200) (lf 112163273179212) (lf 9076689904751377694788) (lf 1835200)) (node (lf 17114325151) (lf 9297978755151535980574) (lf 17114325151) (lf 17114325151)) (node (lf 7986798663) (lf 1144037459111051360) (lf 7986798663) (lf 7986798663)) (node (lf 3375457) (lf 9002983960264349253640) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 138549404860432) (lf 7231799298206673846292) (lf 2483134469)) (node (lf 26941189349391) (lf 1135001672419213328) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040730827) (lf 1135001672419770412) (lf 16040730827) (lf 16040730827)) (node (lf 140204310421687) (lf 1130512368188047382) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1171471) (lf 107212987826206) (lf 8707655918795945803798) (lf 1171471)) (node (lf 101716973740181) (lf 138546787516432) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 1135006070465953844) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227913) (lf 1107993270875504708) (lf 3227913) (lf 3227913))) (node (node (lf 963857191810515078) (lf 107214598438966) (lf 8707800042780114944038) (lf 963857191810515078)) (node (lf 1564851) (lf 117653516124188) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 9298122889031309770816) (lf 1826911) (lf 1826911)) (node (lf 3211577) (lf 7674521149379438624776) (lf 3211577) (lf 3211577))) (node (node (lf 12148121765) (lf 139646433132611) (lf 9076734941847163109446) (lf 12148121765)) (node (lf 1728707) (lf 7896125284738862252062) (lf 1728707) (lf 1728707)) (node (lf 62129722466349) (lf 1130512367248523272) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342703) (lf 7969660049559096819724) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1105927) (lf 100066497314844) (lf 7969741118750436147220) (lf 1105927)) (node (lf 131403384938639) (lf 918833285130780688) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 864786790799114286) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 1098968479434702884) (lf 1040507) (lf 1040507))) (node (node (lf 26939175854089) (lf 94568939421740) (lf 7969885235038023893014) (lf 26939175854089)) (node (lf 30239992635415) (lf 810742494416699420) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 9371954894725486215220) (lf 5973401673) (lf 5973401673)) (node (lf 3375385) (lf 1098997066737025112) (lf 3375385) (lf 3375385))) (node (node (lf 1261056277933637652) (lf 1008911880586788928) (lf 7674737344151785357360) (lf 1261056277933637652)) (node (lf 4094074909) (lf 117655261069340) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 1135030259721961544) (lf 17114587295) (lf 17114587295)) (node (lf 3293509) (lf 7969786148149640167432) (lf 3293509) (lf 3293509))) (node (node (lf 1368229) (lf 1135030262339436640) (lf 1368229) (lf 1368229)) (node (lf 98531217821732469624815622) (lf 7084333445201925619756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503521126143666995246) (lf 792718755963994124) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3187075) (lf 7305703363693911605260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 123151745048604) (lf 7305793440084505690132) (lf 11208351879)) (node (lf 62125695672337) (lf 105557948629008) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 918829989012013102) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 1130511270421233712) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 1008901980485607470) (lf 7969741127546529169444) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 95663149137948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007699) (lf 7896125297933001785398) (lf 1007699) (lf 1007699)) (node (lf 3522847) (lf 6789032397843495747592) (lf 3522847) (lf 3522847))) (node (node (lf 1302559) (lf 117653516124227) (lf 8707746009480191049784) (lf 1302559)) (node (lf 8523358271) (lf 6641611579735509680158) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1144026463994773580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244369) (lf 8781532959386884407304) (lf 3244369) (lf 3244369))) (node (node (lf 11611234443) (lf 105557411463184) (lf 11611234443) (lf 11611234443)) (node (lf 12101460473106039078920) (lf 819749695013699628) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13577312605488510795824) (lf 828747553117241358) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 89620801110032) (lf 9076861010750892507148) (lf 89620801110032) (lf 89620801110032))))) (node (node (node (node (lf 1204363) (lf 112163272884240) (lf 7674638246268285353998) (lf 1204363)) (node (lf 103915728511141) (lf 1134993975837704208) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724033677) (lf 9298077842039919706156) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 891797948303196180) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42333143965709) (lf 864777994370547742) (lf 6494001593950499291158) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 117653516222480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 9297978767246163886132) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162371) (lf 1130537659237564472) (lf 3162371) (lf 3162371))) (node (node (lf 2080563207) (lf 1144013269854871604) (lf 9076734923155465437220) (lf 2080563207)) (node (lf 499755) (lf 1008906378532012060) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1135012667535720512) (lf 6510321741) (lf 6510321741)) (node (lf 3244337) (lf 7305577260705321746440) (lf 3244337) (lf 3244337))) (node (node (lf 417827) (lf 1144026463994478659) (lf 9002947964452679057476) (lf 417827)) (node (lf 12953575609) (lf 864777995511398430) (lf 12953575609) (lf 12953575609)) (node (lf 7315742795) (lf 698134917183275016) (lf 7315742795) (lf 7315742795)) (node (lf 3514795) (lf 6493893502061884063756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 139646432993296) (lf 8707538824106122330132) (lf 4630814725)) (node (lf 25841409253391) (lf 864786790262095888) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027382927) (lf 7527082325669036064814) (lf 14027382927) (lf 14027382927)) (node (lf 2023669) (lf 792723704772952100) (lf 2023669) (lf 2023669))) (node (node (lf 25840603750411) (lf 1144001175226966046) (lf 7231952421693516349462) (lf 25840603750411)) (node (lf 134702591025301) (lf 783713199668314140) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 8265060178308352278580) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195149) (lf 972886377069330459) (lf 3195149) (lf 3195149))) (node (node (lf 1543675913) (lf 1144014371850010678) (lf 9076861025044543668262) (lf 1543675913)) (node (lf 1466539) (lf 139646433034268) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 9372081002112122585152) (lf 8523604055) (lf 8523604055)) (node (lf 3522875) (lf 6493992579054663139336) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 117655261069379) (lf 8781713137456840015942) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 963857187447930910) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 110016382146554406048989228) (lf 972862740790706184) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3482023) (lf 6789077436038792790028) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 105557613084700) (lf 7674638249566820237332) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 98963563118608) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 864786793483468846) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056435) (lf 828753594659684379) (lf 2056435) (lf 2056435))) (node (node (lf 44531361882121) (lf 107213927350316) (lf 9002947939163911618582) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 918828887084204060) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 864791188845625398) (lf 6510288969) (lf 6510288969)) (node (lf 3522841) (lf 1130534364192292972) (lf 3522841) (lf 3522841))) (node (node (lf 237595) (lf 1135012670153392192) (lf 9002902917461288992816) (lf 237595)) (node (lf 8389107741) (lf 1135030259721961500) (lf 8389107741) (lf 8389107741)) (node (lf 12986944728738600517712) (lf 1144052852273938504) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260743) (lf 9076590792574226530312) (lf 3260743) (lf 3260743))) (node (node (lf 1368201) (lf 138549404860528) (lf 1368201) (lf 1368201)) (node (lf 44535120453701) (lf 7895990184446622285868) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718383) (lf 882790748511567884) (lf 17114718383) (lf 17114718383)) (node (lf 3441021) (lf 7674674273965792755724) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13356032135) (lf 10939662364) (lf 7674737328758622568468) (lf 13356032135)) (node (lf 11216124835161333678096) (lf 1008911876090232848) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134419) (lf 95665028497454) (lf 14430134419) (lf 14430134419)) (node (lf 1148555360443678910) (lf 972874286937866288) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1946329107) (lf 1135002771931029550) (lf 7674638258362913259556) (lf 1946329107)) (node (lf 3825655861) (lf 1135002771930857500) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 100063075008566) (lf 1827037) (lf 1827037)) (node (lf 3260709) (lf 7969624018563054534664) (lf 3260709) (lf 3260709))) (node (node (lf 10551960982613777399822) (lf 138549404860488) (lf 8781541992974418231352) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 7895990176750040891422) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1144031961552699476) (lf 1990851) (lf 1990851)) (node (lf 3539285) (lf 7969885227341442498568) (lf 3539285) (lf 3539285))) (node (node (lf 1417261) (lf 117653515763728) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 864785691287486508) (lf 1925323) (lf 1925323)) (node (lf 16443662547) (lf 1062934733740933134) (lf 16443662547) (lf 16443662547)) (node (lf 94562496643088) (lf 7674512145478718750734) (lf 94562496643088) (lf 94562496643088))))) (node (node (node (node (lf 1597587) (lf 117653516083216) (lf 7969885230639977381902) (lf 1597587)) (node (lf 6936768500368374268044) (lf 819749693805658128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 1144008871808499756) (lf 130305886822541) (lf 130305886822541)) (node (lf 13798732086115580952630) (lf 1071941933398343700) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 81000834017446539126980612) (lf 918821190502998046) (lf 7674593214670058078230) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 139646433132560) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511405016791359471638) (lf 864790090139303988) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293443) (lf 936856485035114564) (lf 3293443) (lf 3293443))) (node (node (lf 30238650327059) (lf 918834384642531382) (lf 7231916401692590342182) (lf 30238650327059)) (node (lf 1007679) (lf 918839882200645660) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 918839884616663104) (lf 6241820701) (lf 6241820701)) (node (lf 3424565) (lf 8781316786604770230280) (lf 3424565) (lf 3424565))) (node (node (lf 1466531) (lf 123158389325908) (lf 9076770969544670511172) (lf 1466531)) (node (lf 869299194305118384) (lf 9371810767442782191646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906726059) (lf 1130494775062216712) (lf 15906726059) (lf 15906726059)) (node (lf 3309923) (lf 5534689831825006821388) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13221568645) (lf 94568939094044) (lf 6789140490831622602772) (lf 13221568645)) (node (lf 61026049777679) (lf 963865983540641808) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 9297969756748374245422) (lf 14966907023) (lf 14966907023)) (node (lf 2023609) (lf 882795697320525860) (lf 2023609) (lf 2023609))) (node (node (lf 9961448981879698046982) (lf 810742495423397932) (lf 8707691947592964833302) (lf 9961448981879698046982)) (node (lf 9002857885867424759956) (lf 918821190502694940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 98963563380788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 1071965573368102982) (lf 3211535) (lf 3211535))) (node (node (lf 5972877321) (lf 107215269199936) (lf 7969822198936891752496) (lf 5972877321)) (node (lf 2056363) (lf 112157702848540) (lf 2056363) (lf 2056363)) (node (lf 1843423) (lf 1144026463994478664) (lf 1843423) (lf 1843423)) (node (lf 3440961) (lf 6494001586253917896712) (lf 3440961) (lf 3440961))) (node (node (lf 10847144907794593103878) (lf 1135024766928781398) (lf 9076770976141740277840) (lf 10847144907794593103878)) (node (lf 13691822274) (lf 1144001175227105310) (lf 13691822274) (lf 13691822274)) (node (lf 139104127393965) (lf 1071941932593037320) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342709) (lf 8707538819708075819020) (lf 3342709) (lf 3342709)))) (node (node (node (lf 2617434119) (lf 112155286855708) (lf 7231952420594004721684) (lf 2617434119)) (node (lf 35737416622125) (lf 100060390408208) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750363153) (lf 963865983540854830) (lf 53331750363153) (lf 53331750363153)) (node (lf 114852565098911132447113276) (lf 1130511269750145062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10035389090457605750796) (lf 1144021519279570988) (lf 9002983967960930648086) (lf 10035389090457605750796)) (node (lf 93696104730988573316399126) (lf 94565516541980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761939) (lf 864791191529979958) (lf 761939) (lf 761939)) (node (lf 3473693) (lf 1108015258960576620) (lf 3473693) (lf 3473693))) (node (node (lf 1302683) (lf 1144019866924638272) (lf 9076734929752535203888) (lf 1302683)) (node (lf 12685058221) (lf 1144052852273938460) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 1135019264605585484) (lf 15101305041) (lf 15101305041)) (node (lf 3424585) (lf 7969822176946659196936) (lf 3424585) (lf 3424585))) (node (node (lf 1515697) (lf 139651063988336) (lf 1515697) (lf 1515697)) (node (lf 44535120453641) (lf 9371729710346070769708) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856946225) (lf 1062934733606715404) (lf 62129856946225) (lf 62129856946225)) (node (lf 3383707) (lf 7969876222341210996748) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899086345) (lf 138546787147804) (lf 9002947938064399990804) (lf 4899086345)) (node (lf 12953460911) (lf 112155286896656) (lf 12953460911) (lf 12953460911)) (node (lf 48933972254741) (lf 963865985285799982) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523849841) (lf 1107982275759226928) (lf 8523849841) (lf 8523849841))) (node (node (lf 5704491029) (lf 98966985834548) (lf 7674674287159932289060) (lf 5704491029)) (node (lf 106115288719541) (lf 918833285130780700) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 9371909859828724056118) (lf 1827027) (lf 1827027)) (node (lf 3227943) (lf 6493893499862860808200) (lf 3227943) (lf 3227943))) (node (node (lf 12819095695) (lf 139651063988296) (lf 9002947957855609290808) (lf 12819095695)) (node (lf 12953575599) (lf 810734799982854174) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 139646433362004) (lf 7315693637) (lf 7315693637)) (node (lf 3490135) (lf 9076689871766028861448) (lf 3490135) (lf 3490135))) (node (node (lf 59926672416805) (lf 139646432673808) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 864785693971841068) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224480056519836713138) (lf 1130485979774369812) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 98966985670672) (lf 6789077437138304417806) (lf 98966985670672) (lf 98966985670672)))))))
set_option maxRecDepth 524288 in
private def p29043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x163c20f87590f1a1c0495081bf058e0b4c115922521211ac687b80d51f921864956441f8b1e0f3220ec41f0785104e20e84130a2112be25785108c3304f40a19091252241122bed2950e0512ae1d584aa8ad34a8c87f45678b16173a1e2c58b079905f60be85690ace15942be9111256e445c6fd90ed00aa4a7487f86490ea60eac1e286b30d621ce43c687cb0e020f540df848f04561864337867125654a7602a82cd0382391637d87cf0d564a740404dfba55a15f488892a72212187c1d58e471c8a190c1ea91150a8a12942c19105077e37ec2088510a52718842bd457d8afa4454321864525254aee02b928ea57317e41a052a78aca4a9a95bc63d0c7e4a4a95ac7390f954aa63c687c88e331d5492c42158082022c10a80a285c704fc887417d9c8e0b8c38c92a9221e4aac87f863f222e0754876819300aa16441e286b10f1a1c040e081bf027e0514163822b2122411490a817b02fa05e433c9011047e4ace93a9112a4bb164492e52af8b36171238cd1090e324a5c8764719a55a187c884929d0c7a1c623ddc3a9248d0b8e88882e307564aa488792af21da015495590ff078a1ab43e887bb0c7e191488b91150be61974303847d090244149239044878b0eac040802300560f1488252b1896e4242957d2ab255b075487f52aba552187e0a4910e8c371b6c373456b8c3e15ac30d52a9a552192487f52a987560f5425692a285c744441719108a54704f484852a18326164c0e042e3a53a0b8c38cd1170b1e4942171d29721da015c94e80810d621e3438c92a321224a84171813d21fd4a9e94e9250a54b1f543c88556a543066c0e481d303aa08ac87b92a121fd4a8e0cd81d505ca43fc0e481d3045643dc950c5e9253f0e4c13b529780ae4a7494b8080a53b008c015928322094a6e11881be8ea744242c98193221e015c88b928f0eb21d4c3c687cf0e021aac0e0808105a605140119091247a411294cc759251206fa94bc6b3252b1ce43ad9258a527443c0a490fea523010491e528f8746163c24883cea51b001400a83c4a51700140088108a5131e3438052878ae21762942c233037d492e1d0858308fa0eea260c3ab249512fe25f84ff09814a0e1d483c4a5030e740c2527f8b1e125c1e742ef8f1a1ac2176c2ed065e0bba931c03924c549f60998009010549ee37f86c18f8a1b02907c009000a04b23e0c005025d0b16313862902610b06162832705811e762b786190f3a1f443e04135871a483a098c135002204c233bc6290ced49e61f984448cf70cb4192867a8e131edc384527783d2091293ac59b0bb149ce04480a2a4e302647f4526f870a0b9a936c6cb08161d143b6526b81322cf2934c7cf0ea60f320d4c191005e08140d4526781d60432932c089018d498e04480a68e6f0c8c3a287368e4f1f3439352618112029292fc16301490abe1578106a4a3015c928525d859a070292dc0130af549662c983cd87460f3292bc6f70f7b1eb43de525580920422929c79b0d55129e07884a708f51bce04086f30fa21ab238bc7c50e2d1c4e3e78712a4a30e8c1e680810ea61f3c3554e9783da0942711ce970542388a3ebc7d70eeb1f343ba524f818e1112926c3a9249700fc1e252498af6195c2fd8510a48f01241e2524580061bc43e7869687730e841dc52438f9e1d4a920c191035148fe03380828bef195c2fb8510a47b03ac08440ad8a9e0e3c33d40a98152001c05646338caa151c3198678a47705641b9811902e948e61c186550c4219e2335c6550706150433c835d0a5219ac2cd8110881f150491b440b8816138420752378caa0e0c33d5235893a1a8c37452338a5619aa918c3f70cb2152c2e8867b06621692088c6530cd217d42bd410b8216002408843c180920f0234ec477086e12ea34dc0030d3a1a6a917c6550c4219e427f85fe8da71f34369522d871a19f2910c3ab244119de1c48676895712ac1ea522b85160ba2397d2230e5d19f632a867ca4530ea40cc804b004137ee20d83be8f571f3c3d54433885a10cc25885109bf337ec6fc8510a44f012c1e1474f8f1a1d3a912c179025a005c06352238fa21bca910c4ad07a9023e0b1808ea43f025c04c8adea43b149c1f984690845486e3428681185d06c60d88020a42f10dc90b52198caa19ea90bc43504ad4856075812ca42707b413d8256a42303140f68256a41f19542a585d70cf548360cd81c88d731f1435c47a78f8a1e9a905c18317611f963e287e4a413194c33552078fa21d22902c78f0ef31f7c3bc477f8db61e42383c7d50e0d1df63cb877e8d471a8c3be52038efe1e5c394520184fe0e7a8ffc74f0f1a1be28fec71f0f9a1b7233bc6550ced47ee1348c4ea3f309c41338a38a3ef166c2e147d983da094a3dac6a70fb11a9635287b4a3eb06740cf8340a3e707b411251e3a3c62a1c1358c08a3bf0da48ef51f18d4a1b2406f51ef8e7a1b6e3ea86da8e3b1f5438e51ed875a0ebc28851eb88de12728f4c5ad0419479e0f6835f068147960ab852502d1478e136827114451aa63548779093947861b583691885477e14382d8a3bb1bc43cdc7cf0df51a6634c879b0add1c363ef870c8fa71f543e951db8e761b963ef86e48ddb1e5c37647dd8fbe1f728ecc32705d11a9e35386e0a3af055c04a816b23ab037c8e9c6db0faa1b128e8c5a5067a14428e7c3f70885) (q (ReplayFast.packedGroup 6 0x6fa3e8d2270b261f3e11887cd8eb61c0c0df47c58f8a442c1eb91068f8b0f8c1ee91028f5b13dc3d647b78a7e49e23d6c4fb08891e86036927c8f3f0d4c8eb4797808244221e2c58b07891e3603692248f1719648e8478986aa47a23c3c3a9222d1e162ef90108e8b015494b457d80c615f2157c0ed055d19ae335840e82d3055c0b4417182b205c20bbc15902ed197e326865e835b06440d641a78322069a0d5c191035505ae0ab816a82db055c0b6416582ae05920b3c15702cd0ede1d083b6877b0e841de473985ea477a0bac15902e905ce0ac81728387064c0e141bd832606f21e7c3a3079d06fe0c981be8ce7193c33943d187460f42395c7450e551bbe3a286ee8dc71d1437146d78e8a1b5a365c7450d951b563cb86d48d431ce435046b38e721aca34fc78d0d3d1d663c687588d771e3435d476b8f6e1daa3b0c7b70ec11b263db86c88ebf1f343af471f8f9a1c7a366c7d50d991a5e3ea86968ecf1f543b347338fbe1cca074c7df01d11c8e3ef87228f071eb43f3476f8f8a1dba35bc7d10d6d0fc63e783f080071f3c00145998f4216622b7c79f0add13d63c584f48ec71e1c27a47358f1213d2399c78309e91b363c284f487e31d8c1f843238e6a0c8a34bc733064503a636680e880071a5c001469f8d3e000a350c6a1000548ce2b885c2a45b018c95041a98b0206a2253c3af094d489e03192588cf7150433d52218ca648ca1e0c3a9078117fe32b85fe83eb06740fa46758caa19d233cc6550cf106d60cc81b48b4b19642d246698ca619a2333c6530ccd1996329866487ab0eac1ea4297833e0a5a23dc3af08f506060af81808cdb194c33643c387520f0a1dfc3a9077d112e2a5844a8c670e2431940ad8caa02b28f7c0772419473e1d49226a22f105c1e15115866e0cc417442298532499a111c223065208a2887c68919a544260839105802e028a87fc59b0b811b8637083230f2e1cd2381c7390e0543de01d923ea1db0fcc213509180ca020a822c59b239d3cee2cd857a9c8f15343e3c3f308851e963c887738faa1dca3abd1ef072918761d1861c8ea7064c11f81be87770e841dd41c1832607021e2c193078a08fc94c42e5819202020e4c07303360b940e4461d89260f3a2b4c193250912ce95287728897175c916417d8ad249742b48649221e05f422583ab07ce187488244af896612ba396c075244118769238145208910fe21f8510896f0eac03a84b707a915a630e8569208a00ec225861d0df701ac04145698ad2443c0a390fe8ad343fc2b490ed08960eac30e806b07aa391c24784ab2442445c848859100be190c95991148c3b43fc2258f3b0c3a3cec87f92ab0895187603a92a28ad343fc2b4844b00ee4aaa225d1090746112c027872d1e76019c034909121da164c37d90ff0c9218fc322910f222e445424982d30c391bee3968f3b0ea61bec887475388961cb479d806921da019c84882cb2212164c02783a30c7a190c88b9115092e18762f9861d0eae1f1a396d10902fa0f841ed910f220a19243dd87528df7112c03381412121187e1c881848c331f443d2444ba21205f4225864924fd112e884844b02fa443c1f08f3b07b2187c882444ba1fe442430c8f3b0df6078487b4447888e140422546fb8c86445431e91170df6075c87646fb8726018c1668dfb0df61f3c39682fd054a4ab2947c5830906182a93fd10f07c249760f18f3a8eaf1eb43ab83d08d7b1f3c35e5011840215fc202927e9c8b064c92e4619a1fe05f41ed91050f7618623d7c5cf0e061ce43d747538c3243fa398c179025d187e01f80828c33050c822456983ae3cea171c7df0e620c8a0bec17d0c3201d403590911e7615a432482e28ad301ac79d80750ad118660be804f221218643a9806700d2424487685930c9218fc322910f222e4454249928f0be60b4c30f47c98cba305a3a9c17d0c32442479d875321da164c324863f0c8a443c88b9115257612442f987590f1a1f2430e82d3212239140ef90f69c8b01b4808804f019e391494bc19325353f2629f85628ea73cec039909105c6192430cd109009e43fc30c806700d2424494e90ed212218f43a991168c33442479d90ff0ad201cc03690ed20224a5c06486191f9115f616592a082fb05f479d857d03c643fc1d583d503ae43b472392b52442443c95492a721fd4ad60eb90ed21fe123c848805f0282443c31e8643222e44542c892b39bf617cc30e92b50e054ac631582ec8afb05f479d81e3221243fc2be910f028e4ab682292a98076020a953c147208915f631e911703ae43b4031857d1bf54a760a0910ea52b18ac25f52898a0e140425c4749a4de0e1419b82508e331d243e880630e3149760df82770e271c4c37d51138652094220fc039010505f620f817c8d63141c25c441d8752011420e461f8eb24aa430e441f883e187c87f8649221e051409f904521220e749488fc9019240440bc81848c3f187c3584dfb8326497230fc61f222e444c6fd90eca227074c20f4e47859a0b2c95891169bf701541668dfb25411ac69559108883f43dc06790111c8e1ac431f81d5222e43b402a841f22251ac603d86b103c9444e8848441087e444c33a85e30ce2355230fc63d0c3d49fe2ca85b69bf71c0c39c875b1bf5444615983409bf7015c92c475387460b4c93f92a10b1f4a243ac441f8326) (ReplayFast.packedGroup 6 0x76488e82291f2a0f147f780250f9e3b6c7708edd1dbe035c94d92ab010204f481391b90d5a1aac8718071240e488c3cd83d503a206fc0e084b5096210f48d18239047a0b2428885130f76421c15081a70356080c2c287370fb6197c1df852b15114ad60a19182a56716140d541d18b0e0742956d1cd0c8a460a955c02501ae49421fac3f50b494a9e14582ea8f9f08a47ca805503a644da1e2d1cb04523e540ef81d3230644dc02a813d0292050c7e190e3238e421c813872d008246e43e783c49fe33fc435552a584523e543e783db008a468a7e1c08904523e5409e814321c6421c0bc80411f854a8e0a192a1a3461eec843529da4fa421a94dc58d00aa034494cc23f0102494c0df5285a34619241f391c6a48f08a49238f94a4fb08a47ca8137028a438c39691c6a4f708a47ca81d50e5a460c92cc149238d491e0a28649238d1f3e1148f9507be0f6c92c47a18aa2063a114c22924f51b068718139210d0f3e02d924684530f3c0f0916703ae44dc11485930b1a46e48e5806b0e5a11048718435204e017c16591c30462034c0de86ff0d8202ec20f87ce84531e84114525d805e07f492047a183ba44742c3925c8453075c89b822921c649f437e92230f42077488e47a1a4ba00dc93f81ab2206421a114c1e122ce075c89b83cf0e5a46e403187a1204e4a5c37e9223249a468c0ee911d24fe00dc84381ab007608a293fc035054206aa3d0c3cf0e5a46e40eb913700c6019c0f091670106008c01e8039223a3fbc0fe92410de21e6c921922d058e1e8424783d0a4fb017c16581c0a4bb49348d15247810a032c72152258eea1d8a7e2c4f709790eee23f83ba9c8b07548c143cfa38e07848b383cf004600fc01e803b0072468c88e90871fde088c23f81fd23b23f1481380cb144d0f3e91f83ce8f9f02147f743cf9c8a3fbc01c83cf0df646e21e7d0e3248e409c7228fef238e0f3c0eb9136879f016401c81e122ce164c3e78493079e48941ec9259a3861e1c8d152479c8a3fbc032841ea44b124c1ee83ce9c8b438c8e38e45204e019491251d98b0e49048ff83ba9f8b0f8c1ec91d89c8b07848b380cb015e024487191c71c8a491c87192590282133c8c18a11061204647e252599506046c5054e45a1c6471c92c925d028239141849182a4bb07848b3925d0b4549ee0f19182a4bb0c94198838b070208942678a2914ea097c51f5259a1c6471c923c4bf00d64896041803b0276421a8f4c7bb2345477e2a284b8a3b3470c21b91b888571c9416c4425884a13ec21551d78b26018c88bc2330f990ede01a83b6a21b093c9065095a12a124c8ec5109870e0baa881c29902151876030861ca1fb18342bd50fb8bda1192877c37d073d43ae00b80a4a1d313fc2838448811b0fcc04650e78a0a143c22245a38a9a0602045c5a3011607d2847d10d211d43962a88188a113442423243b788fe0eda81dc5270ac5404e1f98420a01f0e241a041c38232070a805c551030d402629486648f5b1eb47e44ff98e661b627f8d243244d1f161dc874987f6029a016c1d7005902f61cf832705cd00b63a49107201e40240168ff9017a078c7f84749817a00b40be81e10e91160e2c183ba8e93078c3a491d72016439406987c4a01701743e891d121e11d260f191070e913fc68e8900a9f87061414080a29c8b2a0c08e8a5e8f8b2a0c08e811b14be282c233c54d070e060205ec7c50c9202f40be802d1ff2441c7e187bb1fe204e480540bd83ae02f20c6c03f078502f6883802d02fa07840f18467031a02f406990f507ae09de92690f2831b078c87590e707ae43a43dd8139207502f60be802d220e07840f1846700b209dc87d90fd21e200fc2c98231017a17b41e181bf1c8a0fec37f83910ede063213bc17d005a441c0f081e308ce0164165827707ae05f4016846700b20b2c13b85930afa1c043ac83d12026046c05e5013a1e61eec09c903c84ef43d411885ed072609da233d08f211a4224845805d0b26034c11885ed220506360b7818d0aa2119a7e2c11b14c9390e11887d48f8b05f40eb87c52026441c1ee900e8f8b078c0be802d0f8a078488b80d31c8601647e291df07ba43bc2c9857d017a1c043ac811b07a1477e0a0910a8f8b13043e24749a1fa423c87582cb21ea034c1188a5f0e9228e28ebc05d23ae42228ecc4972235425684984912129475e3e8908aa3a30b2c2c7408d811a029287dd0fd07ae43ea88bd0f907ba43d2886c493092a4432884c76f0e951f163e2910780d60f52806c54f03013f1e2a085629f8b43f41ee91009c87424c1ee908e8fcf3904721851083a310041dc402d83ae078491f8067001204cc163812f0fce0f5401d8039007e05f4016858f201207448838a7f0a9a49e2016d00f1f8e033401647e780ce0f5491f8039007e00240be812f02de3f0c03381e103ae1f9a7e1d00f07ae40323f3c7e701a603347e247e78fce0f5c87990e90b2602f20e8c0d3019a3f140e88fc2a20f3f0c20090e8817b016c11881bf24f602f22c7d2270b1e48b2881c3931c8940468ec839e84ef09dc38981bc8fcf403c7e3808521d643d4118805b005a02ec07586c102661bfc16381bc8f9b1f3491340e5828e40f2016d0f5201e43ac8218fc7032608c402d802d010a02ec35f86c10dfe06f40df82c70ada04cc072869a8fbf08fc3eac0bb24f6))) (q (q (ReplayFast.packedGroup 6 0x440c38287dd0e1a19cc1688242a57f026c0b552bd8e4e1cfa2d0c6590b42144295dc519222104a6092812900411e661d483ad08411b2e28c92b48a031b2c3cc42118a0e140425e420b84220c5c10552b7815e113295ac353012a05aa959c3d707ca3d6a3ebc51d0c0a197c3eb92aaa55b0f1422252ab88de132424452a1868e097c95052a58b8615c430943fd89da0ff424352a38c0212221e9c54507a6113212cc6270a8e19e212ac25906620952225c62708954a860f4820ca53f0714176529d838a4454129529b8a824a661c69218a50b14a4904527d8c0a0ab293dc35d241149a627c84bca397098c0f485af01360832047c3f9011d3e561a98f950c0a1b8c3ed91caa4b307e415547118e220912925c54b246d491e3148678a407193c3268d56a3d31a5c39282d48e231bb438851cd83d2098c10651cb8b66148432f51c78c2219a234fc1b70c2a0bb22b7c69f0add470e31584bca3730a2c15f51a3a4060b628c1c36322cf14a433451378e4e1ba288ec6e30eed445e0d782bca22303f40b4510d86620882871c4e90819421e2d98b5aa04f0dfc12b4fef823a0b627e1c28705c53b7e76f84089f2b0d3428d809b02db04140b64f438da2052a76fc76b0dbd1f163be87e28da31b6c368473783e2170238cc0470e310f362b885c0855f071412842298d921baa030c229055e018c0308f24855f08a47a1805f1e5908a6029805500ae4272101c58724b903b61148f950e6e0f3410180ed088246e41148f950876470c1ef82af1dbd0f3610180ed088246e41148f950876470c1ef82af0d5a1aac90392232486489c1e691370aca074c0e781d522ce44748c1925d005249040d58fef03ee0a84044908700824a0c3e291a29dbf020476f80db22cd3b862c981be9dbf077c8c180ed03a644dc10182291f2a10ec22091c32372164c92880d71f863fba76dd25d01aa1bca157c20301da08a47ca8057055d1f3e037910c8e3303bc083458388b61c62258c5410cf10abe22091b88523120c2c1421585c61c6c15640ed842a12c41148f95204e014476d91a3005603b404086ad240e08a47ca802b0c9219148e3924b239908568c184b104523e5481380511db6468c01580ed01021ab491187cf042a011c88e85871dbd08561148f950f9e04f491e90e281db409c1148f95019e459c07691c7042a0e741484215a04e08a47ca80c91fde1f3c0679167042a01047708edd030a445c8c182af2396499c0bd9110a39708a47ca80ed238e04fc871511784523e5492c80eda04e08a47ca80c91fde1f3c0679167042a010406891c31dc23b742b08187031e0e041cd834101da0422258cedb2346080c1148f9507ca0f6c258510385c61c141064edfa20606aa76dc7bb0f9d391621a84268f9f08a47ca90870f9e4ad21ddc02707ce0eea721c2a1034d1f3e92390868e331c641dc45f98bf20a5a3c3c54b0cf11b0606786c08963470c21a91b889530e2433c42e5804a014417244a580964a0a1e2c4a9094a1442148c1492305080e1148f950406459c14880db238603547f784b1086e46e495291cb0b16015c1e29117226d0f161148f950e92468c21b91b9254a015c0e7911d078a49a437843c58b0e08a47ca802b0356490414c81f70f2e421c93f8e448523080c8b391cb04523e5414891b900ae1e1c95283e107b63fbc8e391a3004a1eec84383c50d5a1aac911879b0ad244dc0e7911d03fa49740d3858505424ab21e2c2291f2a3fbc01283c50c92460a3c3d1cb052246e410191670f0e475c89b4787a3960a448dc858b04523e540e7911d005249423a4c0450f0d1b0601592508bcb103421fc76b0e690a461148f950522014c02a90e324f644da148d29d096210dc8e182291f2a10fc39b8290887f08a47ca83e523d10a461019167239612c421b91c30bca01c41d582291f2a020435686ab0d5e481c3cd87170ede15a489b819b087e3fbc04480410522008407590e2887f10fc0238049223a07448d1443f88ca0fec20083c323450a4608991cb0406459c2b49137033612c421b91c30bca01c41d5808900821b049068021039e0a440ea82eb064a0cc4110874908c910f621e843e8ad316342b446c18082080c8b391cb096210dc8e185e5045609d40fb92728963080c8b391cb04523e5481384b123061f3c3cd86c103aa44da3efc04101451f3e25891830f9e08a47ca820322ce033c02891cb0d561ad437880810fbe3fbc0428edb210e49f48dc858b03aa390c89b4edb8fbe3fbc1148f95250a1f3c02481db078644741fd81fd013d1f7e3e792a5237249f484381db223a47a495291b924fa421c2c381ab24820a640fb87968f9f08a47ca802903b64472258c2291f2a12c439bc02b004e4a82360c58d0e8912d615192b28963080c8b391cb046a08a47ca80cf00a20f1435787170bc64a7a1e2c2291f2a02040a4813d0286471c87190870e5a1eec8dc83db2345080e8e582291f2a1f3c1e28fef03be074c8c191370b1a080c2589027010a03243ef44b184523e5425891b9086e470c1f283e92346471c3dd872d0d8112c61148f9507b64a8a101d1cb03a644dc2c681df2306076488e82291f2a0f147f780250f9e080c8e1823d204e10dc8dc92690e8e05240a191c7210e15843dd846b23460fec164c587077108f62c6802501924a62101d1cb03a644dc2c681df2306) (ReplayFast.packedGroup 6 0x9cc2c092410de21bd43d587170b9a17a413a45cd867a0ccc11580db01aa376c6f092170b2a177c2e7858b1bb116d619e8333016e073c12942e19bae371c2bf83bb052237743218de484e7399c6e58e4d01aa177c13a87150c321e140e6ce3f0092380c0b0815f028604dc71d8e2505c204b205bc03106560cf411281cd1cce02dc2ef82730b9a16d46ce80d50be21c4c71a45f1839a09cc2da85cd1b3a0354195833d044a00c405b85df1cce075471d80530d5e1c5c1c9827880a70354011850f0a0a13f428585f10102015c02981490fce38943968e488be3050c0a4813d1c06392471280490e5a38fc1ed8e408b6b1734139832b067a089401881cd016e177c733816302be06a437a8717109216d40638d988b6b1734195833d044a00c40e680b70b2a399c2ef858103521bd43d387170b6a035413c80d51cce0cac19e82250a0a0ccc90c868314611736139832b067a089401881cd016e399c27e85050a1e142c3c580231b96365c2c092410de21e6c2e68dcd00aa15a22e6c5951b96160401192410de20644005800d03aa48346e985cd1bae0e8431786990be215ea317c5890b16379c6ec84ab029237722e6cdd31b960644005800d06560ce40248dc7057615ec15085f1117e2f3434c85890b9a379c3178bec84e70cac19e82250062073405b8e671086372c2c085df0046057c92086f50e2e4b246e282350c3e09ca421c4fd0a1e00c401f842906560cf411281cd016e177c733816302be210c0d486f50f4e1c5c3c28849018e37c2424c235019609d2421c03f02c6057c71f840517a608d40638de8816f399c72685811bc2143c27e81a90dea1be435c874f016e00fc0248dbf1c3e035442184271d8e100c512484382c2057c0a18145026e3a447668e330ac204b43fcc305031102de6f080230a1e13f40af84291d5610145e98ad716ca0ee41de80b71b7e00ec3e8c0ff1c3d02de287850509fa142c06a83db07ca027c75f8ec7016e10dc6fc41cd80620cac19e82250a1e058427e81632452011c21481cd1d56378470f840504022b5c0d987a981fa2f8a0e6c4fd0a1e058c0b09229085200c4195833d044a177c023803d02c6058491480230366073410087a91b52385406a87d11cba1c4e119858d00aa09d438981be8fa3058c0b092290396050c74047a9840210142bf878517a62b5c5f187a904661d3c1de8105039e381a0e6c5df0b2a00f46cb81cd258637320e6c2330b1a01543d781be80630cac19e82250a1e058419984fd02c600c46f58199034248a43e8802108521fe44218201039a37846e682530bbe08cc479484389fa143c214833d0666377c76a81cf04a6399411988e7013621223fcc32b067a08946f5816302c2066401084fd0a1e48a421492cd10861fe4195833d044a13f4287816302c237ac9148429033200843e881a100620ccc0e68253117537ae018832b067a08940b0833302c639149688e67259a37ac129819b00424b149638de10bbe235a962ce6710861fe63fc8dde9bd7399c45dc8bb2592143c0b0850502c637ac0cd802107561132733ce67258a377a968ce4500620cac19e82250a1e058419984fd02c610a41d480210336094c9648deb1176399c96a8dde9ccf07f41008e4a9bd737ac11a82311ccd37ae287850509fa142c6f582331bf14b260b1815f018d3916018832b067a08942878161066613f40b1815f1cf2373c73d8e372592081421483a90042066c1298e53117608fc0638dec80630cac19e82250a1e058427e8163006239e46e787d11c6e0814964842708520ea4010819b1ca639140d48e710de2164c031879b037e057c444843b1bda02d43fa52c99c6e08149668405078639b23e8cdcf1cf20cac19e82250a1e058427e8163033248a401084291cda10144668861012a205a018c32b067a08942878161066613f40b192c900624b4412892d3033248a4010842907564b5c6e68dc51bae376402d87d107b607746cb52d784024b5c45d52d386660cac19e822525924b4412880310a1e058427e816325aa080496988bb00420ea421492d7a59a101472e82311be14b566e68dc51b9608c40ff88baa5a70ccc195833d044a4b2496882510062080445d87f504d22352968c03106560cf4112850f09fa10ec213843b25a2080496683c307fd4b4621d816102c6376c2f592d11b9607fc96683ff0752235401052d1887605840b18199245200841ff898ea59f494c04052cd82c2058c46488cd00410ffe966840307fe375a966cddb080a3a7a018c32b067a08940b08163006200846ef81991c9607f441f92cd1192025c3fa52cd9bbe066472581fd0a1e13f4213843b0fea032c6fb4e458a1e13f472283c2a5974b2c21a8ebca597164c03192cc80630cac19e8225259239946ef850f09fa0ea41d584291d523af4018859300c64b2c72581fd0b0e233492084010de23b143cd92cda52e10ec6fb52cb9cca0eac75e859307523aa401881dd1b7603541ed9250a593143c0b084fd02c6066c01083a908524b2c6ef92c9039e392a964c1fd25914b2e27e850f075210a40e681ff0bd2235a0e6c1cd04024b2646692c790861fe604b87f8839b05846e581cb039a374c6cb81430212371a45dc16102c622ec45c8020a58b07fc6e552c3807a011c6cb8dc70286072c6e952c1886e37620b9c11b02e50b460f4864f041a)) (q (ReplayFast.packedGroup 6 0x392c0238e1d1d52015c1ed83e71d7a3b2c05bc72d026e38c202bcea91c3a015c356920705223b643218e1d1d523b2c1db847f180a026c596407d82863a3202bc0d5028a04dc0408ecb1c62015c3968ebc80bb035410186f905de017475e805707b6020202ec2030df21d3c17786f10d7a01f417281d100ba37da03ec0d507ca01f47628435086e3b546fb8085046a02ea029cddf0046012c01f80491cce392c6dd8e1d01aa014c0a28ecb004604dc718815f0e5a3af402b808107be050c762920f1d1a15843fc405d886e3b12029c6ad2446490472185851d1a191476c400180620cac19e8225016e0004029815509fa00fc01d850f085209cc100805d080a300c607809d1c360fc41f18e17086a386204ec0ff15ad017601f803b0402008c2e68ea51c2a01741ff8c0309aa303a02ec5810322080421a8e9b24ba0e8c37886f50d7210ec6f880850196017404e8a2701f2000a0aac32b067a089401880b7000209cc0aa84050c3236a20aac001016e00c4195833d044a09cc0298155086a36b46db820100460fc42e681a90dea1ae4240809f810a032c04f43f18a1e13f41d883d90852300a0aacdb704020cac19e82250a1e141427e84271b62100c2b185551825014e195833d044a00c405b800104e6080428784fd0882014c2138db108061192029c00106560cf41128031016e11046ca84c304e60804011850f02aa13f40af844f00a60ec41d0857f080a10a44638ad716ca158421d8c131b3214d428c8557010a032c3c7809f0d6a1ae421a874b1b5a0ef42b3800308e21ccc2cb83f080a70cac19e8225006202dc000844104e6080401185cd1b52064402481a9086a36b41d185670876366404280cb00a5159e02e848188763662029c0531b351106220827285c3057c1704441807e00ec01e82010881119606c8a2488830cac19c86430586192423242e18ac2061a13ccad701fe303a13acad7007600f4195833903c60aec3d442738a1e13f46cb803f007a00ec2148e6704e609d41ff86431b8e375c6ee847f181d09d66e38dd7086a37643218ddd0bd20f6423f8d4084e7371c6e58dd706560ce46f282c304e5000605b800104ea3764018802302c2058c21a8ddb0bd6036c13c92291bae0ffc2bf83e521120ee213cc0011bb6036c2f580310046057c7338dcb0b02110437a87170c3e09e213ac001016e00c4195833d044a13f413a8dc505c20f6c1f08dd71bba012c73386430cda12046f242e18046033c02b80810d5a481c91182e11b96160422042e1804605840b19229008e0b8213ac02304ea10ec6ed83df00ae020492886ad0aca164c9118dcd039e110673392411b9509d606d843b1bb5014e37886f500061ae407b809c8003080405b803100460cac19e82250a1e13f419c8053034206442c0925d0de2110413a842700020e8c02b8edb07b60f7c74f8ec900920b0c70c82a9159e2f8c04980f70005000628784fd084e160492e86f50d721bc40c880d50402008c195833d044a00040118a2513d21fdc20183ff0126012400180f71c3100060008051013e100c2f8427580a6160492e86f905de02dc0188023086a09d476d82e500ae10ec6f9427589fa0cac220866d04020cf4112827507b60f842b384811d9d159e2b38ead0092388432481431d29159e27e832b0cda12062f4865d185d09d61958201067a089419984810c920e7c13a8e8489033b040d0832b06723ae41f38e9b00920b0c70b82a909022f92220c58124ba1bd435c80d50402008c195833d044a0ccc2b3809f0002021476d86450c860e7c31783e102923a142208dee8c5f09d4744456786560cf411285670c330fec1df45f19bea110475945cf985e2ffc2dbc6831861159e202820106560ccc322839f1d0209d62f4839317fd014e100803106560cf4112850f02c213f40b1805304ea48a402381b303b610a42328567080a3a040a18e148b6b03f456b456795ae2f8c07e8e150c86300c1f38e1a88cb13f42878429065619b42328be315ae305c6078605020a3882232c4051d023ab470a82a517d216ac5f54275840201ec195833d044a13f40f286450cda393c13a83fb080a0efc71f42758a1e13f43e484290092380c32481451c9107362418c0e80a709d405b8031039e073406a80530d5e10ec220876f02fa39042f5840307be11920e6c275006237a404280d50402008c02986ad0d6e027c20281cc84eb073c0ea8e3a84e7120c1548be4816f0cf405b822b0062008c195822504e609d42b385cd03fe160492086f10dea1eac3d385b51b7e00fc75545b58b9a16040ff822b067a0ccc2ca85df0b9e16dc2c585b5007e0ffc90b8e9a8b6b0cf41998d971b5a036490b8db08acf0cac19e8225045609d419982570a1e13f41d884290b6a17c42ca85df0c32365c06c87851b621e8c90b87ab0ace36b230cc4fd0a1e0ec4214803d1cce372c2028c148be336fc01e8e4c8b6b15fc01181ff24821bc437a86f90f561e9c3a785b51bc236fc202803b15ae1f441de45b58afe0ec42ca85df0b9e1e142db858b25820ffa13ac0230b6a177c2f88d97007e00f46eb8e671b9615fc13a924124461c522f8c5df040209d438a861924461e140d485cd8b9a012c01f8d9c8b9b36a401e8e3e8b6b143c27e8de11b7e080401f84291d5610145124273867a0ccc05b8253045600c401185b51cce) (ReplayFast.packedGroup 6 0x405c832b031638740de82211c9639e40138ec500aa02dc3a3879b0ad24b2c76a40b7804e3b143a48ea90b0e00ac1dd8ecb016e3af41ed82c907f602a20dec1db00f9062e05c833d02c20cac020818b044206bc083418b82c6028a05cc0271d8a1d24754802b02be074c0ec81df1cca392c746805501721bc437c879b0e9e37ec76e81bd0502050c70e804124be11a40c541bd804e3b143a48ea90b0e00ac0b180a3015201041fd8e1d05920eec1ed8ecb09563af205cc58702c6490493f81f70fbe3872000c0271d8a377c00081bf1d7a10dc21a8df71daa021405c8dbb019201440e981bd1cc906fe0008ddf02c6057c0e98e6500c6164c0e692270eb61c0c35981bf0456031c6fb82e503a107360e681d1817236ea0e6c3e107b63b2c75480e78f76192403e8e1c817307841f840278a1e141422780e7088a086405c8ddf008a1bec05c8ddf043201141d480e71bee009c7258dbb00520344028840108e239940e68e8d03a2020435686ab24461e6c25a8dfb1db218dc76e41cd83be36ec0e6842888e305840b1819b00ee0082214c0271c9600a473c80e71bee034402880810d5e1dbc0b180b91bbe0864022833d0656088405583fb21f5100607385050a1e113c2224219889e13f428784211d52039c6fb80271c9602e46ef804324be07dc01c8dbb01a20f9402881938b0e00dc379924081cf064c07340f981f24902073c0e71cf2113c10c806f1cca3af422780e71cf208640328dbb07be01b4718815f23a24a0474642198a1e14140b1815f018e093422141938172377c22780e71cf2010c0b1815f00e209ec06340e7804e02e46ef844f067a0cac12e82210087143c27e81630152028c0228420804f02e46ef844f0a1e058427e81630086064c214844f0a1e141422280b91bbe010c0b180271cf20864051402780ca36ec0738e6508523af420080db1fe2013c040802725163872214c07500e210040738e311bee399419e8333067207640ed8e7904a23a3417382310596310a200c1dd03a336ec0e6c3e508fe3aa471887bb03a1039e227850f0a0a073403780e683a304dc70e41cd8172377c0b18043089e13f42878161032748a4210925e81db0e7421440b9832603b46dd80b91bee02440e681d90001073603681db0801064e72581931d52113c28784fd0122109c1df419381da36ec01280d707ca07340e88e790ea2074c3598e6500aa0202076c0b91bee024403280ec8173113c2878091017236ec28280af088a01ac076c1e1000102e605c83f081cf01dc22240b983a6024407382e524a602e2073c44f0a1e13f421383e5077e3aa205cc085019a014473284711c62064c01282e50d5a1aac90380b9046239e407681c10ada1a6c0738e1d090207647254481889e143c27e8091084e07441e08ea881db0b2c1698e8d0c7e03b2238ce6500a211fc17286ab2486489c75e84810f36070416384708903164425b8edc88ff0f7c1f48ebd0e5a3b2a238c6ab248605840af92271d7a01d409641bd847e16343ea40b983261af43cd81bf037a02e42b6811f0005119629d817688831cf41ca442982be0612201c30d073d1006718813d1d190ffe31384b887e30cac199815f030a0ef6188839e876f0e4c49f42ef807e013215bc3ab08850ad608187d6852329fc4f8809b144507361f281cd040509e63068668839b47fc0e841cb86560ccc1cf415582aa06b4510826314f106b612f82671459055650d8a4304da28da07cd1dd037d027604e83e107b63a9204ece9b07ce3ae2025c32b09fa012a02bc09b1435014e0b080470211013620a83c28097190c33440318e021d641e84001806200040268e6d00a6012c6e7804906560cf41128e371cf20814705832b09fa0ce4321866d1cfa0b0c154865d17d5014e0248e0b007e015c6d0404d8002373c73c80310a1e13f41d8857f080a10a402682051c6e00f40238da11c16014c02bc1451ced014e01e8da10046014c1dc87470f36011c705803d1b4205840af81370286389c734920f025e072c16384ad1ca648b47384053867a0ccc19c83db07ca39c473a843509561cb421b81db039e485c73d8e7f05e237b47348e53047e0b34622404d89fa143c1d884290002373c73c840500620cac19e8225009a00f40238da11c16014c0a18e6880a7014c70582b50b6a2f8a029ce0b039a39f2026c4fd0a1e0ec421480011b9e39e4202857f0062008c195833d044a014c026805702160adc33687c91cf9015e6d08e37080a15fc19e8333067206a437c81e50e9e0ee41ed83e507ce39c473a8e770e5a12ac90b82eb2419014e71b8ad7004600ec70580fd035a1be43a7809d07790006018832b067a089428784fd0002377c02984291d52015c6dd803d1cce03e475e81551bee09e4762840107ae300a13cc33d06664b2421d81d704a509d65118ad5012e300a0aacebd0196055451183d904e70b847654155815e439a07cc00106560cf4112803100a63aa402b8dbb007a00ec70e8e6709fa143c2148ddf01f210d4762840104f103e6000803100ae36ec01e8e4b06560cf411280531d52377c10186f50d72008c733803b1c3a3b5407c833302aa3b1421b92171bee08d404f83b317a9055627e850f0852100413a40f98406476437c847f0e9e3b2c0e8805d85c23b1202bc00106560cf4112803100a63aa46ef802300ba)))) (q (q (ReplayFast.packedGroup 6 0x2d5407f8d789bd70e041cf41c788b6071a6f3cb550b962bca6f2c09702cd37861ab80ec9bbf0d5c8f24ddd831e31166228ddb8702061a6ecc46f067931161878c448cfb019c33e4dd788b610326e9d0b30cba42ba6e7c7db0cbd37367aa865d1ea131160c78c4506be0e7a6e5ceff1f2e035c80b4dbf9dfe3bb40668f4c9b770cdc10f44278a8a109a6d8c1090575368600380c69b3b09cc8e980dc9b3336646424d5b9ab634026cdc54b02c648624eac67f13a918d694386349b3319fc6444d9786ae3d0c8f242b185620d026cac46101c135ae39186d89ab719fc6824a8385162a0a622c281031d303e2e4921897db019c0994bcd85d218543394a838c520ba2511c0090265271e7e98f4f0192406249fc03b058123ce1c8818e91cf13246bd48c78b0e00dc27048bf8e461b3a16bc62905b9091e26a8152848313248f54085848e0c841208243015e19c40428180848f0b5416b81130ce206040578246917718ac09582ea9093046416c48438a7648ea405c0b501c1182e92b860a80e7153c1c780728e23172c38847f98eae05923f3c09502ae1f9c10381a105760a1417187f79af61b6420847e78e161a9c2088d7a8fbf18542e48672884f109c25d41c388b6146c0e147d787ee17442d247d5841a169c2d792211ad51d168f681108ca3068415e40738e8a01cc32847d1812e4752113c331044d1f3e1a480ec8f9b11541d9840a8e03175c38047c9865e0aea3d5c65903e20d02287c1590dca1c3428782e28d6f14ec35b47a98c521e1a3d3c5ad03d208223d1c6db23c91e7e8f886ea8f172f642f88af28eb31d645f8474781861d1a3c2c28505c508e6190823905ad1dbe1bb81768c5f02d41bb862e8eb71c2436f47598be22c5a3a8caf301da31b23a7cc7d1fde312a3a5c70d0db1021608980848e8f030401047458392483403780b680e71f3c906807303011d0e15f82bd00a60d02398c09104e50a3e14785fe8e2f1b543a14715938e272c2bd4713851e183c9174701871a1bee06292128deb0fdc2d246f386be479c8fa828f0af5143e12082cf02e1109e2838442808713f42878043084d1b0608e849c8d6f02d40bb46b5968a03b46ad46b3868247d40f8857a856f0eb415b46afa3b60e52356c01702651aae2fd857a8d33152c33a467d80ca02da328c54f071e19f2317c53902ed073605a81cc8c3b0e1c1a04619824214e40ba45f18a4a4ad22e6c6250af5160e145910889c311842c143fd89c20ff2170c53105c106b613281ac856b0d4415a41738a7205ca2dac34f222116661af9116811b0104046459780da1cc22bfc05b252d03a60ad80e88adb19442cc456786a6120220bc53f082d0ee629f83b885b70d8416d427386ae09ca10cc52704310b2601b82c8896f018c77044018a9a1002256c35d250912ae03b83d489533cec91b44818a464afa23fc5230eae4afa238d1cf083a087a233c51d01fe0d5c0b44429838a49ba20dc5410951105e1f98469089110561a3826b0729104628f92b481db148c0764401871603140c043bb8256119a1dcc52708d2158a19ed23502e90cae0bb822901c10c6e29c811b02e90b96137879e85c313148f542af870a0aba16ec54f071e19e216dc6110ccd09ce292816a847b1244801421987e611a421341d188b6037a0e6c11902e1071e29180970387037c36186c50dca1d9c8718176837f189c33a41bd87060e3c0c240e781ce11220c5c5bf2441058e2e8857a81db025c0b540e7a4ca01c422140b7871e4032055c41108361442042c2dd06360b6a040c415077d0156031805480f300dc2c3924080bb005492d40558b261f32027c5c10142170a015c10301fe27b2013c0fd02c9009609d8e88800300940158ea90002009c718806700ea36ec75e83e101ce3b2a013c0271d8a013c1708ecb0282078c746404f810236ea012c00100f201dc75e83a300e638c40378df700ba36ec0158ea9009e009c762815f00aa377c01280c905ca0214505880b0d5a071c34d811f14bd01e602e8dbb000201e46fb806d1c62020609f80b680f3399402e8dbb00563aa400080271d8a01e471880751d7a164c02a8ddf004a03249284079815e399402e8001022601e402e8dbb00563aa4000804f004e3b1402a8ddf047a10d476a405d82be000402780271d8a141428580ec805700040de80691b7600ac02e8e7900de37dc067818b009e001419e832b02c602043569207244606fc2b283b907f6073c7258221248202ac73341bf800206f403b8ebd00de37dc0c5805d1cf201a43608dba837b01740c58001037a36ec01581c3004e3b1473c8e651b763af40df82728387017473c8e65037a36ec0c58001067a0ccc0388df704a208c40678a38837f013c2c9813f1c6201b46fb80cf259e1d120dece6500ba39e40c58001004e3b1419e85050666142c032806b00ce0b846fb82511d7a38c476584bb0462124c62f405d82be062c000804f004e3b14282850b00ba36ec076c06500d201ac03382e11bee399475e8e311d9612ec2c984930c3a2a0c5d2875b016a1c0c0e1405d80ba3b2c07681491d19062e000818b1b760f6c1f38ebd1d9601d4718813d0c923a320c5c00100d63af41ec80b681732cb469c809b180902de765805d804e017203eca1d0136293a02ac045082e497a000c1d10002062c70e80551cca075403e4055867a) (q (ReplayFast.packedGroup 6 0x2542f886d90dbe1c8c3848e3105ee32146cc826f05ba09643c48615063a1d3a603c3550c9a055c37085f083f307e46038bf09ab71c8c17181e7080203140898251036e0b52603c00317ce2b741c08e5d05ee03f436e86d31c860964610811d180e053a0fcc1f9026a37c20fcc1351c9207e417b8d5a83f309fc18885f10d4e02540ab83550c9a000c07e8e6704de34046c7828706ea392c0fc83228493092488a4d858c2a3614734c5370ce5365e07e8d969ccf3f343cb90509ca7394c39c4e65820a49f272ec5250b69394e95e83949c9f0d3c28f810502d118661b986189c970d442f880fd1c8b1b7438f82aa9c7f048429c82d9226e05d271bc71f0dd138c60f483550be20dc43268e309c2b47f41564df18006333c33f8cca9b9f14941ab8dcf04e537be29d81749bdb006400580a498372b7470c8c1a9bbb174c2bd4a239b7e288c0534dd98b3a11326e5c2bf008e0af26dfc00f000a029a6cec01b001a028a6bdc53b06f605d2232c37b08c93536371878098c3483c0414677a41e48fa125c24b0ced000e001818e91d70da41ca4003800609fc18788ea845308a40b848eb91d6063a562c6170ce5272e2ea857a91df049c091802091d7000c473c3591c2922ee1b091c690e31ec456e809718251f9e6df8dcb019203447e847b38a5648842dc87448f630254935467d8cfa020a001c30f00051e2e23b85108f0b1ba43a1c6d3029d1c462e58ed68d7b0e1c45d46b598560984643466d8712491a30ed26d01c50ed6145861c83770af41a081a103ce08220b1c53909923762074c0b501d1047e29085ab0cbd03a638886b6810f1ba4369814a8007063c6ee81bb06c2058c333866909ee14ac07480030376058c1b086690a562cf45aa8ddd15ba026405485130cce169c5a28af304c2194c5ac83790b96021c5628381023e19b414583b5162d19b693a8fdc876b377456e82610b96116c1da87b11bdd0ed62e5837908b6377456e809903d209843ee870d04860b3433984e9081a1d9c0e1c7b30bdd047e3a180bf8b3e1712001c18f1bba000c72081bb06c2058c33386690b4e13dc289852b0d6a30a460980bf185a03a69579236817f116c6ee8c1b0b9603fc6f88de4810f02d40e140518b4e16bc336852b18d9000e6ee8bd9190a09bc04a835311de23ac0dd836102c60a64333866918ea169c289852b082231b436c86df08b61b24384876b05ca1034071840b041a082c276808700a200a41da832103420b0415e80f50516312c0d586f10d7a000c05f811f01d11ad61a9809504c207a435a856f8eb608320ddc18f037616a40c3838305ba188443a88711b3513be17c8394837713bc0c741b9837606e42b7465180da04b2277c78b06b2058c6ee8e4109de0a2c15e82bf034203d43288c2b1c660d4c63046519c820d5c0c391e50dbe1c2416b8e43012a07a410344ef9bba1e2c720835902c6272c0f481870f0a340c1b886510c9e13ac27184ef1b224ad436c87790702096416e8d850c2a239c3604651812a0d4c0ab87e701ea059436c86df05c61c241428651040d1e160f4809506a6377472081570c9a17c436c86df0e12081c3c481a11a020af41b88784939737746158c29030e0e044e58d4c980f133c60349cb9bba1c4c4e54d4d9bba19fc6164c6183d238fc0b2408586e21c34391854d01091e2e6438ddd0f161b7c3528bd9190a366413785ad030e02b42e485ef13a3118463049cd89da12724e5c8d311a2366a0b1c163031d1fde932800524e516c6329801b001a272c6f991ed133e028c295866101fe262c2d78fb08513025c7d641638c22061c144816310ea057c1ac83810b61058e144818702c61fda4e4c46101c51fde1c0815f06b219548fa89d31c9517d636e86d30299058e0c38e3705121fdc04a81e91bba39040af8359070219548fa85f10dbe02b416e87090f12272c2fa81628fef0e040af87f6938b01fc60347f79bba234c1ac85b18caa47d47254289851216a67248b568513377471b8e411c8a07a42d88d911b1a0de42e58289048a1c343fb42898b62364471b8d8d06f2193c0c383811c8a07a46ee8e4106b202bc05980b10b4627444e6809506a6055c30082990fce35ec07a923d0a3e104401186d90dbe1b7417187090eea083410392ab0b5206ac6c286f10776000c1448d028b63061c1c08e371c8a02541a981e902ae377472083590c020a6432685250be21b6436f86dd0e121dd43c4820d040e27244e28d8f1af237b42d881a106f24aac1718d83050a0aec7278d9d00fe3532727c549015e02cc0588181025648f46ad8023051249140d54e459bba3912726c5490256060271bc6011bba38da682c37106f23412607c3770dca1c340bb82450a5e303a35ac35308221ad2725c60f1b3539265ac867f16a939166158e43985a19fc6144e4184d209846144e3f8eb6081a71bcc8715e62f64642878b0a4a0d5c2d68dcf8dc6373a6cccd99190d38ce615809516ad38c60ab86e09c4f1b7c384820a9c43153c8f6433d8a720cf2368d1d301c5054e36881529c33147c70c4e1fa4ca00149304e1d8a3e0d2470cc0ff02d1385e032806904a11d1632982dd0a9e1d1270ac37f073d382e140830b1bb7376c1cf4e03a21a0e7a6fccc7515e631f46fbc0ff255537d61bf827d073d37ce006801f021137c636f86a51bdf0b6c2d385ee9bdb) (ReplayFast.packedGroup 6 0x1d12390c6db0b690b461ad828105a11c2e1b88fc28dc30d3c0ab871b0e420b8c35384e30b6916c68fe85b489030a1c3704479869e03f472285b485a30e0c1de429d869e393c8fe8e64848b0a4c174423b84f607141c287d8847311e42ff4215810607920fcc017001202920e8c35b01d1070e13481d080a309a402841b98a6e2b120d1c2390ce5009e013818683170d8c0c54027804e063a0aec43b0b45056e190828503f1048e0828e1480e70d6c14080b0804f009c140838106b60ef2013c18f00e6009c080c35d01d30dfc13f83bc81bb0d7433440b38a56488433485b921f902c61be8305073d01461bb80e8804f061c0c7805115ba000c5f3834f00e60d74013815f0ca60e048fa87b3182603b436f86c90db2055c5ec80a910e202b416e8c291c82116c06f80e3015e02dc0e480fd00fe042c7d18dc91f5a08dc11d843505c63eac143858e80a301cc1ae802702be194c1c091f50f6621c400180b106220142058cb05199630ec14e8cb706a602168e6875b090101461c0807306ba009c1cf825d02be194c8fa87b3015a17241a68051190a1d4463686df0b5e116c35285ee80a30d341c08073004e0d741cf825d02be194c8fa87b310e202b42e481e9010a2d5459e805108b6083438381c2810b07a41a6838106ba0e7c12e815f0ca647d43d988710a9e03f40b286df24721c2410685a70cce16c46cd402780e6009c168839d185a2f6456e800317ce0d3c1ae838101fa02c45f8828705ee0214438852b0cd2180415687210d4e306a042c00317ce0bdc14380fd1c820de4327834f02ae059436c86df010a0b8c3648237138a0372058c00317ce2b741c0835d1852172c720834f02ae057c329810110e2048c05881e706820a4c059412380062f9c56e834f0db2306a080c00317ce2b741c080fd1852172c720834f02ae059436c80b102be194c1c0835d03ce0d04149800317ce2b7407e834f02ca1b7c3648e41185202cc609845b138a038a059c38106ba234c0af865323ea48842dc857a81631c343ee83790c9e0b8c1228243050a02bc0db8e4d05d20574610402780e60b441ce802715e607a41308003160a0d3403980b1162e0a1c17b80b30f622bcc1ae80030a562c1458b828716b20de432786690c022c145a2810b0206383410a40b396b2379c57983790c9e2d541ae805103d2440c74792751d1502c6013807301621ec4295815f0ca60d741c091f5244219a42dc887521f902c60138b591bce2d54579800300e60d741c08051058e0de432781e904c22c141a6887310de083438287dd0e1a091412180af016202cc0db85a31c9a048c5a685370ce618542c882e903820a1437e910302b61a6c0118101034606d40838e0080a3169c2d792211679009e03980510372009c168c31106ba37aa0dccd0518960dd4644402783720e7401341b984ba0d740018ccb199e30ec64985cb053a07a404a835302ae0834168870b09ba1a9c95a4027812a0d4c001802718960a1c1ae82f701fa059436e871f055a1804334852b0e55009e0f4825d012a0d7401381b880a301cc1ae8381060a0e7c04a800300a21d0c667837918751d0e12e831d06a60d740dc8379190a03f40b286df0e1208342d385af244231b20dcc3530372363a028c25d060a02541a9815706ba0e0400180511996333c61d85cb0c9e07a414e820d22061c1438582850fba1c343538243256a06dc26e8bcc853b169c2d79221196d01461ae809506a601446448d8f03d206e607e81650dbe1c243ea405187020c141ae809506a6000c0138c8501fa059436f86dd0d921c243ba81b9015e393414e866900a2144c295820b0152042c6fc82a31f4d0a763008c750a3e37e20dcc9d101bd009e327809506a6055c00181e9004e0d7436c86df05c61c240dc820d040e169c14e92210e5702a40858fa68d6b0dec29d827f06fe071418286b50dda1f8c1cf832706520ba43ef8252882b1cec20a46b5860a09fc1bd853b08ca05d405781130b5316a4157460386fa18a480845a9866e10a22b6c3890f5101ce039818689e71d0c36e407380e6063a272c24d050506961b4841480e701cc0d2429b8db21b74171871f24b106965ab8e33034a340c1888d8d00063334615826f0536321c13f82f701fa399a14dc00306e230ac0f48ccd050e0d3c0ab82f701fa059436c82e31baa1e5c70841a596ae38cc1888c2b034a321c35a8d8d03d20b5c6c88003199a0d3c0ab83810b960a6c36c802685370de432787dd0e1a0b8c1218285036e1af46c282e882bb1854734407380e60b5c18881a502ba16a20fcc2e9036e090a0d2c381034906e6190829b040d0576039815d0be21b743ba86df0e12025429282d706aa0c446f88d9904c207a410387891b1e0de46038285053e0a7435e8d83255635e20d2c27f073e0c9c194842902f20aba0aec2d71c8501ce0fc807317e22f641b8838100062f9c1438add1cba0bdc36c87231c860b7412c86151fde3082039c1f9000601cc61d8b0504c207a404a85f10dbe1c243c48cca80e707e40398c4b162e1d6413081e9012a1b7c38487891a0101ce1aa81f9062219341c082870e9e2bcc437887304c207a41b882f716aa16a42d68073015a0b7412c85c90c2a2d3408e82d90e4a1cac38387d30d2e1e9c27984e502b6057472b81a3034a15b432f860303711d3e14381f90702))) (q (q (ReplayFast.packedGroup 6 0xeac1d4809d1b6d1fb623187ec9cd3276423188328f33149c3cc42b78a7e0ada733c55f0ab61442732d1dd0969392e72583ab075239947b383dd1ed139961f183d91ee9392e1f38e4a832f39846f04195832a065c34b43ff87560ebc1ff4e61812e3b7a72fc76b080d396e36e8775090d395e32a854123d9392e1d583a907d20f848c24e45a2ca125c8564daba0e6050c8b64da38b0239126cfd2090a52062206ec52901b924d66be86831a4d0ede902855686770cec1ef83db1d410cee6d983d71b5501560e781db033236e40ec8d9f00aa077432c8657066a194c32a833b1c9615ec1db8e611b4636bc31e82e91d860b3449a4da39cca39ca1dbc3b707b6194c32a897512f624e633f897e876f24e47588e6f065a0cd431e839f1b5e0eda49cce5b1cbd24d649a8e571271367e02a81dd033207647258db90cb2195c2bd8d9f1b86368c31e8dae9b47368c732c32d066a0e7c1db4d9f9b3e396e19a833b0c2a0b3417486551272194c49a8e578cfe24ba6dcc6590cae36e2729c3ab2491015602a8e4b1d0501560ee8da71ca63a1c1ed81d91cd6396c02a91d71d25015632c86550bb208ac02a4e538cb2195c0cc8db9875615ea6d7cdaf1b723aec1ed8ea69b5f36bc6d583e11d3936be1ec83e71b5d393673180631d69392e32c865703320ea42bd4e498b2615fc8ee80789c8b07fc920478583fe3f2a37fc6ff155e16cc54846ff8b5e16b454946f986da0d1414383950fbe1cea35dc0ff09e6386235cc3610a52471a2b2c3830cf1027e08c923b05ee1e12017c02f03fa027c35c86bb0aca1be492e46b98afe027c35c86fe8afb47742be4e43827a4352720c17d22fe38fe15490629c6745d48b483e71eb538c63418d549c4f1a0c6694739823a1ce270acf4907b23d2a706cc1d0b66357227fc4ff0ac511467068a8708a22a42706c45f08b234ea701c6811afd38061ac8d03073d29fe22e846314fd37e60138a8e9be30d6c7014deb82ce1dfc2ab46c188de155c3c787790d81379e1ae86668967145429884b3255537966ef861b02e937562da861b063537260e2875887eb16e41fa4dbf89b2061a6d0c34f02d12a0e1818a829b33148c6f246fb87161bea14ac34f257508e614a8238805300a40be4d918a8a4ab223fc35308fd363e1a9816a9b1b0c9417544d1899613444ce4d8586da0c6a3b7c0b50edd360e3f380cf0196034c77a44bb8a8a12ea6bcc0db01b23b8a283c4ff0a0d356e03a83d49a0b003c00280a2938f271c6828f0901aa3e72682c0cb019e3bda681c32f064a0af2358c6b10899340607781088a07140c2868442876b057c1da4ccf808a4a0a666c1ff03fa3fa265bc0d91ded324e5948d23012e29f2644c5190a2e145459c44fb9dde3d1c06c8f5c897313dc27d41c9839212e2063c0971569001e0038005018d1ace1af86b2990f1b6c2b342c380760b0a55fc099012a2afa642c6550516403a636c09715a513ee27d844298973f4c10290f88a0f141c2264c3b98563d3c0a19058985b42b47a7813720b130ae89f8f47028a414224cc5310931032680e8f5f01923f62356c00f0d59308627c85fe97cf393c562c61b0c311f7e1bb81590fbd284e1c78be68f67026c2d78e270acd1e8e2a587a30b7248c234fc53b0dca1f7438681750ce6090c089869e8f4702cc94983250cf1021604d85af01090a6e0ab81050536393a392c1051c8a393a240c4810a96009c52a866d14ce1c9417b8a130cda299c52a8287070619e430a838304b22f3455047258a9619b45338a5505ee29544fc854b0cda299c3928aab062229544fc8a99020a208c0af835d0f662a3c1c1839f0502042c51580a915891c9609a8a410a960e0c33c861504b22a841a78371050e03f408e82d90f461c92562c09b1f4d120618884808fc31b9491d47df8dca1c8c1718171046e0b52240c481004e2ab455487df030d1c3e2e5853b02b20a1c1ba864f04c61f540f487e10dce1c3a3efc381073e0d74610470f8e1e19cc56282428903061c1ce8381004e0a04515827f148207a455683791552172c52a834d0c9e09744fc81570fbe2a6453384811c311f7e0ab83790c9e2a6470c86d90db60b8c14287df0d7a14dc5504c218cfe2aaa3ecc3730fb11e1e1c187868e8b0c14185829680bb1d1402e857a80cb01946d0808298370c240e29115055d194600b865098270e3c16b82590265301e77a8fe7028a3eb25f8c3690ea1005e00b8011018d1aae8f686ab0a21071e1bb80b5038d017602e801b018d2f9e0af865523ea1eca5ecc287179b0dcc71f416d869e147c0b64b59812e1b4407641b986ea06e25abc0b506551ade1bc86b696ab0a143008122969b1b9418d408786ea14ec08c808702e92d16315812e967b0d740584b17850e048a582c34505592bce1c58d5a958b0b4c0ba49d1825610024e2c5852481234e3118475097121d66df841e90e308b416a486f88aa038a424c10325551f7e3f0870f02b719cc30a815a8fb31ba439387b08fab07a41a686968f630a1c17b88488e0f0d4432f4429861210a214fc2f7055908263838697053e08223d4c1e900a11e9e0e982ec8bef17dc309427986c609e23cbc2f50d5d1d6e1b183408eb30c24174475185ea394a3a7c23705c5048e1a781231c9d1d1600c8013018d1cae1c7865502be47d439592088e870bdc16c472b8b76) (ReplayFast.packedGroup 6 0x7e46689d911b616bc4c94015803e209c1448014803f005404e8561120215744df4015802a141421c8422802b15cc2ec84390a9a005445789df0a0a0ea443d801f015e11943f686e70316487436d873113b1007e1d583ad088a14fc3f640158a0a15cc2ec843904560eac1d68015003e14fc2938799088a093c12683f123da194c2e181f701f217b402a83ab075239cc71c8e6f118e395207cc05507560ea47318e4d1d423ad40be8593006e161c07c401f88721fb42824015813a15cc2ec84390a0a20e400a8685104d00562a687f30756007c00a800d075a0ea429f852709b211144088083104204bc126811b07e247b419d8e2e8a0b15cc2ec8439013a0eac1d685050a7e1114127824d07e2005400686490106079402a855d23d9141633185730e5e14fc413850509ee17644ad86530ae6007c2bb837f06ba49ec2e281ed04fa0d043a2839e8e5f15cc2ec8439075a0eac2228653049a0fc48f685290a9a061a21cc09d0ac210e4413872f08d6134404e852b009647b240bc8271b5a2074342898f10f6205c416483386fe480240ec8391332221c4d8881781fe3662397c8270ca61342042c353010915361d583ad0a9a0314222409d813a043c413866f0d0a1a244868954813b043c413809d051225fa212c27d0e5d108e2b983ad075236742118425100b14ac2e147ed875a0ea4331852b0316367421146c1902e29fa144c01f002a402c2a7838f137e144c3d082d7246e159412c8c130c2a20cc295815d00360034052801f02120a2443d886d10a61fb44338531099a1b02144c881102e20144ce8821131203fc14448058a6213342ab878f0ef2207408e8925100a248404b88d6903b40cc7dd82e11272025c40e4881925e26e441689a5131e047407f8459206520ce805838f0a9e1e842b2861504b20b5c4408833125e26e44ec811d134a0b846a684669067402c1c789bf0a261e842a7801f002a304c0c080af11021a2c4198e6905ca0b4446d488190f61a2c4404deb828640d240bc457102d36de28c8a829b5f0c2494f440386b2100a53fc98f08b220b2480c54b075600541d6801b12011146228845714fd36ae31e82dc82a7386407f81529b53321c3c84d9f86c648224dfc15f137d1dfe26985570efe38625abc38f04b1027e081809e9507155c3bf829493cb0ddc6ea49d5823a1aea4e9c0fd029d218628c851710c1270e1bb8b568f931f241cf49bf8caa38824d9ce4f223a12224d5c38304b1267e08c902c93170bfc877497b86b225ea4c2c52b117525ee14582ff057d25d61be82e692d70c3c0d782c0902f118c40b493981fe2612480c135249d0e261c48a8291af03fc6f5485d8a523f22388c5d90e21043e04e8811003e00341dc896511ae157c49c86530d72399c4b5890124be21740878097020a371a49cc96512ea15cc4bd85c10b56000472b893891af027440889750772259422d853f0ae6003400d85630a5225ec2e0885d014a235a4b0c5291f8d235e2d580971fd12336466898f0b66235a466c5ab0b5a23324a6ce4522a11cbe1bf8e968c13125c7de42fd8e5e0bf204ec00d002a020c04e44cb83fa3faa1ffd14507b645421d7c58505461bdc3de8608813b027400f800d02120ebc4a6814307fe0eac1d48dab07b641e204ec4cb062202744adc95b12aa1a244ef495b8d22258204ec3110c7e0b7404e8188929b0ffc1d783ab075245d41ed916c921b15cc33181010bb1132e04e882687ff0ebc1d483ab07c20ffc0a48e3287ff027418883ff099613544cf44cb8d22132c4a643ff8ae615dc26b8714875f02741ff8637075e198c413890d13b21a3c3c38954921b1a44345878712b5198e2b9857709a21c544ea89d289a31344342868113b113464ef868b13c90ebe26883a907560ffc3228f5f0c6e36dc6d4809d1b5e184448683af131647b433086631356159416e8d9e935736b41d98e7093171344735809d07520eac6d78da91b6e0ffc31b86451ebe184448683af1f22152c21c8dad1f1a0ecc3388998875f007c00683ad075e14ac0c58511036a3cf40868f1b05422444342854b123124361ff84d10c2219147af8da9013a007c006899f121a0ecc4c5818b036a3cf4150810d1e3513461ff809d0c6e39b426843ff813a0ffc24784d1013a26cc4df89a5133e270c34589aa93870eac1d48db7013a36bc1d683af0a5614442a58dac937f39ac04e846a92c31a144b049b39f1e36a42418df31e350ffe6d4809d07520eac6d78e4b1b6e0ffc4d989b9133a0ecc4c489c30a9647b429589be938702744d989b90d0a270a1ffc3ab075e477c04e8da907fe189c4138e7713be1a24340894d1cea276273bc6910d0a1a2c4a689e51ceb0d74295866887ff15141ff8dad0766262c738c98f0d0a26626d6c9a51b5a267a725c09d09a20eac6d483d91efa36a423e809d1c96267a268c4d11366131c4cf49bf8d1626fa736c3ab075e477a725c9a50a8a0ffc6d6c685136136a604e88270752135c7b5494d92aa253434289610a960ffa413c027104d02761d483ab1b5e39b4725809d07b20f846d48e66813b39b472583a9075636bc04e8dad1ccd02767368e4b07520eac6d7809d1ccd39b61d483ab1b5e36dc7358e67875a0ebc7334e6b87560ea47358f6b1eee0f5c7c04e6b87560ea473583df07ca461a735c3ab075246441ed91a69b6f)) (q (ReplayFast.packedGroup 6 0xb2c00e800b020e0e3c48a864f071623841b4834902ae066c0bd817f120a03fc70e904b205a3fd436c82cf0e9d08de341891283fb06140d1c8390312212c165801d0016041c012819d0026067c0d18341070204b4446811910c240b20d1c1a30ca6244c32a87e31229068e009801d025a223408c8e2c83130b2c00e800b1072041c0128189034621540fe91f50caa194c116c88310fa19fc43b41fd850e066c009801d03320d9c1c0837f070604b441d88451106056408c88430c9e40b484c908d0dce0a9c1cc8697045a42920d1c18905960074012819d0026067c0d1834103fa220c1c7838d025a20ec42281191c561be4133887683fb1a1c43b41a38caa194c441868310f906260ce8025033e00740058839020e0b2c07e8e130682066c825834f02ae0a1c0098189034607f4096902d0232047416988b5105a22920fec3670336412c708838b071e05fc47c8ff5046e08c434b84408347068c1c0838f12b9068e009801d025a40b408c88b5070622520c4c0fd003a002c41c810705960674012819f1c260d041b3819b2096066481f8e11069e055c1438189034607f414e8ddf0db21b9417188431142066c429904a83470b2c00e800b1072041c07e8e11033240fc0cd904b033a00940cf8e13068206241b3834f02ae0a1c38d86010cd2144c29485b50db21b943ee872305c6210c0d1885387020e2c0bf88e3046e3fd20d1c3670336412c009801d025a2254454902d06fe14cc16981a311151c6e1a780fd050e0ab4091871b128a1b941c08843114107f6009801d12ae0e04096899f116106261b3834f01fa0a1c0ce81990d061a2434381890db21c6c39d85b502ca2c141ca85130122180412e81fd0cd2087c46c41898d060e441b3834f01fa055c14386e505c6210c42986dd0db61c7c39e8b05072a180411688670cd214a40c4838b11d9219e458838b11e9214e72789a0905b189c83642cb803a20e40128013059604b4376838123ea194c32a86ed05ee245448987e383061a0448546ed85ee0be447e42cb803a002c41c8107004a066c0ce819f105a0b2c1a0836705ee0be447e837f07020e0c470888d122a046429d884320521bb416683990fc640ac1198672859738241658dfe905b0bdc41c8861109500960058013003a057c41c8107105a04b44298025111a212c08c8dfd10c303fc4824025803a004c0af882d025a066c0cc88611cb238ec7148e0f05a60aa474c8e950c720092430c19b033221841508e25059638d2430ce07059637f2429c01d0026057c416812d001620e40838891109e23ec07e8e0f1bfa050408d8e1b1b7e249a416c33302be066c009801d033e20b241cc00b003a067c0cc8db0905b0b9c5a282e8904f244c17d895690430bec4a0481d864a0b9a3a1c2870e85205e17a8bd890230bd458b47e78fce360c6bc8f0701aa3e6a402c099012e2b8a37fc6ff144a28b42d58a2e8fe71fcc79790bb028640ca3f9c7f31e3204f483147f3827204dc7ae47ed801e001405247c989e6377a276c64d0a3a1b321fac52301fe06c41d986df0dba1dac3ba840909da121a0f9c1f307e9044608886788f83172420747a397da002491f47998a7e12fc25e843509f2158a3a3c0950ade1b2a379d2ab0de60c6a2a3c6270c1a1b042a346758a8215922a3c5470ce91d1603290028e631504294867902224862397c51f020a26ca0b1c11b02c51bce3ba86e88d83174421146b3804e208a357c54b247113f633484f709fa19e48fa85008cd70d8c13c92090b76108a088d2090b36044220dc6290835198e23785310935003600686b28b9b00343d1457b801a23ba059c00d016515de00689ca8ae700346ee454d801a366a297c00d0e8d141600686f28a03003494944d1801a1732254c00d095104a60068128897300343354111801a0442211c00d0af500860068020875b0d643e441bf8a8e06fa1d5c30324550ea65f28b01013632ca17fc2ff07522f8c2d58be8875316cc2d68cb885ff32ec5f585af19a1089602a82251c7a39441528e04844b388c15182a91c2506c607f8166811300341128221011206c215bc0090f81043e2698c1e801b043c006818e802b18ac6d7400d821e061c00a800d0a9e48da006c2ff001a043c413801507560eb415b818b10c2205c6d686db09a61e442ab852f08d6110a17fc10f104e00541d5844f1c8e1b02144c37d075103e617f922a813b14042ab400d821e209c2118519001a113c144809d1b5a134c25c89df01f2244225cc519002a0eac1d686851072237c48c82e509722a0a211c87b0d0a108a04ec4d105b6027445d44d1821e0adc41344b98a5e4ada211c289110d0ef61a98e1887530bfc95342b785121342053c37b0635007e03f80e280370d741de400d8846043c41386c10752007c00d9193075646a405381d70019029e00f801b0752464c053817d0b0e00548e083ab235244bc03182b703c245742b486fd2446497425c8fe8856f0ea400f801b23260eac00691a8814f007c00d83ab23520ea48c981dd001b3e0c1ed800c803715cc2e2400d92ca2314006801b014e49c4408401f8b4e00541d582b7003d12e69318446888b08140fe915c856f12e493d410f802a0adc2b0810e87fb11bc07f83fd0e6510e618686111c010cee3578d84849f0d644c5424d89a6235a07cc533150502762b988050b89) (ReplayFast.packedGroup 6 0xa4e312829305d504ce0048005026520b683281371ebd11162228fd08cc7131433141b18a3e06c2413c35b1be903e61be80f885670acc085429b86a60a6a34fc3790d3d08261a682088a1f0dc428748218d5a288a40cc34517e11ec61b987b08e570d8c3954603860e180a409c35d0706044608892368eb718543c3419d833a067c32a838306811c56329875a834723d4471868d11e106260c481a289cb1c5440989570d1613944a748138d1a1a441878025139d1c562ba857913ae254434784e50e291c6e495871b12351e5e1b687970c31203617a828716091fa617a847e859f1fa40c787e9059e061a083c10711551ffe1a780ec8fdf02d43e8c45b0fa21f3a3f4c6b900490b3e0af8653059d1f2607e87c88577067c0cc835f057513961878024816f49a42b1401d812a025c464400d872206140c4838f0af20e440128655033e057c00680ad0026007460980b709ca08523f1c46f0e5d1d460ab873b0e7a0b8c36d81fb1b1d1d3e12f83948d63057c35842e784be11fa10ac21505ce0c3c012818e8e73190416e471b8d1a24c2376c09502c91ac632a838f23e918ee345895089c30cb41cf444191b2234434588d485e3419c84282a320910b3e1c0835d23e90896841867121010626167818913c1068e4ab89510cfe25720c9c4330d61062634389d6820f20a405a88f080bf05bc0c2402580be002c0ce801d0af2067c0c48183020e184c178839d07360e6401283410caa089448a89051226212c446837b0a76064c6f281130232068c47d42f183120b9e18882158336002c0098199042906962928dd48347066c0cf89748313068c0c4805f05ce06145ab81a5134d0b9e0c48944854f185c3a141a58d0626b20d1c18900be269c0d181a510d221541a88185054e1a0c44142a78fd20b5c16e884f0c2a0da408e887704e21d420d2c1a3030a06244a28683135a0b5c16e81a50d1a26d20d2c6150a4a16d436c87230d1a1ce449541a3920a062602f800b003a15e4309810d032606140d18189070e0b5c17882e7054e0bec30281a485cf066c0cf8913104e21f44dd834f09921aec089830905cd062602f8193030a068c2bc861303121104489882710fa24c44dd834f09922752220c01d002604cc005810d0a3a1104302903909c2213c08e886889c3387440886dd124e1dd49554441909623ec48386ed099204743e4418980be064c0c281a303121104302868d121d110602f8193030a068c413887d105e387436e86d302ba25da0c4c189122621f44088930831306243418b57122906260c4868316ae24da0c4c8110d0606220d1c8fd10aa255c0d1851f0c0a1b743ba92ab12920bc448d86ed053b0a1c14e42f18336067c1c3812b0c560bc2167c6830d1a276a153c68312290696184906a832703fc081884a80bf017c2b0800b0026020c0c984d907aa4a0c00e810d054e23fc0d28246854f15840058013010613641ea9283033606640818247101a0a9c78b8f151e1a3c3c78c80370b0e13844b842a789b2002c941801307aa020c2b08103048e25b4237880d09862164167872f0c02460c46182a7012a3eb2153c19901ae3e8415186491f4d091e12382a720ee0f9483742a787b60f7c83842479e2e3c541eb8f1883270074005810d002624144b38083103201fc43182cf01fa064c772415d80fe091a02fc15d00bd064e04a8097119e062c4c0415d859e05bc3298575033a06640c2835d095a0ee42e2821f054e0e6401291f480bf0074294801300be20ec2a185630306215443b868711060e3c609815d015906265ab888280bf0074005810703120d3c220863b059e03f440c83b910260f0c02f84d51019017e0cd8199208e413c35d81531f5e41cc02f809b0766064a31dc7ef03060bec4034441803a002c0838189059e11041dc863b03061c6c04b88208c770b3c0ce8199030a18ec1ae8281043d1c6e0c4801d0016041c0c186ed05e6067c17d80fd123625147d786bd0992252231dc575030a17142564441859e0d3c31d80fd1f4e025404b871b0316110238dc529113a23240c183630e5625044c68687132918ee1dc82cf069e194c0ce819f033218ec04a8097113a23244c0815f06c6393c1a0821f0db6060c1b3825d0e7a0e544a0463b80160ee41e180fd059e3ebc7d480fd0016004c0418ee500fe22644b38183061211f449d88111239110604a88c3119e01fc1cbc4d502a50b3e00580190146062c6f642cb84e20e5211bd095211e442a0fec1131af5068e42a8e4f128906260d181fd05e6066c0cf81890c560ba435e82371119062617988fb03120d743764237834607f4179832506ce08dc36c86e50596066c20d92b1122a044c6f74237909624140d182f30ca606740cf82370682387447e837d0597062447d423783460bcc01241a581fe212a0d1c00b003a043448281a5109603fc0d1823703160d8c153c00b033a066400c8185014a0e7410f4237909603fc329800b003222f43ff8185014602541cb835d1b8e47d20d2c905030623f43ff801d0016041c42581fd1c3a03fc36d81a30e7a069416e89150d0e243a0d2c63b0c56460c47d81a5117907f648387ff1096002c00980190772240c05288ff0106025c267807f1ded068e832890509aa23fa0c4c025107206240d188fd03fa47d432a8653046e24520fec1fd031220e40d188fd1096))))) (q (q (q (ReplayFast.packedGroup 6 0xefc432810b109a135408190728bcb193c0ab80970bca14ec451889b10c60fd221fc3fb07420e9c1d287310d8e21fc4f188b302ae025c327853b087d1b1e33f8885032f0e841d28196845314f41d383a503060ee44b1885f113e20540ab86c70232247c3fe863309f2265c2b189830c9e14ec22784d50a3e08a23fec3b90306227c3638119123e044c29e91c28d8f0ee440a8183113e258c29e86c70ffa26ac4cb47fd8c9e14ec1bd8d7b0ffa1bac28987610ac6113c42a48039bbe14947fc47318e6221fc29189908c8f0e9c1d186468f8f26f426789788d8f13544c1461d8c3e1cd4401861d10a61b1c2618983107e217a363c61d12c61b1c267898716ae1a1c4cb46c78c3a258c03f846104e21b1c3e3855f10be025446586870d1a265c395899090a71cd442983b88f8f0e841d187c690a71a1c34684c310a60b3c42c8884907714fc20080c50aee1cb41dc48038e6a20ec401484187aa15da41dc61d102a11a4293883b1f8d1cd6420897284531cd43b0885481c308a407047c79f02469c26091908c3b18743e34841934613544204869899225ba433c4d5099e266a431c4d51135218622a87ea90b320fc4d747c792e621e441584550f8d21561d083a300fe0faa420c84110f1211e91284869077130c41d87ea908320fc4d146c780fe0e841d180e307d61d7c363480f8ebe1da230ec61d100305bc30f461d8742200442388550a52216c3f5880f04e201fc34388850e5621042d780990c39203e229845b101d2156346880110fd211e41e8801908e2004401c687106d2006423886110060e3c40048038d1a216445948018a8219e43468847106214a431488bb10062154400486188a6203a42cc89b08a61ae420d888f112621561b4852307420e942da87570dbe17a472f475786920bec3ab85b490a721fc41f89a890a3185440cc11d1031213e2948562908f116c3e3483f87420e9c41c483b87420e9c40d88398a3e03fc72d8e1c8d7b0a2c35e46478c8e1dec24d48358a4a0e841d380ff105f396c2334829a23a3862411c6db1bc1204e0ab85e4900f060c41e47c787420e943e785231cc11ede29d837b063613243e3443f887e10222f2c3a7074a148c04b85e489db19340ac83a7074a14e408d84ed135e219429287330ffa1b641b9841b100d13b629c8159074e0e9426484ed0f6d201e428846712451ff60ac83a7074a13d437781748f8f1ba435186c08f6f1dec36047978fd61dbc423816b8bae4a6a066c159074e0e9427a86ef0dc605dc066816a8e631494290885e8e370e9c1d1812109361e0437786188e2303fc24346f38a721b043c086ef014d1b061d383a30236126a359c60101b909260e28309070a306c124825a891b09bc04a85af0ace3f5436f839d0d923f6c07181491fd5122e24584df09191ac60018aaa8d57025c3b780b504d21e7a335c5b51ad61d0a323c3a5074e1b3231dc4690f6d182e2dc805c8bb314a432386410cd20c9425845cd80e20f522bdcb25164e19fc5944445999a1112020c04121d604222bcc27b055d0c161c2827f060a4a72088c38306ba14ac088457788d249e22bac5751aa21a2c6ab45758d0a19fc6a745738a7e11a43e3454d8a9a03f40818b2c8a9b2bf407f8ca88a8f166c6ec42a9855214be30581aa85d7167402e400b80160baa088c00b02211406005881289cb002c36044d1801619aa25cc00b0a8d12a600587308113002c0444441801636e2211c00b0d550b3e00585cc8577002c729422d801615ea059c00b0165085600585768347002c2b9419f801615320cec00b0a5d066e00585008333002c2684189801612a2094c00b0251041e00584b880bb002c211402180160082012d2b90cd1007609d81472149006609d81451e4d002e005821480270d143cb400d86921d5c70e400b80260b3c005800c8027004c005c1350015004e35982cf10520622005c19d003a0064167819d0e3608b400c800b059e15d40098579033e0664272802506be0af415d86b10c0203d490a805d03460dc4083880712ae22544a280b50a3a066c08c86f31ff63ffc4a482cd0c4e401a083c5790aea0174220868d1156041c3884441905e22c405a8710845b067416786b3045a1a3c31d422d92ae1a444eb419d8502002a00cc00b050200640c7401d859e062200cc2cf083600940c48359061a1ff2006c82313c21a144eb400b859e0a0c1ce839b003a06741cc800d0aea002c00c80a3045a176422091f5106a23644f089d7012a172c6f14835803a003441a802710471a2c41c4441859e15d42e1800b0032028c00e800d0af2057c000805d104620d422080270b5a20e634089da906b0a0c414c39d07361ff20cec8f511f21a043fe88ec803b0a0c1cd800d059e15d400585790032067435880a300ba208c00e88b90b8623c42d68000803b0a0c1cd819d0af215d4358805d00160064051800d059e09744148889107e02d46e2801d0b8608642204829904615d40cc8829107602d46f48dc5040a170c000482983d217c404a86df1b8a1c2405a87891155208e47a88d910fa22c404a80b51b891c4617c81191ffd0036167882f0e22201c347800d10451c461cc839b0e211ff641c80248feb129c288471190520b3c417857504fe0a043fe85c30fea16b4000819d23ea1c4441a484b87161c52422c0ed0d96305a175c35d0165) (q (ReplayFast.packedGroup 6 0x98c551868714ea2a5c35c8a531c9e1b643728281154e0e8c55283a115461a1c53a8183142214ec59e819684c72a9c514826314ea1a1c5514263954e0e8c552835d076e2a8c1d18aa5152e0e8435c8a5313ee393c36c81831422172c0f482630e1e2994183869e876f03a451f43a38cfe2a8a1d0caa107460e8455383a787060e962a58318874729d43488aa287432a843428aa2863f1f6491d43198cf218840cf4229871648420dfc30d11cd065e91d8a64820b1a3455140cd820a065c066843f063e033428c8157074e0e940df864f0a661ccc3b884d3063106fe0cb8105063e278c0df87770dc6119a0dfc105032e278c326831f037e03fc11441bf819a0c7c2a98318832f065c08281bf0dba1b8c3ba83a1135e033428083a287430c7c066851902ae0e9c1d2864f0a6613d20dfc105019a06fc4d78685134506fe0cb8105063e033428c83a1074a393c0df891705b60c3445d86110b4e14ac4cb856711ba16ec4ee8457080e1da43ba83a309861314325864713810e8e18f80cd063303fc26d41bf819a134c18f80cd0a66055c32781be832f041435980cd12be193c299831f019a055c4a38197037f03fc24241978a260332082c6b3019a0c7c18c868b020a123c4d58259037e189c260832f071a23941678943010a230426884b918421392082c0cd06321a2c35983b70706065c26083a3020a22ec16d871309ee06221d1c5150199065e3598319019a1a2c2668499032e03341d1845707d622cc38d856d12650fae2b682cf113e1c6c48f43a3876e065c3ad83a2876f12640cb894b112e0fac1db894a8933065c06682dd0c2a12644a589590a6a13b41d14535819a115c167894289330b7430a8197019a14d435783b70746118c41843b7899a03321d1c31f019a14641d383a3076e1262357c66f063e033428c83a707460fb428084990d461e4c2ab846308ae205229ac66f063e033428c84c107da14044c3899b08ae03fc2ab87a509b5065e06685310a6a065c453894b09470e3c357819e832f26ac0cb43198d821acc18f80cd0a32055c1d383a3074a254c4d589b70a621b1c30a811d09461dec36d86cd13460c6470c46c78d661e1c4a946c18ada24b2359c0cd0d221cd2082c99b1212033418f8e4f020a1b743ba84da8c8f188c02e461d8c560a22114c31f02ae0e9c1d28802819b0334114431f819a0c7c43945e5892a463a2ebc5490252060218fc31f09a6219228ac4d3099a266a289c4d3128d140626984cd135e26ac4cd44ed929613144a344db87420e9c28a8486898326f44d58958863f130418f885689830334439869110f10c7e0668873063e21ac4d588850d0a21e2242c3a1074e0e9428a8846863f0c7c432443f93521a044d743ed8a9e044219ec54b0a010c7e0668873063e123c06683a1067a0fb426d8ea287db0c7c19e848f019a0e8c26d8eb7098236d4342897300fe1faa19ec5150a6e193c24783a1074e0fb43238771090e04dc19e80cd0746136c204924d1eed102694683d4867b03341d083a309b6461c8838f6a863f221406688730a2a14c418f883d07420e9c1d182dd0c2a12643bd86a30ee61e4c24385570206213419e887f06c2284c42f845710f10cf606688730d1621e218fc0cd074e0e940ac853902361b043c086a30dde05d418f87630a2a21ca114c02710490336066822908120cf4242843f100e21ac3db8884890b08a4066886710d110fe19e84090306121421f88b6890b08a428f8157090a0e841d383a50c9e1ccc3b88710887f121419e80cd1382046c21f4485867a0334242853b0a722702242c33d0812060c06688a70a6e22da19ec409030608a4083833d100e218c41a88b2887f08a428f815708120e841d383a30936191c3bd864d0ee6278c3598484881308a4066861d129624f426383a1074e215c0ab851f01fe121c3b887770dca1b8c1f6895f08ce0ef40b4895911820c4c294872b0636225a1f6c3a7074a193c29b873284531874114894687d71b043c086ef06360ddc09a88e4867b19d430a8107019a0e9c1f589bd0f8e046c19e8377026a23da1f5c40f019a0fac4b7881f00fe175c4db88e908c209a4070856d12510fae33a86150a7219340ac83a707460e9408d84a30ef61e0436686ef0a4a1e5a114c229019a266c4d781071352060c27688a2845308a4066899b12d2219c3798183114508a630e8946819b1364066419796ae225a070c371023202d407040cd8c3a033449e83b91286065c22a8808832f033430e8809019a18741dc89430c3a24f40cb84d5128d065e30e893d07420e9442b8523012e21544078408819b08a429e83a7074a26ac0cb844f0ac6144c294818307d6055c06687f1106e206c418853b0c9e3fe423340cd88aa226c4bc897d240614ec1bd835701990fae430885a832f26ac11483a1074e0e940cb81830fd61fc441b81570a4614ec32787330eca101c2d384ad106219fc4154197935608a40c183ed07f610fc39883eb110a065c4f143eb87f61cc41d083a7074a193c1f58157012e10243b2876d0e661b8c29d827311650fae32783a1074e0e8c1d2880710b6056429d807f0e661d741f584d510c910fe25685a713ba193c21f881310f110fe29d88ac87db10fc25685a707420e8c1d285e512fa221403f8523080e1da43af83ec8bcb10fc25685a707f60e842f2885b0d72) (ReplayFast.packedGroup 6 0x134c6bb442589a635ca20ac28100350e5e2dc8198842f0bec07e87f88147063c10b83970146002408282cf1b120dbc0c584250d7233146a384151ae5085e0c28009031e028c1678397020a09c435c883b042e10fa1cbc0a3020a00240c7818b084a1ae46508b231a5a11a46888461030a042c07e883b0506415a051c1050146358c6a38b4f07ea35ca051c18f0a96028c0828009026a09c42808d6706de0e5a280c2710d0e2d4c6a580970a021f3a21fc687199235dc6a58415868a0bec08183950e2e0572051c54b031e002408284150146358c63f8b4f0a460dac35c87571989028e0518009031e04142a5841518d60dac1cbc6b9196a2cec3ab851f1ab1028e2a58687020a152c20a85a901462d4c64187ef1789028e2a5843f0012063c35c8105082a14a420d84d1050602a40518dd10c820e5c5788c3917ae1fa462443978a1e02d43e88b0315b60e5c58a46418d3e2b0a2d4c009031e1ae408284150a9613d410b8b531992148c3ab45778b3a11222a5cd1d031e00240828b23012e34b429486b919421ffc36f86c90a961344212454b81de3442287c349068a2c0a26dc103029d12e604c85af041912662dd805c884b1094135826f1a5910965fe82711845105620a8c5504e231fa20ac26504d234b21cbc1e9016a0dac17a850f0829085e1b78498842717cc26d41d1969e1a145a941538426085c1a040a38146026404b8ada8147304404a8b3a801f1a2c0134009820a00240078d8704e209bc1348d2f184a0744640400f8012361c004800f1a5e028c09a839681471a1c6c5400f820a101c004839702a6361c0c18bc3026a362c1bd853b1a9201fc230832b015e14fc2bb83d50956003c0028425014619f21cbc0090972101c0828d870d0e362c6a4807f083633f417c8d4916a235d41a4839689730024697854b1786320408284b91b161adc37386db1b0e014418b8b511c3235d225cc0091a5e04142a58bc3080e32046c3841b1a9212e467e4153801204140a98d2f0b5209c46c345a9801204140a98d2f1aca2d443e780970dbe1b2429a8d4882a700246b2810502a6152c5e18b51012e148c3208c81026a16a46c5464184ba0ddc05a8261184a0d6c0588cfd023205c437386db02ce16d407a8cc70616070e0d783ac82a700246b281050a962f0c0a98c8106fe070c6c58b510a4616a60e88c25256a1b6437288430d6a33f20e1c1c316a1054e0a98d8b0b521ada0a9c38302a62d422d4c6e70db62d4404b81b11ae9070e0a981351901054e04b80b502a6070c6c34153816a1b0c3628c0f0db60c5c076400982a6002409a848c82a700241c881850012054c20386830d1a362423485271b563f1a066c0cd0d41154e066869a89b703343ce426383de08b20a9c009020a101c1318152891b1a343418d88887f0db41b58b7684c71a341a58d6318fe1f3c1b582650db61a0c39e8d89072a106c17c8cfa82a71a345a7400982a600220e6d105025d054e20382630aa607340828183026a0ee426184db02a636246b9837b0a7603fc6f281190919054e1ab867f1a9635dc03f846108ce03fc0a986dd05e61b4c413814d087e044c08c80af04fe16a467f443f8a4a19fc1728c26839b101c2a981cd04c50fae03f8d94839b060c1d381050a7e190433e809104e61b6436f86e50d920fac0e68307087e07341be835b05020e7a33ed2832439190629f8005000e210221fc7f71a0a21021f5cb7717822e9413480ee839b0fac67f8c8306e60732131c2630aa6101c2a5843f026a19f221fc1051bc21b643728135087e2f046c48843091b1ad467d443f820a04d46f086df0ed61b6437280970a4a16ac22d867f0d2e2f14274923b19fe0c1c41385c70152309c7f485610919098e0828553080e152c131867d012e136c21f867f0c8231fa34fcb77178202145b446978b56375a33ecd630cfe359a320c6b70cfe1b9c4118d628c43147430287068983130490e45d383d209841064553880e04145a7867f16a615040c18ac30aa604d457845538cda2c5425c8b2e8a97060c20343f5812e115426a83f48a6b01fc43740098012061228ac3730232144e07f8de48a031b7c36480ee8013101c5918d2d001219fc69840ef80fe2722004cd2d020a140468e82dd0c4219542a1815f0a4e041423483f30772144432084a708f6344400480ef08c219f43f945018a4a378404b845b0b561b6436f867f0dca1dac698840d083613a466e923b173213d605682dd0ba2066a21fcd891ace116c6c48c831ace09a429085ab087d13b63cf846489b72f1433f8bc08983001c94144b984d201fc23080e0887f02d406f86c30d8a1b943b390e30edd101e203843e89330dac64144078972101c24c44b9880e34bc3488d8689331a2c3478d2c880f101c21f41bf84fa06fa203c1870946101a0cfd2390702067a203c4990d02101a24cc1870946361c3428d8a890b101c6c5443f804e0412203c68b1b110fae35b884318910e8e34286811b0d0e8637386e90d2e1c9c438431986c612a2082c31914ea0e840828aa30d1a2a940cbc52909a1041651489f70742065c2a0810514a60e8c51f838d25360ede2e9819b0cf10e8e18c8a750742065c20d8a6505ea0d241b4825f072a1cf436d8e4f152d041618c8a7507421ae40828aa486330e840cb82638706150418c419793ee2a9c1d18aa50742))) (q (q (ReplayFast.packedGroup 6 0xe0428b809d07460b7430a83fd08ae1a2c16880090a6213342ab878f0f221de43b382d705b227f458d8ae1013204742d7840c85b3145c29884cd0aae1e5436487910db61e3c3918567100a28bc5fa8403108a366404b811d04ba0c4c18a850105b10ff61d1900b0a2e027421f80090a6213342178459100627ec55786d90dba19343ba83fd153510be16b84cd0a620b7430a80ad0a9e19540af85170aa2155c3c787910ef21b6c403811d093a11b40548809090a10bc2968510890b36ac7f3443f85a20e8e28b809d0aa20e8c29884cd108e155c3c886db087e1a1434584850ace1dc4619443f908e02741d184cd0a621df431885170aae1e442d486db0ace208a0e8c43f03a21b0408244f381fa13ca212c4cd0849211e22c85a88efb2d743408b5a890b2d743458b5e87470e8c24244f18efa13c424e47c9823a046c5c247ab823a185c120475b8eea0ff60ab83fc89b722fc26d440d939a1032359c329073d0ac6302884884c70d7c0af838706060a2c8dc8dcb057a1eac158819904c5184608e82f70f9106b61338265155d05560d6815486030c048dc45b384ce2b7a27ec11d0236281a235ce0d1af9114608e84da845b0d7c32a861105b616ec27e41ef85160e1c0af871503de0d7c3d5822c84c7098c2c140bf817e0ed2116c3030c22372c0cc822d254d02763d08451013a26ac235879f0a661a143ad446b9ade1a2c0808d7088a311442a8818f20160274080846a8913145c4ff8a9f0d661222235c55108d616ca087c517021e14cc3428840849b14cc3428a9b049a27ea2d9c9ab0b521e7c41180990b8e0e2c0548fe90b5e16cc13f89d10622100c6838fd705ee334226dc2f709b5210656f921f0efe3072087c7a515c6307c0878488907f151c2e2483d861620ca39ac6850e69208e2a8921b104520de5188685145920d65b585b3178d20ae4f3809b140120565af868516b520162da856717d51fc608c83730fe1134e82285c4813b1e844d5809d09a631cc3428c6e89a702743d08517100a205428b868518ee134c52186c115e9205663d84d3148e1b0457c4805813a1e763ce8c8f0d1632323cec6810d0a322a04ecc890f4226ac04e46c188b2025c244c0ff0efe06c427484e70dbe1b743b5877509111a5e2d790868913103440a8488813b1e7c04e87a110561a5c54a8c191ade118c6b084d303d209845a192b50e8e1b7436d85a70eea1e446f385570c02139c6b086f309111a5e3d0809d10561e7434b879f0d8220d4402809916ba16bc3ec8b36900b07a4042856706a61d1c4028d7f0dba1c5c2d380ff0eea139c9518de6906b1e7c60f8ae307ea303234bc09d0f3e1a5a415c09d103e1e7c04e85510b521b04411882b10632d7c0078b5c905707a40428747104b16cc6c948239866003c61848158b4e205240fcd6f0d1635c23b2c567013615ba04ec6850a6602743cf875b982a357459f835308a21c5a0b3c16f201502763b2900b0f420e0400d825d062211443cf85330d0a02a42a8846b0eb6155c3c887950db61b24401880901c602747eb814302cd1d963cf85330d0a1a0433785a9185e11645ad824d0ec9206e64386c489af0a24085409d89ae027429a48158c02379a063c099018d1d8e1ab8762902716ac2d78b6c901f183402e475b89ae1d6a404d21f1005201e58c856717e520162698d7e900727ec2b38a2c80af015c04b80991599015e02b89ea8f4b20144ff809b14611b06130826918611a5e4ff8a31010a2ac22bcc6910d81148617c86ba897309bc25c42b98a421a5a0d6c1ad0f490a7e1a7829e85630ae415842a786ea0a9a2a2c1ed0af1064e2a281928ea30d4c3a846f985ea1be2259c4cd09650a9e08e82a68e8f0d4c3a347fd8d7635723cec4590f391fe61b5836f18e51fc607e8de4849b145c12647ef813628823f5c7eb1949093604d824c8fd71a1465147e981fe327a3ecc4d70a6a145c36286c90ece1e5420684e90aad1f1e68f86851a451ede61885ab18651e963d28c5704de2f3a3d2c26904c22ffa0d6c271035a09ac5ed41c9a3de072425d479f8f4218c62a88770839347bc0e444718c620912110d1cf08e208823cecab108ae2a523cbc2a31c7d1e2e0a38f188eff1464126410d821a4aa23b6d20f0fda1db23b8c35b06220a046ed461b8c3636822bac5510aea1dc23bbcf811fce03548ad47719aa61a046aa476da1d604b23b4c6811ad91cc639887659c0635f23b1c351160d1d7e61d8c2b0292051c788475d9e9e0504793475b89a6350239bc7ed083d1cd63458d0a8e67416489f813921591cc634586851b011c6e1fb8646853f0a1c07e829e8e2f14643bf47138f9e1b6c39e84ee8d1f1c4c34886890d1e364a389c7130d021a1469947139a6a1a2c69b4711824a0a5a387ccdb19b20ecc66b4707a41e48f2379c0ff1ac11bbe0f6884a8d9b27c45408e4f1499059e0b38b328d8f05843c5429d85ea0a72361c02b13ea03f452846c18d1e35b235ec3030d791ace2698a9e8d5f13e47e246a18b4a01722dec5bd00b917063d585c085630154158443d833a11dc21e84ba88eb11d425e469f85f20bec64c469b8a0e12ea320c64117921a2c5e546418d021a145e345a98b522acc3458ab08b531a043428aae8a97087c39b82228a1f0e0420a410d8022001408645018286038a21fcd730d0a35da212c4250d0a) (ReplayFast.packedGroup 6 0x2743558b1b0bfe0a1c1b8811d05ee0b84318442b8a621b0432684cd098a18441b88693023a0bdc3a18adf085613c439444c596321314354468b8d961a2c4fe869314d51b2e4fd869314d11b065ad86931a0d0fb61f6809c8d5713342988db6868b0d14475445f8e6a117a28bc52d0a2d143e3f287c2817f143c05f42e1a3460b82349c5190d2518466458af5099a1842262c60509891aa628c8cf70d27133434444c5898a1f8a348c3271b191a3e3f483a181fa040c59041598c3204840ac834500260bd414383a08d1304741fe450f8a1e1faa342c34f0e491a0622d86aa82a7147c6fb405580aa054a158c51d056118e613887d08b0b0db431c452f82be1bba1d0c371074110f60af843c85531614297403380660aa2222c44502f9132e2658c4b04021e12265d11909964582333c5ad1ae118e61bd837718b114ae93a90e8872f14ac31c83970cc9198e3d28a948cc343648df8493235d17fe57b83ed15d114061b5836f15f1037e28080de837717fc0dd43898f6e3062125c24b071118c65a3868b1691031e0638abf16c914b6296900a8adf0d4c2b78d8e8bff015415e45e79f223cc424b8f768baf190c16042c3807a0b0a2ddc3370652372a244c0ff091116d60d9893e8b1f435424b91a68aaf467c24b90c689ef0d6441e445f9a0e1a0468444079bd63cc2164c383080509361309276803f007c8054111828e05046f240df959a09b457a401f803e093408880df186d044600f824d187a04443428c408223007c1268a33187a1e842a8854f0222003c61f424d803e13d405f89850f39081e04b809517c5007e00f858f05a21e8200fc58f0a9e14b4126801f149602740888a590d16295a00fc52d049a163c1c782590a9e19bc2a8809d08be1e8408884070b6a007c5f5800f17d1007e28c84cd0a620fec0f484f7012a0d4c36586df0dba1b6c36487090eea1e4400f82070aae179c1648cbe8b6b2c243458b068b1f1e842c785b3801602fa2c7c52d08bb15442d4845d0d0a003c66a445d99a61a04668401f88ba007a22fc26904c22fa222ec45d08be295a087c10f1c3114b627a852c8a1f143c347452d8a5a02fc4c285798aa215e441889fe8af31a0440a450f8a56143a296c0bf130a16a4347830d07020d641cf825d0f3e14b22bbc07f08be038a296c8230a5a1b2c36f86c9012a038c03f85748a5b117c2ba42c981fe11bc95584870cba0b2434987830e99145e348910e8a1f22ec347450184be16ca27bc1e90e8d08be0ac8119074205c4118822f23d110ae14383710faa10aa19dc36d067513ce03a812e89c7138c279814702923c7a279d08102863e32271d18120d205147b144df81d649520dcc4a30f8a06e200ccc2d003240ac09f8f1089b704cc93344b388fa048a244c4890db9128e29b87aa862b0c9c40e42ab86a61d92153c2a7023a132426d41fb908638dc406414f81fa053c0fd83a284130d4c8e541fb862a1b3a0f9c369068e0e5439e815701fa0a1c38e86db02d2059415582ad09c608140fd820883470e3405983270946068c0f9805c89471834917449989921aea1fcc3f90bad122e39d84eb0fc112263ba848a890b07c43eb43b7871a134427b83b7253111fe1ab86051c9e1ed408f445984da11fa22bc363074a134419784572462203c333445789f216ec24c8661033617fa0b6c7b502d910fe1b084a8885f17342244425870a071418481990489105626c879884fb01041d64025895a0d74294865306fe09f40f683f1004a1262206d2090b8a166c2bb40f381e611ea116c43704a9027605f80df013a103421784cd087e15b422b8415071e0b7430a822d0d220d24678811d05f21ff2116c519099a336408e8425193a08b468d8bf905c235341de44578af234843458d1e887f2c7c3488b3e885f34743488d62884b16d436e86d307fa074466c4415a1ca10361d380be87fb0bdc1d1c4f30b690c5626f86a88553161415442db823a046c5c4420d81ae2bfc0818b3881af03f407f8cb2817f037c05f8d6f01ae1a4469140d7817e037c04e8d6701ae33d440f8d6f1ac20d7408e84cd0a6215445a1820d197a2a54231877f012a382c60c420d869e0bdc35d40d781be02fc6b78d61013a359c26685310aa22d0c3798187152a118c3bf8db70966025465e860104c6306205fc0df017e1a243e340bf813a037c05f83a30d0a3224266853319e22cfc6ae811d0c2e03fc120877b0f021a8c36d86d70f2606c40a6855701ae2a4205fc3fd099a402c1c0831506ba194c06f8685016209746ae8b3f152211bc10680bf197108366ae835d069e0a5439786df0c021c246f385a701d210546378c1503d2025410640bf83de02fc16d43fd813a037c1d1c6851ac50c5606f86850ed1043e08786d885b30bec1a28394849b0e443d04243868e0dac3a741d185f6274a06fc7a12016128c06f410f8ef2090206fc09d05b2109480585170746037c22b868503a21e9424485310aae043c3c885af04de1b6c3ec8567166d037e21283810a2e0744298824d16ba27ec5a38adf08b2487c2ab878f0f2a1c343bc86c9003609fc12e8af501be14d40f48379015e168c08982410cc619c430b858f048509362988517049a11642ab8da9108109362988517106e2ac454d8803049a193c18a41d1884a145c0e843a385b2143c80543158db21d6c36e42d9a016)) (q (ReplayFast.packedGroup 6 0x1b943648d7b01c604f409f8fd880af01fc07186c50db61d9c02b85670f9a2bba02bcaed082231a200bc3f70ae214fc0b780af002e119437586c907d6015c822856300e24b2428883c508f5015e22784ed00ae316a010c4ad0b8a0fdc2cf859b0b4e14a43298a3b0ff614ec1bd853f015227ac155856703d61b643728d7b02ee0c6c08a8117015e041405d808f07a61b1c35f80210046154a084c0e701160a0413f825d17ba286c08384ad03062d840848bd3159a2f441fa8bd482132f7c29d837b0a7e11a41f98bd108c201fc19580af01df49d422440e781160a0413f825d0cb6039c29f81830cfe2f7c32a840f070612c4077852707720e6c0219233031103be50d8acd17a6015c6f086df0d9203bc5e840e784fe022c33f81830a7e196c0738a47140619b44d58a35001214e44f585151479039e13f82810116060c2d6865b04ba0e74073810b021205b426c800882db0ad404a85250be215bc0b686d9063a2d32084c3b90b8e02a40dd80f39f623f6c0a38fea81cf09fc140808b0cfe060c1ce83990736097429f865b0212171c23480f30b8e0fcc8fb80e682130424054852708d2082e66790128213086408481bb80ae1082084c53f0b5a196c26084b1021219b44d582c515ce002408e8fbe82133f6c00083550a4a17c46e7856f0dbe18040f3870903763214105828d03420b0438381091f7e00ec09e8ef88983086457c8c7318f60fd4633416d96ea2adc0b68b6e8843025457640f3a3ee130420b408b84fe0a0404580f31916103c6468a4317b60e740c18af516f217c436c86e51af6029c421811318fe313420ac1d32561104e293901281e7290c5ed840f191a060c5bc84ad0b4e2bd404a8c7708221b6436f86e50ed61194057841718de1f34631408b84fe0a0420a8c8d020e322c57a853f14862f6c33689ab0306313400485f1158a2de2021c3f308d20864210804301161fdc20983411b2217ec079441584fe19bc1408415191649d4256441597b62bd40c18b790a760dec52185c90be21b6437287dd1af619cc0898615014e105463f42b595de0ad45724717948a2bdc04a8bdc8e071c0c81b90bf02863cca381c70320ce04dc7b04703827a04e478e46f38cfe15dc2bc8985010a1aaa203c6f3080e05240a38f0a8de73ca485e814520591bbe60a826917a5199e3d2809516850e261c486ef0b5e199a377c8251add1bb656b85ad16811b5e4098b650b5a2eca34bc8351761188656f8697167d16e608d811d17190fb615783ed0aa1148633f85508a2f09a44e144a3864e36ea212c6210a2e2e0437681a394ae2c1c0d18cb9197e0fd465641a38c422c1c52b852119a214a40c58be9012a1b5c6628cbf1c3a1b7c36e87090eea054c30086650b4e4a8461e84250346334a212c621160e32fc70e86df0e121484668818b17d2295c04a85290dae331436e877502a6180433285a7254230f42dc86d90ef2128c64a842500b91b5e28b8b810c42295c2908cd103162fa41358b07012a150c26c884f089e32b403f80e30d8a1b6c70e8cbe8a43145c5c08621197e148466981830d06328a290c51717020b5c64a86d7198a04742648517170218840c18ca3160e1d8c29046ed8306328a36bc517170218840c18ca316ae389a289c5390236144a28bc05f14ae2c1c310851719a6041c2078cd10b92149409a8c3d049a1b5c5f4424d816a0ddc95a874b04991b5e28b82d119a5003e0078df88903003c24046cf801e299a365c00f14811b060078aa88d63003c53b46ab801e2a3a34ac00f0d291aa60078ce48d27003c54c468b801e2ee232cc00f1a49195e0078c748c83003c6894631801e2952310c00f199518460078a2a8bff003c61445b3801e2b722d4c00f166115e600789f88aef003c5554575801e31f22aac00f1ad115460078aac8a67003c6a84531801e2a1228bc53b160e32fc07f85170db21b940538d7b10861dbc6628113192a005461e45179bbe36646688cb903162fa413dc3530dd908ee30a838c83f32c9c04b8d208113022411d827b03f2145a296cd3f1a1a1a0c69e41f983f2151228ccd531c623452044c545011207e61ad81ed818a0612044c27b047615140f687ed03f243fc0444517a1fe47ca278cb9d0cfe2e6a266cd2f0cfe34b2262c6570cb201721c6c38d096111e60078a7714ce0bd452a416d82da18820fec6e503f90a4e1498612835b06b452244639a6630042d78d2088bf14fc28843ed801e0fb222ec00f0d61000e007800288571a343418bc8804f003c0138a4087db1a1c55442af801e009a14ac00f153229cc54e8107153d070638181c082cf040c07e8b4a817f007c54d826b1839007e138826d144d003e00781670a2e003c00f80bf02cf003c0b3401f8a5a0a541ae80e9001e007a14ac00f08ba059e09a801e801f15440c78167001e16ca0b3c00f0b5215442bc8519069e0a5437187db02ce19043b8882308561e7413f80e906520abc35583ed0012274422f828705ee11e413781ff0e62188438b85331b250abe28c800f0aaa10040628113055e0ff422f43ed801e15e42d482950dbe1b242a88771104602541f6442b801e16a42bc85510ee2208c04a82950dbe1b2413083ed8aee15d21a2cc6d17f10b8617a8344813b341420f400f8f420b4409a900b07da402c16e861505ae26ac1c8855100121a2c2158463001e) (ReplayFast.packedGroup 6 0x2cfc0aec14f0aaa05bc6b686b9084a03f417d8d5d1c3a1b74369815d1a7505be1c8818502ee2d5c0b7417783d635bc1b781771ac6053c2aa86b9084a085c60a809504d6069210bc5550d7210948c18d5d0c02082e26487e283d7358c1a48555083633c417c811d093235720ddc13518dd06961a4821682ef1a0c6b6416f8d0635ba0b2c42502062d1a0a7c9fb02431b040908a1502ca2abc0ac818314f20d2454d851f029e2ac41b7846f0a521ae421282a709921d5c17d8a690d761cbc0898601230619a40aa83270851053e3608121142a05945578159030629e454d8543071e19e421f8615084a27ec16b8a6905f2132408e814e82b3048450a810502b22d5c55841598d820594557852909a22a6c3608121142a27ec28f818314f20dbc0b28aaf0d7210943ab864f020a28b40aa815913a229a20a7c14f09ba0e8a0b2c121142a1b040b28a7906961a0c558841b16ae29a408289fb05f2047424c8a9a82cb04840b28a1482b30bd414386850a3e0a6c3a882e082430484360816f155e19340bb8105034a29e43418ab1083629a440b81590c2a0e3452141a582ee041429c81210d82069455886750c2a0c7c20d8a68834b05dc082816f155e04841bd81a513f505de4fd81bb14d204641b9817714f205bc55781210d82149407e866b1bca185429d8675156106ee0bb8a790d8205bc557812105320df43198ab10a760dec26c862b060e192c4fd80fd1bca044c149417782de2abc0dd8a690d0605da0ddc12105f60db40b78aaf06a2193414386831562112c521822f01dd05de3198ab082df017c090816f020a1b0406e8601153613243f189fa82df27ec3608107156214ec1ae81211536393c36c86e51af648ec0898a6901620c1c20a4121884a017c0b7812115620dec29d817713f61b0435c8aaf1bca03fc54d41778232046c534861d020905be0898121156235ec37386db0d821ae4557816f13f50486090856d14d104860b28a150d8227ec0838aaf02421b9c36d816f88ce2a6a0b2c1830d81048630c89ab0209045e1328c771916313414e8af4822b2a1c63182651a2904260848e151e9d04261ff83e707c24502076cc23022a03b45b581090bfe04845ff811702422ffc21282fb02c905b683292a91ebd059621280bb01fa307408584c906124192090c1830bfd042605d85ff01da2dac084818317fd04260768b6b1846048436c86db0e461cf45f9810906d20d241c885ff023a0be43a18395084a055435c8c2f0d0605ac618412197e60da41a485ff01da2dac6118121185e1ae42128109023a0be407e8743103205943948a2d01aa1b540a541219bbe03fc60e41098c2a185c16e8c3081db045461185ff017604845ff8109084a05b45f980ed145905b62ff81178d72045c61740ed869217fc30c86e70db603b41dc8c14824317fc084842506b20c34090836706f60dcc1bb839f18622fcc1258bda824317fc08484250d7230bc61180bb0a26307208acc23183a04545b580bb0bfe042421286b9185e144c1bd8377186204d45ed4115984602ec2ff8c1d1812130c07f8115084a1ae46178ddf0dba1b4c516807f029a04740c18bf317fe045e20d85b6822b17fc60e80ff1812393c0c186dd145a2ffc36982fb02b9042605d834f0212130c26c8c23183a046c3f1851f0d7618146ea89e505f630bc1b38bff004e006a084c0bb183a393c36c86e50212308c5f380a717e6106c61841098a7a0d3c72786d90212044c08c8bf30c5612f423681150c021cbc26a8c08822b0c2432541098dca35ec618841b08962fcc5ed828705ee48ec27587de81cf0dec6ea40bb8b6602ec55a810915c6060c0738ad2821316cc05d8ab503062b4c0848ae10d1a2b7a084c5b308362b441b480bb156a2d5c56d811d05ba18541c786b909522b3c1a187430e4e1cfc56f89e901bf0da417c82ca8177037c5698adf01762b8c29d89e915aa01fc2308517159a19fc0808ae08177037c56989ab01762b6a06fcadf01be1a1c57140e78d0e2b7a06fcadf0b66150433680e715a22b6c2258acd01be03bc56786b90d1a2b82077c11905c2122c37c40e795be16cc2a0866d15a20dcc29c8d850dca1cec3468ae10d722b3c18f82d90c2a0e3406f40bb8b6615043368ad10a7248ec37486a30242159430a824115b1023e33f85768117038c8e981648087116c5ac402784fe009c13f825d0212005c0c18a03156e010c04a846916e602ec5b84043821209fc00b80430306280c0478ab7012a041c256808b0d722dbc5ba810b02063eb42f092751f65023e13f8043030612b4083828101521fdc02b4043802e039c13f818316f5005e08480e7050209fc12e80170086023c293846901de082c10c40ef991e291457b8057015e119437386db082231e2021c27f01ce005c0b781090502097432a840f070612c42a0808f0ba2170c293828104fe0ee41cd8042811f2bdc38b8a4518e2159c36f86c90a6a319200bc16f02120a0413f825d01ba041c2568017148e023c633810718e6026457c80bb903614d2047ca470c020ee402b84c30fee2be490e83b118f612242084017895a041c0b7828104fe005c02b80070fee19f202bc3f308d214fc07740218ee6054a00bc281095a171429f85a70a520d743298109011609fc12e8021073a02a400b840d089e15840dd805715d6316c2b386d90dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x3e0c7808f001e061c0c9863105a215440bf86cf02b206fc36585cb03721a4a047c18f030e0b5c2a8817f011e061c00781ef0901003e007819f0aee07240c78027167907260c3800f033e15dc16b855102fe15e430881c90d0e1ac20e4c08500161aaa0cfc18702fe003c16b8520801f003c240800f0d9e05fc30885790d6211e41b4868d0aee0a4c22c82cf0d55003e0bf8187001e15442a781c90d5626142bb868d033e1ac20e4c17f0c2215e404281c8801f05fc30881870af219fc2bb818f070226140078403010a009a0e4c1350d9506ee04a81a482b3056408241a78b620a7a0c9c299090105fe157814e825708bc16d8cee8253149c1f9845e822f07dc333866281af07dc14d8291012a2caa060c58d0ea502e60a7802383e21a343438ab28033056400c8023088e05ec2b0869a804705fc00cc1590032008c060819d025211dc26c84ba804700642a483f908990066011832d06520c9c0ac85730a92057c0c181a70ac202b409580b901ae00641af83630216045c1fb85a5089a08440bc863f054e07d42bd81bb03e2048208bc023065a069c323812a8033035c011832d034e04ac0ac856103060ca42b9854902aa0a0c00c85c70dea234c02e401986c2042c08b8179054e078c00c41178a921c6c22640d7818a008c19482568173035c37d81590046035c1af810b01720cb40d3812b015a15840c18329064e15cc2a4815f032618ac32383f70b4a113410880af02f207241538117029e1a340d642a78e66007600e902b028241420e4c10b0a9a07d415382f920a1064e011832d034e18fc095c1590ac2157c0af82cb097d035e05c8159034e15842af818300460cb4194815f06ca035c0bc81930256095c0aa8283061e18dc160803d0ebd04ae0118159034e158406b81790a0e04ac1948183000a152495480470566095c14181c903c9035e011832902b215cc0d385c70dea158432384be817305640d380ad0ac2060c0118329064e15cc0af83610e2a042c0548341080212fc0aa828300320cfc01f80d70c6e02e206bc6c302ca083c34380d7168502e682c905d20aa414c1ec847d01710d06011832d034e057c0ac85610abe15240bc844d0e36064a19fcfd31f4a04ec7da41a782b2111c0bc81a6866f083c1a28095163d0cae34783a115f5008e0ac84d900461524469844d07ee0172161cb2516ba1a0c5ad4165884a03f40b2429b841e0a42011c179004507c653d867f14f9008e0ac8023034f13642134023804605642b981830802168c06080ad0abe158419f8431087a069c0f884bf0a92057c211429784d209c46294117837609c408b842483770cac2bd826903760fd469341f5822a47e48fd8a6f0d0e2a2a0d3c4bf050605540fa859f077e4824161863701520cdc2dd810b0032069c399829709aa0d047da8fcd02720a6a1a0c20f053a357c3418d60858718fc25f42b5861e042a14bc0a9058600ec296854d034e083c7d241a78dfe1b0c82d402382b2152401185090a1a140c226856102f212ea030c45b041e3eb2011c15909b2057c1a0854906a205e421384bf0d3a17f4011862b052d008e1a8817902b2109c2af843d02be0d0425f85fd0862031406182b50ae60ed49068637061e0d9c14c8023091e01740d985b50b4a01842e381f706da0f443aa9223034e0dd61ba838d211a04fc79c438d828205247914375a126440409e8f3c86db0db48679175027a3dda1b6c36d217204fc7ad436d828205247964367897e18fc1b3858b0b1a4274896814122490d9e1b385932146449c0a0913286cf46cc868814122ed0d460af83410a9211341fb92890bfa017212bc25b03a6095a195cae918a60fd4628431da2d645cc1ed8f5c856b0ad435c815885eb41c409c90c4856b057c15a834085e704ac38842b582b214a42b99209032e0ad2165c17903250ad60ac84d90a92234c2e282eb0a8e1b1c0bc9295052d0aae3c687e682b30abc0ac420f812e026405d415982b223cc24086b082b32d5c0018551041e261422e848f0cfe0562107c18f188a1aac2bc848f0c22083c4e886cb010a0562107c611091e05640c783810aa20aac2bc85670dbe1c2433f82090aee083c36542ab86b20bcc1cf80270de6053a107c5510d9e0dd40c785790ace1b641a981570c9e123c115802715e60c840ac85670dbe1c2404d83530b5e083c0d08438854f339c6718b0f0c72297a14ecd1b012e2c8214dcfa91f5e0f641f18fab086e3eb2149c3ed0d610a363438bca851342ec7ae813f22f509fe3438b5e849744b489a84972141089e1928226845f0b6c08c8bae843710ac5e34211843617020b7c55503761ae46b6816f1ac608445d881771ade0dec59f85131ab905be0b78d1f0aaa482c0bb8d6f049633c41178d6d0a762cfc28a8d5c849708bc6b681bb02ee35bc0b78d1f0aaa060c5d8837b0a7618ac59f82890226379407f8d5c845f155435c81ba842315540b781831a3d06ee0b78d1f0aaa06ec08981831762046c08c8d6319e208446b68217860e105459e42118aaa06ec0b78d1f0226060c5d8811b1ac614f408c8cf10cb607ae26c83070c561abc25e82110c96142c2fb41bb884a05dc6b7816f1a3e15540c18bb1167e35ec1a786e70db638646ae417782de347c2aa8183029e06ec5d8855502de347c59f81071ada14942a092370b9209341688c1482df) (ReplayFast.packedGroup 6 0x79c057864b06fe077c12840d7811e13641dc830706fa0a6400980fd0242136418381d303ae02c41ad80d70152042c7d381151f5d048626c862b0c9611c400680150c2504560a48ee4820335ec089853d03d5005e28f8756801b023c0068101022a1a346ab80210a7a13644278469100201845d5400d811e106c012800d0d7205dc5268017022a04848fc82e10e7e1b4c047839109861364540845101450036047811508360094346816b06d604848fc8d4305f200340094177811e005c04781150836009409091f9072213642ec80a305f204740bb8457050642942b08133247e20841554177811e045420d80250d72176417c812123f20e440c5828302161534828416b824220045b8838f022a023c1c8868d05ba319431386290952028c0128013068606e462e411582fe004c1a48121011e05ac20d91e1004a0e4408a8a870e2605da0bfc0130692023c0b5841b004a0e441dc84d91a8206e4051416b820235520b4c349037104864008135020205fc0908101026a023c5d58a8b0026008435c8cb113a205aa090c61f02420404380816902ff070c6ab4169811e062c0304121820204d4606410182021a1c33783910a31040604781010026023c343836f03161ae46048121195902862df90ed20260284941415d8bee192a080c39100c2061200ac06100261ae42a6810b0202343c6548ba31a720374083834f0a4618046a28169034e0dec36c80251baa1b9400a81a28203004c080815d030a393c36e87750db21b941a7851f095a037408385a70c02069c4248025167a09740bf81a31aaa2eac63381c71a7d068e0bf8b3d04ba0c1c08384ad03462e9c5d08ba516e2010c26c85cb00f649d427141a38d6e35ec0f78c5e82ff041c5458a0b020a07bc6bd415d8d72196c2128c9b194e2df461a8107196214ec34081c882031ae40ae8101193505760098e4f0db21b9400ac101172604d468c80a71af6210c6888113002a0092030c3bf00261ae40c1854d0216057468a8c9b1a1e3434537834f0ffe025c36f8709032e02a45fb8fa900c209bc25c856100860c847d781490965057635c810b0a9a05fc6a0801302ba146c35c81a305f6060c0e88d5506de1d5c8f1811523062d54297417f8d72042c2a680130d0e07446a280211a7e32c4545851b0c7209c43ab80af077605fa0e8c5290836005c3958739004a035c05482f91f4d06ee6538e4f1a71067e35c819e824304848f181ba83932a2435c8a4c8043004c6a585330042355c29486b919620d3c6a284c90a3e38643f186890dba1b6c30080250da61cf406e91830cd23464606832705f6074412181130852319a010cd4b038634640e48021196107c626480ff0bea3862010c53303062eac0108a8a8393397436e8775056235120e1c68d1aa906e608e82f90931008608d85390a6613dc633862f0dce1b6c0dc8d5701ba18040108d44837313dc6338377061617c46f28c0d01ea0a040e141a589f213fa05bc53d016d063e4f6820f15fd01f6103807c82e714a480492090c1a0ca435040c7818e20ac50640d781ae09d204fcde72012063a00bc01312c2005c22b8469013e106c01283710d720be40d2817304ce07cc3ab8523180506965f082e7194d05ce294841b004a05cc33483250962096430a8d4701da097c40c41738c02069c40885231a71027e083809f08ae2fda04fc41b004a041c35c8c9b050e0dc429481e90dc20a7c30090090cd20c9c192922f1a2a182c0428d0c802f041c00b8135189d005e35c81070a52106c0098185026a1cac61a8a3902d62f42009c017166e004c04f8b32802716a400b8b37083600940b98b35020e2c740d28abd0d722bf4077801315d6112c597409f82e62cd42d48107163a09b41338ad5076e2baa00bc1a5030a005c12e8173166a2cf40f88024802f069455e853b02e62cd42d486b915fa06e458e835d165a27c40e484c3013e00940588281002e2ccc3d480ba839306e458e81c90dd61a942d48173166a2cb40d28abd06f607c4012821103ea2172108c1a5157a18543158163165d07d60b98b350b5212b4599844f0b4e17bc2e485cb060a2baa0f8c1c90dce1c742d48173166a037430086b90a9a2bf417b8287055a0d340cb8ad483df044c08c8217004907260d28abd02e62cd44218d7b014e00940898217165d06e630f81a58b52060c58e8b33034a1a1c59b41a58b5205cc59a8183163a27c459982710d722bf45ab841b05ba2cbc428802482e707240dc8b2f034a2c742d486750c2a060c55e89f10a72046c0f781730dd21a8c1208b2c83df02d409a8aea837306e40e4cb370cfe2cca0dcc1a513562c720d2c68d1665009667381a519ae06e4674800b0d52069466b8183170e297c0128bef161e06e467484ad19c61714291845b010a166c2cf82e5188602bc00b9026804b069466b86a9037233a40838ceb03062e1c29d8b0f14be062c6738ce3004a1a0462141b9961e069466b8a5f0d5214940dc8c4303922fbc2f886d90dca060c5c386b7049a1f0467541c9839219fc67341c9834a335c1688cea8373339c33f813519d506960d28ce90d1a339a0d2c6a90d72324452f8b0f02d62fbc22b8ce70d0e33aa0b5c26b012a06948f0816b02fd067e64d81938d0e10920c3c54d1bbe32ba0bfc36906de33aa00fc01f14e50566157800e811f0abc29840038006)) (q (ReplayFast.packedGroup 6 0x14f405583be851f17343f381048513123c24a8d5b215504de0ea83110c7e04dc14481f301450a26117813f010211041f890a704ef05642af8432826f3d5c09b81a9891e12546ad8f26826f10dc0c38f3f1dfe028c21a80131ea6095411f867118f5013602681a903d6071c7a48081026d06a602681eb026e071c7a487491dda03947a8863f0c8a3d5c0d48f54809b04dc7a5863f045e450413b804d0092051482a4277a2b208bc8a087491f9e03948a9864522ae06a62f9865d0b0206a437b87bd030e181a09bc1371e9a07ac8a7413783a207d47a5405b80b6163411f87ae81cb020c79b80e5211604dc09f90f881cb04dc87c80831e6e039411790f281cb020c79b813721f2051426f903c8063164c0184083826e43e404190f5038e09da041c06b03c643c4041813721f200ec0724137826e43d41448f3704f605f40e18276851304dc87a81c921e61eec81e81430c9243c209bc27b026e05f213dc56102b104de396908b026e056426c9106826f3cdc0fc813721e61eec81e4235972219fc5c7423184f60a2411a823121450a267fd8233200909ee84b90b1047e3ff213ad1f721d906c613a84cd0d0e06c213acd8b091a34c2130c1f30bcd097e0c1800e84b314ec28a41cd856e34140e6418b83160afa0f4c19f1ebd062e680828e82b7187c5cb8a0f0d160c440ad8bbf0a82041c33a866d00260b445de8ac117162edc5b38525058a062c5ba802709ee2eec5bf810b04de0074344418b8c3e2e5c345815b177e2b040838bbd141e0b445b385f10dbe1c2404a826103d21e245dd415b9776193c30f8b9706221a2c5078259177a0d7425681bb01d2169c5bf8b7506f2172c1348ac102ae0d3c0c58b67012a47340f487050e1615bc5c584dd06fa056a0c5c1bb16fe1a2c30f8b9701ba1804140818b167a2eb40808b8a84b319fc5dd425786ae0d5405d415b8fba1c340ad82e284a30d241388042849b0d5c0214247892a3ee2121c557230d00361f7800c845f0f9c006421188aa0032103c461001907e61f2800c83eb0fa400641f3899e00320f7c4c7001907ae1f0800c83cf0f7c00641d187ba00320e4c3db0019071e1ec800c83870f5c00641bf879600320dec3c90019045e3d28116818307e453d405b80b60302001c43f000506ee35c800283730be40f941b7898a14120d8c48d1b0d069e05181070011042600683bf0211068e0a78a4b0d1a29620cfc3e30019023e0478288831f48340f2418789aa00320bfc62308e905de4a68493092242d20b8d0a9129a12548ac4167894a088a03fc07f0019036636b869681af035c0b340518ebe036402884fa81b3036406d80d5180d036606c814702e1036678c80d91dc9035e06b8406822f045c60c4171996e1dda03ec07d031d05ae2e285710b3a1fd2069cf111e32034c77e403180c600c20b3c407105a04ec09f8f1282431d740a4813d2159023e04781491c850096012800c8203148c0d340f988a6003206bc139028204f478d40b382ce2c2a057c00d07aa091a047cf8102823cba030cf93086a3de202fc0fd01fe2f92028c0db01aa3f5a012c31d25663d641ef916880430ecc00640158942139c24f4013837a0962006c00d0042004c68c84f500420612009c021001a017c010800d1a1e02bc68884c9002603fc3208529002a01445c9854314de1ae4030884f033e042c0c587e317ee180404a866508323eba00ac021001a02bc68880511726004c687851f14de1904261855d011e00540cf818b069e1a243f18e4f17ee009430086df012a0e1c1cb866522ce1c242d383270ba6372462740af811e008400680511726190426c83b900c1023e006802100bf345c33f8d1480a3017c010c08f0306008402886cd015e014401080130a9a366413d81bb031630147278be0815f01440108013030e00840098e5d1c9e350a028c0510d72023a028c0af0042004c02880b308ce19fc6a040b3815e004c010805108ce351454083830be2100c1408c0480a3008404780131512350c70c80ff077a06c41898d991816024469e80511aae19d430a81631a9218b405940518042004c70c8317077a302c0df8c6500a2354a057c021002602bc5d48467174502ce2de8218815f00840098ba301fe0ef45b1818b174236645054021811e02bc059818316fa023c35c80208167023c01085291176023c0108107015e1b643728cb11af6029c0f78caa8043023c05786d90dca02cc24780210202023c36c86e50166123c01086dd0eea060c5d480d7022a2d8c27b8b7101f22e9a08ac30d050206bc70040f980260d5c36f87090b5a473404a8a0a81af004c30080d6816702cc07c80088203060c5be40f99356045404740b3811e02bc36f876b0db21b9400484d9135602cc012884306e648ec08c8d57151632c40b884e9016a319c1dc81bf1a7e35543d282b8816718ac059824f03a603e2059c9ab011e02bc36c86e5020232c2057c6d90dca023c05780b302420024010c619014e0082090c08f03061b743ba80b3175202bc5d282b117450086012841b0041035e0a98ba28167023c1ae800d01660052057c0d7004a023c00986dd0e3e13644d5829f0c020374057811583062e9c5d5867f175102be04786dd0e3e004c14f860101ba480c1a782f7050e1b6439186e50d4e055c08c83730f62210c3ef82d5064605c430a8c67036e) (ReplayFast.packedGroup 6 0x186c6bd4053801e037400a86c30216024c001402b801e106c291802b01ee033402981050cfe14f426c862b14b2192c6d086130db207f40bf40f7953e03be33f8a9c80a705340664015829e003c001835903060c340dd8015083602c402a81050056014c54e814d156501561ac80b106fa074c157405386fa0d6433f85ab06ae09741458523153e119c37187db0cbe18048dc82bd0342014c02a87b3146100560dd800f0306053c0068a6314d6281c23386d90cfe1de453686750026185408284fd0a720902006c14f04be005400680030a46056c54f867f153a210c0dd86e70e42294200ac00f0306005200cc43b086e0062066ca5b08fe2aca015ca190cfe285a00ac00d002a06ec27b80cd061a0d64001814f00560a040d7827d0a9503365238a0304b22912015c02b010a280412c8a2e805702145184015801a000c291802b002a03343028a17030e04641fe40cd8202000a015c10b0056003c00180dd01270efc0c380210c8641ca00aca0514b2096452d400d8006003c083800d002a024c12f8a17140a3e541688a0081270054007818302b50056009810506e6003400185231baa0c6c37386db0ace0b4450e400d8026041400786750c2a041c33783910006060c0068295142e0dcc0b1400d8706003c201814f061a060c1ac8013020a19d430a800d02b6119c36f870905a2009c1048a00801b0d5c326811d0532055c1b985390c32379437386eb0dd203d407d80f70db61f4c0ca87610e4e1a8c139811f0126180415f8285179a0b7c0888143093a00542398063019a1efc94780f90019000e0078003141a048c53889f301de2a540838a930836004c530810506e6144c54640ef81de293c0dd83191525048e0a780ef149e06ec13640ef84762984143836f1526003c07780dd0c022a3417b812313e508ee1b78a9301de2a340078107152a000c50689f3029a393c08286d903fa085a077c14f14e203bc3438a9481df000c5068a7106de2a4c133800f0836004c530810501de2f6411d8a3a86df000c506800f06322a5420d801314c2041429c87f113e50c6633f814e84cf29c417d836e8007003c0c18a7100062a540dcc687029d000e007838f029e000c512831904d9000e0a7838f0372293c001826c81df053c13380ef06df06ec527426d8d1a2a4a0dcc9f304da003c0dc841b14c10dae94592a881372a4c4fe809b145d08061008ee886471a34685414d8992147c07f846f0a6e046c05386e70dd21dcc36986a3090e05340e4849a82ef01347a7417182ee05c218ec31d06450d9e7df8feb02823f6a1b2c207042205ba1b1c18301b214ec03f89c2865310cc6ad429b8bbe0cea129c329064a094c21d829a86c345ac8bd822f1eb90c5e18b8f8486ab44f48b5917303c20d5219fc33f1e890cee19d914286bf05f40148137096a45ac8b9835583923d721a8d1c5236e071c8d0434da28e454c0e391608697466c88c91b1204639248984347a2aa45240e39162868b0adc91f4343a27244ec0e3913e85a70a6c41941c185a607021a0c34123223da40f5918486830d0411781c9234d0d067ba81c71f010c8e1919192867f44a40e4912a862f0c5c8ca4205840a3bb2155c2ab22a10cee7a681c9229d0cb68e481c723750c8e8d481c91f05054608e815086430c742f585dd229207e47a9431d863a070c0f38f6c863b46240fc8f78838315ac2c881c10f950c5e0e481f923550c4e32485d686170d2c19d82fb0d1a1092146c67f0849086e215828d04350c162788b9e8607072486642758a4e09d433e800507aa15ca09bc137235a3e1c0e4919685cf46748c581eb1edd0b86170917c85cb0b947bc8f8b038e3db2172c2e5233607ac8c442e5845e07248d842e383f207d48cd42e19ec207e48b7402982fa00a401b8f68826f04dc8c681e71ee104de0fc81368177188405d85af0dd90b6e1a4834701750b5e5a480fd05ab330407f8b0885973fa48c980210751017e02f80ba85730c9491542b386060a2c0ec81d31a061d62157c62b075505460f9807f02a10ab61ad80b085573d3c0e49144853f07ac0e38f4885370c94889429380fe0352147c6610b1e125424890cc847b0a3c11e8495092e407a11ec23d20010a46150907e851f40848128493200d095608c815a84272c840108b1e83df158406ac18700423daa065c0cb019e09744e380cb03d603547cc40cb84ba271c0d480cb1e0a071c78141a99de23bcc0e38ef6834b3dcc0e18f7e832346648d781c91f1104de7be81c31f0d00e601c803d0945030604b80c1192619fc0b740ab9fda071c7f0405b9efe3e440e38f72809b01340558137086e06441ea84ab000a10d402d8eff1ea63cfc11f8255250606947a481ef004215d420b8c6a80b710d41ea8005095610dc1179283202a45248a3911f0b2a176c02d4191809a04dc21b80ab01ca10d4109822f086a10dc24781910c7e19141478417077e45248a3914d22961654338858103510a3e03f800e8427084c7a48749077e0a2610c8158842719147aa847d03aa06920d4c589042506967a98eff04aa3cfc11f86570c8a40246e68c78826f04dc0268409026e056429e903b077d04de09b81f5033e3d2209bcf4d045e450a055c04d026e18fc0d28f4d1eae067c7a481a9083a11041f880aa834b11041f881f5045e457c8a1841d051202ae1478159034a))) (q (q (ReplayFast.packedGroup 6 0x41742f6907e80ef41442f6906280e30a6408182d680af131431e87870c8608240ca827b030608d4004805700e20d64700840303660774197833303160afc02e928b1a020f5428885a10b3a0a6a038ccc116122e0c0a68cd480af09ec0c1924d094a4a0c3dd8e01056e296410387f2802308d400481830c7a1e1c155827b05320a8c152810b002212940be85ed2079004613d823500220774883904102fa070c821401184f6060c11a80af00220aec03b84f300e21fcc169863d00561e1c02b828a857708d4004813f0c7a1e1c15585ed056b41c478c81c920ed0aae5ad8d931afa05345e3418b9b96062a13bcf5d0f163e02048c11b0121095630b8cdb0d0633e2050c0a11e5504fe09f833a84930774160413f827e070c0fc8f4a827f3d240f39140800304fc0008203863a333c1448001027e0efc18e41f584320efa09fc219000209ec1df82e481572c2c3438afa80c309dc0a7400183ea10b421a820302e6092400082551b7a0ca479983c700c204fc1d881eb04f63e2c0c381411ec218fc05586711afe36042f1868d1ea20e74695424980fe04fc0fa83b103d6000c010814f040610d4216800104aa09241268277801a27fc33f89fc849310d4124814e84ab08b434c92310575092653986870d1a2a7c54e82412411080e10581f5827e07d41018f83033e08247c54203827e07d411781f9041246f20fac1f507aa0c14396820325161c0a101c649060907d611a830483d706b410c9012827f04fc10c81eb051504fe22083bf040607d4000807f04f6466c09f81f3219209dc0824203877e07d48c982e30e5a432409e864905c107d67b683bf03d7333c144418d83ae07740f190771fee413482b817d20c6164c2bf86fd2446493483881c7006e41f425a864320fd03be06d85c680c716341e7405b80b60efc0a2405b80b603bc8df81f90641016e02d83bf00c503be02d84350d3201fc0a7843700063b4476991c9077e467c0108a9f0b9628f41248a63031a0ca40e880ee831b43842008254828b3e447b9819f1f1202ae7c8805b01563cd40a08f6502760ad479040ab9b82370c105832880c707cc03f81f5045e04fc08291991d623abc13b90ca80b7018c055814503d60efc02d41459efe0514117907b0782463a055c18d03c602ac0e391790282051c86990f720f502ae8b88141028e432c87b907480c746d41968f9103c206340eb81dd22ca467c89a911b0386018c2c991bf01561bc43cd857f0ad2409421d82aa8157080c03c80ab03ee21d2196d1b503920c861df919e834b4abc0cb90fe832306440d281f903ce463a18dc09302dd0af615e80ce8633138c2f1875e853f19a414f429d853a17a42f18350831f066c34c404789764a54680928b008e063a173c18708d50af62f182af855e0b9c0e382bc861b00845c44305845a085a14dc321062e0c74190829a805317cc12e81d903be0d540be83af005227140be42df841e053a14fc5c703ba07842a5424384860a7c248849321950a7e2f290c2801f0d040078341053e3dac0e18f76857b07247c642afa3660b9c1178f7a85570cb48d2429f8682079c0fc9186835715f40d542918f2e0a42049c29f01250a5e82f81c720c10a5614b8c7704ca0a5214fc68d0cfe348a0f4c361053e07e40f4429f9eb207d48b6429d868e176c1a642959a4e00840b7415986c60562145c41302b109d613a815883df07bc0ac42878f5a0562142d16702b1069e0d38158816f02dc0ac4129825205620b9c17302b1015e02b815884fb213c0ac4197832e0562139c67d02b109b641d815884cf15cc0ac42618c76056206ec0dd02b1097e20b815884b30ee40ac424d895a0562122d18302b1090633d8158820f041c0ac423b8a7a056211ac4d902b108b629f81588437150c0ac41838306056210cc46902b1085e2b181588417157c0ac42098aba05620fec55b02b107462948158835b149c0ac41a1859a1c3a0cac55902b1055e0ac8573082e13642e64123885a4a2208fc4350459044625f836d014607cc13081c9048503ee10d830480570d94015800281b748740ac40cf8556033c14f914081a3048485240cf85560a7c1178f4a8187189412240a183863cb2048c11d046a16e2024c049019e034482b40499fee036c7f9404394e601fc02480431a3501260c2865910760124539807f0cde081c13781f70cb20a0c23480571e9a027410c404994e6061403f820704de07dc32c883b08d2030c1418b211e9a025420f8fd0808709bc5908353008500fe6938a7300fe19640af820701f6149c234883b01422c8414b8d290202024433e921d009200fc6d98f1902520cac4b5830f0c1e3d743f984a7028e3e02080c6d104e503ee68d80fb052e040469481bb16420a741958c9f069e022a080c297049a2c8207dc6590e0234ac0cb80f78cfe34a2073c46f099220e2066c1ad04ca09c464540939a421a1c6b840538ce2045a015c0f906ca053a00ac0212339003e0fa81d1033e3d9a006c14f001a000c00a802b14c6292423f8a6b06ba03a40078a35010a065c50f402b802a1b0c183800f0836053c0018523030600ac06e860100a6041404980cd153e039c52840cd899205343f18a5a8127056c1058a0480a7003c001814f002a0c1c361818300560374085841b042e044c029809302b5014e00a86c30006148c0298a9f14a2) (ReplayFast.packedGroup 6 0x1ec0a7804f21fe008c0378057001a27f2037c07b009e0f34116814f00de00340c4867f13fd01be03d804f004643fc0a7805781720014009856d015a1a64051813109fa18fc0f980d10bc64372011c07b009e171c87f8005029e077c0ec828100460e94009856d015a1a6419780a3026213f431b859903e60dd485e90df0546068a027c057029e000c00085ab00e229ec02786ff000a02e409a8485019a063c21a80ce80af013c00086ff000a077c14080b9090a0e94009856d031e066c1c78131086a0442027c0010dfe473c3a4822704460e9414080b88097026c025820f012a2d02025c09b041e305a022cd811afe1a34695404186d213ba01ec7ef13dd00e601c803d0c123f8a01ec491048d00e67e08fed09263f9201ac00504f900ce12c80058c920012008c16500ae1a34195400584f600440198005046a07ac01a8039059e49d413681848073004401981eb046a00d4262859b01b618f4321800523ee013c10e85bd07e208e40c28129033a36ac136852a806b0fcc116842f04cd004613d8010804b16e467d811917810046008823507aa0094883802b25161fca014c245255e027a012c72d002300cc002802904f618f400880a1004a00d40f08039218a429c86585ed03ae0bb484d82cd19bd00e6019802904f600440128035014218f400281d700560bb486c81a1213d00d6050839303c242ac85481c3214d009685d90b9038642da008c005046a00d40088025014618f4019811b023a00f40ad802d01ce2b2455c856d0d062b2a012c0110c7a00a40198041007a00942c1810a8023001411a80a3023604740088025061a056a012c03304f618f40128643043600e412284d3013d00960128191027a125c0158f74807336ac08e864304f607741b5802b049205f40228c97051a3262008c11b006a18f4321827b005200cc1768691050a00e42c1810b03ae004201cc23502b6008401c403d807a125c8b4813920dd00f68b8813920e900460088190806b001411a80a3006600a413d8643007a01bc31e8005046a0474025803503a219a4016802b0d221c3c17a406f8066001407a813906560c4c0ee80248097047410d84c30096160c1c382ed0216060403781d7015d012e3878cdb19b23384586846f0a3620ba01ac02506d600d201ec63d0c8600a400284c30082046c3e4815b15761a4407f8285007a2e72020c005046a028a01ec11b02b62aec5ca846f0a3a119c0108e5a807304ac5d9856d0d062ed201ad06320be070c830402d8376042a014c27b006a18f43218235005a04c42b682b7000a00a4075929124ce165c05e4029806609ec01a84c50c8604dc0128235005a0adc0988209032a044c0028039008200a401e804b02d6027a01ec5c700020bfc32e82fb08c500a601980390c7a06443218137004a15b41638005046a07dc12280fb0362022429c858502ea1b9c3b9803d072604fc185802b005100f6012803d012603e415a835f02fa0a8417e40418066190c012856d000a08d40da81d9048a04fc07d81b101120e4c29c858502ea1b9c3b9803d0bd206cc87f8202807b109469982b11a4d00e631e864306260c040e782b8806b08d41a2802d841209ec019823502f205ec01a923f0e6e1e8c1b5803d005a0104321863d03ae0784174802b064e00e40c68045050a0a7c03b82cb0419010601a923f007a0dac1894035800a08d40bc827b0c8618f46d58035247a01040858133017b06ec15987e7017100d6019863d0322190c09b85f3004a001411a80a3006a0a6418980bd028600ac7ba8f69037e4a3c3dc879b039e37ec19f40bd806602f201ac0330c7a064432181370be600940028035017b00ac15a4035841a050c152832b0d860e4c108813f1ed2076401a8483055205f2019c033077d01161488e4080674a0c02280331b5609b40ab9275051100ce0028184800f046c07d4005800e00cc0a6827b046a18f42e683d50f0e0012003c033029a060c13d8235000e190c31e80dd0f0e064400480110142135c04840a1814243141818f2e814302840f381f92185004601287f3017a00440a180a0817b04f405e4007800e00cc0a6818304f608d425286430c7a1eec18980dd0f0e1fcc004818b00221e9c0484011a062079c78540078066053413d82350c7a1e1c00385cd07aa001694587f300560014941827304be07ac682882724e9001e11a864301ba002431e8033029a060c13d8011000e04fc0c88025026e197410181cd04c204543f985ed029e01fc05e80a0822b0374085928b09ee04549328274839b037401585c70fe6045408541b38bda178c18b4007832a060c94183bf04c20114003828907e6110c41391f6817b125c09c8f16806707841b5803303ba0eb2019c235220e0dac05e814d030609ec321863d249a077406e8787001202440d981cd21ae40cc862817d21b217cc2418032839b062c0e1902e836743340c59030817b0df40a681e103ae02f20c5c165040e1b0a0a6c235029a060c1a2414d846a060c15b8131247a190c4bd8235030605340988d5b056e48f40c5802b00e609ec0128643036a03740be85c705220bfc000418b8306053411a813100e608d40e680da829b08d415b928280ef059402b85ad00bd01c60a7800d000616ac4fe405780e20b52008c27b030608d400486430c7a1e1c15580570532042c03880770022)) (q (ReplayFast.packedGroup 6 0x3e0400f802703e601fc1df8f6b01aa0a5412a8135008901260ef830f0622078c31f80050476017405b8185006a05e408580110091017632281e30622076c0ef807f000a013402e80130066007c01381ef008a24d413880f680bb004c3a4820b0102059c33280010bd2018c2e7400d862218fc0a7805d000a08b412c800d030a00d416e80b880bb0c440f18005009a017405181f304b217a42f18001034a3e3202ec30f0622078c009803302161b0c0158f19003e02e2026c1df03b605da01bc39f06ba100c01781f5041607f40e58005030607740038013006e234c309864b0c5619dc1cf835b013a0d742018005054e00e610c80ef004e00e40a7842502ca083c17882e71f5d00e62f4803101e500de002842d095e0572003d107000d00be19a84e0804b1a3413f401b9052054a003c259004a078400381e303ae07741a2802b0e6e006c032864b045a00bc306824d0a8e0172017c00900d607cc121823702e200e411e80ef0496132c1a58405005d006e1a2837f1066006c0048253051d00960f181e1000e013401281d703ba18dc06e80691c0207cc01b809d04b200ac2e384cb01da0a7403c837f1066385c12992a9237a01dc83e4079845a18d491c84e4806f001c0f181dd03c201346f8835b104e0b4410f927504ce1cda012c1d703c607841a283150162001e1a281d703ba078c05181f3004a15b41768315006e18dc1428006806f0b1c17690cf218e42f484990a10c6e00dc9168e6521bd009605181f303ae07740f181e10262009486790c7215a424c85081c3037a00dc2c390d501061bf49118da324ba01e486d8fbd03ee106443a4083896e15fc1158744804b028c0f987c9004a020c1a19151228a44842c382fb006e06aa043d0cf1e6207248634025823604745c2802504e213f2034c0a301ba0022031c06303fe0812031c20101c901661ae824d020e03a493a4027807601641ce80050076012c0c1806300b2000c12e81e10502009c1b2800102b2023c1c482c50f0d018e01d80590502171a02cc00300b200ec1b2804b03ba075c0c1873700d6171c2228c1700d21e1c3018063058a18dc009812b1ba501ae1ad854a80d305bc60c867f182d018e0b7826f026a0b44377405982de012c001802b00fe3d342f685e90bc63e0c87f8f8480930124069404b809600ee18d8013034e15b40b7800300b21a3458f8cd906ae047403f81f100750166690856d19e605bc0018b410692004c0d382f901be1cfc36981508097018c025816f00b219fc0c18bb480c7012c0b78003089e018c6b88b410a7601fc28b8c7109ee1ad465d8cf301fa0bdc04340638006012c0b7844f0cfe2d0c0318cbd1cba1b7c364806919ea01fc183800300d60ab4413825d101631ca035cb430006045c60c826f020101a600182f7023201fc6cb4063800605bc22780630a72002403f805519ea13dc639826901c1018e5a1800300c6093c6b084670db21b943b7802680c733d428a8d60809709ec0b78003089e492c3c3856d002618540d3804b03060b1409580630a720b441888069059210ec01380b50a2e3ffc0a4900280d3095c00981a70a7215b4034810f00d61fc4676406b8152171c03e82ff1f7d01a6588831f15fd018e2b6801302561e1c162816f05a2171c05486d7018e3efa025c04b00b3060c5d9404b8ada33cc00981a70f0e18541b981631abd00ee68d868d1abd00c6025867f022d007600e80d700620f040f4803b00fe003201dc01d01ae00c41e081e90416061c0f98f291eb2071c7ad84350076028c08280291ab100ee0f484371e02016421a8f63085a369c6d284af002605143388d7f0382178c7a081d31e8d00c600e80d704321eec0f4401da49a061c018819f038e00ec07a813b217642e40eb843703c210d408f8231003a43042f18c76807700c40cf803b00d6107c95490631f4e10d40eb843703c241a48258ff500c6007201dc36b052d00c60f990b70276417c01d92a9212201ac034901b22d2448c0f08593068600c42bf407b830604c2037c37d2021013619886b28053013421b844100de074c014406f87f610b411683f104160ca428880d700de02a410789c71dde0504773406f904e01cc8f781e5035e1c62026c3fb00ae014c0c1835b104e0e7c198837d04420abc06782bd00de013410f80cb012e073c3c68ac716322bd408c82331e4901be1168e1f0eda113404680d680af0a04029c3fb0152083c026cef71dde06a40a383c11dc900a61fd84370502009c054820f1dd63b8c11f8efa80470994646401f83be00a2006c00d0045005600283bf0ce20aba006c1bb03a200140cb8015001a0cf412680dd13fe27d4361810b255e18dc0c38224802b065c0e881bb0ca601ec0018005002a0a0c0ef81d3026a007c21b8435085a05cc2e2859f04b60c94199838b070a19a41df83290c02035c07a804d02b629cc54f8a5103f6298a026c187004245b409e90c6803f04d400281bb00060efc00f86370c1a016c10a82af0ce229f452d8a9f05f6061c010916c803f08b404f81ed107d00560cb807b000a053c00a8435255e00042f48108802b01ec0148197000a07443298003029e0c641e082bd07e20ca402685e3003e061c00a404d80f6048489c822f227d00a60cb81d1000a075431f864503b6016c33480290152094c1208155009a458c0298fd28047) (ReplayFast.packedGroup 6 0x18009000a0964003800b03760034023800102de1a1c6b08cbd030e0bec0819065021a3d7a000c00504b202a40028009000e002c0dd8259077e00f400680011fbe3f6401082fb0326330a000c00900160114000803d008e113c0f98187014602fc01682db005e1b1436480190db61d041dd803700822c4a005c0070012001412c80010b8e009c00f83bf007600840c3887523363f7c1c480330d0e1a0c6174007801200040098135006a0a0c00080130146001412c83bf03e6011c27a80071e9d00260028259077e000400580a303e6011c05480091fbe3bdc109836b00223ebc27a80ff001d004600280068017002c017400f97f634ac0218d268017001412c800102be02a4004800504b2004c00083bf001e002c00f400f801a000400281d10ca606ec022810b06563ebc7d4804d038e10cc7d54003800a09640008003005e13d41df803f032e002e0c38027002a00ec01087371fbd000e017800504b2003c00d84f5001a0004002800302de1fe40148687197a2d0c00b8d608007011c01580110016169c00e81650d0e000c059401d8216008c01880250d0e02ac00e8b4a804b109400e8b468047011c085802b00460e4c78987371f4d008e023802d0d8a1b2436d87670e8200dc205850100420b645804011804a008c0088031069200e200dc4f50002003c02580a3000a09640dd8027004a008c01b83490db61cf4020804904c6180400d801e8097001412c81bb004e000400986bd004a00dc1a486db0e7a008c020804980921a1c19140499a0e1a0c684402380461a0c066400f800a057c12c8001071604d400780490376009401880370dbe1b240158047005a097411485d5036d01260cb8049001e100409a80c50002009401885450002028c002825909b604cc35680a5003e00442648fae8093003c2008113026a00044e88125008e0124012803700061b7421286d305f603f40a54049848a17e4297400f8802001412c8001004e01240dd800f0a5e0bcc0514035805200d4076400384a2000a00ac0150005011e03f8002807b083c00140398116000a01bc7cf000500d61358002806702640014031812e000a016c0e3000500a613880028047000c138802280070004016866f005202e40dd8a4b13de03f45398033000a000c0c3802102160efc839402d8052000453e803108ae00b2018c001005229cc4f78a7b002604142b68a5d09ea282429c8514805f00040c2402d800200a451089ef005200cc001814f010a04d451b4029805a053c0148687153d00a60198029037600b452882fb0006053c2b68a6306d200bc513845913e900be22b8028805b06e40148033000600140dd800d077e00840c3916d05f20bec52d856d149100a60a7868d153a08b41c8814f00521a3405c866d002629ac0b481048053053c34689fc803b061c17d9064802b0304012400f83a209e2005c1d11b3d002619b803d00050006188800b001e0dac085928b0f760d640c18001242a0014419801500120f540f98087074e024200ac001242a0014009801504b200ac0138061011e01fc21a8028802b004c0009215000a011c1408259000a009c0298060801f002c0028001001e005403d8013003a00cc015802700c201fc13b8029086a015a00ec005001e000400a8183241e4a0c03d8013001600bc3af801d041600b403a806d04b200143b680cb00c100b61168005025a1b1c38d8122803b08b4000800500f6004c0c18217035a1db40288060802b019c0c18c60801f08b400580050306035c0f0924d03ba0a9c1d680070026005410b81ad004e1cdc030806b041e003c0264015845a001406b81e103ba0eb4005924d0306001c0bf861300260a9c01b832504b21cdc2a58038801708b40008005049a060c01a802d0102002c098800701ad002e11680dd0c6e00b430681bb06ba00140838183049a074432980010016065c17592af0d8e20cc00a80d70ca20f4c0964015815207840eb867700ca0a9c007804d00fa045c112801d030e050417b8231188d003e02f86c304de0592000c001001e18ac0f081d700dd0006002800f0c56015408580730c9615b400a81c503a62cf430992a5250e000412c84e3071219c402d4015845a0014007862b00aa042c06b84c50c96123c1be82c70722030c17486130672196c0e8803500160164194805b002a15ac2878694801f001412c800f00e602a2007c0730306003c2b68005009603d401680090b8e00c41b38071071202ec06c80a70dce1b6c6cc8026809708b40c1800f0ada001406b804b049a00d41778006809b3e9c7cf81411f5d012e00485c7006203cc06c811b1f7a3e7c0a38fb68063009c01882de801f001412c8d5b068a003c143804d00e601642e3804b009e014e03f8052801f08b4036812f01e205840028259056e356c1a283c3001e10c410584c50a210136116800504b2013415b856d1ab60d1422684e307ee0f0c0cc805b0ce201cc2e2824d07120b92026c2b7247901260b78135091e1004062804902661ab40528003091e00340f987a30192009c34381bb0d3d0126200800302de04d4093800d03e601fc013868703762d0c65e82fb01fa05b2022c22d006900962bd8025058500ee05c803b0526007e02289350d0e03da006c00d06120c440f1863f000a012405182590056016c03f81f3009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29043 : (runProg 6 (evenMask 217) (s29043,get4 s29043 0) p29043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h78 h80 h84 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u115 := (R u124 (R u116 (R u84 Z2663 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2669 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2672 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2674 84) 116) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29043 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3999 u72 72),Z7059,(R u1 Z8 1)⟩,⟨Z1111,(R Z4769 u72 72),Z1111,Z1111⟩,⟨Z1937,Z5462,Z1937,Z1937⟩,⟨Z2946,Z6177,Z2946,Z2946⟩⟩,⟨⟨(R Z164 u20 20),(R Z4184 u78 78),Z7274,(R Z164 u20 20)⟩,⟨(R u84 Z1238 84),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2152,Z5575,Z2152,Z2152⟩,⟨(R u64 Z3267 64),Z6494,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4432 u100 100),Z7515,(R u12 Z473 12)⟩,⟨(R u84 Z1441 84),(R (R Z5120 u78 78) u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),(R Z5698 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3505,Z6737,Z3505,Z3505⟩⟩,⟨⟨Z776,(R Z4594 u106 106),Z7714,Z776⟩,⟨(R u93 Z1582 93),(R Z5243 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),(R Z5852 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3724,Z6856,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4028 u72 72),Z7143,(R u65 Z34 65)⟩,⟨Z1143,(R Z4802 u72 72),Z1143,Z1143⟩,⟨Z1971,Z5494,Z1971,Z1971⟩,⟨(R u124 Z3026 124),Z6222,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z292,(R Z4226 u106 106),Z7325,Z292⟩,⟨Z1321,(R Z4889 u72 72),Z1321,Z1321⟩,⟨Z2214,Z5602,Z2214,Z2214⟩,⟨Z3327,Z6540,Z3327,Z3327⟩⟩,⟨⟨Z531,Z4480,Z7571,Z531⟩,⟨(R u29 Z1477 29),(R (R Z5141 u78 78) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z5723,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3569,Z6762,Z3569,Z3569⟩⟩,⟨⟨Z883,(R (R Z4658 u106 106) u120 120),Z7759,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5268 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2719 113),Z5982,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3809,Z6903,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4131 u78 78),Z7205,(R u65 Z66 65)⟩,⟨Z1169,(R Z4821 u72 72),Z1169,Z1169⟩,⟨(R u103 Z2022 103),Z5520,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3088 124),Z6366,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4327,Z7349,(R u103 Z341 103)⟩,⟨Z1357,(R (R Z5066 u78 78) u106 106),Z1357,Z1357⟩,⟨Z2240,(R Z5636 u106 106),Z2240,Z2240⟩,⟨Z3385,Z6590,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z575 12),Z4518,Z7643,(R u12 Z575 12)⟩,⟨(R u93 Z1499 93),(R Z5163 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z5770 u100 100) u106 106) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3617,Z6807,Z3617,Z3617⟩⟩,⟨⟨(R Z960 u20 20),Z4691,Z7808,(R Z960 u20 20)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5299 u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2781 u114 114) u120 120),Z6022,(R (R Z2781 u114 114) u120 120),(R (R Z2781 u114 114) u120 120)⟩,⟨Z3852,Z6930,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4156 u78 78),Z7239,(R u1 Z103 1)⟩,⟨Z1204,(R Z4840 u72 72),Z1204,Z1204⟩,⟨Z2049,(R Z5546 u100 100),Z2049,Z2049⟩,⟨Z3201,Z6416,Z3201,Z3201⟩⟩,⟨⟨(R Z378 u16 16),Z4370,Z7381,(R Z378 u16 16)⟩,⟨Z1394,(R Z5100 u78 78),Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z5661,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3456,Z6684,Z3456,Z3456⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4552,Z7668,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),Z5208,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2479 80),(R Z5801 u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3656,Z6834,Z3656,Z3656⟩⟩,⟨⟨(R u116 (R u84 Z1034 84) 116),Z4730,(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨Z1827,(R Z5433 u100 100),Z1827,Z1827⟩,⟨(R u64 Z2848 64),Z6086,(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z3882,Z6999,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4007 u72 72),Z7082,(R u65 Z21 65)⟩,⟨Z1117,(R Z4773 u72 72),Z1117,Z1117⟩,⟨Z1946,(R (R Z5469 u100 100) u120 120),Z1946,Z1946⟩,⟨(R Z2968 u60 60),Z6184,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4194,Z7307,(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),(R (R Z4866 u72 72) u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2159,Z5580,Z2159,Z2159⟩,⟨(R u64 Z3274 64),Z6506,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4447,Z7531,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5125 u78 78),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2323 109),(R Z5704 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3531,Z6741,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4600,Z7736,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1592 93),Z5249,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),(R Z5859 u120 120),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3738,Z6861,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4034 u72 72) u120 120),Z7175,(R u1 Z38 1)⟩,⟨Z1147,(R Z4807 u72 72),Z1147,Z1147⟩,⟨Z1975,(R Z5499 u120 120),Z1975,Z1975⟩,⟨(R u124 Z3032 124),Z6250,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4234,Z7334,(R (R Z297 u72 72) u78 78)⟩,⟨Z1327,(R (R Z4894 u72 72) u120 120),Z1327,Z1327⟩,⟨Z2220,(R (R Z5610 u100 100) u106 106),Z2220,Z2220⟩,⟨Z3341,Z6550,Z3341,Z3341⟩⟩,⟨⟨Z556,Z4491,Z7589,Z556⟩,⟨(R u93 Z1486 93),(R Z5147 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R Z5736 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3578,Z6768,Z3578,Z3578⟩⟩,⟨⟨(R Z906 u20 20),(R Z4667 u106 106),Z7771,(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5275 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2747,Z5990,Z2747,Z2747⟩,⟨Z3816,Z6907,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4136 u78 78),Z7210,(R u65 Z70 65)⟩,⟨Z1175,(R Z4826 u72 72),Z1175,Z1175⟩,⟨(R u103 Z2027 103),Z5526,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 (R u116 Z3098 116) 124),Z6374,(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨Z354,Z4334,Z7357,Z354⟩,⟨Z1362,(R Z5071 u78 78),Z1362,Z1362⟩,⟨(R u12 Z2246 12),Z5642,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3395,Z6618,Z3395,Z3395⟩⟩,⟨⟨(R u12 Z585 12),Z4530,Z7648,(R u12 Z585 12)⟩,⟨(R u29 Z1503 29),(R (R Z5176 u78 78) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R Z5777 u100 100),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3633,Z6819,Z3633,Z3633⟩⟩,⟨⟨(R Z988 u115 115),(R Z4695 u120 120),Z7828,(R Z988 u115 115)⟩,⟨Z1773,(R Z5309 u120 120),Z1773,Z1773⟩,⟨Z2787,Z6035,Z2787,Z2787⟩,⟨Z3856,Z6951,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4166 u78 78),Z7244,(R u65 Z117 65)⟩,⟨Z1211,(R (R Z4845 u72 72) u120 120),Z1211,Z1211⟩,⟨(R u103 Z2058 103),(R Z5552 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z3207 u128 128),Z6450,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z429,Z4399,Z7491,Z429⟩,⟨Z1408,(R Z5104 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R Z5670 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3463,Z6717,Z3463,Z3463⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4563 u100 100) u106 106),Z7688,(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z5216,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),(R Z5807 u120 120),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3674,Z6840,Z3674,Z3674⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4753 u72 72) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R Z5439 u120 120),Z1836,Z1836⟩,⟨(R u64 Z2855 64),Z6114,(R u64 Z2855 64),(R u64 Z2855 64)⟩,⟨(R (R Z3978 u72 72) u78 78),Z7011,(R (R Z3978 u72 72) u78 78),(R (R Z3978 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4012 u72 72) u100 100),Z7087,(R u65 Z25 65)⟩,⟨Z1121,(R Z4778 u72 72),Z1121,Z1121⟩,⟨Z1956,Z5475,Z1956,Z1956⟩,⟨(R u124 Z2985 124),Z6191,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z247,Z4206,Z7312,Z247⟩,⟨(R u93 Z1292 93),(R (R Z4872 u72 72) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2197,(R Z5588 u100 100),Z2197,Z2197⟩,⟨(R u64 Z3284 64),Z6518,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4456 u120 120),Z7541,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5129 u78 78),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2328 109),(R Z5711 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3542,Z6752,Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4615,Z7741,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5257,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z5868,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3759,Z6867,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4043 u72 72),Z7179,(R u1 Z42 1)⟩,⟨Z1154,(R Z4812 u72 72),Z1154,Z1154⟩,⟨(R u103 Z2007 103),(R Z5505 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3041,Z6274,Z3041,Z3041⟩⟩,⟨⟨Z303,Z4246,Z7339,Z303⟩,⟨Z1341,(R (R Z4900 u72 72) u120 120),Z1341,Z1341⟩,⟨Z2230,(R Z5616 u100 100),Z2230,Z2230⟩,⟨Z3357,Z6564,Z3357,Z3357⟩⟩,⟨⟨(R Z561 u76 76),Z4506,Z7613,(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5152 u78 78) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z5742,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,Z6772,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z921 84),(R Z4672 u106 106),Z7777,(R u84 Z921 84)⟩,⟨Z1712,(R Z5281 u120 120),Z1712,Z1712⟩,⟨Z2752,Z5998,Z2752,Z2752⟩,⟨Z3826,Z6912,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4143 u78 78),Z7227,(R u1 Z89 1)⟩,⟨Z1195,(R (R Z4831 u72 72) u106 106),Z1195,Z1195⟩,⟨Z2041,Z5533,Z2041,Z2041⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6392,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z360,Z4350,Z7366,Z360⟩,⟨Z1375,(R Z5090 u78 78),Z1375,Z1375⟩,⟨Z2253,(R Z5648 u120 120),Z2253,Z2253⟩,⟨Z3433,Z6646,Z3433,Z3433⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4538 u120 120),Z7653,(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5181 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R Z5782 u100 100),Z2435,Z2435⟩,⟨Z3641,Z6824,Z3641,Z3641⟩⟩,⟨⟨(R u84 Z1021 84),Z4703,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1791 u39 39),(R Z5421 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2827 103),Z6055,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3868,Z6974,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4170 u78 78),Z7249,(R u65 Z127 65)⟩,⟨Z1221,(R Z4850 u72 72),Z1221,Z1221⟩,⟨(R u45 Z2090 45),Z5557,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z3216 64),Z6458,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4406 u120 120),Z7501,(R u65 Z447 65)⟩,⟨Z1412,(R Z5109 u78 78),Z1412,Z1412⟩,⟨(R u45 Z2308 45),(R Z5676 u120 120),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3488,Z6721,Z3488,Z3488⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4574 u100 100) u120 120),Z7695,(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5225 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z5816,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3707,Z6845,Z3707,Z3707⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4758 u72 72) u78 78) u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),Z5449,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2893,Z6130,Z2893,Z2893⟩,⟨(R Z3983 u72 72),Z7039,(R Z3983 u72 72),(R Z3983 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4022 u72 72) u106 106),Z7111,(R u65 Z29 65)⟩,⟨Z1133,(R Z4783 u72 72),Z1133,Z1133⟩,⟨Z1966,Z5480,Z1966,Z1966⟩,⟨(R Z3020 u60 60),Z6202,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z263,(R Z4214 u100 100),Z7321,Z263⟩,⟨Z1307,(R (R Z4884 u72 72) u106 106),Z1307,Z1307⟩,⟨Z2210,Z5597,Z2210,Z2210⟩,⟨Z3318,Z6526,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z518 12),Z4468,Z7547,(R u12 Z518 12)⟩,⟨(R u29 Z1472 29),(R (R Z5134 u78 78) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),(R Z5716 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3550,Z6756,Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,Z7746,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1640 80),Z5262,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2705,Z5958,Z2705,Z2705⟩,⟨Z3764,Z6892,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4048 u72 72),Z7185,(R u65 Z62 65)⟩,⟨Z1161,(R (R Z4816 u72 72) u100 100),Z1161,Z1161⟩,⟨(R u103 Z2011 103),Z5515,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z3081 124),Z6356,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z321,Z4314,Z7344,Z321⟩,⟨Z1350,(R Z5061 u78 78),Z1350,Z1350⟩,⟨Z2236,(R Z5621 u120 120),Z2236,Z2236⟩,⟨Z3375,Z6574,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z568 12),Z4512,Z7633,(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R (R Z5158 u78 78) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R (R Z5754 u100 100) u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3613,Z6795,Z3613,Z3613⟩⟩,⟨⟨Z953,(R Z4680 u120 120),Z7789,Z953⟩,⟨Z1735,(R Z5293 u106 106),Z1735,Z1735⟩,⟨Z2768,Z6004,Z2768,Z2768⟩,⟨Z3842,Z6923,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4150 u78 78) u100 100),Z7231,(R u1 Z99 1)⟩,⟨Z1199,(R Z4836 u72 72),Z1199,Z1199⟩,⟨Z2045,Z5541,Z2045,Z2045⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6406,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z369,Z4362,Z7375,Z369⟩,⟨Z1383,(R (R Z5095 u78 78) u106 106),Z1383,Z1383⟩,⟨(R u124 Z2274 124),Z5654,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3451,Z6678,Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4547,Z7658,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R Z5186 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2468 80),(R Z5796 u106 106),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3649,Z6829,Z3649,Z3649⟩⟩,⟨⟨(R u116 (R u84 Z1028 84) 116),(R Z4716 u120 120),(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨Z1820,Z5426,Z1820,Z1820⟩,⟨(R (R Z2835 u115 115) u120 120),Z6066,(R (R Z2835 u115 115) u120 120),(R (R Z2835 u115 115) u120 120)⟩,⟨Z3878,Z6985,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4175 u78 78) u120 120),Z7258,Z139⟩,⟨(R Z1227 u20 20),(R (R Z4855 u72 72) u120 120),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2128 109),(R Z5570 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3260 u128 128),Z6474,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z466,Z4418,Z7505,Z466⟩,⟨(R u12 Z1419 12),(R Z5114 u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2314 109),(R Z5691 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3495,Z6726,Z3495,Z3495⟩⟩,⟨⟨(R u80 Z755 80),(R Z4583 u100 100),Z7703,(R u80 Z755 80)⟩,⟨(R u29 Z1568 29),(R Z5231 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R (R Z5843 u106 106) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3716,Z6851,Z3716,Z3716⟩⟩,⟨⟨Z1096,(R (R Z4763 u72 72) u78 78),Z1096,Z1096⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5455,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2928 113),Z6154,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨(R Z3992 u72 72),Z7054,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4003 u72 72),Z7061,(R u1 Z18 1)⟩,⟨Z1112,(R Z4770 u72 72),Z1112,Z1112⟩,⟨Z1940,(R Z5464 u100 100),Z1940,Z1940⟩,⟨Z2953,Z6178,Z2953,Z2953⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4186 u78 78),Z7276,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4862 u72 72) u100 100),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2156,Z5576,Z2156,Z2156⟩,⟨(R u64 Z3268 64),Z6496,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4434,Z7522,(R u12 Z475 12)⟩,⟨(R u124 Z1443 124),(R Z5121 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),Z5700,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3506,Z6738,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z813 80),(R Z4595 u106 106),Z7725,(R u80 Z813 80)⟩,⟨(R u93 Z1583 93),Z5245,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),(R Z5853 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3733,Z6858,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4030 u72 72),Z7153,Z35⟩,⟨Z1144,(R (R Z4803 u72 72) u100 100),Z1144,Z1144⟩,⟨Z1972,(R Z5495 u120 120),Z1972,Z1972⟩,⟨(R u124 Z3028 124),Z6224,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4227 u106 106),Z7328,(R (R Z294 u72 72) u78 78)⟩,⟨Z1322,(R (R Z4890 u72 72) u120 120),Z1322,Z1322⟩,⟨Z2215,(R Z5604 u120 120),Z2215,Z2215⟩,⟨Z3333,Z6541,Z3333,Z3333⟩⟩,⟨⟨Z550,(R Z4487 u106 106),Z7578,Z550⟩,⟨(R u29 Z1483 29),(R Z5142 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),Z5724,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3572,Z6765,Z3572,Z3572⟩⟩,⟨⟨Z900,(R (R Z4659 u106 106) u120 120),Z7761,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5270 u100 100) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2720 113),Z5984,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3810,Z6904,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4132 u78 78),Z7206,(R u65 Z67 65)⟩,⟨Z1170,(R (R Z4822 u72 72) u120 120),Z1170,Z1170⟩,⟨(R u103 Z2024 103),(R Z5522 u100 100),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 (R u116 Z3092 116) 124),Z6368,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4330 u100 100),Z7353,(R u103 Z344 103)⟩,⟨Z1358,(R Z5067 u78 78),Z1358,Z1358⟩,⟨Z2242,(R Z5637 u106 106),Z2242,Z2242⟩,⟨Z3392,Z6596,Z3392,Z3392⟩⟩,⟨⟨(R u12 Z579 12),Z4519,Z7644,(R u12 Z579 12)⟩,⟨Z1500,(R Z5164 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R (R Z5772 u100 100) u106 106),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3618,Z6809,Z3618,Z3618⟩⟩,⟨⟨Z962,Z4692,Z7810,Z962⟩,⟨(R (R Z1761 u100 100) u114 114),Z5301,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2782 u114 114) u120 120),Z6024,(R (R Z2782 u114 114) u120 120),(R (R Z2782 u114 114) u120 120)⟩,⟨Z3853,Z6946,Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4162 u78 78) u106 106),Z7240,(R u1 Z104 1)⟩,⟨Z1205,(R (R Z4842 u72 72) u106 106),Z1205,Z1205⟩,⟨Z2050,(R (R Z5547 u100 100) u120 120),Z2050,Z2050⟩,⟨Z3203,Z6420,Z3203,Z3203⟩⟩,⟨⟨(R Z379 u16 16),Z4378,Z7390,(R Z379 u16 16)⟩,⟨Z1395,(R Z5101 u78 78),Z1395,Z1395⟩,⟨(R u45 Z2300 45),(R Z5663 u100 100),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3458,Z6713,Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4555 u100 100),Z7669,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5212 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2482 u128 128),(R Z5803 u120 120),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3661,Z6835,Z3661,Z3661⟩⟩,⟨⟨(R u116 (R u84 Z1035 84) 116),Z4731,(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨Z1829,Z5434,Z1829,Z1829⟩,⟨(R u64 Z2849 64),Z6088,(R u64 Z2849 64),(R u64 Z2849 64)⟩,⟨Z3885,Z7002,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4009 u72 72) u100 100),Z7084,(R u65 Z22 65)⟩,⟨Z1118,(R (R Z4774 u72 72) u100 100),Z1118,Z1118⟩,⟨Z1947,(R Z5471 u100 100),Z1947,Z1947⟩,⟨(R Z2970 u60 60),Z6186,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4198,Z7308,(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R (R Z4867 u72 72) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,(R Z5582 u120 120),Z2160,Z2160⟩,⟨(R u64 Z3278 64),Z6513,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4450,Z7532,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u84 Z1450 84),(R Z5126 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2324 109),Z5707,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3533,Z6748,Z3533,Z3533⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4604,Z7737,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1593 93),(R Z5251 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),Z5862,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3741,Z6864,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4035 u72 72) u120 120),Z7176,(R u1 Z39 1)⟩,⟨Z1148,(R Z4808 u72 72),Z1148,Z1148⟩,⟨Z1976,Z5501,Z1976,Z1976⟩,⟨(R u124 Z3035 124),Z6251,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4238 u120 120),Z7335,(R Z298 u78 78)⟩,⟨Z1328,(R Z4896 u72 72),Z1328,Z1328⟩,⟨Z2223,(R Z5611 u100 100),Z2223,Z2223⟩,⟨Z3351,Z6554,Z3351,Z3351⟩⟩,⟨⟨Z557,(R Z4498 u120 120),Z7597,Z557⟩,⟨(R u93 Z1487 93),(R (R Z5148 u78 78) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),(R Z5737 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3579,Z6769,Z3579,Z3579⟩⟩,⟨⟨(R Z907 u20 20),(R Z4668 u106 106),Z7772,(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5276 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2748,Z5992,Z2748,Z2748⟩,⟨Z3818,Z6908,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4138 u78 78),Z7216,(R u65 Z71 65)⟩,⟨Z1181,(R Z4827 u72 72),Z1181,Z1181⟩,⟨(R u103 Z2028 103),Z5527,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6382,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z356,Z4335,Z7360,Z356⟩,⟨Z1368,(R Z5072 u78 78),Z1368,Z1368⟩,⟨Z2247,(R Z5643 u120 120),Z2247,Z2247⟩,⟨Z3399,Z6634,Z3399,Z3399⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4531,Z7649,(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5177 u78 78) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5778 u100 100),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3635,Z6820,Z3635,Z3635⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4696 u120 120),Z7844,(R u84 Z1017 84)⟩,⟨Z1774,Z5312,Z1774,Z1774⟩,⟨Z2796,Z6046,Z2796,Z2796⟩,⟨Z3857,Z6952,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4167 u78 78),Z7245,(R u65 Z118 65)⟩,⟨Z1215,(R Z4847 u72 72),Z1215,Z1215⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z5553,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R Z3208 u128 128),Z6452,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4401,Z7492,(R u65 Z434 65)⟩,⟨Z1409,(R (R Z5105 u78 78) u100 100),Z1409,Z1409⟩,⟨(R u45 Z2304 45),(R Z5671 u100 100),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3464,Z6718,Z3464,Z3464⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4564 u100 100) u106 106),Z7689,(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5218 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2496 49),Z5810,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3675,Z6841,Z3675,Z3675⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4754 u72 72) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1840,Z5441,Z1840,Z1840⟩,⟨Z2856,Z6118,Z2856,Z2856⟩,⟨(R (R Z3979 u72 72) u78 78),Z7017,(R (R Z3979 u72 72) u78 78),(R (R Z3979 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4014 u72 72),Z7088,(R u65 Z26 65)⟩,⟨Z1122,(R Z4779 u72 72),Z1122,Z1122⟩,⟨Z1957,Z5476,Z1957,Z1957⟩,⟨(R (R Z2997 u106 106) u114 114),Z6192,(R (R Z2997 u106 106) u114 114),(R (R Z2997 u106 106) u114 114)⟩⟩,⟨⟨Z256,Z4207,Z7313,Z256⟩,⟨(R u93 Z1293 93),(R Z4874 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2198,Z5593,Z2198,Z2198⟩,⟨(R u64 (R Z3286 u60 60) 64),Z6520,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨Z512,Z4462,Z7542,Z512⟩,⟨(R u29 Z1468 29),(R (R Z5131 u78 78) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z5712 u100 100),Z2329,Z2329⟩,⟨Z3545,Z6753,Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4616,Z7743,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1624 64),(R Z5258 u100 100),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2591 49),(R Z5871 u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3760,Z6874,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4044 u72 72),Z7180,(R u1 Z43 1)⟩,⟨Z1155,(R Z4813 u72 72),Z1155,Z1155⟩,⟨(R u103 Z2008 103),Z5508,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z3044,Z6278,Z3044,Z3044⟩⟩,⟨⟨Z306,Z4247,Z7340,Z306⟩,⟨Z1345,(R Z4903 u72 72),Z1345,Z1345⟩,⟨Z2232,(R Z5618 u106 106),Z2232,Z2232⟩,⟨Z3359,Z6570,Z3359,Z3359⟩⟩,⟨⟨(R Z562 u76 76),Z4507,Z7614,(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),(R (R (R Z5153 u78 78) u100 100) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),(R Z5748 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3591,Z6774,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z923 84),Z4676,Z7778,(R u84 Z923 84)⟩,⟨Z1723,Z5283,Z1723,Z1723⟩,⟨Z2754,Z6000,Z2754,Z2754⟩,⟨Z3827,Z6913,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4144 u78 78),Z7228,(R u1 Z90 1)⟩,⟨Z1196,(R Z4832 u72 72),Z1196,Z1196⟩,⟨Z2042,(R Z5535 u106 106),Z2042,Z2042⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6402,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z363,Z4352,Z7368,Z363⟩,⟨Z1380,(R Z5091 u78 78),Z1380,Z1380⟩,⟨(R u12 Z2255 12),(R Z5649 u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3434,Z6648,Z3434,Z3434⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4539 u120 120),Z7655,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1508 29),(R Z5182 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u64 Z2441 64),(R (R Z5784 u100 100) u120 120),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3642,Z6825,Z3642,Z3642⟩⟩,⟨⟨(R u116 (R u84 Z1022 84) 116),Z4704,(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨(R u103 Z1809 103),Z5422,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2828,Z6058,Z2828,Z2828⟩,⟨Z3874,Z6975,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4171 u78 78),Z7250,(R u65 Z128 65)⟩,⟨(R Z1223 u20 20),(R (R Z4852 u72 72) u106 106),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 Z2095 45),Z5558,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3237,Z6460,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z452 65),(R Z4408 u120 120),Z7502,(R u65 Z452 65)⟩,⟨Z1413,(R Z5110 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2310 45),Z5678,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3489,Z6722,Z3489,Z3489⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4575 u100 100) u120 120),Z7697,(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),Z5226,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R (R Z5839 u106 106) u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3708,Z6846,Z3708,Z3708⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4759 u72 72) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5450 u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2895 49),Z6134,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z3984 u72 72),Z7041,(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4023 u72 72) u106 106),Z7118,(R u65 Z30 65)⟩,⟨Z1136,(R Z4799 u72 72),Z1136,Z1136⟩,⟨Z1967,(R Z5489 u106 106),Z1967,Z1967⟩,⟨(R Z3022 u60 60),Z6206,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z267,(R Z4215 u100 100),Z7322,Z267⟩,⟨Z1309,(R (R (R Z4885 u72 72) u106 106) u120 120),Z1309,Z1309⟩,⟨Z2211,(R Z5598 u100 100),Z2211,Z2211⟩,⟨Z3319,Z6534,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z519 12),Z4470,Z7550,(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),(R Z5136 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R Z5718 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3563,Z6757,Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4651 u106 106),Z7749,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1646 80),(R Z5264 u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2708 113),Z5962,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3765,Z6893,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4122 u78 78),Z7202,(R u65 Z63 65)⟩,⟨Z1165,(R Z4817 u72 72),Z1165,Z1165⟩,⟨(R u103 Z2013 103),Z5516,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3082 124),Z6358,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z323 u39 39),Z4316,Z7345,(R Z323 u39 39)⟩,⟨Z1354,(R Z5062 u78 78),Z1354,Z1354⟩,⟨Z2237,Z5623,Z2237,Z2237⟩,⟨Z3378,Z6576,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z569 12),(R Z4514 u100 100),Z7634,(R u12 Z569 12)⟩,⟨(R u93 Z1495 93),(R Z5159 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),(R (R Z5757 u100 100) u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3614,Z6798,Z3614,Z3614⟩⟩,⟨⟨Z954,Z4686,Z7792,Z954⟩,⟨Z1736,(R (R Z5294 u106 106) u120 120),Z1736,Z1736⟩,⟨Z2769,Z6010,Z2769,Z2769⟩,⟨Z3843,Z6924,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4151 u78 78) u100 100),Z7233,(R u1 Z100 1)⟩,⟨Z1200,(R Z4837 u72 72),Z1200,Z1200⟩,⟨Z2046,(R Z5542 u100 100),Z2046,Z2046⟩,⟨Z3158,Z6408,Z3158,Z3158⟩⟩,⟨⟨Z372,Z4364,Z7378,Z372⟩,⟨Z1384,(R Z5096 u78 78),Z1384,Z1384⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5656 u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3452,Z6681,Z3452,Z3452⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4548,Z7660,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5188 u78 78) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2470 80),(R Z5797 u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3651,Z6830,Z3651,Z3651⟩⟩,⟨⟨(R u116 (R u84 Z1030 84) 116),(R Z4718 u120 120),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨Z1822,(R Z5427 u120 120),Z1822,Z1822⟩,⟨(R u64 Z2842 64),Z6070,(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3879,Z6987,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4176 u78 78) u120 120),Z7263,Z141⟩,⟨(R u84 Z1228 84),(R Z4857 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2133 u106 106),(R Z5571 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3261 u128 128),Z6478,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z470 12),Z4422,Z7512,(R u12 Z470 12)⟩,⟨(R u12 Z1425 12),(R Z5116 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2315 109),(R Z5694 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3498,Z6727,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z756 80),(R Z4584 u100 100),Z7705,(R u80 Z756 80)⟩,⟨(R u29 Z1569 29),Z5233,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z5845 u106 106),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3718,Z6852,Z3718,Z3718⟩⟩,⟨⟨Z1101,(R (R (R Z4764 u72 72) u78 78) u120 120),Z1101,Z1101⟩,⟨Z1924,(R Z5457 u106 106),Z1924,Z1924⟩,⟨(R u113 Z2933 113),Z6156,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z3993 u72 72),Z7055,(R Z3993 u72 72),(R Z3993 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4004 u72 72),Z7064,(R u65 Z19 65)⟩,⟨Z1114,(R Z4771 u72 72),Z1114,Z1114⟩,⟨Z1943,(R (R Z5466 u100 100) u106 106),Z1943,Z1943⟩,⟨Z2965,Z6180,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z195 1),(R Z4187 u78 78),Z7284,(R u1 Z195 1)⟩,⟨Z1254,(R (R Z4863 u72 72) u100 100),Z1254,Z1254⟩,⟨Z2157,(R Z5577 u120 120),Z2157,Z2157⟩,⟨(R u64 Z3272 64),Z6498,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z478,(R Z4442 u106 106),Z7523,Z478⟩,⟨(R u84 Z1444 84),(R Z5122 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),Z5701,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3527,Z6739,Z3527,Z3527⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4596 u106 106),Z7733,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1590 93),Z5247,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),Z5855,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3735,Z6859,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4031 u72 72),Z7156,(R u1 Z36 1)⟩,⟨Z1145,(R Z4804 u72 72),Z1145,Z1145⟩,⟨Z1973,Z5497,Z1973,Z1973⟩,⟨(R u124 Z3029 124),Z6238,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4230,Z7332,(R (R Z295 u72 72) u78 78)⟩,⟨Z1323,(R Z4892 u72 72),Z1323,Z1323⟩,⟨Z2217,Z5607,Z2217,Z2217⟩,⟨Z3335,Z6542,Z3335,Z3335⟩⟩,⟨⟨Z551,(R Z4488 u106 106),Z7579,Z551⟩,⟨(R u93 Z1484 93),(R (R Z5144 u78 78) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),(R Z5733 u106 106),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3574,Z6766,Z3574,Z3574⟩⟩,⟨⟨Z901,(R (R Z4660 u106 106) u120 120),Z7764,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5271 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2731,Z5986,Z2731,Z2731⟩,⟨Z3811,Z6905,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4134 u78 78),Z7207,(R u65 Z68 65)⟩,⟨Z1172,(R Z4824 u72 72),Z1172,Z1172⟩,⟨(R u103 Z2025 103),Z5523,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 (R u116 Z3093 116) 124),Z6370,(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4332 u100 100),Z7354,(R u103 Z346 103)⟩,⟨Z1359,(R Z5068 u78 78),Z1359,Z1359⟩,⟨Z2243,(R Z5639 u120 120),Z2243,Z2243⟩,⟨Z3393,Z6610,Z3393,Z3393⟩⟩,⟨⟨(R u12 Z580 12),(R Z4526 u106 106),Z7645,(R u12 Z580 12)⟩,⟨(R u29 Z1501 29),(R (R Z5173 u78 78) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5773 u100 100) u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3620,Z6810,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z967 84),(R Z4693 u120 120),Z7823,(R u84 Z967 84)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5302,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R (R Z2783 u114 114) u120 120),Z6030,(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩,⟨Z3854,Z6947,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4163 u78 78) u106 106),Z7241,(R u65 Z115 65)⟩,⟨Z1209,(R Z4843 u72 72),Z1209,Z1209⟩,⟨(R Z2053 u39 39),(R Z5549 u100 100),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z3205 u128 128),Z6430,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z406,Z4379,Z7489,Z406⟩,⟨Z1406,(R Z5102 u78 78),Z1406,Z1406⟩,⟨(R u45 Z2301 45),(R Z5667 u100 100),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3460,Z6714,Z3460,Z3460⟩⟩,⟨⟨(R Z692 u16 16),(R Z4556 u100 100),Z7671,(R Z692 u16 16)⟩,⟨(R Z1552 u78 78),Z5213,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2490 49),Z5805,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3671,Z6837,Z3671,Z3671⟩⟩,⟨⟨(R u84 Z1036 84),Z4732,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1831,(R Z5436 u106 106),Z1831,Z1831⟩,⟨Z2850,Z6090,Z2850,Z2850⟩,⟨Z3889,Z7007,Z3889,Z3889⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4010 u72 72) u100 100),Z7085,(R u65 Z23 65)⟩,⟨Z1119,(R Z4775 u72 72),Z1119,Z1119⟩,⟨Z1948,(R Z5472 u100 100),Z1948,Z1948⟩,⟨(R u124 Z2973 124),Z6189,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4202,Z7309,(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R (R Z4869 u72 72) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,(R Z5583 u120 120),Z2162,Z2162⟩,⟨(R u64 Z3279 64),Z6514,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4452,Z7537,(R (R Z509 u76 76) u106 106)⟩,⟨(R u124 Z1452 124),(R Z5127 u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2325 109),(R Z5708 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3536,Z6750,Z3536,Z3536⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4606 u120 120),Z7738,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R Z5254 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),(R Z5864 u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3756,Z6865,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4036 u72 72) u120 120),Z7177,(R u1 Z40 1)⟩,⟨Z1149,(R (R Z4809 u72 72) u120 120),Z1149,Z1149⟩,⟨(R u103 Z2004 103),Z5502,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3037,Z6252,Z3037,Z3037⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4239 u120 120),Z7336,(R (R Z299 u72 72) u78 78)⟩,⟨Z1330,(R Z4897 u72 72),Z1330,Z1330⟩,⟨Z2224,(R (R Z5613 u100 100) u120 120),Z2224,Z2224⟩,⟨Z3352,Z6558,Z3352,Z3352⟩⟩,⟨⟨(R Z559 u76 76),(R Z4499 u120 120),Z7598,(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),(R (R (R Z5150 u78 78) u100 100) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5739 u120 120),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3581,Z6770,Z3581,Z3581⟩⟩,⟨⟨Z908,(R Z4670 u106 106),Z7773,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5278 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2749,Z5994,Z2749,Z2749⟩,⟨Z3823,Z6909,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,(R Z4139 u78 78),Z7219,Z87⟩,⟨Z1184,(R (R Z4828 u72 72) u100 100),Z1184,Z1184⟩,⟨(R u103 Z2029 103),(R Z5528 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6386,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z357,Z4336,Z7362,Z357⟩,⟨Z1369,(R Z5088 u78 78),Z1369,Z1369⟩,⟨(R u12 Z2249 12),Z5645,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3401,Z6638,Z3401,Z3401⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4532,Z7650,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5178 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5779 u100 100) u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3637,Z6821,Z3637,Z3637⟩⟩,⟨⟨(R u84 Z1018 84),Z4701,Z7846,(R u84 Z1018 84)⟩,⟨(R Z1788 u39 39),Z5418,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2805,Z6050,Z2805,Z2805⟩,⟨Z3861,Z6971,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4168 u78 78),Z7246,(R u65 Z125 65)⟩,⟨Z1216,(R Z4848 u72 72),Z1216,Z1216⟩,⟨Z2083,Z5554,Z2083,Z2083⟩,⟨Z3209,Z6454,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),Z4402,Z7493,(R u65 Z440 65)⟩,⟨Z1410,(R Z5106 u78 78),Z1410,Z1410⟩,⟨(R u45 Z2306 45),(R Z5673 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3465,Z6719,Z3465,Z3465⟩⟩,⟨⟨Z696,(R Z4566 u100 100),Z7690,Z696⟩,⟨(R u29 Z1556 29),Z5220,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),(R Z5812 u120 120),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3679,Z6843,Z3679,Z3679⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4755 u72 72) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1841 u52 52),Z5442,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u64 Z2860 64),Z6122,(R u64 Z2860 64),(R u64 Z2860 64)⟩,⟨(R (R Z3980 u72 72) u78 78),Z7020,(R (R Z3980 u72 72) u78 78),(R (R Z3980 u72 72) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4015 u72 72),Z7108,(R u65 Z27 65)⟩,⟨Z1124,(R (R Z4780 u72 72) u120 120),Z1124,Z1124⟩,⟨Z1962,(R Z5477 u120 120),Z1962,Z1962⟩,⟨Z2999,Z6194,Z2999,Z2999⟩⟩,⟨⟨Z261,Z4210,Z7318,Z261⟩,⟨(R u93 Z1299 93),(R Z4875 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2199,(R Z5594 u120 120),Z2199,Z2199⟩,⟨(R u64 (R Z3287 u60 60) 64),Z6522,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4466,Z7543,(R u12 Z513 12)⟩,⟨(R u29 Z1469 29),(R Z5132 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R (R Z5713 u100 100) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3546,Z6754,Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4618,Z7744,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),Z5259,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2682 49),Z5875,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3761,Z6876,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4046 u72 72),Z7181,(R u1 Z44 1)⟩,⟨Z1158,(R Z4814 u72 72),Z1158,Z1158⟩,⟨(R u103 Z2009 103),(R Z5511 u100 100),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z3051 u115 115),Z6350,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z308,Z4250,Z7341,Z308⟩,⟨Z1348,(R Z5058 u78 78),Z1348,Z1348⟩,⟨Z2233,Z5619,Z2233,Z2233⟩,⟨Z3372,Z6572,Z3372,Z3372⟩⟩,⟨⟨(R Z563 u76 76),Z4508,Z7616,(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5155 u78 78) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),(R Z5749 u120 120),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3595,Z6777,Z3595,Z3595⟩⟩,⟨⟨(R Z934 u114 114),(R Z4678 u120 120),Z7780,(R Z934 u114 114)⟩,⟨Z1729,Z5284,Z1729,Z1729⟩,⟨Z2756,Z6001,Z2756,Z2756⟩,⟨Z3829,Z6920,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4146 u78 78),Z7229,(R u1 Z91 1)⟩,⟨Z1197,(R Z4833 u72 72),Z1197,Z1197⟩,⟨Z2043,Z5536,Z2043,Z2043⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6404,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z365,(R Z4354 u120 120),Z7370,Z365⟩,⟨Z1381,(R (R Z5092 u78 78) u100 100),Z1381,Z1381⟩,⟨(R u12 Z2257 12),Z5652,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3437,Z6674,Z3437,Z3437⟩⟩,⟨⟨Z618,(R Z4540 u120 120),Z7656,Z618⟩,⟨(R u29 Z1509 29),(R (R Z5183 u78 78) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u64 Z2452 64),(R (R Z5785 u100 100) u120 120),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3644,Z6826,Z3644,Z3644⟩⟩,⟨⟨(R u116 (R u84 Z1024 84) 116),Z4708,(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5424 u106 106),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u103 Z2829 103),Z6059,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3875,Z6977,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4172 u78 78),Z7255,(R u65 Z129 65)⟩,⟨(R Z1224 u20 20),(R Z4853 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 Z2121 109),(R Z5567 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3258 u128 128),Z6462,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z459,Z4414,Z7503,Z459⟩,⟨Z1414,(R (R Z5111 u78 78) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2312 45),Z5679,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3491,Z6723,Z3491,Z3491⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4576 u100 100) u120 120),Z7698,(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5228 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R Z5841 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3710,Z6848,Z3710,Z3710⟩⟩,⟨⟨Z1091,(R (R (R Z4761 u72 72) u78 78) u106 106),Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z5452,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2921 113),Z6138,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z3990 u72 72),Z7042,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4024 u72 72) u106 106),Z7121,(R u65 Z31 65)⟩,⟨Z1137,(R Z4800 u72 72),Z1137,Z1137⟩,⟨Z1968,(R (R Z5490 u106 106) u120 120),Z1968,Z1968⟩,⟨(R Z3023 u60 60),Z6214,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z268,Z4218,Z7323,Z268⟩,⟨Z1315,(R (R Z4887 u72 72) u106 106),Z1315,Z1315⟩,⟨Z2212,Z5599,Z2212,Z2212⟩,⟨Z3320,Z6536,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z522 12),(R Z4474 u100 100),Z7559,(R u12 Z522 12)⟩,⟨(R u29 Z1474 29),(R (R Z5138 u78 78) u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z5719,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3564,Z6759,Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4652 u106 106),Z7750,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1649 80),Z5266,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2713 113),Z5974,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3767,Z6894,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4123 u78 78),Z7203,(R u65 Z64 65)⟩,⟨Z1166,(R (R Z4819 u72 72) u106 106),Z1166,Z1166⟩,⟨(R u103 Z2016 103),(R Z5517 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 (R u116 Z3086 116) 124),Z6360,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R Z325 u39 39),Z4318,Z7346,(R Z325 u39 39)⟩,⟨Z1355,(R (R Z5063 u78 78) u100 100),Z1355,Z1355⟩,⟨Z2238,Z5624,Z2238,Z2238⟩,⟨Z3382,Z6582,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z573 12),(R Z4515 u100 100),Z7635,(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),(R Z5160 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R Z5759 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3615,Z6799,Z3615,Z3615⟩⟩,⟨⟨(R Z957 u20 20),Z4687,Z7798,(R Z957 u20 20)⟩,⟨Z1737,(R Z5296 u106 106),Z1737,Z1737⟩,⟨Z2770,Z6012,Z2770,Z2770⟩,⟨Z3847,Z6925,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4152 u78 78) u100 100),Z7235,(R u1 Z101 1)⟩,⟨Z1201,(R Z4838 u72 72),Z1201,Z1201⟩,⟨Z2047,(R (R Z5544 u100 100) u106 106),Z2047,Z2047⟩,⟨(R u64 Z3169 64),Z6410,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z374 u16 16),Z4367,Z7379,(R Z374 u16 16)⟩,⟨Z1385,(R Z5097 u78 78),Z1385,Z1385⟩,⟨(R u45 Z2297 45),Z5657,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3454,Z6682,Z3454,Z3454⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4550,Z7662,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z5189 u78 78) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2474 80),(R (R Z5798 u106 106) u120 120),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3652,Z6831,Z3652,Z3652⟩⟩,⟨⟨(R u116 (R u84 Z1031 84) 116),(R Z4719 u120 120),(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨Z1823,Z5429,Z1823,Z1823⟩,⟨Z2843,Z6074,Z2843,Z2843⟩,⟨Z3880,Z6988,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4182 u78 78),Z7265,(R u12 Z150 12)⟩,⟨Z1229,(R Z4858 u72 72),Z1229,Z1229⟩,⟨Z2150,Z5572,Z2150,Z2150⟩,⟨Z3263,Z6482,Z3263,Z3263⟩⟩,⟨⟨(R u12 Z471 12),Z4426,Z7513,(R u12 Z471 12)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5117 u78 78) u100 100),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z5696,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3500,Z6731,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z757 80),(R Z4587 u100 100),Z7707,(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),(R Z5237 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R (R Z5848 u106 106) u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3719,Z6853,Z3719,Z3719⟩⟩,⟨⟨Z1107,(R (R Z4766 u72 72) u78 78),Z1107,Z1107⟩,⟨Z1925,Z5458,Z1925,Z1925⟩,⟨(R u113 Z2934 113),Z6170,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R Z3994 u72 72),Z7056,(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4006 u72 72),Z7066,(R u65 Z20 65)⟩,⟨Z1116,(R Z4772 u72 72),Z1116,Z1116⟩,⟨Z1945,(R Z5468 u100 100),Z1945,Z1945⟩,⟨(R Z2967 u60 60),Z6182,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4188 u78 78),Z7285,(R u1 Z207 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z4864 u72 72) u100 100) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,Z5579,Z2158,Z2158⟩,⟨(R u64 Z3273 64),Z6500,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4446,Z7524,(R (R Z506 u76 76) u78 78)⟩,⟨(R u124 Z1446 124),(R (R Z5123 u78 78) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),(R Z5703 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3528,Z6740,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4599,Z7734,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1591 93),(R Z5248 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z5858 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3737,Z6860,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4032 u72 72),Z7165,(R u1 Z37 1)⟩,⟨Z1146,(R (R Z4806 u72 72) u106 106),Z1146,Z1146⟩,⟨Z1974,Z5498,Z1974,Z1974⟩,⟨(R u124 Z3031 124),Z6246,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4231,Z7333,(R Z296 u72 72)⟩,⟨Z1324,(R Z4893 u72 72),Z1324,Z1324⟩,⟨Z2219,(R Z5608 u100 100),Z2219,Z2219⟩,⟨Z3337,Z6544,Z3337,Z3337⟩⟩,⟨⟨Z555,Z4490,Z7584,Z555⟩,⟨(R u93 Z1485 93),(R Z5146 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R (R Z5734 u106 106) u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3575,Z6767,Z3575,Z3575⟩⟩,⟨⟨(R Z904 u20 20),(R Z4666 u106 106),Z7769,(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5273 u100 100) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,Z5988,Z2734,Z2734⟩,⟨Z3813,Z6906,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4135 u78 78),Z7208,(R u65 Z69 65)⟩,⟨Z1173,(R Z4825 u72 72),Z1173,Z1173⟩,⟨(R u103 Z2026 103),(R Z5525 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3094 124),Z6372,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z347 u72 72),Z4333,Z7355,(R Z347 u72 72)⟩,⟨Z1360,(R (R Z5069 u78 78) u120 120),Z1360,Z1360⟩,⟨Z2244,Z5641,Z2244,Z2244⟩,⟨Z3394,Z6614,Z3394,Z3394⟩⟩,⟨⟨(R u12 Z581 12),(R Z4527 u106 106),Z7647,(R u12 Z581 12)⟩,⟨(R u29 Z1502 29),(R (R (R Z5174 u78 78) u106 106) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R (R Z5775 u100 100) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3632,Z6818,Z3632,Z3632⟩⟩,⟨⟨(R u84 Z970 84),(R Z4694 u120 120),Z7825,(R u84 Z970 84)⟩,⟨Z1765,(R Z5308 u120 120),Z1765,Z1765⟩,⟨(R (R Z2786 u114 114) u120 120),Z6034,(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩,⟨Z3855,Z6950,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4164 u78 78) u106 106),Z7243,(R u65 Z116 65)⟩,⟨Z1210,(R Z4844 u72 72),Z1210,Z1210⟩,⟨(R Z2054 u39 39),(R Z5550 u100 100),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z3206 u128 128),Z6434,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z4388,Z7490,(R u1 Z408 1)⟩,⟨Z1407,(R Z5103 u78 78),Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R (R Z5668 u100 100) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3462,Z6715,Z3462,Z3462⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4562 u100 100) u106 106),Z7680,(R Z693 u16 16)⟩,⟨Z1553,(R Z5215 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z5806,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3672,Z6839,Z3672,Z3672⟩⟩,⟨⟨Z1042,(R (R Z4751 u72 72) u78 78),Z1042,Z1042⟩,⟨Z1833,Z5438,Z1833,Z1833⟩,⟨(R u64 Z2854 64),Z6094,(R u64 Z2854 64),(R u64 Z2854 64)⟩,⟨Z3890,Z7009,Z3890,Z3890⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4011 u72 72) u100 100),Z7086,(R u65 Z24 65)⟩,⟨Z1120,(R (R Z4777 u72 72) u106 106),Z1120,Z1120⟩,⟨Z1950,(R Z5474 u106 106),Z1950,Z1950⟩,⟨(R u124 Z2976 124),Z6190,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z244,Z4203,Z7311,Z244⟩,⟨(R u93 Z1287 93),(R Z4871 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z5586,Z2189,Z2189⟩,⟨(R u64 Z3280 64),Z6517,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4454 u120 120),Z7539,(R (R Z510 u78 78) u106 106)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5128 u78 78) u100 100),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2326 109),(R (R Z5710 u100 100) u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3538,Z6751,Z3538,Z3538⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4608 u120 120),Z7739,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1595 93),Z5256,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2589 49),(R Z5865 u120 120),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3758,Z6866,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4042 u72 72),Z7178,(R u1 Z41 1)⟩,⟨Z1151,(R Z4811 u72 72),Z1151,Z1151⟩,⟨(R u103 Z2006 103),(R Z5504 u120 120),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z3038,Z6260,Z3038,Z3038⟩⟩,⟨⟨Z300,(R Z4240 u120 120),Z7338,Z300⟩,⟨Z1336,(R (R Z4899 u72 72) u120 120),Z1336,Z1336⟩,⟨Z2229,(R Z5615 u100 100),Z2229,Z2229⟩,⟨Z3353,Z6562,Z3353,Z3353⟩⟩,⟨⟨(R Z560 u76 76),(R Z4500 u120 120),Z7607,(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z5151 u78 78) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z5741,Z2382,Z2382⟩,⟨Z3582,Z6771,Z3582,Z3582⟩⟩,⟨⟨(R u84 Z920 84),(R Z4671 u106 106),Z7774,(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5279,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,Z5996,Z2750,Z2750⟩,⟨Z3825,Z6910,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z88,(R Z4142 u78 78),Z7220,Z88⟩,⟨Z1193,(R Z4829 u72 72),Z1193,Z1193⟩,⟨Z2030,(R Z5532 u100 100),Z2030,Z2030⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6390,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z359,(R Z4342 u106 106),Z7363,Z359⟩,⟨Z1374,(R Z5089 u78 78),Z1374,Z1374⟩,⟨(R u12 Z2251 12),Z5646,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3432,Z6642,Z3432,Z3432⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4534,Z7652,(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5179 u78 78) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2424 109),(R Z5781 u100 100),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3639,Z6822,Z3639,Z3639⟩⟩,⟨⟨(R u116 (R u84 Z1019 84) 116),Z4702,(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1789,Z5420,Z1789,Z1789⟩,⟨(R Z2810 u39 39),Z6054,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3866,Z6973,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4169 u78 78),Z7248,(R u65 Z126 65)⟩,⟨Z1217,(R (R Z4849 u72 72) u100 100),Z1217,Z1217⟩,⟨(R u45 Z2084 45),(R Z5555 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3211,Z6456,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),Z4403,Z7494,(R u65 Z441 65)⟩,⟨Z1411,(R (R Z5108 u78 78) u106 106),Z1411,Z1411⟩,⟨(R u45 Z2307 45),Z5674,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3467,Z6720,Z3467,Z3467⟩⟩,⟨⟨Z724,(R Z4567 u100 100),Z7692,Z724⟩,⟨(R u29 Z1557 29),Z5222,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),(R Z5813 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3691,Z6844,Z3691,Z3691⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4757 u72 72) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u52 52),(R Z5444 u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2863 u52 52),Z6126,(R Z2863 u52 52),(R Z2863 u52 52)⟩,⟨(R Z3982 u72 72),Z7029,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4016 u72 72),Z7110,(R u65 Z28 65)⟩,⟨Z1132,(R Z4782 u72 72),Z1132,Z1132⟩,⟨Z1963,Z5479,Z1963,Z1963⟩,⟨Z3018,Z6198,Z3018,Z3018⟩⟩,⟨⟨Z262,Z4211,Z7320,Z262⟩,⟨Z1304,(R (R Z4883 u72 72) u106 106),Z1304,Z1304⟩,⟨Z2209,Z5596,Z2209,Z2209⟩,⟨Z3317,Z6524,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z517 12),Z4467,Z7544,(R u12 Z517 12)⟩,⟨(R u29 Z1470 29),(R Z5133 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z5715 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3547,Z6755,Z3547,Z3547⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4619,Z7745,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),(R Z5261 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2687 49),Z5954,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3763,Z6889,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4047 u72 72),Z7183,(R u1 Z45 1)⟩,⟨Z1160,(R Z4815 u72 72),Z1160,Z1160⟩,⟨(R u103 Z2010 103),Z5512,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 (R u116 Z3080 116) 124),Z6354,(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨Z314,Z4251,Z7343,Z314⟩,⟨Z1349,(R Z5059 u78 78),Z1349,Z1349⟩,⟨Z2235,Z5620,Z2235,Z2235⟩,⟨Z3373,Z6573,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z567 12),Z4510,Z7625,(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R (R Z5156 u78 78) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z5752,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3596,Z6794,Z3596,Z3596⟩⟩,⟨⟨Z936,(R Z4679 u120 120),Z7787,Z936⟩,⟨Z1734,(R Z5292 u106 106),Z1734,Z1734⟩,⟨Z2757,Z6002,Z2757,Z2757⟩,⟨Z3830,Z6921,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4147 u78 78),Z7230,(R u1 Z92 1)⟩,⟨Z1198,(R (R Z4834 u72 72) u120 120),Z1198,Z1198⟩,⟨Z2044,(R Z5538 u120 120),Z2044,Z2044⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6405,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z366,(R Z4356 u120 120),Z7374,Z366⟩,⟨Z1382,(R Z5093 u78 78),Z1382,Z1382⟩,⟨(R u12 Z2260 12),(R Z5653 u100 100),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3439,Z6676,Z3439,Z3439⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4546,Z7657,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),(R Z5185 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2457 u16 16),(R Z5788 u100 100),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3647,Z6827,Z3647,Z3647⟩⟩,⟨⟨(R u116 (R u84 Z1025 84) 116),(R Z4714 u120 120),(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨Z1819,Z5425,Z1819,Z1819⟩,⟨(R u103 Z2833 103),Z6062,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3876,Z6984,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4174 u78 78) u120 120),Z7257,(R u65 Z130 65)⟩,⟨(R Z1226 u20 20),(R Z4854 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2122 109),(R (R Z5568 u106 106) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3259 u128 128),Z6466,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u12 Z460 12),Z4415,Z7504,(R u12 Z460 12)⟩,⟨(R u12 Z1416 12),(R Z5113 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2313 109),(R (R Z5689 u106 106) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3493,Z6724,Z3493,Z3493⟩⟩,⟨⟨(R Z748 u16 16),(R Z4582 u100 100),Z7701,(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5229,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R Z5842 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3715,Z6849,Z3715,Z3715⟩⟩,⟨⟨Z1095,(R (R Z4762 u72 72) u78 78),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5454 u100 100),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2927 113),Z6150,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z3991 u72 72),Z7045,(R Z3991 u72 72),(R Z3991 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4027 u72 72),Z7138,(R u65 Z32 65)⟩,⟨Z1142,(R Z4801 u72 72),Z1142,Z1142⟩,⟨Z1969,(R Z5493 u106 106),Z1969,Z1969⟩,⟨(R Z3024 u60 60),Z6218,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z270,Z4219,Z7324,Z270⟩,⟨Z1316,(R (R Z4888 u72 72) u106 106),Z1316,Z1316⟩,⟨Z2213,(R Z5601 u106 106),Z2213,Z2213⟩,⟨Z3325,Z6538,Z3325,Z3325⟩⟩,⟨⟨Z524,Z4479,Z7568,Z524⟩,⟨(R u29 Z1476 29),(R Z5139 u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),(R Z5721 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3566,Z6760,Z3566,Z3566⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4656 u106 106),Z7752,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u128 128),Z5267,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2714 113),Z5980,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3773,Z6901,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4130 u78 78),Z7204,(R u65 Z65 65)⟩,⟨Z1167,(R Z4820 u72 72),Z1167,Z1167⟩,⟨(R u103 Z2021 103),Z5519,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R u116 Z3087 116) 124),Z6362,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R Z326 u39 39),Z4319,Z7348,(R Z326 u39 39)⟩,⟨Z1356,(R Z5064 u78 78),Z1356,Z1356⟩,⟨Z2239,(R (R Z5634 u106 106) u120 120),Z2239,Z2239⟩,⟨Z3384,Z6586,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z574 12),(R Z4516 u100 100),Z7636,(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),(R (R Z5161 u78 78) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5760 u100 100),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3616,Z6806,Z3616,Z3616⟩⟩,⟨⟨(R Z959 u20 20),Z4688,Z7801,(R Z959 u20 20)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5297 u106 106),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨Z2780,Z6014,Z2780,Z2780⟩,⟨Z3849,Z6927,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4155 u78 78),Z7238,(R u1 Z102 1)⟩,⟨Z1203,(R (R Z4839 u72 72) u100 100),Z1203,Z1203⟩,⟨Z2048,(R Z5545 u100 100),Z2048,Z2048⟩,⟨Z3183,Z6412,Z3183,Z3183⟩⟩,⟨⟨(R Z377 u16 16),Z4368,Z7380,(R Z377 u16 16)⟩,⟨Z1386,(R (R Z5098 u78 78) u120 120),Z1386,Z1386⟩,⟨(R u45 Z2298 45),(R Z5659 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3455,Z6683,Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4551,Z7665,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5192 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2476 80),(R Z5800 u106 106),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3654,Z6832,Z3654,Z3654⟩⟩,⟨⟨(R u116 (R u84 Z1033 84) 116),(R Z4720 u120 120),(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨Z1825,Z5430,Z1825,Z1825⟩,⟨Z2844,Z6082,Z2844,Z2844⟩,⟨Z3881,Z6994,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4183 u78 78),Z7269,(R u12 Z159 12)⟩,⟨(R u84 Z1232 84),(R (R Z4859 u72 72) u100 100),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2151,(R Z5573 u120 120),Z2151,Z2151⟩,⟨(R u64 Z3266 64),Z6486,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4430 u100 100),Z7514,(R u12 Z472 12)⟩,⟨Z1440,(R Z5118 u78 78),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z5697,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3501,Z6736,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z758 80),(R Z4588 u100 100),Z7709,(R u80 Z758 80)⟩,⟨(R u93 Z1581 93),(R Z5240 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z5849 u106 106) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3722,Z6854,Z3722,Z3722⟩⟩,⟨⟨Z1108,(R (R Z4767 u72 72) u78 78),Z1108,Z1108⟩,⟨Z1936,(R Z5460 u120 120),Z1936,Z1936⟩,⟨Z2942,Z6172,Z2942,Z2942⟩,⟨(R Z3998 u72 72),Z7057,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29043 ok29043)
