import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s28644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123151745310760) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 138546787041320) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939107644646129676) (lf 1008916274136924232) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194641) (lf 6789194530728616263694) (lf 7584194641) (lf 7584194641))) (node (node (lf 109960357789828) (lf 954868679756505152) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987412517) (lf 864785691690139692) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 6493884492663606050824) (lf 64327403610181) (lf 64327403610181)) (node (lf 1729450434148171840) (lf 6789194535126662774806) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 117110136283283) (lf 1135030259721961539) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548349) (lf 8855355985369596788782) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 8707655911099364409352) (lf 1810635) (lf 1810635)) (node (lf 3473719) (lf 8560118003799113007142) (lf 3473719) (lf 3473719))) (node (node (lf 125906229502117) (lf 9298023790048298139676) (lf 125906229502117) (lf 125906229502117)) (node (lf 109964519030918) (lf 1135012667535654966) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906676933) (lf 8707601870102859120652) (lf 15906676933) (lf 15906676933)) (node (lf 3539297) (lf 8560262142076933308496) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 1080958479508570156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142049619144025096206) (lf 112155958018088) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 8707800064226900869260) (lf 8855446073854818779212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085497268139327664) (lf 9003056021156922195982) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 112710479093893) (lf 954873083104755784) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973625493) (lf 94563771990060) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 8707502788712033533960) (lf 134704738771093) (lf 134704738771093)) (node (lf 3490065) (lf 7969741127546529169444) (lf 3490065) (lf 3490065))) (node (node (lf 5972877333) (lf 1080949679992406044) (lf 5972877333) (lf 5972877333)) (node (lf 12685058205) (lf 864790088797044788) (lf 12685058205) (lf 12685058205)) (node (lf 16980386013) (lf 7969885227341442498568) (lf 16980386013) (lf 16980386013)) (node (lf 3178821) (lf 7969876242132420296752) (lf 3178821) (lf 3178821))) (node (node (lf 26940786663461) (lf 1080949679992717340) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 138546787237942) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960214593576) (lf 8707655913298387664908) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 918833285130903604) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 1080987063388209192) (lf 35737416622121) (lf 35737416622121)) (node (lf 5436465225) (lf 1080987063388209238) (lf 5436465225) (lf 5436465225)) (node (lf 139104664330421) (lf 7969732111551181389844) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95667109314694) (lf 1080976068271767619) (lf 95667109314694) (lf 95667109314694)) (node (lf 11437260579666835947542) (lf 810743595673223214) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 12617996333166656897046) (lf 6789077433839769534472) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3195173) (lf 8560118002699601379364) (lf 3195173) (lf 3195173))) (node (node (lf 10478020865789331144716) (lf 7084333436405832597532) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 900818886755680308) (lf 565315) (lf 565315)) (node (lf 15101305049) (lf 6051171644292049518604) (lf 15101305049) (lf 15101305049)) (node (lf 3440973) (lf 7969876246530466807864) (lf 3440973) (lf 3440973))) (node (node (lf 31339370061833) (lf 918828887084204072) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502125705) (lf 9298059838636526469184) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 8707800028486463782924) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 810733699330375708))) (node (node (node (lf 13355786375) (lf 116561319460918) (lf 13355786375) (lf 13355786375)) (node (lf 106114751783085) (lf 810742496161595436) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 792724797103849499) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007723) (lf 7674728321559367811092) (lf 1007723) (lf 1007723))) (node (node (lf 1543675923) (lf 1080980466318344259) (lf 1543675923) (lf 1543675923)) (node (lf 12886417588) (lf 7527136368864564609070) (lf 12886417588) (lf 12886417588)) (node (lf 123709622493385) (lf 9002749773083725561864) (lf 123709622493385) (lf 123709622493385)) (node (lf 3440941) (lf 8560262117887677497380) (lf 3440941) (lf 3440941))) (node (node (lf 1843393) (lf 9297969746852769595420) (lf 1843393) (lf 1843393)) (node (lf 125907840344261) (lf 8265096207105371308084) (lf 125907840344261) (lf 125907840344261)) (node (lf 128658162860194) (lf 7674512144379207122956) (lf 128658162860194) (lf 128658162860194)) (node (lf 3473751) (lf 8560181070686570725444) (lf 3473751) (lf 3473751))) (node (node (lf 1417261) (lf 98959670804520) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769480) (lf 1008911876090413120) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 130307497500845) (lf 6125057700878335901710) (lf 130307497500845) (lf 130307497500845)) (lf 85767678877724)))) (node (node (node (node (lf 1204357) (lf 138546787147816) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 954868679756480552) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 9298239987019668127816) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454063665) (lf 7231952417295469838350) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476770955) (lf 1008911876090257472) (lf 11476770955) (lf 11476770955)) (node (lf 93089501971846011145191444) (lf 8855301941074556616748) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 7969624018563054534664) (lf 64327135043605) (lf 64327135043605)) (node (lf 3219847) (lf 7674674279463350894614) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283269) (lf 1135039060579942512) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 1080959575597367342) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 7674674271766769500168) (lf 6510321749) (lf 6510321749)) (node (lf 3391803) (lf 8560226090190170095654) (lf 3391803) (lf 3391803))) (node (node (lf 1026919682631049378) (lf 900805693153017884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 109956934729782) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 7231871351402665394188) (lf 15369543845) (lf 15369543845)) (node (lf 3211625) (lf 9003056057440805912656) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630585349) (lf 900815587818102830) (lf 4630585349) (lf 4630585349)) (node (lf 11879702699) (lf 116553870327848) (lf 11879702699) (lf 11879702699)) (node (lf 44535523106831) (lf 1080980466318344270) (lf 44535523106831) (lf 44535523106831)) (node (lf 13724936101522781798484) (lf 6789077440436839301140) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 918820095354028164) (lf 1080973872671359048) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 8265096202707324796972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 6124985639985762959368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3408153) (lf 6789194542823244169252) (lf 3408153) (lf 3408153))) (node (node (lf 3825377289) (lf 774704901438930972) (lf 3825377289) (lf 3825377289)) (node (lf 16980091037) (lf 1008905279020384308) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 7969930263337716285448) (lf 14832803997) (lf 14832803997)) (node (lf 3293509) (lf 8560181059691454447664) (lf 3293509) (lf 3293509))) (node (node (lf 31339370061863) (lf 8855392004271011168284) (lf 31339370061863) (lf 31339370061863)) (node (lf 57730333810761) (lf 123151745466422) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175145161) (lf 7674674273965792755724) (lf 16175145161) (lf 16175145161)) (lf 3441021))) (node (node (node (lf 13221798021) (lf 1008905279020490804) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 7084333445201925619756) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395977) (lf 792708304429342728) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007257) (lf 6494001592850987663380) (lf 2007257) (lf 2007257))) (node (node (lf 3288457225) (lf 116553870327875) (lf 3288457225) (lf 3288457225)) (node (lf 1515577) (lf 8855247898978539700270) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 8559964864919107715080) (lf 1777753) (lf 1777753)) (node (lf 3326245) (lf 7674728330355460833316) (lf 3326245) (lf 3326245))) (node (node (lf 85837127663780156267462668) (lf 783712102841171996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 9298059832039456702516) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 7231763265011608305676) (lf 843877) (lf 843877)) (node (lf 3359055) (lf 7969885253729721565240) (lf 3359055) (lf 3359055))) (node (node (lf 89462576903014139050622984) (lf 1080958476085461032) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 114912455598217) (lf 8265060184905422045248) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057873069) (lf 9003056020057410568204) (lf 132507057873069) (lf 132507057873069)) (lf 864780749122306076))) (node (node (node (lf 11208417415) (lf 131952334995510) (lf 11208417415) (lf 11208417415)) (node (lf 105564995961004) (lf 9297969755648862617644) (lf 105564995961004) (lf 105564995961004)) (node (lf 131955422757064) (lf 828759096714264624) (lf 131955422757064) (lf 131955422757064)) (node (lf 114852565098911132447113276) (lf 7969930269934786052116) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161191059) (lf 123151745466435) (lf 14161191059) (lf 14161191059)) (node (lf 1007677) (lf 8265006131814288850990) (lf 1007677) (lf 1007677)) (node (lf 123159866671304) (lf 7305658325498614562824) (lf 123159866671304) (lf 123159866671304)) (node (lf 3408175) (lf 9003056033251550101540) (lf 3408175) (lf 3408175))) (node (node (lf 352291) (lf 85767141900316) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 1080962874132316212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 6124994649384040972300) (lf 7047258181) (lf 7047258181)) (node (lf 3277145) (lf 8560226106682844512324) (lf 3277145) (lf 3277145))) (node (node (lf 59926403964965) (lf 954862082686615592) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181295691) (lf 9298167925027583557696) (lf 7181295691) (lf 7181295691)) (node (lf 8855504637150434525356) (lf 7305649321597894688782) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1080949679992365084)))) (node (node (node (node (lf 1204359) (lf 900814488306286627) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 1135012667535654952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 1135019264605536332) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177905) (lf 8560117990604973473806) (lf 16175177905) (lf 16175177905))) (node (node (lf 1155085) (lf 1080971125838446656) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 7822320301741961707564) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 6124958618387998687240) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3482023) (lf 8707800033984021921814) (lf 3482023) (lf 3482023))) (node (node (lf 954862087049461892) (lf 85765531172892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094009373) (lf 8855392014166615818286) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 9002839845076273135624) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 8707908129171172032550) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 918820091125661724) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 112155421147190) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 8707610877302113878028) (lf 6912794663) (lf 6912794663)) (lf 3195245))) (node (node (node (lf 2483200005) (lf 1008913530592428078) (lf 2483200005) (lf 2483200005)) (node (lf 11745452175) (lf 138546787237928) (lf 11745452175) (lf 11745452175)) (node (lf 100948774286038799349235726) (lf 1080987063388209230) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13724936101521842143284) (lf 8707538824106122330132) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 918828892453707908) (lf 954875282128011340) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424645268) (lf 1135001672419557420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 7305577260705321746440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522841) (lf 7969786163542802956324) (lf 3522841) (lf 3522841))) (node (node (lf 1261038683465875464) (lf 774704903049543708) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4228309039) (lf 7527136372163099492404) (lf 4228309039) (lf 4228309039)) (node (lf 9298167940976408625308) (lf 8560262102494514708488) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3260743) (lf 8707800048277673082928) (lf 3260743) (lf 3260743))) (node (node (lf 57728185999399) (lf 1134992876326535196) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 1135030259721961526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925323) (lf 7305793435686459179020) (lf 1925323) (lf 1925323)) (lf 3211649))) (node (node (node (lf 2617368583) (lf 1135006073083625524) (lf 2617368583) (lf 2617368583)) (node (lf 62125695672361) (lf 783720898934194220) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510223437) (lf 792710508485935116) (lf 6510223437) (lf 6510223437)) (node (lf 1777849) (lf 7305703368091958116372) (lf 1777849) (lf 1777849))) (node (node (lf 5435924489) (lf 131948912164931) (lf 5435924489) (lf 5435924489)) (node (lf 35737953558569) (lf 918829986595913774) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 6493992579054663139336) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326247) (lf 9002893903664964468772) (lf 3326247) (lf 3326247))) (node (node (lf 12684861581) (lf 810733698457960476) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 8265060178308352278580) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 8559928838321111941132) (lf 843843) (lf 843843)) (node (lf 3539279) (lf 9002947957855609290808) (lf 3539279) (lf 3539279))) (node (node (lf 3154485291) (lf 900815587817930792) (lf 3154485291) (lf 3154485291)) (node (lf 128107668971721) (lf 105558888267840) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104396091621) (lf 7674512145478718750734) (lf 139104396091621) (lf 139104396091621)) (lf 918823944650850332))) (node (node (node (lf 73733) (lf 138546787147830) (lf 73733) (lf 73733)) (node (lf 131954281685164) (lf 94563234922540) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728595) (lf 972891874627551259) (lf 1728595) (lf 1728595)) (node (lf 139104060407996) (lf 7231862349700968775702) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1220629) (lf 131954482479190) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 7822320302841473335342) (lf 417835) (lf 417835)) (node (lf 761883) (lf 8707610875103090622472) (lf 761883) (lf 761883)) (node (lf 3522863) (lf 7305703377987562766374) (lf 3522863) (lf 3522863))) (node (node (lf 1466531) (lf 1080949679992520732) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 9298239976024551850036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549)) (node (lf 3473755) (lf 9002983993249698086980) (lf 3473755) (lf 3473755))) (node (node (lf 90671650296583557193433100) (lf 1135006070465789992) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 8855355999663247949896) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974507) (lf 8707601871202370748430) (lf 1974507) (lf 1974507)) (lf 1134996726765027356)))) (node (node (node (node (lf 1335435) (lf 954857689941966892) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1008916274136809512) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 9298113888429124780108) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057856721) (lf 8560226076996030562318) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5167751181) (lf 918844280247222339) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573477) (lf 918828887755554860) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510599237829) (lf 7305550239107557474312) (lf 121510599237829) (lf 121510599237829)) (node (lf 3375377) (lf 6789149506826970382372) (lf 3375377) (lf 3375377))) (node (node (lf 5838921751) (lf 85767141785628) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 1135002771931185198) (lf 12953559213) (lf 12953559213)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165)) (node (lf 3473729) (lf 8560118009296671146032) (lf 3473729) (lf 3473729))) (node (node (lf 88859811120685952352403462) (lf 8855355975473992138780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1135019264605519926) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040680) (lf 7305703363693911605260) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3473779))) (node (node (node (lf 10000343173) (lf 864790095440904244) (lf 10000343173) (lf 10000343173)) (node (lf 26941189365801) (lf 1135023662652096552) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 1135023662652112980) (lf 1712209) (lf 1712209)) (node (lf 16443547861) (lf 6789140490831622602772) (lf 16443547861) (lf 16443547861))) (node (node (lf 5301723143) (lf 112163272966220) (lf 5301723143) (lf 5301723143)) (node (lf 31339772698647) (lf 810743594062610478) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 8707529810309797806088) (lf 52232775720983) (lf 52232775720983)) (node (lf 3473693) (lf 7231952429390097743908) (lf 3473693) (lf 3473693))) (node (node (lf 1261056277933621256) (lf 8855211860285916020764) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953559225) (lf 8265006135112823734324) (lf 12953559225) (lf 12953559225)) (node (lf 1843297) (lf 9003056017858387312648) (lf 1843297) (lf 1843297)) (node (lf 3424585) (lf 9003056039848619868208) (lf 3424585) (lf 3424585))) (node (node (lf 57727649128485) (lf 783720896249823272) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311039013063) (lf 7822320312737077985344) (lf 119311039013063) (lf 119311039013063)) (node (lf 68727060930605) (lf 7969885229540465754124) (lf 68727060930605) (lf 68727060930605)) (lf 774708756574732316))) (node (node (node (lf 4765048839) (lf 112155286855734) (lf 4765048839) (lf 4765048839)) (node (lf 4362477609) (lf 810742494550982700) (lf 4362477609) (lf 4362477609)) (node (lf 7583965257) (lf 792723702625468452) (lf 7583965257) (lf 7583965257)) (node (lf 15638143161) (lf 7674674278363839266836) (lf 15638143161) (lf 15638143161))) (node (node (lf 1225023080049508360) (lf 116554004594755) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 4362543157) (lf 1008901980485500974) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 7674584199774221926408) (lf 6510288981) (lf 6510288981)) (node (lf 3457321) (lf 7969930278730879074340) (lf 3457321) (lf 3457321))) (node (node (lf 1237135) (lf 810733700068573212) (lf 1237135) (lf 1237135)) (node (lf 97926090784102505085681668) (lf 1008905279020580916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 6493920523659648335884) (lf 1876163) (lf 1876163)) (node (lf 3539285) (lf 8707908139066776682552) (lf 3539285) (lf 3539285))) (node (node (lf 15772000427) (lf 95663283355688) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 954868679890862144) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104396091565) (lf 6051207674188580175886) (lf 139104396091565) (lf 139104396091565)) (lf 954852741669879836))) (node (node (node (lf 4899282953) (lf 918839888039215168) (lf 4899282953) (lf 4899282953)) (node (lf 12148170899) (lf 1080958476085542956) (lf 12148170899) (lf 12148170899)) (node (lf 116562394103954) (lf 5460866824533992112136) (lf 116562394103954) (lf 116562394103954)) (node (lf 7584096321) (lf 8560027923010472411158) (lf 7584096321) (lf 7584096321))) (node (node (lf 5704687637) (lf 1080987066810892384) (lf 5704687637) (lf 5704687637)) (node (lf 1548467) (lf 9298059828740921819182) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 7305703361494888349704) (lf 680011) (lf 680011)) (node (lf 3506485) (lf 8707655927592038826022) (lf 3506485) (lf 3506485))) (node (node (lf 88255274378863047984037892) (lf 7822284264148849655836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848834) (lf 954868679756480566) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 7305649320498383061004) (lf 16443580645) (lf 16443580645)) (node (lf 3440993) (lf 8560262136579375169606) (lf 3440993) (lf 3440993))) (node (node (lf 90673421238059478307602444) (lf 116553870131240) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947140) (lf 1135017065582280776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16108044462) (lf 7674593210272011567118) (lf 16108044462) (lf 16108044462)) (lf 105564055535656))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 900825483422728232) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 1080973869248593992) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194609) (lf 7674638246268285353998) (lf 7584194609) (lf 7584194609))) (node (node (lf 13422895238) (lf 105564055715904) (lf 13422895238) (lf 13422895238)) (node (lf 31339638464533) (lf 7822284272944942678060) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 6789032397843495747592) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 7969786155846221561878) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 1135030264486920288) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 9298077843139431333934) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 9002803816279254106120) (lf 1728715) (lf 1728715)) (node (lf 3506487) (lf 8707691956389057855526) (lf 3506487) (lf 3506487))) (node (node (lf 125905692565637) (lf 7527172387765978988572) (lf 125905692565637) (lf 125905692565637)) (node (lf 109964519030918) (lf 918844280247222326) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906676901) (lf 9002749775282748817420) (lf 15906676901) (lf 15906676901)) (node (lf 3162467) (lf 8707836094666878156880) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1089541) (lf 1135001675037114412) (lf 1089541) (lf 1089541)) (node (lf 11142112670088899674126) (lf 1008918473160097832) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651140117478999998514) (lf 6051207677487115059220) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 112711552835717) (lf 954873077803057219) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 1008900880974069804) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 9002650693891923230728) (lf 134705007206597) (lf 134705007206597)) (node (lf 3522833) (lf 8560036937906308562980) (lf 3522833) (lf 3522833))) (node (node (lf 3825393673) (lf 1134992876326158364) (lf 3825393673) (lf 3825393673)) (node (lf 16980091061) (lf 900818886352879668) (lf 16980091061) (lf 16980091061)) (node (lf 15101304989) (lf 8560181037701221892104) (lf 15101304989) (lf 15101304989)) (node (lf 3195205) (lf 8560172052492199690288) (lf 3195205) (lf 3195205))) (node (node (lf 31338833174565) (lf 1134992876326469660) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745221) (lf 1008922871206674486) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145189) (lf 9002803818478277361676) (lf 16175145189) (lf 16175145189)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 98966985883700) (lf 13221601413) (lf 13221601413)) (node (lf 3288719401) (lf 1135030259721961512) (lf 3288719401) (lf 3288719401)) (node (lf 62128917192783) (lf 1135030259721961558) (lf 62128917192783) (lf 62128917192783)) (node (lf 134705544077493) (lf 8560027921910960783380) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1006739465) (lf 1080976073842098252) (lf 1006739465) (lf 1006739465)) (node (lf 11437233557518980268054) (lf 7822230230848925761582) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12617969311018801217558) (lf 7305586267904576503816) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3227941) (lf 8707691955289546227748) (lf 3227941) (lf 3227941))) (node (node (lf 10478164980977407000588) (lf 7379481341585722294300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 7822320306140008218676) (lf 581699) (lf 581699)) (node (lf 15101305041) (lf 6124958620587021942796) (lf 15101305041) (lf 15101305041)) (node (lf 3457357) (lf 8707746009480191049784) (lf 3457357) (lf 3457357))) (node (node (lf 57728186064937) (lf 954857684640038952) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147913) (lf 918839882334961728) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016824868412175078228012) (lf 8560262104693537964044) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 89620667088924))) (node (node (node (lf 10134610055) (lf 5771911222) (lf 10134610055) (lf 10134610055)) (node (lf 132503030849709) (lf 810742496698466348) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 828753594659684379) (lf 132506252353737) (lf 132506252353737)) (node (lf 2072701) (lf 7969876226739257507860) (lf 2072701) (lf 2072701))) (node (node (lf 82814444134824463330082835) (lf 1080980471888609364) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516157) (lf 864786791201767470) (lf 516157) (lf 516157)) (node (lf 15101272277) (lf 6494001586253917896712) (lf 15101272277) (lf 15101272277)) (node (lf 3457325) (lf 8707836070477622345764) (lf 3457325) (lf 3457325))) (node (node (lf 15033958556) (lf 864776894657511452) (lf 15033958556) (lf 15033958556)) (node (lf 112713432342661) (lf 8855392017465150701620) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 8707755023276515573828) (lf 3490135) (lf 3490135))) (node (node (lf 26941055131685) (lf 864790088797028392) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 1080969471202082880) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127393965) (lf 6493992582353198022670) (lf 139104127393965) (lf 139104127393965)) (lf 107212853395484)))) (node (node (node (node (lf 1335429) (lf 810742501865848876) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 105558888153128) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 112155958034508) (lf 112713566560397) (lf 112713566560397)) (node (lf 7583965233) (lf 7305739393590442262542) (lf 7583965233) (lf 7583965233))) (node (node (lf 13624254603) (lf 1008913531800387648) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 9298023798844391161900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 8559919828922833928200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293443) (lf 7969822184643240591382) (lf 3293443) (lf 3293443))) (node (node (lf 810733704834072708) (lf 774704900767809564) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 1135002771931119662) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 7969822176946659196936) (lf 6510321741) (lf 6510321741)) (node (lf 3440955) (lf 8707800042780114944038) (lf 3440955) (lf 3440955))) (node (node (lf 1026915284114751620) (lf 8265042150715703230492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 1008916274136809526) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 7305658327697637818380) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3228009) (lf 8707908156658962727000) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409392645) (lf 95663283527726) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 5772001320) (lf 11879702695) (lf 11879702695)) (node (lf 43435743043599) (lf 123151745466446) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936101522781798452) (lf 7674521155976508391444) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918828891447050372) (lf 1080973869248479299) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759956) (lf 8855392013067104190508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 6493920521460625080328) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3424537) (lf 7231916400593078714404) (lf 3424537) (lf 3424537))) (node (node (lf 5972860937) (lf 7084324429206577840156) (lf 5972860937) (lf 5972860937)) (node (lf 9298023808193998979228) (lf 1080962874132054068) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353229) (lf 8560226073697495678984) (lf 16980353229) (lf 16980353229)) (node (lf 3342661) (lf 8707755012281399296048) (lf 3342661) (lf 3342661))) (node (node (lf 26940786663433) (lf 9298113862040845713436) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 131948912230454) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957033566408) (lf 7969822179145682452492) (lf 131957033566408) (lf 131957033566408)) (lf 3473789))) (node (node (node (lf 1105927) (lf 1008913530995081268) (lf 1105927) (lf 1105927)) (node (lf 7583703087) (lf 7379481350381815316524) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418185) (lf 666609712476880908) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007225) (lf 6789149498030877360148) (lf 2007225) (lf 2007225))) (node (node (lf 5435940873) (lf 5772001347) (lf 5435940873) (lf 5435940873)) (node (lf 35737953558581) (lf 9297969756748374245422) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 8707538817509052563464) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 7969876235535350530084) (lf 3162407) (lf 3162407))) (node (node (lf 10537312397) (lf 8264925057125391384604) (lf 10537312397) (lf 10537312397)) (node (lf 1630403) (lf 918833285265195060) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 7305550241306580729868) (lf 942181) (lf 942181)) (node (lf 3408207) (lf 8707755016679445807160) (lf 3408207) (lf 3408207))) (node (node (lf 89464347826477860678582280) (lf 1135001672419213352) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906181) (lf 8855355995265201438784) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127639757) (lf 5534689832924518449166) (lf 139104127639757) (lf 139104127639757)) (lf 864776894858919964))) (node (node (node (lf 13355901063) (lf 131948912074806) (lf 13355901063) (lf 13355901063)) (node (lf 131953275027628) (lf 864785690750533676) (lf 131953275027628) (lf 131953275027628)) (node (lf 131956429430988) (lf 891813885987192859) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104597410012) (lf 8560226080294565445652) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12013723795) (lf 123158389325910) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 8855301942174068244526) (lf 516147) (lf 516147)) (node (lf 761939) (lf 7674593206973476683784) (lf 761939) (lf 761939)) (node (lf 3440943) (lf 9003074047650059616292) (lf 3440943) (lf 3440943))) (node (node (lf 1351843) (lf 954848888547098652) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 1135006070466068532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 6493929530858903093260) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 8707800059272789360708) (lf 3359067) (lf 3359067))) (node (node (lf 59926672416805) (lf 98961818288168) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 9298239982621621616704) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 7674584203072756809742) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1080953531236483100)))) (node (node (node (node (lf 1335431) (lf 900814494413422636) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 918844280247222312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 954875276960628812) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145169) (lf 8707691943194918322190) (lf 16175145169) (lf 16175145169))) (node (node (lf 1946263563) (lf 1135012670153392192) (lf 1946263563) (lf 1946263563)) (node (lf 101716973740181) (lf 8265042159511796252716) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 6493893499862860808200) (lf 119311307530389) (lf 119311307530389)) (node (lf 3514795) (lf 9002947939163911618582) (lf 3514795) (lf 3514795))) (node (node (lf 7822230220957683957892) (lf 864776894657396764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107757) (lf 9298113871936450363438) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 7305793433487435923464) (lf 8389369941) (lf 8389369941)) (node (lf 3375425) (lf 9003056034351061729318) (lf 3375425) (lf 3375425))) (node (node (lf 30239724216359) (lf 7822338307344378200092) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 112155958018102) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 9002758782482003574796) (lf 1908841) (lf 1908841)) (lf 3244397))) (node (node (node (lf 4630683653) (lf 1135002771931029550) (lf 4630683653) (lf 4630683653)) (node (lf 11745419407) (lf 116554004594728) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588720623630) (lf 1135030259721961550) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16980549861) (lf 9002686729286012026900) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 954875276826345539) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 8855446056262632734764) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834291348) (lf 7674512142180183867400) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3375389) (lf 8560081973902582349860) (lf 3375389) (lf 3375389))) (node (node (lf 1261056275651919880) (lf 7822194192156302082076) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1581121) (lf 864790089736650804) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 8707836055084459556872) (lf 6510338135) (lf 6510338135)) (node (lf 3293511) (lf 8560262124484747264048) (lf 3293511) (lf 3293511))) (node (node (lf 57727112241161) (lf 8855446047466539712540) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754491495030974873608) (lf 1135039055815114806) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1925291) (lf 7969876222341210996748) (lf 1925291) (lf 1925291)) (lf 3244417))) (node (node (node (lf 4764852231) (lf 105564055535670) (lf 4764852231) (lf 4764852231)) (node (lf 4362477613) (lf 8264925065921484406828) (lf 4362477613) (lf 4362477613)) (node (lf 7583965261) (lf 1062926485121359884) (lf 7583965261) (lf 7583965261)) (node (lf 16443580633) (lf 7969786154746709934100) (lf 16443580633) (lf 16443580633))) (node (node (lf 5436219405) (lf 131954482479182) (lf 5436219405) (lf 5436219405)) (node (lf 4362543159) (lf 95662746550318) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 6789140484234552836104) (lf 6510288983) (lf 6510288983)) (node (lf 3375401) (lf 7674737337554715590692) (lf 3375401) (lf 3375401))) (node (node (lf 14832345229) (lf 7084360458003596869660) (lf 14832345229) (lf 14832345229)) (node (lf 46734412161093) (lf 8855355988668131672116) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 8707502790911056789516) (lf 942187) (lf 942187)) (node (lf 3375445) (lf 8560262128882793775160) (lf 3375445) (lf 3375445))) (node (node (lf 3020251147) (lf 918829986595848232) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013001) (lf 1008911876090347584) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507057823949) (lf 7969660050658608447502) (lf 132507057823949) (lf 132507057823949)) (lf 918820090991370268))) (node (node (node (lf 335881) (lf 138551552344118) (lf 335881) (lf 335881)) (node (lf 1466419) (lf 954857684640120876) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 972891876976427088) (lf 5839167571) (lf 5839167571)) (node (lf 8389533793) (lf 7305649325995941199894) (lf 8389533793) (lf 8389533793))) (node (node (lf 1946329107) (lf 138549404860502) (lf 1946329107) (lf 1946329107)) (node (lf 417819) (lf 900815588757667886) (lf 417819) (lf 417819)) (node (lf 778323) (lf 9002758780282980319240) (lf 778323) (lf 778323)) (node (lf 3375413) (lf 7674638259462424887334) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 1134992876326273052) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 900825483422728246) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 6493992581253686394892) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163))) (node (node (lf 90673421238059478307651620) (lf 105557411676200) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 109956934778952) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175161519) (lf 9002749776382260445198) (lf 16175161519) (lf 16175161519)) (lf 1134992876326379548)))) (node (node (node (node (lf 1597579) (lf 1008900885470511148) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 1080973869248479272) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886822541) (lf 1008918473160179788) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856689) (lf 8707800029585975410702) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 42334217805837) (lf 918844288233209928) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 8265060173910305767468) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510599237781) (lf 7674485120582419595272) (lf 121510599237781) (lf 121510599237781)) (node (lf 3408145) (lf 7231871364596804927524) (lf 3408145) (lf 3408145))) (node (node (lf 10134634630) (lf 954848888546983964) (lf 10134634630) (lf 10134634630)) (node (lf 12953559197) (lf 8855446057362144362542) (lf 12953559197) (lf 12953559197)) (node (lf 8389369885) (lf 8707745983091911983112) (lf 8389369885) (lf 8389369885)) (node (lf 3506497) (lf 8707691961886615994416) (lf 3506497) (lf 3506497))) (node (node (lf 11678310562) (lf 9298077833243826683932) (lf 11678310562) (lf 11678310562)) (node (lf 57729259986953) (lf 5772001334) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 7674638245168773726220) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277173))) (node (node (node (lf 11074084997) (lf 900818892459933748) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 123151745466408) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 8855446078252865290324) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443547829) (lf 7231862348601457147924) (lf 16443547829) (lf 16443547829))) (node (node (lf 5301985295) (lf 1008918473160097859) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 7084360467899201519662) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 9002677715489687502856) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490077) (lf 7305739405685070168100) (lf 3490077) (lf 3490077))) (node (node (lf 237595) (lf 9297933718055750565916) (lf 237595) (lf 237595)) (node (lf 12953559217) (lf 8855301945472603127860) (lf 12953559217) (lf 12953559217)) (node (lf 6510321745) (lf 9003074032256896827400) (lf 6510321745) (lf 6510321745)) (node (lf 3457353) (lf 9003074054247129382960) (lf 3457353) (lf 3457353))) (node (node (lf 31338833158153) (lf 94561624227880) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035271) (lf 900825484362317888) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722466349) (lf 8560181039900245147660) (lf 62129722466349) (lf 62129722466349)) (lf 774704902311346204))) (node (node (node (lf 9597689991) (lf 112163272884278) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446953) (lf 7084360466799689891884) (lf 62126769446953) (lf 62126769446953)) (node (lf 7584096337) (lf 891802894427799588) (lf 7584096337) (lf 7584096337)) (node (lf 134155989614776) (lf 7969822183543728963604) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1225023082331226124) (lf 116561319477332) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 3825639465) (lf 1080959575597170734) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 7969732104954111623176) (lf 5973385289) (lf 5973385289)) (node (lf 3506473) (lf 8560226089090658467876) (lf 3506473) (lf 3506473))) (node (node (lf 1228942) (lf 810733700605444124) (lf 1228942) (lf 1228942)) (node (lf 97926681079912863791333380) (lf 1080962874132250676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 6789068428839538032652) (lf 1876131) (lf 1876131)) (node (lf 3359063) (lf 9003074058645175894072) (lf 3359063) (lf 3359063))) (node (node (lf 11745452171) (lf 1008901980485435432) (lf 11745452171) (lf 11745452171)) (node (lf 7969930299079227113608) (lf 8265096213702441074752) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057627309) (lf 6789077437138304417806) (lf 132507057627309) (lf 132507057627309)) (lf 954848888547205148))) (node (node (node (lf 9195012228) (lf 918839882200670272) (lf 9195012228) (lf 9195012228)) (node (lf 98968060313746) (lf 1135001672419295276) (lf 98968060313746) (lf 98968060313746)) (node (lf 1744981) (lf 5534653800828964536328) (lf 1744981) (lf 1744981)) (node (lf 211114554949728) (lf 8707601875600417259542) (lf 211114554949728) (lf 211114554949728))) (node (node (lf 46732801187861) (lf 1080987063388209219) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 918829986730311726) (lf 1548459) (lf 1548459)) (node (lf 614427) (lf 7674638242969750470664) (lf 614427) (lf 614427)) (node (lf 3359031) (lf 9002803832771928522790) (lf 3359031) (lf 3359031))) (node (node (lf 88255274414891845003001860) (lf 864776896133988380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 105558888153142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 7674584201973245181964) (lf 15638241477) (lf 15638241477)) (node (lf 3473761) (lf 8707836089169320017990) (lf 3473761) (lf 3473761))) (node (node (lf 97318390292645) (lf 5771804712) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 8265096218100487585864) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 8560036925811680657422) (lf 1974385) (lf 1974385)) (lf 109962102112296))))) (node (node (node (node (node (lf 1106053) (lf 131952334995496) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 918839882200645672) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 1135017065582346312) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161873) (lf 7969786151448175050766) (lf 7584161873) (lf 7584161873))) (node (node (lf 13422895236) (lf 105558888177728) (lf 13422895236) (lf 13422895236)) (node (lf 64325255864357) (lf 864785692227010604) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 7305541231908302716936) (lf 64327403610133) (lf 64327403610133)) (node (lf 3187075) (lf 9002803823975835500566) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 1135039058432458864) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 95663283617838) (lf 4362575917) (lf 4362575917)) (node (lf 14765670602) (lf 7231952413996934955016) (lf 14765670602) (lf 14765670602)) (node (lf 3522871) (lf 9002839861568947552294) (lf 3522871) (lf 3522871))) (node (node (lf 125906229436549) (lf 900805692616146972) (lf 125906229436549) (lf 125906229436549)) (node (lf 13356253318) (lf 109956397858870) (lf 13356253318) (lf 13356253318)) (node (lf 16443547845) (lf 6494001588452941152268) (lf 16443547845) (lf 16443547845)) (node (lf 3195235) (lf 9002983999846767853648) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1409359877) (lf 95662008352814) (lf 1409359877) (lf 1409359877)) (node (lf 11142112670088899641358) (lf 1080976068271767592) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8707854107422429315212) (lf 9298239989218691383372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 6124994653782087483412) (lf 2007157) (lf 2007157))) (node (node (lf 112711552966797) (lf 109956934729795) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 1135001672419491884) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 5534689829625983565832) (lf 121510330671253) (lf 121510330671253)) (node (lf 3358995) (lf 8707610890496253411364) (lf 3358995) (lf 3358995))) (node (node (lf 5972877321) (lf 6420241642551826022428) (lf 5972877321) (lf 5972877321)) (node (lf 12684992669) (lf 98961281433652) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 8707754990291166740488) (lf 14832804045) (lf 14832804045)) (node (lf 3227973) (lf 8707746005082144538672) (lf 3227973) (lf 3227973))) (node (node (lf 22542605918217) (lf 954848888681562140) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 1080980466318344246) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388489) (lf 7231952416195958210572) (lf 132506789388489) (lf 132506789388489)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 954862087988478004) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688745) (lf 1135039055815114792) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510223439) (lf 1135039055815114838) (lf 6510223439) (lf 6510223439)) (node (lf 1135041811574325428) (lf 8707601874500905631764) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3288457229) (lf 1135019267223158860) (lf 3288457229) (lf 3288457229)) (node (lf 11437260579666835849238) (lf 810743596210094126) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 12617996333166656798742) (lf 7674521149379438624776) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3260709) (lf 9002839860469435924516) (lf 3260709) (lf 3260709))) (node (node (lf 10478164998020038606868) (lf 7527055294175667142684) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 8265042163909842763828) (lf 614467) (lf 614467)) (node (lf 15101272273) (lf 6493893502061884063756) (lf 15101272273) (lf 15101272273)) (node (lf 3490125) (lf 9002893914660080746552) (lf 3490125) (lf 3490125))) (node (node (lf 57727649128457) (lf 94563771711528) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013061) (lf 7822338327135587500096) (lf 119311039013061) (lf 119311039013061)) (node (lf 139104396091627) (lf 8707836057283482812428) (lf 139104396091627) (lf 139104396091627)) (lf 85766403702812))) (node (node (node (lf 11208351879) (lf 123151745310774) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607919) (lf 8264952087519248678956) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898653896) (lf 891803993939427366) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8389566573) (lf 7674737328758622568468) (lf 8389566573) (lf 8389566573))) (node (node (lf 10134659219) (lf 1135023665269669972) (lf 10134659219) (lf 10134659219)) (node (lf 499763) (lf 7822284274044454305838) (lf 499763) (lf 499763)) (node (lf 14564368585) (lf 6789149491433807593480) (lf 14564368585) (lf 14564368585)) (node (lf 3506477) (lf 9002983975657512042532) (lf 3506477) (lf 3506477))) (node (node (lf 303139) (lf 900805692213346332) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 9298113875234985246772) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 8559955859918876213260) (lf 7315726437) (lf 7315726437)) (node (lf 3539287) (lf 9002902928456405270596) (lf 3539287) (lf 3539287))) (node (node (lf 59926672416811) (lf 900818886352863272) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 1135012667535835200) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 6789140487533087719438) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 1008892084880957468)))) (node (node (node (node (lf 1597573) (lf 864785697394393132) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 1008911876090232872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871693) (lf 1008918473160114252) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177961) (lf 7674674275065304383502) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476787339) (lf 1080969474624847936) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 7527172396562072010796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 8707493781512778776584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3350935) (lf 8707691947592964833302) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 783712100156768284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074909) (lf 954858784286212142) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 8560117987306438590472) (lf 8389402717) (lf 8389402717)) (node (lf 3473723) (lf 9002947947960004640806) (lf 3473723) (lf 3473723))) (node (node (lf 1026919682161262724) (lf 8855337961075482624028) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259987013) (lf 1080973869248479286) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7969741114352389636108) (lf 7047274567) (lf 7047274567)) (node (lf 3309929) (lf 9003074076237361938520) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 1008901984982138926) (lf 2483134469) (lf 2483134469)) (node (lf 11879702671) (lf 123151745400872) (lf 11879702671) (lf 11879702671)) (node (lf 52232104501263) (lf 131948912230478) (lf 52232104501263) (lf 52232104501263)) (node (lf 13724936101522781667380) (lf 7969669061156398088212) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 918828892453707914) (lf 1135017065582231619) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002839869819446395028) (lf 1008900880974135340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 6789068426640514777096) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3473689) (lf 7305703376888051138596) (lf 3473689) (lf 3473689))) (node (node (lf 5973155861) (lf 7379472334386467536924) (lf 5973155861) (lf 5973155861)) (node (lf 4362592311) (lf 1135006070465806388) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 8707800026287440527368) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 7969930285327948841008) (lf 3162439) (lf 3162439))) (node (node (lf 57727649128487) (lf 1008892084881113116) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 138546787303478) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 8560117989505461846028) (lf 7315742795) (lf 7315742795)) (lf 3539325))) (node (node (node (lf 2617319431) (lf 1080962877555081268) (lf 2617319431) (lf 2617319431)) (node (lf 35737416605737) (lf 7527055302971760164908) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436448841) (lf 666609718919331852) (lf 5436448841) (lf 5436448841)) (node (lf 1908953) (lf 8560036929110215540756) (lf 1908953) (lf 1908953))) (node (node (lf 5436219407) (lf 123151745400899) (lf 5436219407) (lf 5436219407)) (node (lf 31339772813353) (lf 864786790262161454) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106603593) (lf 9002686722688942260232) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 8560172045895129923620) (lf 3211559) (lf 3211559))) (node (node (lf 12684861589) (lf 8855220867485170778140) (lf 12684861589) (lf 12684861589)) (node (lf 1663171) (lf 7822338320538517733428) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 7674485122781442850828) (lf 827459) (lf 827459)) (node (lf 3457359) (lf 9002902921859335503928) (lf 3457359) (lf 3457359))) (node (node (lf 89464347826477860678565896) (lf 95661135872040) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502109321) (lf 9298077853035035983936) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639725) (lf 6051198666989325418510) (lf 139104127639725) (lf 139104127639725)) (lf 900805692213452828))) (node (node (node (lf 13356032135) (lf 131954482479158) (lf 13356032135) (lf 13356032135)) (node (lf 1080969475564880044) (lf 900814488306368556) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429430984) (lf 891820486613844036) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104597409980) (lf 6125057705276382412822) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 14161207443) (lf 131952334995542) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 9298023799943902789678) (lf 516139) (lf 516139)) (node (lf 761931) (lf 7969741112153366380552) (lf 761931) (lf 761931)) (node (lf 3457327) (lf 6789194543922755797030) (lf 3457327) (lf 3457327))) (node (node (lf 1368227) (lf 85767678771228) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 8855446060660679245876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 6789077436038792790028) (lf 7315693637) (lf 7315693637)) (node (lf 3391835) (lf 8560262135479863541828) (lf 3391835) (lf 3391835))) (node (node (lf 59926672416781) (lf 1008905279020367912) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053954476615417994) (lf 918844280381472840) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 7969732108252646506510) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1080949679992627228)))) (node (node (node (node (lf 1597575) (lf 900814488306475052) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 954873077803057192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 8265096220299510841420) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145137) (lf 7674737325460087685134) (lf 16175145137) (lf 16175145137))) (node (node (lf 3020136461) (lf 1135012667535679552) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025331) (lf 8855337969871575646252) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470319301) (lf 6789041405042750504968) (lf 134704470319301) (lf 134704470319301)) (node (lf 3547567) (lf 8707836062781040951318) (lf 3547567) (lf 3547567))) (node (node (lf 954862087519248516) (lf 900805692213231644) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107741) (lf 1008901980485763118) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 7674728314962298044424) (lf 6241820701) (lf 6241820701)) (node (lf 3408193) (lf 7674674293757002055728) (lf 3408193) (lf 3408193))) (node (node (lf 88859811084653856798556166) (lf 918820091662532636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 1008918473160097846) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129453998121) (lf 6789194529629104635916) (lf 62129453998121) (lf 62129453998121)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 98966985687092) (lf 4630814725) (lf 4630814725)) (node (lf 792729753094504590) (lf 1008922871206674472) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12322848423588720590862) (lf 1135039055815114830) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16980549845) (lf 6125057704176870785044) (lf 16980549845) (lf 16980549845))) (node (node (lf 3154239499) (lf 954875284275494988) (lf 3154239499) (lf 3154239499)) (node (lf 31339772796951) (lf 9298167914032467279916) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 7969660047360073564168) (lf 48934106587207) (lf 48934106587207)) (node (lf 3391773) (lf 8707655926492527198244) (lf 3391773) (lf 3391773))) (node (node (lf 1261056277933637652) (lf 774704903586414620) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362543153) (lf 7822284277342989189172) (lf 4362543153) (lf 4362543153)) (node (lf 6510338127) (lf 9002983960264349253640) (lf 6510338127) (lf 6510338127)) (node (lf 3342663) (lf 8707836077074692112432) (lf 3342663) (lf 3342663))) (node (node (lf 31339370061861) (lf 9298167905236374257692) (lf 31339370061861) (lf 31339370061861)) (node (lf 119310502125765) (lf 7527172407557188288576) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 8560172032700990390284) (lf 1941613) (lf 1941613)) (lf 89620666974236))) (node (node (node (lf 2617434119) (lf 105557613084726) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446957) (lf 8855220876281263800364) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 972858891627593748) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443580601) (lf 8707655917696434176020) (lf 16443580601) (lf 16443580601))) (node (node (lf 5436219401) (lf 138546787237955) (lf 5436219401) (lf 5436219401)) (node (lf 3825655849) (lf 954858784151748654) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 7231862342004387381256) (lf 5973401673) (lf 5973401673)) (node (lf 3408169) (lf 7969885242734605287460) (lf 3408169) (lf 3408169))) (node (node (lf 103914386137229) (lf 7379508363183486566428) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734143692805) (lf 9298077846437966217268) (lf 46734143692805) (lf 46734143692805)) (node (lf 106994141370981130044981282) (lf 5534689831825006821388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391829) (lf 8707836081472738623544) (lf 3391829) (lf 3391829))) (node (node (lf 11745468587) (lf 95662746484776) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 1080969471202017344) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823917) (lf 8707529813608332689422) (lf 132507057823917) (lf 132507057823917)) (lf 85767142006812))) (node (node (node (lf 598025) (lf 900825489529700416) (lf 598025) (lf 598025)) (node (lf 3691421747) (lf 94563771793452) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 1098997064119549979) (lf 5839151123) (lf 5839151123)) (node (lf 8389533761) (lf 7674584207470803320854) (lf 8389533761) (lf 8389533761))) (node (node (lf 3557007381) (lf 138546787303491) (lf 3557007381) (lf 3557007381)) (node (lf 1007667) (lf 8265042160611307880494) (lf 1007667) (lf 1007667)) (node (lf 778315) (lf 6789194527430081380360) (lf 778315) (lf 778315)) (node (lf 3391797) (lf 7969786164642314584102) (lf 3391797) (lf 3391797))) (node (node (lf 29140078370853) (lf 7379562406379015110684) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 918839882200645686) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 6789140486433576091660) (lf 6778560549) (lf 6778560549)) (node (lf 3375457) (lf 8560226107782356140102) (lf 3375457) (lf 3375457))) (node (node (lf 90673421184014633310388236) (lf 112155286749224) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1008916274136858696) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974447) (lf 6494001589552452780046) (lf 1974447) (lf 1974447)) (lf 94568939094056)))) (node (node (node (node (lf 1335443) (lf 1008900880973979692) (lf 1335443) (lf 1335443)) (node (lf 91276186993368266130636814) (lf 1135017065582231592) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132676) (lf 1080976068271849548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 9002947934765865107470) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95118293049483) (lf 109956397858883) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447589) (lf 8855355984270085161004) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 7969633025762309292040) (lf 134704738771141) (lf 134704738771141)) (node (lf 3440913) (lf 7305658340891777351716) (lf 3440913) (lf 3440913))) (node (node (lf 1543675913) (lf 85767678656540) (lf 1543675913) (lf 1543675913)) (node (lf 16980123837) (lf 9298167915131978907694) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 9002893888271801679880) (lf 15101305045) (lf 15101305045)) (node (lf 3522881) (lf 9002839867066505691184) (lf 3522881) (lf 3522881))) (node (node (lf 11208507526) (lf 85767678967836) (lf 11208507526) (lf 11208507526)) (node (lf 48933703852101) (lf 123151745400886) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282128667113555558440) (lf 7969786150348663422988) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 900818886352986164) (lf 13221568645) (lf 13221568645)) (node (lf 3288719405) (lf 131948912230440) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434573) (lf 9298167936022699835476) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443416757) (lf 7305649324896429572116) (lf 16443416757) (lf 16443416757))) (node (node (lf 11745222795) (lf 1008918479804039244) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 7379508373079091216430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12617996333166656897094) (lf 6124994647185017716744) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3522845) (lf 7674674287159932289060) (lf 3522845) (lf 3522845))) (node (node (lf 221203) (lf 6641611578635998052380) (lf 221203) (lf 221203)) (node (lf 12953526449) (lf 9298023803242437673012) (lf 12953526449) (lf 12953526449)) (node (lf 6510288977) (lf 5460875833932270125068) (lf 6510288977) (lf 6510288977)) (node (lf 3539273) (lf 7305793459875714990136) (lf 3539273) (lf 3539273))) (node (node (lf 57728185999397) (lf 864785690750451752) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 8265042170506912530496) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 8707754992490189996044) (lf 68726792233005) (lf 68726792233005)) (lf 783712101566103580))) (node (node (node (lf 10134560903) (lf 5235040310) (lf 10134560903) (lf 10134560903)) (node (lf 7583703081) (lf 7379508371979579588652) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556937) (lf 936838887815544859) (lf 123709085556937) (lf 123709085556937)) (node (lf 1024123) (lf 9002839851673342902292) (lf 1024123) (lf 1024123))) (node (node (lf 1225023082331226120) (lf 1008922871206674499) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 4362543145) (lf 1135002771930923054) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 8560027915313891016712) (lf 6510288969) (lf 6510288969)) (node (lf 3375405) (lf 8707800041680603316260) (lf 3375405) (lf 3375405))) (node (node (lf 1581213) (lf 8264952078723155656732) (lf 1581213) (lf 1581213)) (node (lf 97926681115941660810297348) (lf 1135006070466002996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315)) (node (lf 3408215) (lf 7674737355146901635140) (lf 3408215) (lf 3408215))) (node (node (lf 15772016811) (lf 1080959575597105192) (lf 15772016811) (lf 15772016811)) (node (lf 8560226109437932765320) (lf 8855392024062220468288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 7674521152677973508110) (lf 139104127590605) (lf 139104127590605)) (lf 954870333855924252))) (node (node (node (lf 109960357789828) (lf 105558351306816) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 7379562415175108132908) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 6051162634893771505672) (lf 64327135158341) (lf 64327135158341)) (node (lf 211114554949696) (lf 6494001593950499291158) (lf 211114554949696) (lf 211114554949696))) (node (node (lf 99516339626131) (lf 1080987068958376032) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 918829987267182638) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 7969786148149640167432) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3408183) (lf 7674674288259443916838) (lf 3408183) (lf 3408183))) (node (node (lf 88255274414894044026257412) (lf 8265006121918684200988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 1008911876090232886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 7969732107153134878732) (lf 15638241445) (lf 15638241445)) (node (lf 3490145) (lf 9002983994349209714758) (lf 3490145) (lf 3490145))) (node (node (lf 97318390292621) (lf 123151745204264) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 8855392028460266979400) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194665) (lf 8707610878401625505806) (lf 7584194665) (lf 7584194665)) (lf 5771911208))))) (node (node (node (node (node (lf 1138821) (lf 138549404860456) (lf 1138821) (lf 1138821)) (node (lf 103915728511117) (lf 105558351282216) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 8855446071655795523656) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161841) (lf 8560081961807954444302) (lf 7584161841) (lf 7584161841))) (node (node (lf 9597722763) (lf 1008911880586788928) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 8265006130714777223212) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 7674476113383164837896) (lf 51132995510293) (lf 51132995510293)) (node (lf 3195139) (lf 7305739397988488773654) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 1135039055815114819) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575901) (lf 1008901980485697582) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 7305739390291907379208) (lf 1810525) (lf 1810525)) (node (lf 3359035) (lf 7969876236634862157862) (lf 3359035) (lf 3359035))) (node (node (lf 810742502000967812) (lf 7822320292945868685340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 954873077803057206) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 6789149493632830849036) (lf 16443547813) (lf 16443547813)) (node (lf 3178857) (lf 8707908152260916215888) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 864786796906020910) (lf 2483101701) (lf 2483101701)) (node (lf 11142112669538808283150) (lf 1135019264605519912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898083468) (lf 116554004594766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 6493929535256949604372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 774704907278172292) (lf 1008916280780783688) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 954857684774584364) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 6051198663690790535176) (lf 134704470204565) (lf 134704470204565)) (node (lf 3375385) (lf 9002758795676143108132) (lf 3375385) (lf 3375385))) (node (node (lf 5973155863) (lf 6641602571436743295004) (lf 5973155863) (lf 5973155863)) (node (lf 16980091053) (lf 98961818304564) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 9002902895471056437256) (lf 16980353237) (lf 16980353237)) (node (lf 3260741) (lf 7969885249331675054128) (lf 3260741) (lf 3260741))) (node (node (lf 57727112241189) (lf 8265096193911231774748) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 1135023662652096566) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 7305739392490930634764) (lf 15638241481) (lf 15638241481)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 98966985949236) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 783720896786710572) (lf 4362477615) (lf 4362477615)) (node (lf 7583965263) (lf 9298240000213807661152) (lf 7583965263) (lf 7583965263)) (node (lf 2007273) (lf 9002749779680795328532) (lf 2007273) (lf 2007273))) (node (node (lf 5435940877) (lf 1135019264605519939) (lf 5435940877) (lf 5435940877)) (node (lf 11437260579116744491030) (lf 8264952088618760306734) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12617996332616565440534) (lf 7969669054559328321544) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3309861) (lf 7305793448880598712356) (lf 3309861) (lf 3309861))) (node (node (lf 10478164998020038606860) (lf 783712102304301084) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 680003) (lf 8855337974269622157364) (lf 680003) (lf 680003)) (node (lf 123709823844560) (lf 6789041407241773760524) (lf 123709823844560) (lf 123709823844560)) (node (lf 3539277) (lf 7674737348549831868472) (lf 3539277) (lf 3539277))) (node (node (lf 57728185999369) (lf 1008900880973791272) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 918839882871832640) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057873101) (lf 8707908114877520871436) (lf 132507057873101) (lf 132507057873101)) (lf 107212853133340))) (node (node (node (lf 13355835527) (lf 123158389325878) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607917) (lf 8855247897879028072492) (lf 132504104607917) (lf 132504104607917)) (node (lf 123159329734856) (lf 828759092217905179) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389500989) (lf 8560181044298291658772) (lf 8389500989) (lf 8389500989))) (node (node (lf 12013707411) (lf 1135023662652096579) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 864786791738638382) (lf 499755) (lf 499755)) (node (lf 15101272265) (lf 7231871349203642138632) (lf 15101272265) (lf 15101272265)) (node (lf 3359023) (lf 8707908128071660404772) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 918820090991263772) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 1008905279020646452) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 6051207673089068548108) (lf 7852597349) (lf 7852597349)) (node (lf 3211609) (lf 7969930296323065118788) (lf 3211609) (lf 3211609))) (node (node (lf 24741897609229) (lf 98961281417256) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302231115) (lf 8855446067257749012544) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368016167084) (lf 7231862345302922264590) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1008913529384468508)))) (node (node (node (node (lf 1138823) (lf 864785690951942188) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 1080969471201902632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 1080976068271784012) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177937) (lf 7969822180245194080270) (lf 16175177937) (lf 16175177937))) (node (node (lf 13624270987) (lf 1080969471201927232) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593222676) (lf 900814488709169196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400632852) (lf 6051171642093026263048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3449251) (lf 7969930271034297679894) (lf 3449251) (lf 3449251))) (node (node (lf 954862087519248530) (lf 810733698323644444) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107765) (lf 8265096203806836424750) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 8707691939896383438856) (lf 6510321693) (lf 6510321693)) (node (lf 3506491) (lf 8560262118987189125158) (lf 3506491) (lf 3506491))) (node (node (lf 8412526040113556504708) (lf 9298059818845317169180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1135017065582231606) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 8560036924712169029644) (lf 7047274535) (lf 7047274535)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 1008901980485607470) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 131948912164904) (lf 11745452199) (lf 11745452199)) (node (lf 12322848423588720623686) (lf 138546787303502) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 13724904574675183108148) (lf 8559964871516177481748) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7527046286980775231620) (lf 112155421147203) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857884217955877012) (lf 1080958476085805100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 7231790284410349322248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3490073) (lf 7674638258362913259556) (lf 3490073) (lf 3490073))) (node (node (lf 5973155849) (lf 7527046286976412385308) (lf 5973155849) (lf 5973155849)) (node (lf 4362592303) (lf 7379562419573154644020) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 9002947931467330224136) (lf 16980353181) (lf 16980353181)) (node (lf 3211591) (lf 8560226095687728234544) (lf 3211591) (lf 3211591))) (node (node (lf 31338833174537) (lf 1080949679992782876) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745161) (lf 1080987063388209206) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941739) (lf 9002839847275296391180) (lf 1941739) (lf 1941739)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 1080962874132160564) (lf 4764803079) (lf 4764803079)) (node (lf 3288703017) (lf 783720898397323308) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192781) (lf 675616918174089228) (lf 62128917192781) (lf 62128917192781)) (node (lf 1908921) (lf 6789194534027151147028) (lf 1908921) (lf 1908921))) (node (node (lf 3288440841) (lf 123158389325902) (lf 3288440841) (lf 3288440841)) (node (lf 3825655861) (lf 900815587817996334) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 6125057697579801018376) (lf 5973401685) (lf 5973401685)) (node (lf 3309863) (lf 8707745998485074772004) (lf 3309863) (lf 3309863))) (node (node (lf 14832345237) (lf 9297942725255005323292) (lf 14832345237) (lf 14832345237)) (node (lf 1728707) (lf 918833285802065972) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 7969633027961332547596) (lf 942183) (lf 942183)) (node (lf 3490127) (lf 8560226100085774745656) (lf 3490127) (lf 3490127))) (node (node (lf 1400875) (lf 864786790262095912) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 954868679756595264) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 6789068429939049660430) (lf 130307900154029) (lf 130307900154029)) (lf 900827138327379996))) (node (node (node (lf 1122313) (lf 138549404860470) (lf 1122313) (lf 1122313)) (node (lf 131954281685166) (lf 918828887084285996) (lf 131954281685166) (lf 131954281685166)) (node (lf 1080987069898653896) (lf 1044943973456347206) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104597278908) (lf 6493992586751244533782) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 14161436819) (lf 131948912230467) (lf 14161436819) (lf 14161436819)) (node (lf 516123) (lf 7527172397661583638574) (lf 516123) (lf 516123)) (node (lf 1007709) (lf 8560036922513145774088) (lf 1007709) (lf 1007709)) (node (lf 3506479) (lf 7231916401692590342182) (lf 3506479) (lf 3506479))) (node (node (lf 1400995) (lf 1008892084880850972) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 9298167918430513791028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693605) (lf 7674521151578461880332) (lf 7315693605) (lf 7315693605)) (node (lf 3440987) (lf 8707836088069808390212) (lf 3440987) (lf 3440987))) (node (node (lf 59926403915789) (lf 1080962874132037672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 7822338331533634011208) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 8560027918612425900046) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1080971123422527516)))) (node (node (node (node (lf 1204363) (lf 918828892922937388) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 109956934729768) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 8855392030659290234956) (lf 130306960629957) (lf 130306960629957)) (node (lf 16174948529) (lf 7969930266636251168782) (lf 16174948529) (lf 16174948529))) (node (node (lf 5167620109) (lf 1135014321366990912) (lf 5167620109) (lf 5167620109)) (node (lf 99517816152213) (lf 9298059827641410191404) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 7231763262812585050120) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 6494001601647080685604) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 918820090991149084) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 1080959575597432878) (lf 12953559221) (lf 12953559221)) (node (lf 8389369933) (lf 7969876220142187741192) (lf 8389369933) (lf 8389369933)) (node (lf 3440961) (lf 7969822198936891752496) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120682653817520134) (lf 8265060165114212745244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 1080976068271767606) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 7231916387398939181068) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 98960543236148) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 1080980466318344232) (lf 1450033) (lf 1450033)) (node (lf 12322848423038629232654) (lf 1080980466318360660) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16980549813) (lf 6493992585651732906004) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301723147) (lf 112155958018115) (lf 5301723147) (lf 5301723147)) (node (lf 34638441930775) (lf 9298239971626505338924) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106587159) (lf 8559955857719852957704) (lf 48934106587159) (lf 48934106587159)) (node (lf 3440925) (lf 9002803831672416895012) (lf 3440925) (lf 3440925))) (node (node (lf 1261056277933637640) (lf 8264916049926136627228) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 11806208975238779568176) (lf 864790090273521716) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054863) (lf 8707908112678497615880) (lf 6376054863) (lf 6376054863)) (node (lf 3375433) (lf 8707908134668730171440) (lf 3375433) (lf 3375433))) (node (node (lf 26940786647049) (lf 9298239962830412316700) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 900825483825446976) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930637) (lf 8707745985290935238668) (lf 68727060930637) (lf 68727060930637)) (lf 85766403588124))) (node (node (node (lf 4764917767) (lf 109955995164726) (lf 4764917767) (lf 4764917767)) (node (lf 7583703085) (lf 9297942734051098345516) (lf 7583703085) (lf 7583703085)) (node (lf 6510223433) (lf 792723697592205339) (lf 6510223433) (lf 6510223433)) (node (lf 16443449529) (lf 7305739396888977145876) (lf 16443449529) (lf 16443449529))) (node (node (lf 1225005487863463944) (lf 138551552344142) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 35737953542185) (lf 95663283421230) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 7305649318299359805448) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424553) (lf 8560181053094384680996) (lf 3424553) (lf 3424553))) (node (node (lf 990895282651824268) (lf 7527082315773431414812) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681115943860034904130) (lf 98961818501172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 6051198665889813790732) (lf 1925349) (lf 1925349)) (node (lf 3424597) (lf 9002983986652628320312) (lf 3424597) (lf 3424597))) (node (node (lf 11611234443) (lf 954858784151683112) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 1135012667535769664) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091597) (lf 9002677718788222386190) (lf 139104396091597) (lf 139104396091597)) (lf 107212853329948))) (node (node (node (lf 4899282953) (lf 900825483422752832) (lf 4899282953) (lf 4899282953)) (node (lf 7717969971) (lf 1008900880973873196) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 5239505895649074839560) (lf 14295916691) (lf 14295916691)) (node (lf 8389402689) (lf 7969732112650693017622) (lf 8389402689) (lf 8389402689))) (node (node (lf 5704491029) (lf 138551552344150) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558540946620442) (lf 8855337970971087274030) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778267) (lf 7231916385199915925512) (lf 778267) (lf 778267)) (node (lf 3424565) (lf 8560081975002093977638) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414894044227608610) (lf 7527136358968959959068) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630687948871) (lf 105558351282230) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906709733) (lf 7231862344203410636812) (lf 15906709733) (lf 15906709733)) (node (lf 3408225) (lf 8707800060372300988486) (lf 3408225) (lf 3408225))) (node (node (lf 90673421238059478307651596) (lf 5234933800) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 1080973869248528456) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925295) (lf 6789149494732342476814) (lf 1925295) (lf 1925295)) (lf 98966985670696)))) (node (node (node (node (lf 1597587) (lf 1008913530458210348) (lf 1597587) (lf 1597587)) (node (lf 11142112670088899674150) (lf 112155421147176) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 8117504253868195217548) (lf 1135019264605601868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 8707908115977032499214) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 95118293049477) (lf 109964249645128) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447573) (lf 9298077842039919706156) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 8559928836122088685576) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457297) (lf 7674593222366639472676) (lf 3457297) (lf 3457297))) (node (node (lf 3825393685) (lf 1008892084880736284) (lf 3825393685) (lf 3825393685)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 7674737322161552801800) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567))) (node (node (lf 95668720124038) (lf 1008892084881047580) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729796874309) (lf 131948912164918) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960348811304) (lf 8560081960708442816524) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 918833290969448500) (lf 10000375941) (lf 10000375941)) (node (lf 62125695688749) (lf 138546787303464) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436465229) (lf 9298239993616737894484) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461493) (lf 7674584206371291693076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 1080976071694614604) (lf 11745222791) (lf 11745222791)) (node (lf 11437260579666835947558) (lf 7527082325669036064814) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 103366625961301253300994070) (lf 6493929528659879837704) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3178789) (lf 7969822192339821985828) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 783712100693688348) (lf 1286173) (lf 1286173)) (node (lf 106115490054320) (lf 7527172400960118521908) (lf 106115490054320) (lf 106115490054320)) (node (lf 12986944728738600517712) (lf 5534662810227242549260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391821) (lf 7674728341350577111096) (lf 3391821) (lf 3391821))) (node (node (lf 57727112224777) (lf 900814488306286632) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906183) (lf 8855337980866691924032) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016824881924623630630988) (lf 7969930265536739541004) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 810737553593761820))) (node (node (node (lf 11208302727) (lf 116553870237750) (lf 11208302727) (lf 11208302727)) (node (lf 7583834161) (lf 7527082324569524437036) (lf 7583834161) (lf 7583834161)) (node (lf 132505178579145) (lf 936838890701586468) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007731) (lf 7305793440084505690132) (lf 1007731) (lf 1007731))) (node (node (lf 1225023082331209736) (lf 1008922877850550356) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 12953526453) (lf 7379562416274619760686) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210438565960) (lf 8707601867903835865096) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3391789) (lf 9002947946860493013028) (lf 3391789) (lf 3391789))) (node (node (lf 1843357) (lf 8855247889082935050268) (lf 1843357) (lf 1843357)) (node (lf 117111747322053) (lf 954862082821095476) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 7305577262904345001996) (lf 1925283) (lf 1925283)) (node (lf 3424599) (lf 7969885260326791331908) (lf 3424599) (lf 3424599))) (node (node (lf 8633859947400709554314) (lf 1135002771930857512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8560262138234951729288) (lf 9298113881832055013440) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 7969669057857863204878) (lf 139104127590573) (lf 139104127590573)) (lf 89620667351068))) (node (node (node (lf 109960357789828) (lf 954868685058244672) (lf 109960357789828) (lf 109960357789828)) (node (lf 29140480991253) (lf 7527136367765052981292) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 6124949611188743929864) (lf 46734814781461) (lf 46734814781461)) (node (lf 211114554818624) (lf 6789149499130388987926) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 117108525670547) (lf 1135030262339436640) (lf 117108525670547) (lf 117108525670547)) (node (lf 12617924778) (lf 8265060175009817395246) (lf 12617924778) (lf 12617924778)) (node (lf 1810643) (lf 8560081958509419560968) (lf 1810643) (lf 1810643)) (node (lf 3424567) (lf 7969822193439333613606) (lf 3424567) (lf 3424567))) (node (node (lf 99517413499013) (lf 8855301932278463594524) (lf 99517413499013) (lf 99517413499013)) (node (lf 13423403202) (lf 1080969471201902646) (lf 13423403202) (lf 13423403202)) (node (lf 16443613413) (lf 8560027917512914272268) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 8707908146763358076998) (lf 3514795) (lf 3514795))) (node (node (lf 130304007577771) (lf 131948911968296) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 9298113886230101524552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722695761) (lf 9002758783581515202574) (lf 62129722695761) (lf 62129722695761)) (lf 123156241842216))))))
set_option maxRecDepth 524288 in
private def p28644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127c2508ec91af640f2824d03b2159080610082fe9af700a4012856906821e243d1872306b60fbc06790491af53eae03090a89db701ac838449389261412041c34b1f550096041834b004a0dfe1c3837e81073b6c84c908319b242ac0418ed8a157193476d50839da6009476d8399071e3b64764865920d642aa041c08300ba049c73a47918f461e42041ced3004a0e1c76d80830cb2420a856c0cf1af5020e7698083004a0e1c841ced907163b241cc90a719b1020e01283872106020c66c50839da63af40128edb071e3b24841906b8af641aa855d0831d79429e01e807ca10704a471f506b893e41aa383c7af0e0e0bda830cebd0967048c66c40259db612cc012806b00c239d466c90610cb2420a83ac33d04e141860308cd900d64182807c4a1201e3b22012cedb0966193c012506d84520bfa012c0251d7a017473a9043214d009675e8ed319b2009483a4721829604341af80a8804b3af4025906100d2018c74f8deb0b2206bc0128343025238fc061878f1af61e8481d872120d9424e2bb85af0c1a17a2836c4a120d913fe15c906e8967424c66c807b0012046c8498cd91db601ec01c8e3f20863b640908e7487030d2c1e18380833b05b40ce44af895e13fc25950a9807201f2853c1271db1428e09090a286df0d241b750a58aae17e2851ce3f214300e403d509f806e01ea84ec03700f9424e8498edaa11b0ae40cb47858692010c84644a1893e12843c28ec8a1370a7c14982fea133193c75e50978a3a151a84ac0c31af5424e3278ebd0c9a41d2848c14b0151417682e8732a11f005c00480a6a11b106c1b6440b8832102c282508b84320302830d0611d79412601f80c9209237aa844c14b007e02a23c2c5711dbd15563d187850aa9421e04380c0a10b052c0865083824a3b62840c017015d41fe2d785e8a0fb0d04014835ca0f716bc2fc50798c1a17e2835c34920d541de0ee82fe822705540895075825e3b62839c02920a941c61a583bf070141ae023906aa0df059c2c88196a0db11ec24f835d1d9100960118029004a38fc764849f069215ec835c3cb06dd41a60978ebca077052c01f80b08f1f059c81d42078f1e1b420fec20703fa0bfa833c11906f941960a58162a0c73f3c3975061824639d282fc2a5022141763b986cea0af1ccc82b8596a0b7082482d4edda0b2167476e856904123b2482dc41b015541662b2859ca0af1dcc3c65055868215c4240835ca0a705646f550518bee1582036c06d1fb1413e2c28560a09b120c1ae449d8b0a12748074f9b86923e6a825c03f2093052c811478f8e221e3c2cc438380c20e0a823c1670b1e01540cb504586960dfa821c3d701090ac60338380855b0ac417c82ac833b01b40ce5041806e01ec00780aaa07f05ac02081868bdf039408545eb8bde155c2f547ab8f561b8e3cb86e2a07b16342ce503b8d961cb40ca80bb203940e60e88222a06f16240c75035892e1412819c087014d0ff635183fd0e3e1d1a818c44708b6114c606502f8132265a816c0e5022140ae08382aaa05303040eb80870429409e1a4851d0a3e0dc237fc79f0dfd4096107821703ae02a2811c08701514086149810aa03f004c2b0501d8b22406e1a1837aa0330d0c02c837c8f371b143cac7950f35405e023810ca02b039c08550138f061e1a808c1d504691ea63d487578f3e1d5a807c349079a00f41b7500d82ca00b42b5817ca0173104804c4451859401e1a0835a86f30d0c1bc50058f421cb20bcc16502f1400e02e807ca0030d042b4839f06b53ffe0ea82fe9ffb15a41d1859c8c83190433740b181ca0432056c0ad000e02c27fdc52506be107a7fcc5a908be1882201c31d0a4219c42d7811487fb0ff427684029fef14ac33841158cde19c42bf8560821f043c0048114810b021400280829feb01740414689808e0daa343c0030d121a1a7f9c5b107d93fc603583849fdf1de4355c79f0d553fb62bd83689fd715ac0bc44a382da06720a6c14d0215125624a84a30a093fa629284229fcf011c0884fe58f421e1a7f1c0e502353f8636087889fbf1624024836c8e531dcc39446c18f461b027eec3bb1fb11b2607382fe8d1b1a343644fdb812e026449c47698f2a1da27ecc34b07013f5e28d850f15693f5609f81628e931d243d78774870b0d2c1c2419f82da067a7e9c51f08ba107a3cec7af0e911e4e3ce87929fa3147c20f47b38f3a1eca7e7c7a30e453f363ba875b8f5e1d6a3a6c6a10eed1a46348874c8dbf1e9c36f46978d2e1d2421a4fcb9f92131a3b1c77f0ec51a3e347875e9f931d8c3bf87029f8f14ac21247678e461e8c3b34fc58dee1e7c35b4fc38e461e8c3c44fc180e633427dfc5af0bcd3ef617282c09f7705bc0b882fe9f7307541094fb784be094c54a4f9d865a3e7235ac7150d431e9c35a46938d261a827dac7150deb1e9c37a4fb3869a0d3c2824fb188e613027d7c0a302fe08527d6c2911f493eae03583809f5316e40fb4fa786120c1c4c74fa583aa0c7c17f4fa38276146c0a24fa18d2e1d6c2604f9f865e0cb456746e78d2e1b9c37d822305e20b027cec27505813e6e2c2836e8f071e84365471d8122036a34ac6950e391bc634a86f08d0b1a143c185548ddb1e5c3764f998f5e1b9a3d2c7a70f493e5e34986ba9f2b04ec04a81471f27036c7c8c6b50f4e1a6a7c7c3eb0839) (ReplayFast.packedGroup 6 0x1ec02e906ea09b021485684c907b200f403d805d001e3fcc1c38025209a3aec74f90050f0e031c6ba905b1d8642ce2b285ff0b2d41361c381b121621e1c82650b180a21e0c8028deb1d3e39ca857c0c71ae142b60308384a1571e247e78eaf213e3502851c0c71af942560908d56a1073f3c3c4904ea0df049c73c504d870e4132834c51f0839419e1f783f30156417e1048ee2a0bb35e46b88d771d3e15a480287872079407680e8e3902423afa71dce3b02423b2a757c02f1d5d414e08c837ca09f18142cb47a19ce610a43d0504d8c0a152281bceb1024238da81ac21b0329407608f81271c813fce2c785911dad3fb60938ed49fd700f43c247a19cda01447398e791cde06b43d0479f8f3e3b0474c81ad1d513f7e281841e8b43017c3cc45498b4215242cf4fa99ace12ec6be4f9d8d161b3a7cac3f5200d3b7e06680c71ae53b7675c83f51ae93b6675e856900661e247e790609da7163480d4ec980a2086c2c781949d7b15a42cd4e3f98be417471f4eaf87ea40023d7c02b09060fd41ac47a18b22086c3d08c5e8f4f16041b647a18e6a1b440ca479f8f3e3acc0d48ea28f3f06c40e18e968f3308ac0cf47979f6640d23bfc3111f291d7e2c7875e8efb0c4c7d4477380b601ea3b8c0691fc51db61a4904e89ff016427f476b82ca3faa0a2c13b028919a632e866882ef05940bb417d82ca05f20bdc16502f5051e09d8146829304ec0a44141827605020a1c13b02850d5e1a0835686b30d041ac471f85963e720ccc16703310df61a1837c832b059c0ca41fd874607f2382c71f0e091af638f86bc8d631c7c35846a38e3e1a8a3a7c77f0ef91d163bf874e8e871dfc3a246af8efe1aba345c7730d151cce3b987328e7f1e5c3a1473b8f2e1cea36cc7970db11a7e3cb869e8e731e7c39c46f78f3e1bda36bc79f0dad1c263d387088d071e9c341470d8f4e1cfa385c7af0e15038e3d780e28df71ebc37d40038f42000a311c7990c4513f63b884fc8e171dac27e47098eda13f217bc70b05ed1a9638682f68d071c2417b40e38d4a038a001c68300051a2e34580029d3f164402c8429203539d602e909e9c7f016483742b186960ac266cc16b206d317e02c901c98bb0d347f9468986921a2223cc3491fd9077e0b781de87db0d341f6418f82d6063a0c6c16b031906260b58188831705ac0c5436b86920daa1b8c34906e109ee0b8827a87070d3c23c418782d6061a1b6c34906d90da61a48368842f01a4251421186923f7a02ac05300b23782012c2111da6009402a805320a508467f8805480c7084417d821680ab018c02a805f07063b6462f8c5d0049317e03183831db2015402f8e7500ae3b4c62ec3c11fb10e0e031805500be428c73a40559cea3a7c1c18ed9024238fc02a802500c600e4030807a8707018c02a83828f0b018403e41fd806607f223fc10b002e029a1c1c02507820d6e1a58382832f16bc2f2402580c600942c9835b032e39d402e808500f600f41ec4197804a3b4c1ad8ed9072e16341a180630b2612ec090812706fa38fc75e873300721dcc042807b0f1a0f6400881970b2e159c76f84a720bd065e1ad8ed9024238fc0cb81271d7a0cf42fd82e105261b2a0cbc0251da60d6c76c83971dba163475787851dba009475781ad032e39d476981670b1a11fa3c2c7a10f0e1d7a0cbc0251da60d6c76c83971dba049c0cb8ebd0ace192c76f472d8b021e121adc65106b51c3e2cb85fb0d9709bc7d28270832f059c2c68343207a1e1c3d086cb0e5a419c0cb449d80ba01ea1adc35b070e0214031435b804a3b7475e81b1093a1324769858d00c6317c62e8cd9207a38fc08f8e7506b6017408d8ec900120f3403e46bb8d760bdc3bf870ea04300e4807c05f00f53b7674f871100c5127603180250ace15a476f849d1d911c4602f84a28da31c443684deb83623b7266cccd900c600942c681b10b3a1e1c3d086cb1dba39d46bdc05d1fc5336603180250ac615a480747a3807a01ea3afc1ad1af51d5602d807b0e47001c0604487a026166a1bfc05d06fd11fe36581950436414a1bfc11b001201ea1bdc5af0ac10d761a485f7209d0d6e01983430f121e1c3d187a10e461cb41ad835d06fa0dec243847f0a6e0f9c27e875f0981066e0b6819a80c733640398cd9004a018c1d38ec906920e6c1bf8ed289671ddc250c7a70ea907f61a085692099018e841906909423abc66c84b31c7e03947f1800f000a018c6f59095029640840fe80a6896712cc76c812b19b1420e8418e74a11b1ad419b508389663b640928cd8a0e30d0c8385069896641a476c50358a0a03b423c44a5894a40d2830c34106b912ce3288ebd0966336409481231c7e39d40358fe29fcb059c0cb4edd82ce163c84644b39da61944259478f84564262259cebd20c23a7c2598e7519b2013c012858d09423abc0948e3f1fc6003c00280631bd61e3c84a8fe51db9418675e8cd920c239d4034812921054266034819e942b052c08544a199b2128450a81251cea01ac09590839fc638fa834d06919b128560128cd9094213242c983e1004a07141d78a170992134c2678a19212e2852838c4bb06f91dbe27e875f8ebe1e7c3b744a1894233640648deb2093019c1c244a19db2194466c8ebd02523b6466c8ed31d7a048c73a8e3f094241226bdc6070b3d1286012839b038a)) (q (ReplayFast.packedGroup 6 0x67a76bc59103293b36073827a9d7b03a40854ebb84461bb43524e9b888e114c74d44ff80ca13fa74fc7070de60a3274ec58f1ff93a6e803906318bd39c62c48e70822700fc0894e7b8eba12f273cc04306d531762c4804906e1022e0458c5c83bf077c17f4e738b66077a738c04906dd39b628884731c8f0ffc39f84fc9c87052c8194e418542063271dc2851c7538f62ba90069c7715cc0bd4e358aea3e52711c6731439187e30f827083f707ec17f4df38a72058a391c72300f937c630483930b3537be8038fc30b3537b6019828302f537ae2c3818c9bd300d41c6817b1fc240f26f3c31f1f7137962be818a9bc31b043c4859a9bb3120c8304dcd806e1dca6c1c4bb07220df23d7c03b00f91e862c4818c8f330f4c042473587aa187c2d5472f807a0f2403f47218b12062a368c20303150e0603083808d0f00ec0c3461b845a0302305c22d210d168601d807a884f163c0d981948843108428084268b3f164402c87832116065227fc233033d126e2c687890f0e3f3c8029001087e406a249c49b0925015627f805500be009403d80371a82034c3cc8de28ae3015c83844ff80aa017c012909f0b423b7a253c7090eed0f0e0a582ac83bb07742b04357894e0dc2070cfc30b2d01560428387004a03841ab8de11bc60f0c6f480550b22034c6a08e751bb213fc6f683d7079a37bc6f381ad0c123af43c38783200a414c82344ff86ae03846f1802501a6350473a8dd91bc202141e18de90b2201541c384bb06fa1cd436885711bde186c0d484fe8ae302141c383571bc2009407083c31bd2164402a8de301a6350473a8dd909760df480287870c1606b42cf43c39bc60e1c1e18061076e37bc6f3858f035a18248558ebc86af03840128721004a033404287a1079e0f5c1c38687004a3a7c3978fcf01c21ebc7588eab1cde3b7c0908127006e427c71b8ea9001e00440a59091021604341f782a508f63adc2b883568f4300940668085070e1a1c0128e9f200a1e1c2c8837301c23acc3d787a11dbe00dc84f800f1b063ac41e68df31d55360e7598373070e009426483d9099242cc75a841b212240da3d7ce751dbd1c860668e968d0f00940708687019a3ab2343c061213e3b7a0ccc53908b6402a070c08501c20f5c0cc8ded06fe3764093861b8c9e3792104c0090235066604280e107ae00940cc8ea1041239b40638d71006e427c007812702423a6471a833d0296058c2ff80a8841339d48574199810a03841eb8387004a066474f872f1f9e1a1c39080c71afa00dc84f8e75001e004473b90670c36052c08680a708f608246c183568c3739043d780330c36401c6c1c56d1dc51ebe720901d00660cf480382710ada417a390c025010a0e1c1eb86871d3e1cc43b4872f1f9e0f3c3d780c70e4200e403d800f0022360c0a5810b021a02a4053847b07de08241ab856d0ae218f47754d839ace3ea40938d750a7a137c23d848102220a946c14721804a02141c38e9f0e5e3f3c39887690d0e0f5c1e787af018e1c846e684bb0242407429e84df090219547234dcd9c4600cc241835907de0fcc82082091cf51c8684a87208f5f1cbc7e78e75093a008c01c9055018e355c6c1848306b219540968edc8e43359c3d78e228d0f02141c380251d3e1cc43b483cf07ae3b2c0638d77006e427c73a80111ce212ec34384df1c7611ec84246878a7a3b2a0ccc08501c20f0c1eb8ed5033200dc73a8e73213e003c0088fed1d760cf40908e3d0296043405481630a4a151a2ffc51f0a8d066604280e1078600940638d7881c302141c38025215a17fc0708de11bde37b46f48ff3079a01546f3856921063abc6a08e75209e37643c387831bd619446f240e18bfe42b40428387004a37c41ec8721068610a40298e9b02ce3fcc74f872f0e6a031c7e786d11b9a3b346bf80371cea427c73c800f00223a7477382092082029c1f7814b1c8600cc07090070d0e15c405a8ee903320ae432b8ec09d3b0fcc2b68357200e11ec01990851c85373621480531d363a7c80287870e6a1b447f990b31dae39d46e68e9d067a37cc76782090c2209c276bc42900a63a6c74f90050f0e031c7f98df31aed3a6e7518e9b0b1a15a480d90050f0e413a74eceb91be715a48274721870e3b5c74e8ec70b1e1c843288eba9be30e1c01e83cd1d423b8476a8ff31d3e401403d8787001e42cc771905b2145373602887211bd639c2390c569036216743c487871f9e42c4757805d213e41722ffd0ad010a0e1c01284c907b200f42ff8de11bde37a47f98055093a376425d837d0e6a401436887871bd642cc6f28df100f600443908447087e18442cb8c1d0ace0d7c0908df31b9a0a947f347219bd212ec1be87310ed200940908dcd0a7a137c615847b02be04322ffc085215a13241ec8387004a17fc7518e9d0852014c2c6901b200a1e1c8598ea5018e35c4104841b208117fe04290ad09920f6401e80251fe641342ff807b001e004402e8e79018e35fc09087211c8517fe01e808500f6003c008805d0bfd1c3e290866a8bff0cf41c38025018e42dc2ff812120de3a7c25d8731200a1da43c384df08f642cc85a810d1fce052c14982a51b06159c387506f9af21c8471e45ff9ce641bc74f85650bfe415a85bc53d004942d6722905b1aad41be6b3905b1cf54136856808509920f6401e904d1d82) (ReplayFast.packedGroup 6 0x45fe01b917d893a01ec8b2c05b02b5456e8b2915a85270c7c0ab82931f4945de0ea831f1f5b3eb41065167814a058a8b2d15f06120b2433a8baf14820cb403983370e261c5438c87171f321bec350869f0d5645ec58d91770bd609c4559913922ca26cc190852d02ae03c4083813922ce30ea8bdc193057e0bc410f5177863e29040398baf059207547d28c3104e60a448bb820d22f308b40ad8117058145de048903d01be26cc21f80a5184145d61af841ca2e70d84235517184be094c55951418a4a45028b7c1d90bf145b6107916b85220bfa8adc2c922b6458a8b4c10702ad459e2678c40a2c709c48af83090cea2acc5d7832d066e1c5438c87170d421a7c355913913660c84520807322c614b48b2815701e204c408c8c40a2cb30c452080730122437c06b80b30852056c7f88e7519f1458e6188c2108d616f421f8f30a2c30c7c29680a502ae0a84031515f84b2097c520515b863e0c24164867514822ebc12c8073065a0cdc38987150e323e64350869f0db2456c58d826f032607240b9820f039e087a8adca4100e630c48ad8c2122b226cc28d911f028a30ec8aec0f10c7a44d28acc1d5063e02948ac515b83aa0c7c21f80df012245667d29157852208528a9c0bb087e03728a4d14916dd453604c914b887e42aa8a4cb39061245248a9512d8b7a44b28a4cb39229617d45638b392292455c19b87131f321bec5b38b2902320b04178914ca2af2ce41698b28a2ab026406d5153967219d45b651518cb6169c2b0513589ca44d28a7c325014a084a8a6d14716b145261979148a297091c8a4c5f5158d1b4602086d0a28f02ec111514582e60aba8a1c503083945060b1913f863e041c0528156a27b13940839134a27707240b982a904e60afa89cc51b21a944de1b0858aa26b0d7c257513385fa0852898c31f03aa3e9414b8214a25f018c10a81d504dd44b604c81f6a2571d0c3725129844644367cc87128d471a8c3a85109863e4422871c43f21c54426131818103aa083a871c09921bd43762f985609d37116474d449b8712126a162c38d058903861d780e0a1b3163c884505b8622438a6f4c5751bd137c62c68df0a06b14cc86e4e9d809e44323d4c30f0f5138d629590d89bb30c3482d4d8383623a7202bc0571b0500b60168e348cbf00cc6ec413d80a240d2071c13d01c5188e32f8622a24f0c4487650818646420281ec3152079381e0308e069c7b00d471e4ed780b23b5a877c58721dd41ce1d29072a1630c4c85851258afa0632764c1ad1d910d5e2c283568e43012439050cb8a5e432a66cc04919b142de85b81f0a1db146487651238a3242348765121820a055a88fc51301ee0c540a2511d883a10842818091096203c40a0511b8a3e11842a35119860a094c19b51178a2a435220bc519082d12b631e84ac9f7b3ef419b50dd89963ec2840c6370cd9414e18f9053055140f628d81468d0b011c25290828bc7178c7fb4417812e051a159c2f1065a0cdc159821c8813102420b8504858b16342b4903d00521e243c38fcf200a418426790fe85870b1417582c28cc3197c330868482ab14dc23990dd097d044e01f81552102044a213c04d084d03862b480e120e5381e1de909c86af011c1ab4dfb806a15d48304df5a22e37ec0e281b31be937ee70381ab1bf5445e6488c93035a327a88ac61120f5444e0028fd8890f121c0ca5111812a2a323b5c6c10ed5443e01a857502f1407e00a901ea1f70f1c87d4ded8aea37b2105c0410b06082c0c550bb840a42ea886c38f2035442e19a8a06a21315940d9859a9d5f165c7e18eaea20f069c01243f187e21c2a882c6130b55440e04b89c08f5303e43d450798b5e41e2880c00d0ac143fe027837ca1fb0d241a583dea1f71604207836ca1f318d433750f78fea02543da50f5925a025c54650f38c2611a2320c52706461902878c10705c143be1518188a1db026c0a350eb8b8e174c2b050e38876142c04d81471ffa438a874c6ff0e2d439e2d88504a1cb143c82d4109821218f425750e38a1642aa870c5d10b8a158286fc24f00e6037a86ec43121b71a443b050d98bae109286bc50f21a907e63518780814302840ab41f583f20b9c0fa50d5862202540a350d388da1082868cf691a560e3c7ba50cf8c1e41fa866c5290c6a432a3d4c5130c4e19a43d490c8a1970ca433750c988e6133c24750af8a5e42ba862c30504764312863c587031d43160e881f6a18716d433850c188e61c2a85fc627051942f618e867080cb01940cf50bb8b06062a805c223201610ca0f1c1e3051142e62c18188a16f0bc414550b58dca3e5c0a450b39f32088a11fc1d1047e07da858c5bd0a2e19a2857c3290ce142ae1f383fea1470f941a8841ca12b18dc33750918afe41fa2e4c5d50b921582845c5af0afe1792843c521064e19c42e68114a0bb0c9c82e50858d2210ca841c58106dd3f267e482c0a0e30c9c290866ea0bb148482e506f834a3bda833c6bd0eb1418e0c982bea0bf03c4156505d8bb219c2352c27503261a94376821ea0b703d40a25055855e414e17e820ea09f02440a4504d82320dd4262504782320b02820c2750e0d40de7fe83faa03b3ff40a4500b8de21d42800cf9502613ff639f86b89fdb161c0c44fa987da14127cac6a10d513af60228ebc830f01140c34eeb8afa062276ec187000a))) (q (q (ReplayFast.packedGroup 6 0x2b62045c3210be2022c00b827903bd022e0cd85a906423eec7868ea706123b9c2ac863b0cb613941c1808b02a609a420691892326465405d81d104461ba436f912d232e43ac7fc440d86120cdc20687450e3510367548f1d1e323bb40d390eb1b91054e31d8f0d0b0609a47fc91971e3a46242de80991b41022e0a98505011610341348ff89e3b3c6c3328f1c87870c7c7dd81630be20f0c8cd863b0ac2007c77343c3863e3eec17e82791dce18ec0c083c323513b9e2f8901f1dce46ae08d815aa3530c7c2ea818104293b9e2f88561203e3b9a8d3c0c102b534e669c9138a34b03f40818020a3471cfc8a551a186be10828cfc2ad0e4212ba815c321205546762fa8742a29b145c2de914ca3370c7c15482ab0302053c7c45199820e058a8c8c24704be2c6a3a1c2910e8646428cbcb9515fe1064511519593b60b4456c51378bc244da8c8c26f22be066c33a9190a3272e741688a2ca3232c6c5d78a410833064c1688eec882745bc17f4371863e16bc0ec85b105fe0dc413c8299070608542828419082642b28b9c3df22e60f828c7c2fd05f60aa28c6c0bd00411d0e8a482910e85462e15482ab008a062a8b1c81b103e15823a1c5f70e86458c2f3857f0b0615dc32d82ad099203c433a8ab318822ebc8c38119065a446409a86af0e35458e3a19162a3130b4c53b51638cea458c8c3c2d3175d23f647c88fd0ac1171e2e385610cea23e2883c5170a36265a1b8c46b215a3cdc1b8506584f200823a1c74320ca17848838162a0cb17dc83251818cea2902883c1d5063e14b40528fa5042a0a5c0ab50658b8e450a3a1c5f70e8608b483285e5040a15fc2c0857702c60ab4235810302b63fc424e83dca0cb171c0ea831f220e45b40c08579042a4194156516d8bee450a883c743045a11ac8835143863e3eec2b0510782b63e9413c8ff1063e3eec2fb81d5220e060410a90651cea0ab41ae83dca20f407c08d47438bee075418f87430bca15fc0c082ad20ca08323a1c1d5063e083c0b581810ac2171e33a88fc8523452414982910b8e17d43a14f3b8a4a0d7c8a184a88e872ba45438bd3017617c43a18bc908be3cec2e985a504d2188279dca8715d208f40e8910712fa2df489c83311a7342cc3594743847a074418985170b7a026489686e50e86452c5e945c7a2920a4c1488d390b8e3cea8b0c52d02ad171e2e985c702c6441e190852d1f763e267d985609e77183c30685af0bda160432890ac9e6f42b4002803d070a0f82798c25904a6271a789c6930e3534e68a48293052234e42fa82689bfb010c1f141dd9f76077417f4d39a2920a4c1488d391bf93c36123825314a537960208de49bfb0c2416486d51d4e0cdc38a86df0e261bec3ce85a91ff2188421c8dc91bfa02cc0ad81171dd20b0416182f10326294c8968afe9dd32e7405d8ad89d4f0cbc7744dfd866e1c6434f8df980e6037269cd1490bea0a4a148c2911a72221c44585c89a730a4475386170c2a17d45748bd30176283418f81fb0ca234e40cd8b7d1bfa2f240c9843f1bf13a9e1488ea69e17064c77c86651df53a9e44588870be2388417e831f0ac2192c0b18181055e052c03142919d4e0a42774c32d15b13b9e00d80c09d4f183c306831f1f7619442e4834906960f62749d133055d3a4617f8fbb03b21582710c31f22d9387e5118417123d38760c080629c37233c05d88309bff00f424e4dfda0523a4c03383e09b93276c5118a2d1476364e1f380bb087e14dc2194291863e0a4469cc45f0be2058c29680a51f763ecc2108bdb86c21582148c5a90bea1b541c3829117b617d418f8617033607ec69c8d931f0e3b9c78881a51a6e3a4c0ad8e1f1cea031c6e34d939b2637240d981a71bfe337a6e4cea5037e33c47498dfd02b6031c73a8d909b27441c7854d3993b6288c4fe8a2d147602ec21f81191c3605647484bdb8bea17ec79b85f103363be42c7864b1e76159c2cb87890d822f6c0d981a71a023cc475a4bdb863e3eec0f0880302ee15840c08eb4852316a42fa86d5070e19945ed85a90bea0c7c30b819b0c9638740fd82911b263a9c77481a51a723a4c0ad8e211cea031c6e44ea78366069c6708dff9d2601526c9cea71e2606fc6798e9302b637fc73a80c71b253a4e02d902885233c348838f8883f70c7c14881fa9c3b276c51189fd145a28ec05d843f023238740ac8e92a2bb010c1b8515b802e046a5edc5f5063e17ec2f8819b0c963bec79c858f0aca165c3c486c122b63eec5ed515b8366069c6818eb71e6305fc0c0901f00f52f6e0f0880302ee15840c08eb68dab096412389da8527456c5f38a0d04ba0a4c54382710b721b542f58bd3141a01cc0b18b7d0592192c89e8be117b6046429b84cf08e6130409b86b10ec91b565f381630c96193c3288be11e6e3cd4267860517b63cc489e846a8527221c44586d5052645742e785e10ac145765be8a0d15d2064c137807317ce09745e4845308d633ec3888ef28527221c445816322ba11ac20a852d0525457632786510b5e15842c090ad87c642b41ec46d597ce2834039825d16fa0b248c0826f15d2064c8c285fd0b6e072c5e486d522c21a848ae897ca30b340477c918380be067a8c0cbe7141a01cc5e9844722b2058a8aec3150a36447c0a2915d17b545660ea831f17ce45647d28bc908d60a442db8d2d042a) (ReplayFast.packedGroup 6 0x32f2701c2991a8b0c7c19f4c93992635140688e02818f324c64080c719f544fe65082c0a2670c7c15682ab02fe4192800c193197b0b547764299833640041e18299067a2ba45be819300e644cc5f08119197a05648cd8c90a2670a6419e826f22ca09f48a48084a05314a489f500185320f0c19e8a0c9ceb1a7c3564299a3f60a62719c3830a09384e07891ae9baf40f47c880d68533480c8b2829913b601cc56c89db05aa05744a58e75106220b458a8119194603c407b91af161e0dec31e8d0f1bab19946884ca3862a40047d142999cea480c133916502ba0a644b789fd00e608dc6518baf02b6375483d8d0f0bfa199468686471a2137560598ba9062a2e74223853701ba1a6434d879d0eb61a842198fa309f204b408f84c0994727f40ac80731dd2325464881b10346327c6478647040a1c7214cd2031cea45941b8829899431bec359437180e6480214cc33102ba099c11b8a41123e0c541b881591c260a640788fa30d661ae47cc869f240a0c7c11181cf1c650a6651d851b0ffe200c18f91af06f615840ec91b5145a02ec14c871d0252375c3328dd48e3b328c3328ca085330c7c31282990c7a1c7451a869b01ee12848644e13822e247c18a87ff10060cc418f8e1301e203947d1811b0d661adc00286fb0d5604341608131026a18f41398075099246d48a88a189c271ffc40191af06f628b405d8c951c26373c2fe812b1c22193470740b1823600140584371923e0c54198815b147602cc08c913306e203c47d186b30d723e6434f9029039e088a814c15b01660c7c719c2ff052e1c765208a2d20f6111c38e82149c6341ec814437194821ffc40191af06f6158451684471c621924323863d06e228642368075198938c690381291c6219947195207999a19946655133862a0cc46608075143244cc7d186e70d6544ce09580f71d16139451a4e75863e3eec903805d093a39d48995207863e056c7dd805b00f6427c899d0a1001a05fc89982ad0afe0dea902c0bb1459480e0cd83c304de2ba41e18a0d00e6459413e9149010a2df4900c19305aa33928ffc075177947f602e811aa3f7085c8fcc4ff02b547d601b820ca2cb0f0c5f482df14860f0c5f4831f067e09840398e7ea28701748b24e7f94862ec416a91bf03363394621811906fe39fa388c711046917ce80685f32285473e6ce8cfd018638128bdc00f015145e635081428b3b0e1c2ce4e7d81e204c408b815b0166473c06e43c386660f0c8bc8c4704be058c18f8a4300e645ec8fa826f237e2ec40cd865119c63bd46218119099e39f461e8e7522d147d6199917914860b7403983c3188e097c0b1831f1f4a30cc5d88273088e0cb4621811905821c04381869f0d5e037c09b8091099e45a461e517b866645e452182dd00e60f0c623825f120623fc0b1917b1f4a465c5d88273065a45b462191af023247d416091f78df61a9a8fac0f1020604c48c691e6a2f7290c16e833304de33d48df91831dd945e61e1867522f62ebc196827d0116301c61884411f4a09cc8c3807508da0c248af8085066e33ec38986fb22f1464657f8193172945ee1e19191061219d45208b1b05ba0cbc19b8713175e3e6437d917aa213136c09c500d8baa44221e1c5f507862c74197824714860b748064fb1899e3ec28f3c11702b540362fd81e104fa19ec3d886c1163a47cc5218073237e479c34c86d301ae072c80681c8a3e702ec61951e79f322c748df91e7186542ce05d90b2a2d314a48b4513b832644ea8f6c273054d0f0e13e808b010a3a9c36a830923ca0cdc38c869f0e260f0c8f891ed237b01cc36a864f0ca233fc67e9045237a33e41cb8af4a3e3021467a91ef80e601d450c43c384fa022c0428ea70daa0c248f283370e321a7c38983c323da01cc30b8651237a2bd45838b150882135469451bd80e61bec36a91bd23d62e74615819302320b0a8dec6d517ea02ec8de51ed93b6286403a8a2d23d702ec8f4c44101b9479e05d8224a30f461c16986751761479616e82d313f9478e0069022a3c3003408651df85a62ec28dfd1bf17614776151820ea3b742340a051c9860e47228ecc2e7066d475e88b8c3c8dbb025409d86dd03e205cc15382ad04e618f43838c3d0d66445a36ec13b0dba1b943838f9704e6445c155863d187946268c481f0a2670c7c89982a6a3ab18dc86551d3812202640ab852d184541fe156858320fd47462f88560a39f111c61951cd887e30c260dc4531835472e3509116822b3ecc08a51c9a11a105a8e3c0971f25470e2eb8ff6a21b2ad48e1910d223147161838416a3872c7455a8c33238307448a351bf9486064c58e51bd9d4e2e2c57a840d143146ee34f8719066d46e60b982aca36f05c483251b583b20bfa789c3371e2603728d9cab3227226ca8b0c0a522c146c66038441186146be0c0863b055946b6529913912951d0e3a18a76881b1bec7cc819305a210328cec1cf041d466e05d8bd2a32f09e47d251958bc211aa8c6c0bf231945260459149052246542fa91968143040c0505197950e2ba411e8bd301762ba45be8a0d04d20b540c98e0100ca3bb28cac5f50785464e0bf807aa31305cc1534ee781760cc469cc1d1047a34e26e4c6e30d711d16059815a8e8744e44b7440da0c60bc410e41df82fe408a045c16322920a443a1919d0786022a0a9cb15208e)) (q (ReplayFast.packedGroup 6 0x1c5c7cc86df0d3e1aac8de81d1044602cc0ad811723de312468081310e0e16d40788273228a07ca8dec085059246f44e3515182ba09f45be9151141947fe042826916360b245298ae913b60c4c75383370e261c6434f91bca2a301cc0ae9151052202128f8c0d705be058a774cbb112de27f404a8ee8a3cf064c72451df8d5604d28cdcfb30a5a22f231fc63d2055035e06b83210c7e462e29790af1f7645262d78114a21b19d4559463fa31618fc0168b1b04fa44340458b1b04d247948f8510d9d4e477c8864587854e161c15543fd87fa037a31fc02d23162c6c8a4826d15d2066c31f8a0ca293462c5f4802d150e2ba40e88b1b04fa45248cd8bbd23fe2f4c8f586991f3248241115189864202440a591889e1b01cc5064b1b9e1a2c6c5745155887e45528c5c15d01ad44ee154858323153e8e04c85bd03e91b760398a4282a701cc4e340d782c600b40a983232162035c0a983230dba19b258dc247047a2a1a36ec611067d1b6e6e481f682a7054c0b146d98b063efa0a9c153136a197401689370626252c0e8823d133e02ec4a5896f066225bc4a58b1b123e01cc16a8193192a460c6fb46d38666058a15fc2d3066d054e0a98162839302540e881f082a70c5c0a9833f046e035c01681c9156a48345d88a43062207441988073057e43540a084ef01e21b7215fc2d506621acc35c86fb0db244ea0e4c13b0cba0c540e4809503a244e435986b90dc607c40b982a904e61c1c1988ee913f9072601689c714ee01cc16a833103261b6c13981c90df60afa0e4c3150d661b4c7d181c9237303c48dc46db862a0aa4155817301e207247d18f970db5054e58e802d235a1ae437186b30df6294c04a8313062e035c90b8273067e2b6411b89db00e60b546eb80b323ce03c4156817303e20bb40a951e7a3ce328a90bc02d062e035c90b82a8a4330b540398130a42f05cc58e91ad0d721b8c5298313067e08dc0f881cf05fd48261988b7ca3e714dc3ce875b23db10cc8ebc4f90981035e06b8162a39744e48eb40d78c6e035a7d0c0971ac1386e03989da987b149420e482d88b2037a06bc0d7005a44b2321c63d15522ab488f8a77099e11cc29b86b302323e8206bc3171f7620b4312802d067e08dc2f886170c221db432189b5126e267c48f81d1017601cc3d589970842024406b86991f3225bc19882228c871db401691dd012a386c48191f314861584039864301ae30f48e5869a9c37025418881d122721acc35c8f990dc607c470d8dd70446088419881a513f9386e70d9208a3bb2ad455189c7017601cc6eb8091012e108454d512d862e42c6135833e96370c5c48f896f00ca064c16a8371043a318c02d807b21421ba4341803b23d91eae18990b10f5644b2416c625005a2c744168831235a2c6c35b875723ba190c8e851dd9296146c8ee5215887e1dfa909cdc903e148460de8ef696372c744a58a53163646b428d83150b72340e35e8d02a41f02546eb520d956a02544da4ccf99ca333c0de8ceea41704ec35d52098c76158215ac2b50e0d481e04a92058d721b8c0fa52038d7202548fac1d123c71b8c0f84201840208f412189c68403276c1278a52805b00b4100852f063e478c2e68fbb0229478e01690af0401478621f91938176036a100c20102c545ee7c880de9f2b3e5409c50018a2a40028afd15f141a09745f35177a13e00dc8bd506fa2ee3acc8378cfea2ef47d40d981bf1d2d434628a8307200303dc0a246d580b6017c11a463fa0022df214ac6d5141a090c5744201805a434414a826103aa0c7c2f1863f23263eec100917723f60dec8f18234852b434419e91e121a200b418f8fbb20f60a52880c07322a10a5631f9193240607648804201863e14bc86590af054a0a541008156a4070c7c2f190af0cda0a8c81251f599a2069c67151e1a1a200b418f85d9238618fc857866d23260a8c0b781d9220240928eecb0f12962c548cac0f72191464e18f91dd0cd94596130833ea2b30c7c0bf91f4a1a343440165133801a007c08650d1863e3eec0ae863f0c820cfc31b908121a2081413c837b23c20ab261dc9b301ee30ea898d0a100720044086463f863e18fc2ef866ca1a30c7c31b9081040a0aa2777c09702853516121825d163517ce18a8416878707040e281ab1e010a6618a8fa2852703c4098402da3f600b40ea8eef046a35141e18299110e222c8b2831f017e17cc5e98be7088e0a4c8b691971c423f645de846d030215dc2c0918d041a00dc868859514193bbe1e18299005a098c5f38a0d1a8a222c8b2829300e62ef422c8595045a45b40ad846d1fea058c695857722b1351601681d51a8a08d41e18299110e222c18f80bf017a45b48cb8181231a083c106803f0afe44ca6a2c02d045a0f0c14c888b22da056c1318be717a6111c5be8a0d235e058c0a58d7b2262465403982d51a1132f603a90d11a2a1b1e1c68d1e85330b7c01682611a8900b60cd83c30d8e2ba414c8cbd03c209f45be80730e5245448c9802c997b0f0c3638a0c8e5301cc8a191508d8f0b7c65e402d8486064c8a88e972142021484f807b1c920e1c6c28023007a3bbc2ba817d0d8e1ca432f802d1dea0f4c7794ee980e63ba46eb51518486064c6714e03800e469a681c7ad0cd1340668186651a0132f60cd83c31c062df41e18e0315d20a6450681930486) (ReplayFast.packedGroup 6 0x25bc1878175049e025435c86b705221b8c37b85b9216e2ebc32187a584ca0cfa07ec00303963fb43528625180e03f432187a516de2ad45f4827502ea0c2c19688ff866e3ed414547a58006190c31288ff0f4a3aa40ba8a870bea443247fc5f511fd301e19f80030f4923fe0018b6f12ba2db453280950b720a42352c1cb0eda1a940b1476d800627b44e389db148627f448f827503a20c4c89c83310cba482a352c1cb0402189419f826b1636066c7dd85f10c22185c3b686a51dd229da352c201000623fc603865d061e1eac198819318c61a940e891dd126d23fe0018b6f11fe257261dc1752405301e55a920d237e05d46c3903f1d312fd60018b6f12ba2ca447fc8ff158d2c6e001880091ff29947738b5890030b5416d8b288397072c0b147a5a0da09ec075822d02b5190e3218b2905ae2df2321c2cd05a22ce20e5d1650c4a000c19f823704ce190c0e781cb13da276c52189fd123e0c3c13a82cf0662197409d80f51d3d072e0cd81cb0aff1b7473f41cb8006072c594896f175e324c187851b01ea0b6c6ec8ca30d721af408b869f0f5a056c33480b30afd072e32e80030f560cc40c9821f0dd21bac3d286d703960c3c1668c630d49072e4ae8b6d0a360c5416a80730cd217f40e547ab958e252c18782cd04ea146c07a8dd90d6b3f141464643800618c617f827b01d618b600b8011234d161e004801100f515fe30080dc8a9718e42b042918a360c54681903c8413084c10780411bd5035e00c800b015102c6318854b0c5900b614882090155000e00191d502c60574001832301623eec0168587242e0cf48a2846b058e02b47398d9a8163035c0018323067e161c016815d0c820c8c7dd914520da09e4116815b0c6e4204058907e8af3001408642c7a06247346104291801e00140554229a29628b20eec525084a140c25841d383a630c422c8bf483a7111c2bf41858d6a4462045d1e5244e2df2001c0d7000600b404581698bea09c2071c32d066d000e06b808b04ca0cf411b802d02ba000c55a920d136a290c62383111866111c86f869b0d42038c8e590d50282449c2da863d0a0e03c461182ad0e42447425784e508d9038e18886a10dbe472c0a081f50c7a46e2001c08b067a057406b8265046e00b40c2815303ba324c8de83130b72025489c851b0d661ae435e86fb0dc61eb43be81f50cd208b40b482ed05e2074c0b980270c4a056c156811701e20b0416381bb1c7601344008a3b0d7e000c23a80e2830b022c19e815d01ae099411b802d0522061453b89fd12de1d0c5ce80950c850616045833d005a08dc18b815d01ae099414885790b7208ac11682290bee056c17f8279023647f4002901f0f56247c0c28a2c8f570b546728d0f217615dc66981a71a19190e35c84470b8f1a7c86f4579862e05741328937138e2a8c16a8643155a08b4114811902b60bfc651827901e247f41568d110db219946874185888e0612148c02d156626cc1488095022e1d146eb4291805a2ebc4d98a4123660b5435b8ca30d5603c461d81370c7a13248cf41dd80e629020edc57d0af20ab20c2c09522f644e2045c185011609f48f7802d030a022c07e816306420b2406b81db156a2ec45f4832d22321c6438b869f0d5617d46238c331cfa111c8e980de83b700b40c2808b01fa035c13e85f5052241143278651010a11b467c8cff19fa33ec1cb8605180d061616f808a829f17d490b4103956a093c52140fd9e62030e9118a868117486c90f80d7005a161c0458ab517622fa4196917105a6446438987190df61a7c061827305fa30cc58d823502b6064408b82bc8187486c0458be917620cb40168ab505a6446438b86ab0e2a1b7c2c3917118ce31a4182890311fe487c19080d705fe073c0ed8683231236548e980f1020603f48c680211c02030c67a813100be0aec776408b8b0e486c90f80d7005a09f40a781dd030a45c4045846d230e19d48d88f148aff1104603418584f20bf40b8888b0bee15840c2918d02b608d414dc0690235077606b802d03ba17dc31d85c683bb0a6c5438be70b72095c0ee8e551e3604b43248f3483bb15fc7df414f8b0e486c90f832101ae00b413e9077227645c40ee902b05560aa408180fd029e052c0b5922101163ecc7388729231a434c23780c683bb00b48b880d70642189488682ff039e1eac8cd863b03b944ee5be8a8717ce095c2dc8321244a44ec9145225950e2f9c12b85b9064241dc91292299e36489e16a8a0ca44b15fc2f34b1b805a2ad406b80b3163609e40b883ef0142466c8c65223849e28320c2c103030a0ab22c3c5f501ad062e1538587031548862c185e6a43f486c0b1521da3fe01a411a521b862e0cfa90bd209138e095c5205209849e09745595033a066029c00781db23ff128c11a51f1864642528f7c6dd052247ba739d02f126e025c54d408d811a39ca8dec073123d455684f8037001e029a649c07313f9035e06b8323231647c2063c0c71926030c0658d9aa2a314bc8a490aea28b14ac7fb85cb022940be04a902e9893045c3a24b1ba2aa308a394d14300f9028629683210141035e0cd802d23e2057458d832104d2035c55a8b1d148646fc5d880730e52338c850909f23a6361206bc02d01ae47c40ae827d052247fc042865d04d2066c58d83210592192c8a883091d4e0cdc38987150e32)))) (q (q (q (ReplayFast.packedGroup 6 0xc3435a8dd6811f023c1f641159f760454338511d84f63ba600b8011018108a611481629b3714947748d9b07d61412717c35f08d908a6114911d04c2075418c800305fe247c2fa8a4113fa27b419f8a3b04f6193c08c80f501ce03ac71786071c4d447688e8229000644ec2938a35123e27b44ed8dd70d661bec4fe833104ea28ec08c913f859e0b0289dc3191f7642f408ac5cd0229447648f8a430a36000c4f689db04520c644fe8331221a09d419f8a3b0592376408c913ea21b0cf407e44f78446402c37484f70d0543e61ba80751a4141061989040a1db0c3409d86f30df21c1c7cb84ef1bb10bde07a830d0276430c14484ef05ed3f167e28dd8a1870c3407a84b7896e376285fc03f021542ee064833682a70c346eb8fc502a542de4ae809716a142c600f827aa0ff005c00480a8a0670b3c1444ffb8b6a189433448ff84ea0b2c47f4ff781f2269a2f1c3270bc53efe29390f89f3b0f9c21f84328d6b03ec35a42298452271a70fc3431f392c6e2dd91a30d711db613f8560851f006400580a684ff14ac819422982c6247c3b68fbf0006387c13f89ed063a1e94188809523862c6c35b86f70d721cfc1648a230a3203d4147822898a314648a5428f8b6a07ac3368625051d09fe3b6831d1c3e470c0568fbf000627b418e8265012a0c440018b1b04fe0bb47fd427f863a1e941648265012a0c4400186b70dee09fc17880f5051a3564312810f0a4e19ba13fc6b90dc61acc628831102763fdc13f87069c3f1db48368095062229045118e1f0a3216ec35c873f045141de7e28140a0db0c74823cfbb228940ce2ee902b8c6619aa80fc6350cd5405600280c09f7f058c4e3876d063a3eec8a280ad1ce6000c7df85f1022a141c80a895d158e2d445ac823d0176485280ac91f13b60c747dd85f1022a000c8a28527202a08f40e8901ea02b0cfc30b891f13da288c516810f01ea10fc6b04fbf93b61db418e8fbb228a405448f81d1047a000c18e8e731f7e02b480fc33d1ff53efe4ae8b6d158e3efc5a88311047f08fc6e490eca02b1db418e90b09ff703d47fbc3110282356435c810f0dc6149c86181f685ef1bdc17b4fbf8b6a16ec7fb8b5084ff09fc0f84f9d80b23e7476b4fb5a3be1ada23fc03f08fd3c16116826c9dd311dc13d47438e862df2046c2ff046202320f1c6f703c50bae17581170e8a088a773c07523d51aee189865d02761aec89c4e9f89ca196a3bed0a91abd1db607e82c91486247c28d89c721aa1ae437186b30df6025400189ed13fa1db413a85f51482485c3be4e7f82d209a273ec31922c9010602091249cbb1b5c34e4e558b6a3fe2631c073044b03d46514221844a0bb41104b1b81ea05020e4c45f2341040e0ba81c881fb058c081891f1486000c4f680fd06320cec4e3876d012a17d452092170b720a446338287050a393c6ca803f2065040e08181628e8719d45d7428b86ce162a100cbf50e3d054e07d90be829f18e4828410381fa000c18c833b020603f419d83190006053c4ae896f126e0b3412781751d523fb485c8f1c829f03f419d831904020bec18080031636053c53b8743049e05d404a86b90dc607c417888010971053e07e82fb04020c6419d8b1b0602000c1668275029e30ec35b86f70516054c67a80f518c6393a61dc51b1bb10a2e0ba8c670cca0a2a0a7c0fd04020c640a74b1b8006299412780951636365481f90331d52001401b91ff19ea069427f8eec97eb43a419b42018402058a3d5c6390cb5080607e800306320cec100810396de2ec41668102840303f418c82010676000c3d5895d129625bc0c982cd1ca91eae07e831904022c6c19d830117ea1eac56c8a7718761d0a3d5c2010f56064c72ac19b1dd9375e186851501f605126cdc56104f60d9c07384ae82072dbc0818ab5241a05d46ca903f1d51361e01c810a81fb03f44fe8a431b0e366c5068a430bea46026cdc00313da09d448f87a5067e290411b8261138e025489c85b90d661ae41488c670df61b8c142877d8efa28ec17690469b0f03f44fe89db0662290c48f851b000627b413a8d871bb21acc37d90471475361e07e800313da0b3c4fe40fd81fa058a603c9b517622ad49068275059a0c340ba80f5096e050207ecc0701f9340e075827a89730c3c25c913898d3025489c86b90d3e437c2238b5898cf025490291388aff000c594896f175e29dc3a185b902ea481a07ec0fd02c5072e02487a081fb15fc00181cb040203f45948a7715b21d0c4b7830f187503f60e580fd067e09ac58d819b0f5618440c98f030cca3c123d5c003158e294c4a591ad04ea0c3c0ba84b981ea12de35b86f70511072e32e80fd0006072c5948ad912de090c09d851b1002324c07a8dd919461acc35c86b7022e1a7c35581390f56189c5d1815b01662ea46eb80dd0972135425b8091012e10e45c5870b172a0f947fd47ab965225bc07a8d111cba07fe8a190a08397000c58d81cb0f560cfc0cd8c670cca07fa633c94b1c3603d46518119162907fe0c983711e0608140ff8e9905fe0a1c72580392029318e85080390022042a3d5c003158e064c19f866503360dc4781914303fe01ec17f86a5801209ea0e5c0fd1636000c3d5819303363c1207ec62503961a9407e89c71486247c04a82910b7217d452040fd8d4a072c312800301fa2ca453b8bb10e86) (ReplayFast.packedGroup 6 0x12e619384b8a20f143488350e5861a43928fdc0270049448e1889122a3f3134c44151ef8372068478451eb9a2e0e7c69851e58622051a8f1ccfb034a3bca062c0c7019203140668c86a39f03540698c76a39b003c00280a6a31747347964e31a39e32768c58c9d019e353a20dc41b1c61324e64991cd01aa32728efcd05071a341a791cf23071e3ca2858d0b11e6633f40e38f16a3a718ec8e951dd9b7e0daa8e9c1810b1547366498e16a34b456c8aecd1722ba34c2787cf0f1a6206b4676519199fe33dc1c68cf8a31703140648c88a30b03a40864bdb834206dc67541df863e083c0ef821284f30f741a48bda831714342858a268203002413c8101031545a619091689e733ce48a2517380ea04da8b5c3a71ecd1dfe287877ea2bf39c410184209b370f0c6cd515ba2b63db41c78f78a2bb0e34690515b87360e9c7af51459e2e33f40dd8eb0a21b4434495824712494436129823d128142de10883690d12161415650b1a16207040e18d30a163342c0e28f529e1f06ac0e28f0ea12315ec1b750658a1a14245ef505589b2134c5ec502f89b2134c61c4dbf809236fa80fcc8319ea034c6845015862209348914cef8fea094c3fc43c3878633bc0d681c319c933be1e18cef03523432719c2791c650aae19091b705560aa40b591a49e733ce467681a119b53ce60db81ab1d413c3608084b08bdb143428789228547156c2af85ec85430a841514ee18a1a143c285899a9d833b0412c824315bd3b064e8824714053a4618f8e909d7b1434287850913553a8e35091269d273dcc7c0839b1a5139ce18f90549cbb16041b44e318b02457266ec307060a0c2449d429d853a45aa667ccdd1c9638c40d381bf199d392e66e81c70362333a718ccd303663a6266eccdd1c62068c0dd8cce9c633c040d28d0c99bb3b0475181af19b9386e70d8e31034e06fc6764e3199b606cc7504e1b9dc234c40d28f0e9b7f0c7c02180471d25366e6cd8eed1dee071c6714d9b9b3633fc0d88cf49b3706cc0d78f189a8b025c4954c69847a2b9a4d9c9b318d10a8e10882a3095d340e7dd906505fd324e06480cd1a5131a66348243047a26f2634ca49049e273a633c1931df9318e0d68ed698c30cc48314c47934e33f40948e52980f3a0c67e811d1ca526ce129824704b226e24d3cf1719ea04ac727497d8a6612f2400c00f22b51ea6293901e8f1f026c2dd9205224d08fe04d85bb047d087e11c821e8bbf177c0ad4743a1964244857421f83a2087a36ec721217240fc21046a582ea2ce2321c0910849177e68182fe8453190c4fe89ed05962832073c0e70da608a40ae800322be022c17087430d4a04642ef8e8106fe33d478686750db91bf629484aa8da70ca48c5422981ce08a4137827103aa08b419282ff02b6000c68145df975e2f9c62383090bbd1a966208be10cea310a2fecc871b7e04ac6b045df97ce2db4163c32d040108a60ae80e683a700dc81140e781ce058a07ec0072029039e07e82c706320cfc11480031f76194432785df0bfa17e40ea91fb05fe08d4858827b1a0602fc2b080e70b0e0e148b9807308da074c6598d29024233122fec557236a1a940c645df81fa0b1c18c833f0c9e3eec11480030bbe0754107820d23f60bfc11a90b104f60dec00485e12045177e18c8d45033641bc8a1858723fa38c40ad457f8f1e47e207ec0fd02c512e62ef86330cd903f619e8229058e09840cd8319046e000c07e85e31f7e200408784b91fee46446568e4b1926064c70d44b98bc6000c5b690b708a62d42163c16309720c747dd9145015a39cc001822924121b84163833f1ae619443258fbf1b3a368c087857f050e35622bfcb61099e2d9a163c33d058e11ac4008da889731b4c25c8be917ce25f454380030452319c59c44b9800608a407e82c9097215fc5328b6f18d225722e3c5c70d7115fe11480fd221a0ce400186fd0c9e194432582c909724824603857f0bfa08a43d48937155a046463147a9845201cc7dd817518ce07343f389ad205e41443d489a70a4a366c1b382ff095e12a41188ebd08ee056c8fe8cd08dfb000c11480fd059212e4886920903361bf45948a6516de2b1c2dc807313651bf61149209180e19742bf82751cba0cc40c9906318c21bf43509189187624da72ec2291296319c52949b3832641ec8c245fd8bfa199479c44b98452482462389b316da2acc72e91b1062a12e404a86b905e2478a8e5c175141945861929160a37b00e48dcc49d1cdd319e12e817518cd07360ba825d00e60b6c0e64c678b72319a85bc0030bc62d4418c8fbf16c214440ae895d216e01cc07b80df1f22050a890c529064a027c89051b3812e45ec20b5191a30645dc7258d5b2322025c4a5819312dd3fde07a8ff6a36329040ba8ab283bb3fb485c903f19b2061c0ee4e5da366311a370cfed217219b236bd0a10072004408841cd9cba07d437086e50dae1a4c0e6860521bd39762fe8601039a397486f4c07980e08a28d6c2750d69468e18e8fbea3430c0c146519f808a08328ceccfd19fe0e5c67c519b889a037a864c0f9219146260e8830b0d051b7e2ed914e85030b3c14641f38dbe1a0c14081f2a30f0c9c17f5181a30228328b8c3eb0bf1080616582009c5f14942128e2f084545963838173233944ee31c828a8e871d0c5d845e5841a16bc2c185e48d6b)) (q (ReplayFast.packedGroup 6 0x1e14688417d806a0c244c690610e560a643468b8d0d4205f41968715049a0cda237c64d0af60fdc323864f0afa0ab408385770b4e168c032862903b603c43328ce1180626345c681191d1a328c10b85ac87ef168c03283f7167627bc33f846f0b46169c1fb8ce1168d11be2d185a707ee31cc5a343f78c9a191c32785a70afa168c2bb857b00ca18a40ed83f7143611bc5df4be782321c7a237c30f18062e34196811904b208021fbc64d0c8e193c2d3857d0b4615dc2bd80650c52076c23784af199a33cc1fb8be71bda335c1aa838b074a3d2c7d58d0e9bdb193c2be85770af6193432385a70b460194314866503b52f9e5f382850cca3b3a1fbc2db03820d541fb8f4517960e2c1d28525187a3d346888e07084933ce66686470c9e15ec16b8a41199a0b5c670c64d0c8e193c2bb85a70afa168c2bd80650c52076c1aa86651e860e2c1d28f4b06b6343a666c64d0c8e15ec32785a70afa168c2bb80650c52076c50789ff059631c41aa4c738af6193c3238a4088df1934323864f0b4e15f42d185770af6019431481db08de283c51b862713fe0b2c520cf450c9a191c32785770b4e15f42d1857b00ca18a40ed835507160e94639446f8c9a191c32785a70afa168c2bb857b00ca18a40ed8a41199a2f74313846f19af0b345bf446f86aa0e2c1d28f4d06b611ba666c64d0c8e193c2d185770af601942d3857d0c52076c52082d706aa0e2c1d28c730cca3d2c1c08d0e98e7191c32785a71e9a0d6c6884a4194822f7416b8bf19e8a2f9e3328f4286ab0d547aa43f79eb63d5c7a2839d07160e941fb8f511e9a34447038dae9483189c6398f45099a0b5c5f14629a15e42043d484b90cda09fc33585210c522f9c5e58b3b15122efc5078bdd06a605d426b8eca8c5318a450d898d168e2ff454a8bf105ae03ec0ba809b1c72044c6ba46298c5224844f78a371392289452084d701f6026c1a98e63022636ca314c62905ae19fe1688b2a8c5319fc1968ccd19c218a466b84d716c533867628eb9090226a45559015182d33367a08ebf199a05d45558353153933365b1835316a519fe33f8ccd1e81335e8d88b6c999b2e941a98b968cff2e9426b8bae8c5305d48d884d71555076e03285a30b4e193c32681db17d511be68284811a21076e6048a4500f20b74666862880cb15dc2d185a70c9e191c3268dc503b601942378c0900ee021433f8d0b199b1354622467f85aa2eca237c64d0c8e193c2b185a70afa168c2bb857b03b60194237825d00ee19fc314808519b645140d1857f19d919fe326864f0aae169c2be85a30af6076c323857700ca158c237825d00ee02142fc90450ea61c940d1867f045633dc1c58cf88e4b34141c58d068cff33a41c58ce68c530214685446f9b8a01cc042846f05aa2e3a237c3331a16343c6698d051a2200d4240860120c2342439287270f261ecc3ca86290162154c0ba85c307de11bc29c867e98eb05d416d8ea88ea733541c58cd68953199468e8ed103763d12032c06503b615dc2be864f0c8e193433384a907c91c1e1d283991e7a06ec76345018a021c1c0d18dd48e0f199467045018cca3474679838b00da349a254c0730cca338468881a3024e33cc10b8ccc8383140c28084a880cb169c04286470c9e169c2be857703b6070438382610b8201942e0821702b51c1e323864f0b4e15f42d1857703b60704135808504561702333c5a70109070604281c08b8316b466f8d0f034633c22d6c5ad037606bc75245ad9d86069478141c18b5a070478d81b71d8507060e081bb1d6916b666f8d0f036a34022bcc525095113463328d1119c2068c1158cf28893337c68781a319e2085c0938cca87cb0d541f281bb094d0f963328ee486ab19947ab42b79dc606ec7aa41db82c2076a15ac0110af1076e2d183e503b60a0e33980e683b7193432385a70b4615dc2bd83e5089229047c18a370c9a191c2bb857b07ca168c32785a70892286c2688c7306aa0fbc4ff8a3d03b6199408c80851d2a129c041838f1ef5076e23985330a1a19742bb857d0ac63e3463a8ee51eae199c38386c30f26076c24787530e160ad42d681e90b81076e078828303b627ba15ac75b206a0adc15a470788e637b40bd910f091e09d40f487530eb61c1c15b90349f071494254850308da30f2224c161240e286c520844909a3134451e4449a40e45e450d8a4108923e0c332846f1f093e0e2378f82a40f45e42db86731432112c51d8465208a28b41ba8f76a2f328943398a2298e73dc43328f6e98e3135451e44a79a66199469a43e58c8e15dc6e2857b0b4615f42d3864f0c9a291450e83e5144e31c4042807519b634cc6858d35094e345a638cdc509aa28fa2f6c5bb1395129e2dd828506a6443c23ec79b01610f962d386470aee371450e85a3148a15ec32681611486115490383e51472149425784a901e2140c2128a3f012214cc0a589230bda10760a1874d0a7d0f966e283e50a5a248c5218509143a481c5228455146211b429a84211f0a3d9c29f8091091245e43bb43e59b8a287452192070a12291422a8a3108da14d4638841d1f0a31cc7b3853f07ca11f4253520789a228fa6e2c31d0cd937066e285451b81455e18f82fd22ad1db63d485cb0ed9481618e91c2a4070c340a24f239e460e9c1cd8f1ea2a30ca48a84eef8a323bba89ec63d2279) (ReplayFast.packedGroup 6 0x7ac76b8d7f0d9a1b3c1088fcf0e6636d403b856d099e41f2166c39b06a9038623080ad0c26118c07090451b7615141d78db881c301b423080ad0c26183c23185fb01c106fe3a386bd224d038606480e11b7a0ac46a940e1819201bc07082b11fb201ac2a28d3f024a3272070cd8b1b7606b4026856503b608f4123816114f901b623080ad0c2e118c03680e11b32032427f8d4a81c3118c23086170c1e184c05685fb00da03840df858d07360fdc6d085650b361e1c80282cd0ae204ac6b587711ab10fde23184610c2e183c30980ad0bf601b407081bf07361634027834300de10e406483f70aca166c3c390051da643fc1f2825303d608f42098545193a350416282111a91104e231823302c22b7a1fbc4ff1aa50f9629b859b0f0e2044546892d0cc20f9c28c8f9d02761d2c350870d0e123bbc1fd84731db106fe0df8d9e86ab0e642a28dc2837f13fc0648d5081c313fc0708d510192367a070c1bf038a071c6ca8d731b3243bc108858d1b46365c07082cd8a8a367209ec461015a184c307861708c617ec6408c8b191a15940b08545191226cc10c813d18fe01b41668c8504b2093c1cb8a7c827b06b42c785990f0e1e0c09e8c6318ee0ac464242cd80da32142c6839720b21e1c802857118f617d484c42b785be1e9214bc2971d99096e2928fdf0961076e2c7848682fb03dc7da900082270c8c290909482130c7c7d2841281631dbc26340778b224062032c5a7010a009e03b8113021215ec2bb85a30afa169c2ab864f0c8e19340be81db00ca345c7658f6f1ee2180c0138f211c76411435f8f5f0f0617e410c822b1dae3c1a032c64d0c9e169c2bb857b0212044c0be81db016201943008d29071e3dcc04181231d1d02c6699838f1ef6020c0918e9480cb193432785a70aee15ec084811302fa076c03b80650afa158c323825b094e34d466d8285006a180c0bd80b119f9096e326864f0b4e15dc2bd8109022605f40ed807700ca15f42b18647071e00a48228ed51efa096c30182851c763c9c058c6c30d8a1e4c3ca80b10c560d4c2a983550b85076e7a08d0b071e41147a4417d80ee044c08480650af615dc2be85a70c9e191c0ed82cd056e0e2c0be83f707ca411439243f7a08a1d4a1f2c03509020a1423e8e3a856f191c32785630b4e15f42bd80650212044c03b857703b60adc1668d0519aa34743018601050a33dc68a83e50d8a1e5426d80b087cb05dc1aac1e10c3d0b361cc83a5025e411479e42b7856e0e940978f42856f343c69d8cdf1a361204142803501621e6c0bd41db83b60adc6878d1b0cea0e2c692808313e6067466582b919e10ade1d2812f17e1076e0ed8399074a19948228f6483b7199468e838b02fb41146934077822615ec2bb857d0b4e193c323864d00ee076c333817d056e0e942808448856f0f9415b84a684b73dec3328f7c83b7191c32785a70afa15dc2bd80770c9a0d540898bf1074a076c1c5839d04b60d6c7a5425b8cca3d4412d8f4c83b7375422440778cce0b340ed811300ca169c32683f717ca01dc8228d2106ea2f5a1fbc4d517c90b36326864f0b4e15f42bd81130cce411416e82cd07ee3d041c78d0a87ef1c1c39242cd9e923cf41d28d0684b701847ee425184e23ac20edc113021201942bd85770b4615f42d3864f0c8e193485790810f5212e413f866b0a42076c12d8251059a19e41fb82d708dd0fde5a8844b06a616ec7b5861f1e490b36166867916c10b3616b81751d8616ec33c8c1484a3094433c8aa884a3094433c8a9a84a3094416b867914c909461a9844b08ca3cfa0edc1db14b62a0c5438a7f09ae0d4c7b88f41050a3b2a0edc25103b62cd45e2897902ea1e3a0edc1db0b762cc45e4817508aa119401241db83b60d4c5988bc902ea135c77141db9ede3b3c26b86a48227042403285770afa169c32382cd03b62f0450190af21021ea425c866d04fe25d45978bb914fa2ed407d8175013616ec72281131b01076e16681090aee169c32381db143a19ac29086791431076e32686470c9e169c2be85770af6042416681db05ae0fdc33c84a909a205d45c784b90cd6148454944a98c8e169c2bb8109059a19e41fb8b8f0f5219ac2908bfa87ef1934323864f0b4e15f42bb857b02120b340ed867905ae0fdc3d484b90cd614845fd8a9308df05d426843f784b60cb41818c05023208020edc67907ee12a484081db08de2872254cb490e1e2d12237c2d121020ab4602846f09522ffa268cec51d72120475f44a98232133c75f8e8b042e35ec77f81a51a1511be07882d1065a041c7d38119066e1c5c355921887ef2e3c8408b22859b0424032857b0aee168c2be85a70c9e191c326846f0cea2cbc5018b7317760b341aa825d1e3a0fdc25784cf177111be33a8a0304ba2dcc50182ad07ee0b5478e43f78afe280c137822d02b635ec2e0807309a1076e11b825504b6414c4df417d89523b3c0dd8d1a8213168c032810902fa0b4c16e89fe82fb283c16a8b7e821305f4323864f0aee15ec32685a70afa168c032862903b62efc0848bfd1806133c1aa417d8c8e193c2bd8ce11481042632686470c9e15dc2d3857d0b4615ec032862903b60d540848c7114350426326857b07ee0424323864f0afa0ab4083847b0aee169c2d180650c52076c1aa80f104fa158c2378f451d8a05f41c583a51e9a))) (q (q (ReplayFast.packedGroup 6 0x9ec0464245867a33420cfc10302ba1f9a0c7c43d2155040e09f834b0aba156400f8015001a0d3c2b288310946040c47e810b1006067c433824523cd040e1a7813f003e0034085834f1096219c13a8102831b149c0a4c5d92179040e251810305921594418834f10960c341a58015001a05241448803033e219c0c98e49036e06e46548e4d0b5202020a4c56510620d3c4258559001a1be47cb818d10ce052419881cf21d905260c7831909460d3c425830d0696083c10685d90122240c28d8148831f128c2b2834f027e1564006818f103e20c4425834b003e200c0ba8239021638da251c33d0207039c2b682370946240c2b28831069e212c186834b04ce4814401881f117a040c04a8519216915b62518903063a0cfa251c4a30ada099c073456d903e02542b2883103a208dc28d834f10960c341a581490d721b8c0f88175100515962fa80e689470d3c09f84a28953356c6ac8d57050a07ac33444a38696156400a800d095201ec401818d094601cc6548cab0342329a254c01f001a042a1a7c27d05890d2e2b8834b0a5215b21a5c0f106920d3c16280f911be1594258815d11160b64254834b002a00341a484e50cae229c03e855289530b1407c88df0ade1f9c0068015095201f407884e50ac912a625485718ade1f9a254c0f1095215942b644a98ada03c41a58349069e14a427284b1114e23ac32980750952348a2b7c0f5058915b646f80f9058915961a4834f0df9155629591f08aa7477c1cd83a71e7914062978fb289af16a431044d181ee22d2243cf9d0f3a1aca22ac44511a5107607b841c87ef17ec23543e587ca3ecc119889f0466150c28f889b0a461f3c28e8015001a006c054807d2266025c21f85fc87cb0fdc1a58015001a0d241f2406d8ade01b21f4c5210a8d08ce119838707d108ce1c3855906960d241198455220a11f68ad8399075e0e947b0446587160e5c68c4455890e08cc232834b08aa23ac23e84a91a4111f6475834b0692184c467837508f9115626e84870466184c268423384661152268c34b06924572254c375119d121e2328387090e11b422a4487870e08cc232846c88fb344c237c3a31a45119623283f70465119622a83f7869a0d3c1fb445586960d2422a8d171a420e24694445586960d2422a839507423d7a22ac34b06923d9c1c78f728893116c484442d88861f5a1fbc5430a0908ce119834b06920fda209c3a70d8d0fde1fb8d13072234521fbc39d0716347a119c3a504650fa600a800d00f90ade0b18317056d0f9603d83da86ab025c81b42cd8d6e1d5c24642c58006212a13bc5411f6508ce1a5834907560e647ae421b806e37f2103c0f901ea246a0edc9e901ee243a0bccd3119b606e467e41679e4646420b2c56b037237c209ec58d0ad23aba070d03500ef3f3429f4045808a390202fc1671c3d01462b483a720f901362308613015a0134028807719150146026813d08c202b402680e10c1e118c2fd835b00be014402d90a702f205946de8d911b6e16340d685690b36076c3c341658aca02b40bc805b214e15140b281ad0b1e166c3c487871f9e076c6d88db90cbe1df20edc1ad00b6167c003807c82cb10e46c581db0b1a05920bcc05b214e08ca036c1eb02f1014602f846306b61184056804d01c2184c30785fb00a201b4119803d06da086c2b18dbd1b221634103421b86b608cc1088565043635c47f98207835a081a119c277071a0e5c11942779b620e8c13b421b8aca0d6c0dc821b1b16163c103421b8b1a0e5c10d42338a8a36ca10dc5451b1a081e1038ec880db352c1c683971a92353c01e84e306d5014623080ad08c610e42fd806d037215ac0ed858f00a2166c6a9878903d61b041aa41db8ad606e46c88d8b03d616346f0835480db118423185fb00da36446a98d8100a208442b48db680db17ec2b281db1b16352c028c05100d9076e2b284630bf616340ed8d431a8206b401d859b0f0e40142a290031a9e15c469f41db8b1a159423185fb00a601b40b2cd710076415c2a290031b1a15c46b4406d835a086c0ed405f88c60d6c23080ad009a038430785fb00da08cc16282cd0b1a017c6c085650a8a35f42cb878702ca40146bb8571007a400c6b341658f121e1c7e790050ae2197c6b387711aad017e2c68343015a10e40b281b90ad6166c3c487871f9e1b04802866106aa07ac6298d5300a63b4c1be842b085a017c01a90611cda38f202fc05f214e36da1aaca8d125a2a3c0bb8179221e0f9c28c830d006240741fd42cd846636f46bc81eb037226fa162c05f058a0e5c1d1872f1b610b1602f8277071a15143978db284ef15146dc423380be1eba070c617190201de231808480db017c1198722809b118405686130c1e185c23185fb00da03846cf8d851b4201341cd8076809b013403bd0451b3101360d9858f009a43643c387831fca40143c4856503b6059c21c834318be01dc29b83310f22159405d83e503a2088c80586ed09f20f9c1f485bf0aaa199413b862281c301b423080ad0c26183c23184390bf6038416683550a8a02b40e28413058a0fdc4df4413819216340e2804f068637046c6856521b2076c3c3823d200a2a3c1f2807687ef08f41fb8d911b1207ac1088d7087ef318c3c187870ebd0d5623184610c1e184c05680e1059a01b46e38d8f035615146e189bf047a) (ReplayFast.packedGroup 6 0x56c2f486570cea23b232bc51b1bb21acc37d867517ce21a22f4c013003203062fa80c08aeb007400980191072046c0ad80c10bea19d442640d78a3a138c2a340358bd21514273800b002601f406b8fd909c6156c1b7801d022205b40b5803510761e6c07b87bf2196195c3298ccf0fed00d62a284e70016004c03e8fd909c6156c1b7816d02d603e43cd879f196232bc6538ca9196600d42ba8e9b1152417440981750ff51e7e27384e30ab6002c1b780131fb201f42a280f90f3601cc3fd479b8f361e7c73283a11cbd1e7e1c783951cc11e6e6588caf071232ca06bc5e909c60074005811109ce004c42288a100fa01d40af87d901ae03d43cf8c788bd31e6c2f447a180ea44223cfc095012e20642f188b08bd30074005810b0f4214843cf854702c217a406b87c90fb203e43d78d630f721f5c3f547b9a0ba446c3dc80990fa11f5e009801d0032097c729811b0f9f186c0ad47af899e1f7a2f4c7af0bd11e7e00e800b02161e843cf87a102c20aa416c88528f3f035c186852100161f5c3cf80f51ab6025404b87dd0bc61f3c22e85468fbb148440b8115864e04522f4c5210ab6002c31a85e9095e0db423185468faf1f740b781710fae025404b9187102d1f5e005801300f6035c3f180f51ac631e40928d550a4205642a38fbb1a7a118c19380c90fad1f8e07a800b002601f463c807300ea1fea3eec0d7061a148400580130bc6446c2a3816108ba01f43d787cf01ea1f5c63c80751f6e21d23ebc0f520ea35623e7c0951026206403a87c789b615ba3d7c7a90c6a103c25740d78016006405385e301ad1e9612f83368bd3157c2ad8fbf0f520c9c2f447a1908e210c3d0811910691e86423852102c220e40af85470016004c29b83850f4220ec03e84d521f11e863df813b0a42157c0058013003a006422e883f01520fb48e2809707ce146428286b308e21c2c08d8c4e8f3f14843d4863509c612bc32d90fb0a8d0aa616782d310710a9e005801d02e205ac15482a70c7a04323cdc3291f751e4e40580f50f711e4613a913e8f1f175c3d440c7859646b2062c0c7018a473c64d80cf1a991e1612e80de8efb1df46628e89025238aa3bec77d1966048c72c477d823e0474684476d801e47fa3afc4651a251d4e0da87f4801f003c00280a88e9b3ed414c472f8a3a0d7c7e984e10a0612aa395c51901ee13441a986b90d6e1cfc3ab83fb09f21232243c487082d10d629b844106ea10d2392ce531c4e12ec7284707848e464a37cc15f175e057437c8b7e83f307e406e42ab802e004415546fd888a2e7a37cc8690cee45445d946cd8a4219a2251c51501f6128a363c49d02b51b0e7dd85608d7f16342b4838d0b2d19fe33f868d8d1a1a96507867314211a3633c8677148919fe8c08a428cd345243384645892a1912333c42119b20092006c00d0ed90aae00682aa8cc30034748465f801a46da315c00d1a05152e006854a8c530034828414f801a053a311c00d2319187e006916c8c0300348e845c9801a17222fec00d21b90dee006837a8baf003487045c3801a43aa2e0c00d210d100e00684028ac300342b04021801a00822dfc03f1c8515c601e836a8a03039450a44d181ee050a17dc2fd05f60a9a024c0490e42379c3d04027804e16aa0fac17503e9081e6838d0d072634220edc20703b5115622a8a3509a628ca22ac4d9099e28ea224c25d1bf10f9607a84a8836b1e7c1f281b50372068478043e587ca068c908442d87260eb4689441d804a2f6c8f141ab9d323aa40d58cd287cb3bb40d38f18869b136420e4277849e05d46b9423f8cca32ea00dc5350a7d00360068277003502ae188823e803f16ec82d401b87ca003600680aa802b0984808400d869a14e400f80151f66141c280811b02ba11248d1852b08d6006c00680a9003e043422a87ef0fc61f1c21687dd0a66134c070c11901c1115622a845b09a2236c45c80f71f41134629984d309a20464430885b012e1072268ce2b1ade025c268445590da23c447188c3023203dc2288e2a8893007c00a85010236056c059815d1f66141c1a68571089221b4478890909a6046429985bf08aa14fa2dfc7750eee1d6c35090350be6238c29288c288930d347d98507003e005408d815b0ce621cc47b8449016614cc269853f02321dd48f988d68ae31fbc3f187c7085a14cc26981190a7e1dd48f987d68a0314e40b1834d0a0215c22d6c1291c59167e28783488ae315c44488677121115c63398570858b0c5c162457d81ea09d48618e270342389222ac45b08a915c633c88968adf400407b8f948adb3a8c3bb452f866637ca1a7c4d90a7e1d34800434d803e005400d85f50236469a1a5c0bb1f390d2629f874d21c90b1616f833e84670b540ba819f84ea430a081c5d7215d02ae162819f02060ca4006827d003e14bc07391c3003642bc2ec80ab02ae3efc0884103858a067c073834b069a0d243f38103061a222c1a782d904661c543508141082e024471a88bc8abb0c9c2ec866c869f0d3c0734559865e0cda251cdd720ce123a119c7e70206222c19b82370fce040c445819f01ce15742ac800d0036091c88c883122c607542f183270bb202a4109419f900601cc00a800d00f6067c4458259058a0b5c481830901ce0d2c1a783370e2e1aac09c84c90466229c2d490fc869f0cbc2fa8830811b)) (q (ReplayFast.packedGroup 6 0x117c1f1437b881e39721aec11923e50c6e0018b44834b0c6c68581a51d7d0c6e0d181af19b506ee75081bb1dfd0a9e15380f501f2261a153c95501ee2d0a14fc0650e690a160dc817a84f315ac0dc85988017002c2a9420180161b320dac00b0f1d0036005800c8357002c13c41a180163e220b8c00b0a9505be0058628829f002c0a7416d8016188a0b5c00b0c01053600585c8815f002c2fe408180160dea03fc00b0bad01f600585c2806b002c2e0402180160d7200ec00b08050066005856080270084005c575054e01f400980190026002c01a81711f4a156a00cc5f502dd004e005831b04b2002c18d8243104d002e18d82a702da05ac05781b5003205bc32685a906360a9c00580130102068425482dd0f850066057807f029a00d4005801d02be06ac142810d063e138c88d8018829b0c6c153800b002601ec10082d5034102be03f800b003a3eec14f814c80ff004c00e811b00fd006618d82a700160064057855f0bcd01fe18d82a702da05ac03f861b20dd01fe326831b054e05b40b5807f1d623bd40d1864f1e2d01fe18d82a702da05ac03f8e371c92068c3278e4e8673148c2a3407f80fe05ac15381211cdd01fe153807f055f04840968e8080ff0a9c03f81eb824204ac65f407f82e205ac03f83cf067218941438485095e2114472887f055e0c8433b81eb0cea16a447c4339854e19540908e84863715d418d83390ff10c6e153807d80fa0c647dd41eb863607aa3e4c2d720291f0e8fc88868abf20343e4809b10f10a9e153822d002600748d542a7854e157c2fc416f81ce1f0c33b816e8f87224c33c890486770c940b14339900e19dc0d587fe854f0a9c19c8035054e099c0b183251f750a9e134833b1f750a1615380348357057c0f541a182da05ac0d581a105091efe2d7862082ff05fc32f47ab80ca1eaa3dcc009000a046a3dace5b023a342a3cfc3030f3d1036198840c834308dc0d04657888a195a0b3c52502cd134628a84d088cb0e642324413873e104a155c0090555140601f85008f5f1be44b841f3861607ca159c2e505651e7e19688fe805b2004016440d8482103236fce5d23b90816102915e858f0c0c16346698592392a2a9c31d0cd113c60ea86de85cf0b9c805418b8a1a14e42788a11031619fa278c50d0a1e0574491418b8a12143451c88070316143c491833309e2272c89085db014a40a48b081c913e2287416c90f10c021ca4032904506ce154c03a8d0c89e314242868a390316143c49184f106660784170913d143a02142fa807504a61944327904504d24672278c50d14020cb40f085091472062c287892305a61e7c4f8911904ea0cb428684f109de1c548c485f513bd1e7e083863d22d244f41568a1d010a28fc6f2872100ea343408c85531fe23302100c8690402214a0d0c16d02d606ac0d081b719c91e6e165827523411e4e16591228eff11148c943298652470a2bac31b0aea1d4e36981628caf08f405d877e86530ca40b145e9861a105a2f3c16d02d635cc6c281a31b29156e6778259049e2032251c0f51ab5107622991c723890c6e0898034855303d43a64291a1661aca0f5c291066600d42ad81710cc20aa418d8013003a046c0ad8f05066607ac0058019014e004c03d841d012a19d42f38804883b19d441043e588e6128a18dc03506360ce618f8fba863723cc009801d023621bc18d811910460aa40058019014e094c04a8d6a86370ccc0ad822d0bd209b20c2c32d030a44e2154c7f1052219d43f542918026007408d85e902b50a3e11d9122840319d443741ed812a050200dc445003507ae154888d04ae20320b7c6731119059e22f917480fb05bc0b8807d063a0bfa03ec20102ce3eec03e81eb1042208c18b80350ce6206a0f5c1eb0b5201fa0f5c16d02d61d4a03ec1671f7601f40b6816b07ca06d418d85b5051e01fc1e783d50b5210840f589050b7623120f5c5bd0b7222fa03fc00b002601fa0b3c07d1f760ce418d831702da002c0b58019006a07ac3fa8823103606d405381670bce19cc20e8613104107ae18d800b00320f940f680a703d507b60b6816b03de07b414841eb82da05ac2f381eb035606a46b845e782da05ac2becd85190206946b943e586360c5c180800b00321ed4403851b014e435487b86bd0f5a1ed428d87f7001600740b5810b07c912a60b6816b1e710a8e1cf8dee852333440d581af1d2d0a1667a81a51dd901f67dd831b062e0c04005801d02d60064053807d0c36042c0b390f70f6a1fdc40387f5207a146c07a86bd0f5a0ce42544167803a002c085816d02d6093c3c98073194e0684654407d8abe156c00580130afa179c15182850c32103c22f8fd900fa05b40b5906f02ce1fea142c31b00160064053831702da05ac30d8339083a35cc6c28d9503461ed43fb8807050a0a4220ec16d02d643dc20e80d119ea33440d18ce28c37002c009807a8afb0c6c0058019014e05b40b58da11d6a3be419c8f1b034643da2bac31d1f750aa6129825f1041080619c8fba806b05840af80350026007415488510fe2224c47983070236056c43785e9065a04641008904855315d415487df0f920c3c009801d0236056c3e185e9065a04643f5820184be0802154c575003a002c085816d0026006428d86571106046c0ad88530c360aa408c857d0ff1195e009801d0236) (ReplayFast.packedGroup 6 0x10de29b834706861d6c25e4431867223a446681030a36197409d834706860d1429b84fd01621a4408b8745086d02c6081851b0cba04ec1a38343068a02c2081c33902061f940ae888902060ce447480031092039c21885f51d4d10c619c88cd0a6e0ce41a3834310ca04647e58790820710c408184d30fc110c608184310b821b4c2e145c989a6232a2e1c8e7099623d22e0c4310206433426988f48b2b070420f44bf89b2134c46c443182ba040c26986771109100644284cb11010ace1a083470a121232081c2b302060ce436988f511d21434200867311dd10064658535086217d441543b386860d1429a842e85671f84081c2b302321f141d982b302ba046442a8119080219e433b885910d6040c43844018a1614cc1a3834308a20bce29f877505df1d6c4be42b387661004177815d08020ecc1778343068e14cc25f868f0ef21d9438286950ec21bb417986770cf21b4c48385f5106621c446a832f048e02ec16982b305810bce36988950a1a170429f42ef8fb60bbc3e586770fe619e40da87ec85df16541a183470a6612fc3b2870523461fcc3e2865d087a0bbc17982c105aa1eda2cac50d23461fca221c44310f90ece19c83b301cd100620083390fca14242998341068e0d0c4be875d0d1e12843bc848d0a7e03e43e085950fe60c8c82387d308761f522cac3390fca142433987ed0bea1ef421887d488031b4c2ca840088630d0c1a28445017614fc3a484308b2b144c1a383430b2a14cc33b897d0d1e1de429f815d0b83111443e459586720ecc47d867502ba22221d9c339068e0d0c1a285f5105e0ecc4664401867224041a3834312fa1d94382815d112a19e448385f5106621c4404811905a60d560c982c286730ce40b08885080221dc1aa887c8aeb0d1c1a183450a6e10bc86d84bc887b0d1c1a185c887fb0fac00c43b38a6e12f405d90db086d0ce619c84c90802138c0af83b307fa122c3f083550fa90ff646c88c906ab11041fe433986aa0ce488d88b70672446c200889902be1f4c26a848b116614742a388af08720ff21d9c5c311450d561aa8401087a057c1d9885d0802218c1fe88568767097c2ba82d3065a100421e825f06860d141d987cd060e0cdc45287130a6e1e7421743b385a60cb4200843d0b8201d412f834106861f8418383370e321cec1d985950ff9170603a84d50232188c09b86b10e7915d6169832d08020d1c1a1889d0faa0c1c465833709aa04642e043fd8a6e0ff221ec459088e22721aac40111560d54271815f0ae90ff61a38343068a135431187370f3a1d6c2188c49097d0d5619c88c10a3e100445583470686151c21c88d111de135429b84bd0c461cec3b0433988020fbc21e835507fa11a419c43fd87fa0d54200869d115515d647084db0c010d561aa85f5087a10040af90450aea175c1a18629089a1f6c3de84cd048e3dcc30b8f268baf22742eb87cc86ab17d421e84010a3a151c21c815f208a185c2ba85e706aa1f322f3c3430c521ef426a82471e4d15d645286290fc1130e03a8d28887b13240af86cd0bea130c331905d02260ccc20085750f9a1eec886844d013210f22bac51907fa100431485e7105220f411d832f0895130e0af84c909c615d432e85170986236424587e08987138c0af84c90802194482284c28b9312a473d44c3868e0d0c1a285c90f8a1f5416981190a6e31ac3b784c28b930fbc24585c88d9b0ff420088ab02be1a763f68629889a0d522e0c5c10985188e1a0834300ea0ec2300c6010fd9186e1b48e5d0b0a19aa300c48b11c1179e20088ab115a417440a45c389161f3221ec07506820d0c06f83b10e721a721fec4010682170c2f3852102be1f3421e825f00ea04543dd85bb01320ff22f3c6750b86179a225c30705b242346ec443d889610f444e45c18ec61c6a2bac7f30916239a200c40108c615d42e0843908ba23041aa815f0fd915d62e0825f0aea1804089815f0f821f842fe87c48c03170412f840108ba10e41aa820106462104200845d0b8222dc42c85fd82320b1a2bac5c1080211742ba8675118d15d62e0840108720d5433a85e688031004273857507d2179e0af87f28aeb139c1f484e70802151c28f851d118e15d447345d7887e0d522e1c45306a9122e1a08347059b145407b82cd21a110062738401212e17fc2e0848b0b8617264598355087e2322245c8b706aa10fc46544018b820c241a0834706860d142a385070a3e147429187d30fb61f1419687e1099e0b4c08c84c30eba1d9438684a10d2a1ac42458337026e199406784008b87133c2e445c18b8205840af87cb0b860fa444a85d7212e22022ebc5c9099e22122e4c51b06820d1c07b82cd223d170e0b0815f0f960d041a384c909c2220428a80f7091a1d6435e911f2002225418082008b83118c22e843902c217041a08345112a21ec44785170b6e0fe43a386bd0be6057c3e545c186820d14290801d10f6223c36981150f9608044078519060216ec1fc87470d7a105a1aac341068a471428c835480c3018484f457581ee141c1a08345012e3bbc35c873f07f610fc46a456180e60b6c09c41118296467c08844338a6a1c4c38d879d0e9e10cc276853e8abf05b40ad455b80e604dc73a80de8aa7090c8a9421d8662064c121821c8a973764650879089530d141a38708890b172c00c44038b52))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6435c86b70d3e1aac265815b022e04cc26484be899702cc05f822d01ba018c30186070b4234da25fc13102660b2426d87ab17b112f622e84e70a8d12ce07880f5166e3e948ab91ae8917122c4bd44a980ea20b2245cbe315ce092c21e8bc70a3e2dec5e885f920f602ec22385b108860244211845d177601d406e86991f3208840c98a0a88873e4c81e443d8a3617cc04b85b70d721cfc8a58bd08467057c0ccc2330aca0662201c35f09ca100a21dc45f09ca3cea0ccc233188606645f08309162a0cbc0018b6705b2091c19b8713185602ec5d4840d14750c4e13184f085cf0cb456b423385ce19dc173823303320c4a21bc3310f210c4e18986730bea2f8a189cae717a2111429a850d03fe05ac2d18b7b06262a142ea843b087a14fc264905509ba1eac21b8bba887b0c945bd8331017614d43ba877b1f321e7434f82231f3a1dfc0e78bc701220bfc8b091a91d9910ee57383438486282a189cae7066202ec22285350a1a1974189834303a2088c80586e90dde13ec341874f0d2609d429f877f166e41540489168876702441a883fa85cf06645f282e70cf23112173cbe50bea17c400c8b19185e2eb42d1832f048e14d422280bb05a60ecc558814d085e10ec29f843309da0b9c19b443b8992137481787ab180a10de1b28431a3a60b82217c32f0eea1e047cc869523b2088a1d9c247065e07448949118846706640b141ff8ce619dc5f141998332310c073815d0bea30ac4d68b150176146c0018b671bb21acc37d81ff155a0c64133833f059217d458a8ba9147609d463041ff847a483c0398a3a833307fc119815d0bea14340b7806503320c640ea826106c239f417f82c904e63b3413d85870ce626bc51e8b6900e603d48618cab037232da0ccc5f50ce606644d78aaf2272025435c869f21be28f21b0c26105890d2689c85f315310d061278c74846707fc0ae82330ce60d021a3d1b5223a177a1a0cb17175626bc1a3900906810d1e1d98b690d6609d416786fb18c228f21a0cbab162e30b42fc86570176155c557866104e628f416a842e846705ac2f882f50b4608cc21c844508a2115c6058bf300fa0d840d5917f084108ce0b585a30be2066c2868341046625245628ad7160a09d4167853502a6430c1a48b0d02e6132426e817115e60d94856860f0b1508ce0cd834102d6168c2868431068e0c641194347862a04ec286865d0466099c0a6833f0c420b2432583470a6a02ec2438437066210ec87282750d664594861443b93d62d3c039824308be0214680443797262c9c22f834909ba2e221a3cb5717360d1c51542338466195c05d8a6314ea27141678275085d08ce5ab8b9b154208cc515443192da26744ad82cf04ea02ec48e842f80e6090c63080dd0d261c0a1a0c2df068a0b1430b842f086229441a089d8886310c432b8a7508022712218cb9b080228aa217c94912da2474200c2d518cd0fe622d845118390ece5b490e5135d0d0689c80950b8d07fe1d98341188a116c17a85f702de30bc032853507f22dac0ae89b10a1e0d2426484dd205e30140b8836507be07fc25743f982de01945d682df058a18ec0ae8e7d046e08b432d8a3f13622ac40ad84c905aa025408b855a8767057458c8bad13620ecc5b590e5059e09d435986fb18c228fa1d9c19b175a2c6416f8a3f00e648041c2d14306fe380c03d43418bea05741a0831904ce0cfc164815d136217d458c82c5175a28fc5b5834784ea43946508c60868b099c162434384a631a21a0c9b116322ac432b8c2e8673176c7fc42f38c3a42ba177c00907050a6e271911a81d703ac14d401581d60a6c00a42b3a0f6420212ac3270bc60da472e85850cd906fe2d28620820717446e240b185de02c412a86730672040c12a850f06820d141598885112a0d0c17984010a4e1ea400681150b6a21ec40781bf07f10d0e221825485670ce412a82b30686116c179434389a60952179c10304aa143c1a3834305e50ace08182550a1e23d483691a3097e22dc46c844f01ee14fc25982b286730ce412a40b184aa02c419cc5330a6a232a058c0b105de040c12a850f02760d0c1a285f502d6066c03282f5067212a43a58385119611142174385820604ec12a850f09521d2c21e853d0766172219cc3410aa215341a1865d0cfa1ecc3c58c6d18de16242cc8c65034e316a17ac3851fe2019c0ad40b185ea0bbc08182550a1e04ec1a38343068a223c4778533023202c426389070eba468c350870911c20ba480042f582060bbc17a865d04aa143c09d8343068a218c42e853309521d2c19c853d085d0ce608182550a1e04ec431853308790bd612a885510e221ac8d1832310c6217c41b84cb05e90bbe12a867905de0cb4435832d065e17d441242ef84aa19e433b82ee8647420419185d10b8a1b0a17ac2550206375c07d86b70eae0aca177c33905de0bd4169887085eb040c12a850f02760d1c1a182ef11ea134c299887112fa10f408c876505ea1c1416042ef84aa040c1a38343036a1904477884f09a6439417786b286730ce412a88e711c212fc46c816b119209fc2ba843b11650ce612a810309b2122a12ac33904aa237447484cf0672000c19c825511ba23a408188491bae233421b86b284ab0ce42188901036a23ec8d188891f7e0c9c40e82550a4e47c44248103001a22ec432832d0f25) (ReplayFast.packedGroup 6 0x2dd41a98b728d9b111422d8bd487b30f6401e83e08d470c7c7d7469d8c76168c32d468f86d2161436f468b84be091c12c89dc8d0b060431d85a7226d1a0e22d8451133119b610880248cd339c40314661977225d46eb8b2e8c9307548c34629888a115c22d8bf68ba3052c2e84623947219cc51b40b5816a02dc571408f8b62023a303c0731405180633b8c248ba306048c791a88b9f17842e78018884744940e583de883f107c3428422813f116c2228451181d027604e809e8b9311142288bc2857b064c15e44a9895213ee102800d063a099c19f864b0ab912a60068205063a17042f382b3068f16cc1a340df8252037a1fcc4d9186d08ce11983f91881003610284fb001a172429084610952151a2e4c20509f6003482e86010526081427d905d009a0fa4254c16b0c92174438742e785b203d48ed400d8c020b9c10284fb0a42045413f84bd001a170c00c907b07d6439c1778383211e3f1a173c607040a13ec08982e7183a30b45b4815f135e025c8e285190d721cfc8a585b50e1e1ea43128c37018e2eaa173c20509f6181c300825f05ce2e4c196862285cf13ec10286070c020b9c2fb80190c661c3c2c080650a42045414981130b9219842e4825f0c520cdc17a84a88cc3097c176832d12da29d48e28dc90a9912a6229825f0e2a1c64350869f238a12a406f898900de139c1ef42e784be0b9c311825f0226148422982e70b9218a419b87150e321a8434f91c51292267408a82930e0d18a616982d9164d188e0898b4f132a0c1c22580f505b2145419b8c130e2a18d4350907105260502303cbe3178e13ec303820481d703ac11a460782be25ec28c80970a42080408a8301150a2f4458d84168c03057c27d40b181621b3a03fc07f2055179e25c80188baf02ec243409f813e004a2e4c3070606256a2e1c27f02dd170625c816e8b4b432c319816e8acb03e409a454d813216ec0fb44fb82c61246369820489171eac00c443d83260882218c30d028d0a7e32d829f004d0fee312849085cf0cbc173436f89f63aea149c2930132025c49a4293953202544ca423388b6306a102c20504660a4c622854d0bea2c62149c25d147d08ce102843d17ca06641b7823307f610c4059815b02be045c4d884bd02de30145d6807505a60cb416387c7066e2dac61c87170c76138c1b386ab052612ba218cc2f07f612f46028bad0aea0b4c19691ba87f70c1c218436f840a0dbc119819916320cbc25e8bad180a0b4c61780bb0aea1a7c0af871913620c1c19b436f840a10f45f24233840a10f45f2823304b228fa119c205087a2f9460f819906de08cc4d891c5012e146435c869f0e7e122c60285f505ea311461785f708a60f9c06f83fb09ce0064037835100ca0f7a1b7c205087a2f9460f8b19046626c48e280970d721a7c1b745518d4615d22a6c243147d10c60af89b086df47846174349810a333a103c097088508161a18199040a081c33a85f5155e2eac169832d22321c5435091390b91036603a844101b1081e10283430332081c0ea8309066617d433a84bd0bee300c5d5801900ea0b4c03285e1052e26bc3e38c3709c6053c1b384310cb50a5e19280a522c20bfc14b8214840f08142fa8199040a0d0c0af86750aca3074616816f0a36471404b83e7087e2eac03286b90d6e1cfc37b914b07f616d4332835123a6170c5b44205868606641a4820506de081c184815f129212f414d8af315ae2c3403a82d30f8d0a460e882912271081e0af8247065e0c2425e8207066e0b4c5cd8a75171215444b642078e321a7c38a86a102be0a6c25e854d13123b9c4ce420586920d0c0cc836f05ea446c2ed8461053612f43268651033618841028085199e285c4fd807505a6081a2bac07523d10dbe1a4834303320dbc33a8b1686df091c1978309097a19d46168c03175602ec03a844105a63c4a177c2ef06dd0d261a181990aea175c2d283490d661ae43508f990d3e1cfc38a85c115fa2a64605832f048e47022e0c5c1160a453452845c1812e17022d2c1990b4a0d0a058c0b10d15175e2d283090bae2bf4605824701762bf41978b9305a6288419b840d0e25175e28d91c5012e1ae435b86a10d3e1cfc37b87150b822c141f3843f22960fec1a885b502d62b5c2d191d3158a19942e1c0f50f351706184832f048e478419b82d3173516962e183090b82091c0af899d017625b416983370e26103448e4575868606642d285748b93057c4d745c3865e17060af89488b4b19d41848c1d162e471419782470d421c5419b82d3175515d60af85658cea26ba1a1c43d0685154605d8075241d153689c911f154d14f6133833889fb0cc4167827520c513c607a80f716bd132e133833e887b05840cc43438466066421e8343178e118428f854712f617d45738bd10176132c542823d241e01cc50544cb862a132a26ecf9101b1132e2ed85f50992118425e829b0c9a066c5dd8bd90c4201d4102856f14160214334434392f60d0c2fa8ae6897f025c22684db0e550d0e1a18bd089674034057448b80ea466a1a1c0bb012e10fc1a18442887b0664119897b17c6122c5e88447087a2f1c2fb801900ca12f45dd80750966024481e86b90d3e12a430182570c0e2a142f080a30e5234da25ec51f097912ce2598a852272025412b86b90d3e12a2259c0750bee006403285e10966)) (q (ReplayFast.packedGroup 6 0x19cc5a9445189e63762227c7e70ef10b8e4b382e313250fe629a8c0a87e30fc44ab80f913250fc607a80f716990bee8fb87e282af123c3594135812a29ba070d0d5153d036e3f087d8803f142c00f86770cf2036c07086d3188a14cc26986f905a60464228853f0eea1ddc3bc86fb0eb61c34355871f1f62130409a8b71187e13e423880f10642055a174cc29173e0b8e08c8fb083ff0b64181833681b70bec06d41bb8be2179a070c52f003d036e00f84510bea19dc199850b001a14cc269853f0ef21aac06d8add091a277a06dc50b0a66134c29f87810d2a1dd437d879d0696023e1978ba1048e0b4c08c8fbc803f036c36984d1003e07fc07086731702046406d845109a614cc285853f0eea1d6c7d884c117be11c4294850521ce023c0ad880107d90386268801f03fe036c09f85390f5e134c299850b08a214fc3bc86ab091a19fa06fc97f0ce6260206dcdf3003f057406f91a30a160ecc070844f003e06ec29984d30a7e1dd43bb877b0eb61c3434f82e3206a045c08c815b125213d4059825701b50b8e4b582e3126506ee06f83b301c2007c22791a3126a269414985bb09b21a6c86f8454803f113c8d1850b003e14cc269853f0eea1ddc3bc86a109421aac89382e914e612344e1401f8a161f7c553801f184d038626880df0766468c28583f1135e26a40dd87af0a66114407043f18a160fe429984d307e1123e3ad8fb087f30fe4285848f186d0ece18e83b30bce17041a343f188a214fc2b687da81bf057406f855285c7026408c85bb0fd9037e339844f0a1614e40cc853309a614fc3ba87770ef61de437d875b0d421c3434f86ab07e2046424684c1124613e420b8eef012e0ffc17182e50c06037c16043f1940225cc03983f08aa7134404f85390332134c29984d10a1614fc3bb87790d421aac2a9848d0f1d154e5d985f30f5d07fe0ff8be489e703d47da42fb85f61ba2268c2fb001a1724269850b0a6614fc3bc86ab0ef61a7c3ba879d09a10bee2f882fb003212e6319810285f712e4269853302ba0bd42f885f50a1614e400c85a305f618ec1a282c505be196c30b874908a214fc3ba87770ef21e743ad86a10d5603f408b880109820fb423885050a6212643ea8cbd09e60d2c2af848d13a113ce3e88bf9207a261207ec15b0efa3ba407e808f0926043217dc4b909a614cc0ae85f50a1614e40a684510a7e1dd43bb877b0f3a1d6c350870d0d3e13cc2a9809905f602cc0ad8117098213e41ff85bd13460d2c4a742fb81323e7406d823d0f9905362f880190b46057417a85f50632099c265814d0ca2188423387f102b61ee41bf82fa8fe303f43aa82fa89f70c6426544b982ba13ec25c82048fdf134c2cf41578c7a055a370cb7706ea2dca35fc23923e912e6056831d23461144149845500e612e431b82df21020b1430e8749190d12e62fd810f0dc212e46b08c791aae02141e983c9077a0e1c2d48d631aba357c6b284d91bf63f0c35f44558a1614e448e8a3308aa123a3f6d1d707fd189e31390c88553046415447eb8232152a3f3c6ab09190aa616782a88fab18f474f46c385a60b0a2afc5f50fa903ae075815a8aa724c41a5892489a317d42688acd09e312344e744d189a20d2c50344d1891a13445bb4437823210da268c0730aa504165458673151103fe078810501fe04d408b855e897313c44ad80f913490af619882bc87670c7c84084b90b9a1b0a174c13b08e6400426880f705d1055e2948157076612c23f2c4e500de0f823c2c2f105110af616a82bc891b04643f143f1812e1e12174c48d05d20fc21fcd1a307f11f0e3e18bcc8fc701cc16a81368fc3376488b8b4c8fb31f6449747df89b2123a2b2c2cf0ac91f6e49c8fdb069a2aaa279c5f309e507d612781f489eb026449444f39bb2449c534421f8662064c10f448f88a2025c07b834d09a213d427986b90d6e1cfc3ab83ff091e16d43ed47dd85aa0d523edc6251b891f666ec8a5e8eb30c543ac47d78baa38723eac93f224e291a3e9c097013224923e8c097013224c23e6c947224e293a300c6790c011e4e169817c808b0c94022454d84ae1532211c4230f250a0618682808687198c1a142858ad60a12141c5fb050519162c28644854715a415147cb8a1e14fa09ec39302791f1e184830713351f1604c823d23c11f0e3398bca8f6f03dc59a469b8a161a6c34f870d0ef60ffc27a853e8f271e4c575825714911e4e125823d1511108e12f824704a6295217dc423204900ee01d82fa8e93450c3c942fb80720bec8ac47358f6e0092022d161014a011236ac1d50daa075439a8748895714941b384aa8f8338140658cfc8f7b1de429f47b7a3de1eda3ddc3191c420cfa3dbcef3034e3cba3d5c14b1ce51e6e2e7914e869b143c1a64793a1421684156478f948a24842f98a248edf383478a80c91a111ce67978d2b019238620ddc4d91351069639c81a5037506f671c8ebf09063ae20d1c0250ede06f40d18f088edf3d3c0d38efc8eb30c3c4af47498b4208323a3cc47134e04bc0968caa8e47016c39147459e1e33f239ece531e2e047c7414739834a33b239bc31903aa098473e8045841a1cac02247358daa427a395c2130b06083238dc50d0a162c0a383c42f0a7d0a0613a80f505011bb61d783a31a290d3e287834e8dd314e43a946df888a115c5db46cf96f2) (ReplayFast.packedGroup 6 0x28da005c00b03b1062e198829682fb117c0df400b82ba002c13583450bf216c42ab815d058a4454840819b05be14e40cc84d30a6608dc0be863d1c5e1d2404886d1055a03c424984a5034a30f40c584390a7e1ddc3bd86a10d3e050c3bf891882fb14e40cc84d31d7a071c222842f08b62e7c6148c35145e046418a817c838f134c29985390a7e1dd43bc82e90d560a0c20081c704d204645004401946212345d042e98eb6134c29982e9038e09a408c89fe84d705740058539058a4454080826a838f02ec8f94101858a0bd416f815d062e05ac34e85f10c2e185431d8749035613a408081c7239a182c8d542b38eea006a14bc23d03a214d405d84452072402c37784ed0e9e006a134c07303f107660478269056614e40b181d90df20a0c5c041d98a72058c047826904de0acc0cd840106ee1a340c98243088a17e4779907b03b20a5c2354401833614e40b1832104d209bc15984230d4a064c1bb84450bf23bcc2d985b108d611b417f852d227a38ca1bbcbd50ce62f5a134c539064606641348b77170227cc26980730a1a090c0fc426985ea066c0b5863b0b4614e40b18323033209a41bb81810baa1eac3eb43778ac617ec4d9840108ae064c77d8ef11dee0ddc1ba85970f161ecc33e86651df2174c2c1860f0b921cd222bc18b09a613e2200ca071502134c246821f1f321a9a134c19b02d618ec2d1853902c60c8c0cc86170c2209a48e981811b7e100422b865109a645f470d818b09f3046422280bb0963142c00d44578c7617448d744018a72066450380e109a601cc0528685038e115c5db41f9888a02ec0fc801a82cf14940b3835f0392140c20084b088af14e41c38457010a13a469443298cf20ca2277c45b088a2c22247c44516b510be22d844513410ca633b8b1e85cb19dc5b8408f8cf219dc1998539011e0b943a98b7085cb0b9431b91f1219614ac06d42e58a7203845d98b1f065a091c0cc853309a614a42388473187e149487385f8811f023c172832915950b9603b83330a72155456e832d05a62c2c0cc8163088a14d42698119085e006c3ba87790f021bec8f986ab0d2a0b0409b82e5217510be269832d09d614242948b1304a640a452b408f865e091c0478329165a123c1698b5d017610ba194c077066614e4194448f8a722cb45ae8199088a14d4269852909d614fa047c24700ee155424787750ef61e0437d869f0d2a13bc269808f088a02ec21780dd024647ca247c0770aaa091c19783330a7213bc29984d302d6058c09f84f909d61424294848f174202ec2a884348a530b4c08c84c10eca1a543828fbc89f3174c2d18555003614fc21c84570c422fe4342826889df0ccc006448f92e62e3c89e8ba687fb0c2c28c809b05e2430a195c0252172199a0e3c4211fd20d9c1fe41b389b2123a0d8c32b05fd06be0d981af0362071c67841af9e2206bc69b44d989b21bb40a644d9873a0ea41d58d1883673d6468781b31e0512666958e93072e347a247d1eb1a51121e023836c88ab039480b41eb980e07ac7138125195511463dc85ee8217001408543fb89021ad2144c27f02d505f616a817c83e70d7c1ed41e7865a0c1419b8715027603d413a81e683df14ac2e58f8f0cd60d441fd41e78dea1a840a2814105120a3427781ef03ce07ca206c4cf02f90fe61f383f8880303c482743f98a6e4302149c25905250d36206871306990dc62d185d50c410d36197824105250b8e29b848685270b4419b420983aa099c18c85d90aba1eec104409b8136484c89342338a3216ec04d91271ffa063a0a6cf691f020e94695410da34a11f43af40e180ee036c00f815d01c101de03b808181fa1ba203bc0fd003e01dc29984d3010204642fa810d09da13ac286853b0e36130460880bb210a1d82086c11909a614cc086867705a630445818445048e02ec383410d8a662f0c57085c90a5102060408b7481fb057406d40e18c021f0a06dc00b1be5027e169824117ea1f72040c677173101de60f8677178d002e00f80e101fa002c8d185070102265429984d30d0601dc171408181c2002c28391a301fa0c7400f814d0766027c31b908105be0b140408583231e0ab4364810d000e00143dc87ce813f134c29980db0d421ddc04f853e829b007c07080fd234614e4254823318260a4c1fc834c81fb038425c816a81c3007c0a682df058a03844b3899b0ce626642fa8617132225140cd8917088a1002070c5390332134c2998ee1003e038426c80fd0ce6116c29f87790d56114207ec5390332007c07084d902320534162823709a603f41308a25153a027c16a80950ab503f629c8199003e038426c811909a63b845808533013e14a460740e1829a0b1416f85390332134c2998ee1003e17d41a2816b0be2185c30a819b091e18ec34e874906e2111429f80fd0eee1a84070437195f60dc450f40fd8a72066400f848f02320bd426985331dc214fc07e87750eee20043ad86a107da130481e84710a0a14c424c87d5197a4442228c48d144d053629c819909a63b8400f814d08aa1364167811908a1053600f8539033214cc2698ee10bea0534247811909f226444a284450a5302ec29f850ba3e61dd227cc4d116962afc32b8a5e891f259c5688b910cae29ba228c451091d13ce16d845089b32e5c3398b9889a30b3c228448f933219cc4cd445596aa))) (q (q (ReplayFast.packedGroup 6 0x24e41a389a083f329e43d78adb0cae2e7a0ebc9b7056e2eca07ec5f70915038e83680808037006c0b584b9003608142fa816b0b460bd40ae827d01c60c6413384fb0baa06d4328864b087203ac0e581d901fa14f4042810d128607e448a40eb841e018c2c581d70086104405440e3803608142fa815d01d6134c15e894f121a251c071893e857b134c0fc89191216062c48841f989a6090c03981f9051309d408c80b483f325cc4b4850d03f103ae10285330bea143c26990e5056e167c35984451f322b4c53880eb13ed076629987ee81d703d40e8830d05b608e40ba84f305d612da071c50d051102d617d82bc80371ba400d408f858e312429982cb05ca038a03bc0eb03b1006e2fa816b040a0bd41a285a30aae0814159850d00ee134c2e9808f16ee2b3400d80bb0eea1ddc3ce84a1086a0b7c5b981710875023e2698533059e0464190833115c6023c00d84b10eea1de405a834f8df61d6c35582c309821314246813708ea01c402f432182320b3c13a84d30a661e4419087030e9e1abc00d853f026e2f3c21c87e50dbd0d1e05d81d1047a0dbc27b42b38a662bb45eb8b8101760cc422284d302320aca1a2c67706060b642698347088a0d3c2fe8add065e02ec1a2434f84b2091c4ef434796162e8412385fc85cb0b1c38982e508650d16219833685cb12ec34b42d792c62dd42eb8b76849b0c0c16b855881c70c0c071409b849a1f240ba82ed013509460348250838f01a417285c3038d0b961728b3a86472dfc33b8bb286433f2481a431793e219cc4f742b78a1e0ada154cb1f129a134c15442b789a60ada082c1050cf219dc55b40df81be19e433b89b685670acc3c842fd8f6e0ba607a80f912f10b7e5c0821d16f10ade08c84d085671c0438186910ec647b2155c93b12c205d44914297977e19cc5e04251967a19cc59d41b586e205aa0ccc1b50331026e188809a846314548ca417d8ba605f2115c4c909b108762898626842b097c20e41f180162b1a077c0ef04f50446088810e802b056400a41d989ea259a0dbcf411eae122472d41ab82ea093c12841a5837206dc69541a38f0a07c20ccc5f90b5e1ea20b4c94f20da250209ac0bb043903ae04b813481430c4436d91e480d301a413e800b02d20d8429c914103aa0c7c30f91970bc20604032838323a6102c10a406980d21904070827d001617d413e800b014208b405080eb02ba09c2075c53904fa002c050806902b6200412d816f06ce019417a822b0c82058c05382df0faa1b1c236862921a632f436c81a3052d028603485250c7a09f40058539058a05bc0cc8367014205b423b8f0c814301a413e800b02de0d9c162863d0a7203ac15991990c7e1944257406980d20aac0d2406984fa002c03481a5064202840ec41a58a72058c13e800b00d20c5c16f822d067d01a603481698556036a034c06904fa002c0d2815d02d1069613e800b0a720adc29c81630aaa3af413e800b0a720b7c102853302b60bd42fb801900ca08c408b837f0cb6132427481ab087214fc3ba87790eb61aac81a8623091a06941418ba680d301a415982aba3aa0382034c27d00160b142aa80690566028424885f50a7219fc0ad86510d8e134c039921d045e193c3a240698aaa09f400582b30bea0b1429c815b0bee00640328231055601a433f42b3858a37ca0c7c5b7031d04368d2810d08fa119423742979c46286a12dc7b902b508c631d816e843f0e547bc420399261f048c541d9817a02fc118862a8393094c4e440698f72127408d80691b3503ae17e80ea833302840b141678bea002a0a1c5ad198d04061af81c91ff6096a047c44515c5007e576867315d5002e0058143011e007c55f408f8016050c0808ac9011e14e483682831595050e047815d01b6002c080808f02ba41b414b850f0a720664269853305be0c5c19f81d90b9e13bc2fc83eb0f961ddc3bc86a10d56059c10f863d1c5e0244101905f0285059e3bb86a10eea1d6c7d8911f02cd0a5e4a68673129d0766047810105be44b20b3c11915b9023e080800b011e2aec0b3801f15c1059e57586730aaa2bb2080c00b03b205740808ac1127a036c29a844520da2b2c18a834f1586002c0ae893d20da2b2c18a850f158214d42f8816b02e22ae456285d30232134c29f87750eee1d6c35084c502ce0dd455e410182ba14e408080da8513113c00d421f95aa12344eb410182d60d142e9810083b3002c0478abb06462b8c5768535088a14340ec800d0d56134c3de41d9801a2b3426984f0838f007c5a9400b838e002c04781d91be6036c2f184a909a614cc29c85cf043e0a2422d828312c227c4596844f0f950a264f78b2b05aa046424691f706a9087e18c85e30996099c29e864b0ca2021410f8cfd094e090c4f8421f80e6087a135c3470bf1087e03a89e483b31244269815d0da62cf428681d905662cca0ecc4d316662c8405d844506b9071e005808f038e14e406d81d9043e41b40cc8269037e29a41418a66837f143c269853321ae1a843bb81bf0a7d09a61348960843f002c04781c71be50766047800b038e036c29c82890332134c0ec850f043e298427c8a58843f143c32b90d5164a1acc7cc821f13cd071e0ae81c714b509a6339895e83b3249c4ac818b12a1071e0ae8b3309222c84269818a837f116c247415782ae40020d2cba5091a) (ReplayFast.packedGroup 6 0x2c3a1aec00b15590d560058c00869f002c4d6434d80162fa21a3c00b17910d160058bbc8657002c532432980162d42191c00b16c10c860058b38862f002c5b642fb80162dba175c00b14ed0b960058ab485bf002c55142d780162a6a168c00b150d0b2e0058ab2857b002c55442b7801627b2159c00b13b50aae00589c68553002c4fe429780162832144c00b14850a0e005893684d7002c4c542698016265a130c00b12b90946005891e8457002c51142218016286210ac00b186507e60058c3083db002c4cf41d980162e720ebc00b17a507360058a2c838f002c57f41c18016252a0dfc00b160d06ce0058ae88357002c610418b80162d620c4c00b168905fe202864482d30c440f6416783aa17947dc40b18aee065a04dc36b1cf200f464340778cea304200fc307211a434200ac5a702de0054290864720f219aa00ac0150b4e05bc0cd84bd0b52139c00f815f0c8e08140cb816105ea09bc03b809b179628145e6824b1e15026e05880bb0a6e0d2c04d8751122625fc378825d087902c65ea8bd7140e092c2db81931df1026e04b8519017614dc1a5874b0ea21c34378914b0136283c121843c8137092c2db82210326284203bc26f139e2b845758aed15c6250412e84530b6e197428b83e70a6e04ec04b8f2b1e6a12d4723401f82be169c00a816f003e0584566401f802a12f410281611702258c5bb83150a6e0b5a00ac4bd002a19d400f807701362e640af8973042a02ec5d0409b82be01dc00f80150cea12f404d8923144e085405d8a308137007c2d485a702de1a2c199826f033605a203bc01f002a16a42d3816f0d160ccc137819b097a139c1c38113006a0fa4058818907aa0eec03b9101015a026c0b3890b0132245a0b3c0952205026e6ce8c81024a35ac09584511ab101de05680771b0a36642be8e3f137627d41198910803f005433a85a702de12f42d4801f139a2b745688113006a02c455c8a47013624fa00fc15f003d02c601a8742803f169c0b780150cea16a4345833304de12f400f8113006a062405889d31372243411989d4816302b419682d10162251449e89250fa609da058c307066e1c543508417157e02c4526401f865a277c4a78b0305a2472200ac5a90b4e05bc34584bd09ce059c00f8adb05a205fc1ea83c7001605bc56d82d10d160ccc13780150cc6044c01a867b1592062452a87b1035605d47e78cd10f3e41cc755401595b60cb458f8309066e1c54350815f002905fe56d832d097a139c2a383e90a462c7c00a83092119007e0b385a90b4e05bc345833304de066c25e801f02d3193c20c401f803e1ebc5cb86b9012e1a7c8f08b9e82cf0ccc2d3816f097a16a451289dd145e02ec0af8921001a0c1c171414d96b60fe45b1413780163cc2082c1b3045604140a683a11ed904161d6916a81ff33d478a80d11b29039e0658e0081c7002c54391cb1671030e00580c281c31dbc06680d51929037e0058bbd048e2bd206dc00b16de2ec45218303069902de8a6912b1f45000e0058002813b002c073408183aa0c7c7d2817f041901a6192809d1f71007e3d78b7f238a2e5a00dc3270b8209aa00ac94d238a2c02005c01f0cf202dc00a801b038e002a00fc0690036007c0054069816e005400d8250802b01a406d80150bc6020200ac0db063202dc00d820500160c5c7ff82611cfa037c00a86510daa134c0398119198d036e07180b70036036c0ae8205037e09a206fc01b165a19cc59540db8036299c3398a688173127c27440b78036059a05acd4514fd02c604a8276811f1afc35c407183a2484a00fc5a50b86036a00dc01b00e21ba200dc07100360384006801f016219e433b832303ae17f40478237020a07543cd40b1803e086400d8071001a134c29980e106ee1b340ec80df016a19cc5c08119059e02c427590650982053c3b286b122e603fc89a8296816304642698533016102d6269853317d62dfc2868119059e02c629f84b10eea1de405b834e803f01c400d800d003e02c433c82470bfa0c8a058c0710036007c00680b10ce60aca058c539003601c400684d316fe09d408c80b50cfd007e194801e811f2fac61a8253088a023a038c15d066609f429c8071063212a41d980b1050602e473e826103aa3ffc0b782f50592194432786d50e5609cc0778ecd04f641fc2e784ab0816083c75e810d07be05cc861898e8173116c06d84d303b225cc0b48289124502c600d815d00e20ecc254831904fa075c28680b11cfa09840ea8fff02de0bd416486510c9e1b54395827301de09ec83f85cf0816083c08683df02e6430c4c640b189a6062c4a687af05122482046c6b70d561582038c0e3011a057400d8539040a14cc038845b0506036c26981d912e604640588ebd135614fc7f7856481630a0c0ae8973040a046449d816f00ca09f40a780b10b06248c05c8091039902e6155832b08da44d427284511ced02c61b3858b207e38bc86984e5038101c600d815d040a14cc046821903ae1434269818b085e1fa44d087af0a7e046416787750ef247cc37d875b0d5602dc05c82c3098a13043f181371dae11d403880b083170adc37e81d8811b006c13e818b063a17e42d985df1dd202320c5c15d0666006c29c820503f2116c14180db09a607644b9893b1346062c0b441f983ae0c3c32e81f904ea0aa419882b7085e)) (q (ReplayFast.packedGroup 6 0xfe40c981c0802f036c00b8752826f075c05d81b2818704dc06141bb8912026416b40db802e027410a834d000617d421980bb01b5005e04e801702ba108c00182fb0bea085421981bb039e074417283190c6106ee1bb8433066202ec1678275061a03d417b8173037605043598f99088a089a0ddc091012e025421782e50bb6099c0314017800602740dd801683c7090c15b41039f8a0a0200bc1030322005c0ae83f88323057404f40178206071c04e92050322005a0e3c15d04c106460ae8098802f0b3c13a8103013a481418e815d04d202b40c881cf03a20bfc0d180ef03da10fc1f381c703c642f42e2827b002e3ea20f1c30b0a0e149c1ff810f00161d040f18d58838f16d40f481e51b8a35cc13d8009218d06460ae830b059e09d40c885b51b8a42f43128527021e002c625828d189a1bcc82081c683230644902815d04d21b9434981ed0f8a071e2fa81c0832307d42274103813a481408183c707d60bac2f486b90d3e076487182a8820704fc04e920502060cac16b85e90912146435c86b70e7e1bdc14086251b8a16d48a582de8207027490281030652449c35c869f056e438c0c5410386220274902813f013202b418e833304ea0b3c07a8191028205d435b86f7051a18940818dc50cde149c0878d5b067a356411e84190f661e2c20985f5038d104e84990cf1aca35842268548843f104c216821f08ae3482250c4a1095217b451344a98b7216dc4e044a1835627242de8a44893f03e426785608133026404a826889330784244809513050bf66d58d6d024a320a157c73d055e389c0938e4e816b122405a809512ed0ba617e82e912a504ce0a680f50265124e5c6898d177e2ff4196801e891f092c12f8ae4891b114c2448d6089170564062432381ee0c8a244c0970132027a161c23d058512165e2809712f111f62ee848488eb094404b822a88df09bc7964465923228a45158a0708e60b3222dc4e707c1115e21683931a6110b6209821f07520e44691421f875a0eac10f441389323a4c1d783991ee90ec624f845485270a4c65e841308590b9e17382dd05aa2dd2173ca0505a627d2163c0270cb50a4e65e829307420e2469142939a320e547b041ab85262f2c0b081aa852706ac149815f13310a4e60e830703562e5c169832d0232103460b851d052605342a582c70a36094c612811515390a4e1838b9705a6307408c840d182e0cb43208c25030a2a740848273144a0b04874829285970c1c1734293865a0a4a141c1d522dd04ce0a680f9135103ce4b290d1170d024e72e866880bf00ac33a800302be00ac00181131562337404f8a7b08a22a9429b8a7b0e261c543ad86a1238a2a7c25e8a9709aa4132015c2cb05060b2c0158161151100ae01586a10e2a29e4196830705a60cdc12c89c8805729e4196830705962abc0158ab70226053408c82d301ea1e442fe81410e06033c357813080570a6401580f5029900ae14c903d005603c453c832d060e04cc55785f3153a03dc555863d226a12bc54a835102320b4c07984d500ea024c8b986a70d5a1aac37d873b0e2e0cdc123825901a60ec402f86c282670b2c55781330507057c04f41338596138c55584e7152a132407b8283029a044c55b82990d6e1aac03a8133023229e2141c2cb09c62aac07b84e7152a375c0b086b715121aac16c87a0811b03d40468298813f0a0c0b0892b126a24a408c832d08ae24ec66e8675127217d4492809f1215115e1418929065a24d408c85210226080449383010f221bfc38b807f1272114619682d30f4901fe03f816a8347068c132809c889f05741284415862242d40fb41a386b610ec1598237034506be76e90b91dd61a1c0d7435b84ce02720d1c00303e20c2c0ba815d0382025407a82db02821ae435b86e30dee068a0c8c0f520ee064218bc4532365050e18b8143025e04b4652431799823a2c0958e2885c7118431042c384860aaa118c2b3017607320fcd03103f210fc0d5419184ea03d4819414f8af61604310414d862e113c0a2c14516c605345b44145862e057c4af814f16a6471435c873f0a32025c0a28b710f5216d48a58b5a829b0c5c0af895f029e2d4c8e286b30a3204ec23d80f7097e133c0878b4709ce31540a6414f862e057c4af814516e214842f18a67012a2da40a78b6321a21ae435b86e30eae08c4312866b0b6a43142e18ac8829f2da418b815f12be05145b885e314ce02543d484e307d2117420a8b5b168e135403a837519120d6c6dc4145862e058459d8b691656046418b8309065a0b4c0af895f028a2d4c8e286b30d421bec38a9119066e299c11b824705862b240c881d5046a2d6c05982e2828b0c5c595815f12be146c169832d06122da408c8451029e2b2412383370e2a1c5c35086ab028a051c07880910e5e2d1c26a9172829f0c5c22884e30a3a151c22e814f02de0bd45a3806506ce043425780390e5111465b18b2b16d20464267831702c2057c59d895f0eb21e4a227c1611675002e0058ff68637002c18d4229801608a2045c00b01150a560058294888b002c8df443d80163a9a21dc00b14a510ce0058b1c885f002c6114423801626d220ec00b1819106600586808817002c26f440180162b621fcc00b12dd0fae0058b28878f002c5ca43bb80162e2a1d9c00b16f90dde0058bb086df002c5d143618016) (ReplayFast.packedGroup 6 0x36606c903c821b078c2ba40fb847a483a046c09f05560cac04682e481e7057418980c281bf056490e40d99f220362063c0d5019e36a2024c04900c501f606680d31a8d01e603c801a80bf0f8410f801a805b0f74149801a8057043400d401f86a6006e02f801b1776006c02f802d003e03cc0158bc10a360c5420b80970d721cfc03e8bbf031e2eda03ec02d003e03cc02f801b00562f0418a84170d661e742fa8bb71b262b7a016c01b00be2ed400d805f176e14dc00f80f300562f0428d8315068a01f408c81571772138c14d80d7005a051c89c8c3b012229f45978283063e173c08482130c7a455c14f402d8036017c00f80f300562f0403e8119005a2cbc1678607044900b635c869f0d661d6c00d805f068a007c079802b17820c545db853700fa04640ab8bb901ae10e414d8bbf09c6147c28d865d0276031c2568471098e1c2c215802c818f006c02f834501ae10e414d8bbf09c62edc28f802b1782007c07980f1018e03f456f85f920f6092c05d85b10886129432140c780be006c0158bc1003e03cc1648607194500ae015801b00be07dc1a2402b8056006c02f8345003e031a015c01b00be0d1400f802b0036017c1a284e300be006c5dc8345003e151406f86610d6e1d5c07d8473177503ee00f80f30036017c06f8b2f01f6145413f81ef0031037e00d805f02260d1202fc16100bd029e04b8c5080bf01f400f80f30006062404e85fb059e005c1aa8119044a01cc1104035a0fe42fa016c4491405007e0af801b02ba0d1200dc01b01be017c03e8675026a0cbc12f802d09c62ffc169801f022900b602f81350bf6029c06f401b81be006c0af802a8037037c02f811300fa00d412f85fb0666194400682d30232051400d826d1d0215143dc9003005a122a0a2c0df00be01f4089865105a6138c01a825f0bf60ccc2f1815f04da043c1538e4e826b00d402f80df066619d457c815f040207dc006807d01e60c040f38af080bf01f402f821505a603cc18380351f3e0ccc00681191d820cdc38987151f321bec35082c105e200d48e28bed142604d4577405f842a03cc18380df00fa00d4199814515ee017c2718bfd03ce00320a2c0f3060e037c03e833300fe446c14d8461099200340b5864d0ca2174c310823703ce0b4c08c85fd17fe06143a68b431c262a4201ac18101be17d401a814500fa302416981850229060606f85f5006a07847db83050cea01f41968145057e2fe422387190d3e057c079809521be28720a2c5f50da6079201ac215044e03cc18380df066617d401a823308d20514604825f02de003403e80650bc2079c2fe8bff03022d220a2c5f5046611a418383330a3619d40b7800d00fa01942f0832d03ce1fac5fe81450303060489d423381be00d42fa8307066608cc33a80d7001a01f40f38bfc8467037c183833301ae003403e81e717fd089e10a80df0bea2a5433a8a9703cb079406b85c3018d08662ed82e2842b057c06fc07d06660c6c04e85f5001a037c2fe41998bea027208ac15f01e5031e0cc80f3022601fc0b082a7021e031c5df8b2f17722ed418685e9012e1ae43718035015a29f46ae848d04ae15342a2831705e2358c09783fa818f044c08782a70a4200ac08a865100fa031c05682d31ab507de27190cd005507d6271863d058d079e08c82d3081906c627184ae83330da472e81f480ff198c2fd807f002d050616a8b208017002c1918260818f126487a40aba15e37143878162814f057c015805f01e60cbc03e82d3048e007c199846901ae124c33a8bfe80bf446c28f824700563e9c03e8331043217e410290a50b5e16cc2d890e700be029c15f87131f321bec19882d3023217f41608b4105e2451a053c2190bf216c42d985af066604243518e330e5218f41378e21058d017e28f83330432066c88d8fa700fa0cc40798fb704da02ac02f82d3066e1c4c7cc90390166056c40087b901da47f40538383084a18f424b80c7053a1d1a063c5ab055a41bc1648185143902ae07781b0805703cc290801d07d2044c0a08219015600d401584611f6e09b40cc85f9208a0034153810f0b621e5c392402b815601f4198811305a6031c015824903ce112c28c8a8c818f29741478b3e805701f4063870f0c1e300c015823b0bf9031e31286350206031c28c8bee8157007429080ab022a29f2055c07d003a044c59782750662074487682810c4a1c3c3078bbf08fa02ac5da4141803a03cc0a08adf0bea17042e18bbf14fa2edc1198bb482830fa4089852101e607dc08a8abd0282292a0fbc5f503cb170c23440f384d603cc4c7816112ea07944c6825f022625544c485fd00f9079613580f3131e01fe290807e81e709ac079816112e903ce07989890cc63e9c2fa8943048e0cbc03e898502320b4c05d83370dce1c4a079c675131901f603e8b7302c20eea03ec1f7171e01f40798b8307760c242fa8acf02be2e244b281e5170901f60fb8b8f00fa03ce33a8b8c80fb0eec5c4851f0cba446c230829b00fa2e140af84c9170e14dc4b280f30a2611cc09d86b3059a428c38541f78776044c591815f12ca050401a8a6c828303d41818253012a050416586b905da3e7c37181f702de16d40fac6330e1d07a60e6818b02ea0b7a0f2c5370bad06be6ba8fed035e19946d7419388660b94211842f051208e40ba83fc81b7)))) (q (q (q (ReplayFast.packedGroup 6 0x23c3988769052611ec2418e37029644c2047c05300a2009404280291d62015c1468e6f00b310a40ac8de280ab00bc6b980611d5a00dc2c8900f1d2d00be755805300a2009404280291d6200bc1fa80591bc6016c02a8483214238da02ac05505250166028802501223b7a02ac767053d014e0288055011e04ea028c08500523ac41de8ead00a23aa40968e3700a612ec8de405380523ac404283d51d66014475483c91d56014c6c18e97025a408471b4053810a00a475883d51d660144754812d1c6e00e41de8ead0b1a1e1c802829100a61dcc6f14051810a0ef4756808f010a0ef475680b91c6e00e48078e9700b20f54759858d05221cc43b483c91d5600a40288eb0817302141ea8eb3077a3ab41e48eab00523ac424181fd0e4e1da4047829280a30a4c23d848100a1023e0148eb109760dfc73740519d6e0a9436b402981a202e406583b91d5a0f14755808f1d6604f401481a3032500a609e80b901960f4c668808f1d660f1475583b91d5a034401485690b1a0a6c1f780510e66061a028c0b901960f1475583d319a2023c75980510ad200a414d851107723ab4027858d0992315c62c8e9d05220f9c29b84730e121d7432884c102463aa20c3c78d030d068e22f809c832715a42c68fcf0f12061e1fb82be82eb052c01a413d8a8a032a068c0b901960f4c7e040cb8172139c06580d10277412475640cb8172034475683c1019503460688eab004a023c1b9802d00aa04ec6e68d72827713fc0478eb3005e04f40478e971d6615a474d40d181720f34668808f004a139404e80d10c41032e66880250196378a068c41b01a235ca08bc21720dd02e60478eb3022e33441198ead0276045c0478eb319a207c401282811d56047471b85450171045e0478eb30f32045c012413b810639ba08bc241043e3aac7f58eac811f023c8218cd0811f023c01283d100e9023e0478ead0442139c04e808f1d5a16a411040c1810e0302080c14b0569023e04781010049023e2a2808e82033b6c73783bf07020402047c3810276378c047811682770efc1584117804a032c668410199a2092408e8eab20d638da047c613013902360b0801080e31c84834820b1fa100460ae808f03260c3c32e81a304ce004412882ab0276074489c86b320820aa2008c071032609f40b4920504ce05d404681010022043c850835d080608e2080c267013e064c039808f05b6089408b827d02d2481404684c902020cf407341018326023c133809f18761af43d686b70d5605a49028fd7061e45540428101057a127c1ae4071811e064c187827d034605a41338265046e061c36e802500e208fc3aa805480e303440398251055601c489c423f8326099c11b824519a60b6c13e8251055606bc04a8ca708fe31f20c3c19304fa023c0d1816904ce099422f861d010a01d419e818719a60b6c12882ab046203ea0d7c0f504a1061e0ee8fed030e002c11f8cb88327000c0e3408f84ce05a490282e50512068c0ae8423012a023a0b4c26704ca08dc0b4815d015a05840d1833d000606bc03f8192860b03d40c841af838e122428b81af04a20aac07a81d10b7a10520d7c1c700e60b6c0d78c8302ea161c6c384a30321064e14482fb05b6064a0e3c0d9038d05a60ae816902c208aa0b4c267060a058416b81bb04d2023e18880d901ea05d40478168860b05840d143019a9e049c69f4079831a01e42b742ff853a072a17bd0270a8d0bc6042805e85db39a471584bb1cc9092e6ce8d6b097636620a3c2ed028e092c4e742ed828e283a16ccae504862822166c5eb1b0a35cc6d08d9f034e1282165c3870b2d0afe1c3859a854f0e1c830429f870e0d6214dc387200d0a4e1c3840a85230e1c1be428f870e406a146c38706f10a0e1c3854880370e9400d4281874e006a13dc3a3003509b6226801a84d7110400d424d88b2006a124c3a1003509061cf801a84770eac00d423989aa006a11ac4cd003508ce1cd801a844f0e6400d4223872e006a110c3950035087e1c9801a842b0e4400d4213871e006a104c38d003508161c5801a84030e2400d41f7875e006a0f8c3ad003507be1d4801a812739e404941e584820932058c60d0161044e08980028203117c08041e385ba074e16c82d313c1042e2bd848680230044085401d801a007410241cf873a006a0c7c5fb002d063626d801a8313003485e8204828b016c0e9845d2139050e1ef805f08ba0d5a09ac01b010a113426d84c280eb01d400d40ff886a006a073c13502890386070876f01ce33d2063c0ff018e407a09ac13502850616158802c828f09640a34181830227041298a048303093c12c8a7e8293373c0908dda828f09741218aea828b050c3da8121024a32b2082c10507c6006a09ac11f024e048c65a4131833a412411a411586ea006a086c0d901ea089409886a90d42480c2f48507029210ba06cc0d900060fac198819903e10366001818b00063f5406c82fb013a0adc9028329012e146409f843f021a0cac0c68209001607c477780bb04863e4a086c5c721a90366001819903e2036411b810d06560a440c5410d86b63f5206cc003033207c40c580bb01b20ca404b843f03c6110a06cc003033207c40c580bb1a720cac001819903e23f5404e818b01760c642ed8339003603640488213039e045434c810c822b02ec7cc81e30445) (ReplayFast.packedGroup 6 0x18601785f500c102be02280850a8a010c03a808f9a16013e11c800c808b119c013c043010a08dc0138295018607540b180f308da0112013c08f009e01542f1805703aa021411b904500de02f405f80af0146009a057c04f00ae023c11b8055208a178c04280bd017e02bc013c08105c21514163817f004e033c0c38193034502be027805702da023c11b8055208a057c28f8043010a104420391970a0a0b842a2800d08ee03a4163802f004e18946f58235037a42c47a980b91e9237a47a0408f809e015402b81d50a3e010c04282370246011405e80bf208a01c4047854709fe035c264864d001a00b41e1835108ca09ac08a8f46811f028c170831f0cbe3ffa038c0c701020b82022c045014a031a027c089046e11840da4043809e0cd4045808500ea0034070846100020ac4021808f03520b5427f86e119d1010e042808b009e03842308001015e01ac16482371366010c23080710c9a140c230818508120b8a038c51f00e204aa021c653008504ae15685bf083d038604580af001a01d419a80850276411413581150a8a347a057c0af066a022c035804f01c228240c689f300ea021411b800d0232331c88d805500ae075406f40e184ba090c12782d514d62dfc2598acc815f01ac027808b0592021488d81f4809f0cd403582c9010a0b9c070804f0c7a02bc0838211055a042c32d410793e601d4257800d020e08e408c8913198e025c4009089191102be02780e1066a022c12e82d516fe02bc84b404f81c201d4173833500d60b2404290b7009d0386173826d00ea0cd4035808b0592021427190b701c2282400f85451a290386045800d00d60b2427190b700ea0cd404281a905aa1b3c673819d0dc2344a057c07505ce01ac089833501c20b24042869d015e0da4027c0c5009e0b5450440c5831a051a057c63d0cb6003430c8239094d023e045833500ea27cc042823708c20864000800d047204640ac864d198d01ae028825903a5014602889f3059e278a028c2db0281010e0c2814f015d00060358001024617ec11b80c50086188402884e70e5a023a028c237019a1ce4062820b004a06e4028805f020a0674396812b0506404c76440438c9a010a070cb8105aa2842021c123046e168c2d4806b018a0384021911b06d90386649806b046e000406680c500a234542ff82051a3e151c291800f1fb101ae11b806a800308dc00080e1011601440978c9f1936048c11b80c5032a080c31084e70e5a090464b419580a204bc64f84c9046e326c0f7812304360312097c2370002038409780511936048c2d4826b221500060288c9b024600042d48659192608548228c988003014464f81c3033a04ac2c7812f024617ec11b80c505c209f4310820b191e09e42b587890f0e1b043c1828502ee000411e81948387014464f8c9b00be326410f82e109ce000a097c25900a2326c0918237025e03840e18c9f0b5209ac16a8b76825f09640288123046e04bc6fa8c9f033a066c0dc802d045e0bfc647412f80fe326c2d4860d0caa09ac38e8bd6825732440668cea824b06a415c89f304be27fa091c05700aa045e0ea80c9846e01be06f815a80d7000c0fe4051846e01bc09180e1019203540628075022e324c09581251ba237740a5903b00a2003c03581f2822f01d427381168247045c11b806f018a032406a8075025e04a409182031ba23774270903a822f027411b806f022e17d403a85fb018a032406a85a91c3218840e2828304160acc3c4802523f608f43b541fd81160b84070411780de07f411b80c50192035408b821b8b52086c082814f05ed07f62738074839302b40ea876c8347033c0c38d17041234820a3c01f1a2d033e0a380cf0345051e1118205028d068e689827b1a45033e067801b044e36c20c9c0cf050236ca0c3cdc3019e34c20a3cd19019e36d209ec061003e2b8412c89d28277281c12e8bd4822f385c11390451c29039616182b3049e10ea068c09f049e0942065c0430822408a05cc0b904be00bc1f28920817328241f28912811f4114016408980aa17d44d9406185b2091c12c89d680af1a2c0a3405580aa096412e824f1511015602a825704be26f202ac1c9141d014e12382590bea275a027c9f904b22de2017c02f04be096451b402f97ba09745044029805e33440278e6f00520494758404f805e33440148eb1025e3aa4027864f1d650146072803f0a02004c044909a809f0144027802f19a200a475881f706be04ac71b80e508aa3f9c0a5800308ba122a027c04f00a3164c017802919a23ac40fb8ff107bd013e0178cd100523ac40278357025638da027ceb70ace013c756806b005e33440148eb102563f8c71b404f805e33440148eb103ee164c027858d025638dc08b859d0f0e1e0c802828f02b21dc46f18e970176109a017c02f007a00a475880511c6e04848dc40519af60154042802f076e3ab41e78eb30b1a014c028802500523ac473780570e621da4149847b0dad015602a8085005e0edc75683cf1d661634028802500523ac41528eb70ace018473780570e661e3430282ca80c337fc0174055810a00bc1db8ead079e3acc2c6803d00a600a47588ea9024e04b47378e3700aa03943988769052611ec80b902d00b3057c001405580a60144012808500b20a32017ceab00a602140148eb1005e35cc0308ead00aa)) (q (ReplayFast.packedGroup 6 0x81c05981c9046100ee655800b09ca046c0f540398632000c01c80731902161c6c386d51ab2460c07a80db1b0900e61158251035e081c6ac87370461009e00180ad0376071c01c822b04a2009c7fe85e88073071c0398c810b0e361c3438d5904ee0c12018c5f50c2e00c2019c1ff066e0c2417d403188c6000c22f80310452001c019803900e60adc1598303065e0cdc38986fb055210dc006403988c6000c1148007070a00de1708cf4806710e414b834700060c840398033026e06cc06e86990df613f41d940338006075c01982e1006d00ce1798263006500de14b807306420b6c67a8037064a1b5201bc321052e0b44343834080670b4407180b7069900c62318162804f0aac11581cd229a0a22003c463046e183c30980070bea039418c84fb000605740b582f50ca2192c07581cb030645f41ef4023856e093c195401982ba070411e81908027441c0dd80d108621ae439f801305d60b5c16f81030cca029a009c24f039a45341154009859e0b6c15440078bea118c14a400582ba000c0874001804e0004002846300ae01540ea823700de009c000800508c6015c02a81d5046e001c170831f1f5a001c1708113000a009c273800108c6015c02a81d508ba08dc6e6815f03be032c05882f507bd001e0138001000a118c02b805508ba08dc0038009017e02f40408dcd204600fc0ac854501cd00260af8004800f009c000800508c6015402b845d017a150c0038649064e19c42e680ef1f51001e0138001000a118c035805702be02fc05e815908ba001c12f8259145e29140d5814d13fe248428b85f302061ae4332873f014d001e00280010a8a009c231805508ba08dc067800701ce0024844809705f90026489825d12fd001e231845d07aa05142d080632116196a002c003000a0a5406181d5000208dc0b180bf064a001c004912100d204448b0860f08d5001e0618163064a001414a80bd017e075400986c90186058c14a800122c217d42354005852a045c061400180320a5406181d50192006406280051b9a00640008003006605640ba877c800b006404580c3052a08dc0028773018a031a002c1d50116001c00280710b420cec1064019804e08dc044801903aa008c098802f802a116a011c019004e02240ea82370e221dcc01e801509ce42b200cc057011208dc0da40018872000401380230032021c01780332112056427280e6805f10e40008019010e008c01384e1006200dc0ac802e806f13841af83db00ce0302018c4390002009c01184e10032021c02a803106be028c1ed810500ce004c23b86470af100c6013802309c210e40008031003100be84480e68047008c00cc2370872031c00080d301aa009c044801909fe31fc092802e8047008c0198027097a008a019d167018500662d483710f7e0062011c0cd01a6009c11b8023011601ac2738033011200ec03d877300ba0c0400780371bbe04b40a58dca806f049c08f814b1ba500ce011808b004e139c06980d5087200040188c89024e00be0ac8c7a804710e411b8023099200bc00080c70063412c057402f819a034c017807d0ee600e46ad812102b235b2017cdcd213e01740808148804703340698027005e008c7078dcd1b55008e06983d7079a0f04018807d1b4a369c6d6877300b616842b48023007235d46ad81650f123f3c36082a701f20a12018c3c1079a0f5c0668dcd006e427c7048e0b1c22403c02581010b1a18242b48df71b9e06b4019849b057d00be06a8439004e08dc00080c71a16412c656802f07960ed462e841b1a1a341c6698d0f006206e40b28fe100d900be06a8439000208dc063904b195a009c6828033005e343401686090ad206746728d9b0b1e0afc151878907e63f3c3608d0f054e082c07c817b19a500be11b8439018e009c27382950186000c0b181d500820544107860d03f1009e11b80850086009c03a80450002018401780c71a1239e46828201011d00be029826d005d014e05c82e10226018401380750086014c12c80e10f8e245c0c6856e80a72f145028bcd12ee0c5403c402f81720b840898061010a011400080b3004e01d4017825900a604d400f86591a2a0694336405397be25e4242831509ba105a017c04500c203a40178053141103a6328813481c30184029802e8173057c05c406180c202e605c80c580060b8205cc045004e01d402180851a1209b4135841c815f05640734061810a011400080750086138c03082e11a12342c10a808f8562341a030c4e3010a01d4021808f0c7a09f4271847b004e0a840068045004e01d4042823901d234a4126826d017207840c04045810a009c03a80af008a018427182e105420034074863d0226031407040e9847208dc327817881c3003411c8075140a27cc50881070232129c3d387b9198d0136244804c818b138c150863d08f609f403a825f04a6096402780b99a6a336c2b981770d8a1b043ca87890c5e153c2cc864f1a61018605782e1022601140138075010a013c03080b904a6091c12c80e10a8a03a4062868f1cba0da44e5863b094d03a62fa89d281c3009c23440b980c201140138075010a08dc05c80550126033c2a280c4819f06ac12e8a04817308dc01385f51366024c030804f087201d4042800d208a02e41218ae3027a045468940b9940e28144f989cf07ce045408c80bb02a9) (ReplayFast.packedGroup 6 0x2a009c02b010a19340078045005600ec00980712105004e015864d008a00a4006803b1ce20d442648013199e01bc01184648027004c007864d0afe1882009c02b010a0114007864d00560134011804b002600ec023918522e21412025c045001e19340158053007600a40308113004601c4025806f001901c6023804c809739c41a884c91f36420c156804b202e465c03882dd08c9018601d80610046043a038cbd517ae16e45404061801e00ac022864d009b0184026404580564112016c64d00590096012827d01f20112037c11500ea09ac0078d1e809b0154026877d023a04a41108e86809b0154026877d023e332410f8cc280ab01540378e67044239aa037c05500de07c4732406180c200ec73883510992004c3dc8f9b2106008c014818901060ec43288217055a0d24028846503b6045472b40619fea020c016405380ea01366848d07043e3432025c075208a012c0268d251a5a08543268052809b012c822804d1a4a34b410f8d36809b01340f882211efd01367c382331eed012e03a804b208a003c327804c8097343c0078d33208a0134025812d19720184085405580aa32ca037c233043e32ca031c06f00e2089c031407199f2088c67f406f9e6633f41198f2680b711e42b8836b2226017a017c06f005d00de042805b006e016c0388d1704023482038c05b044209247af406f80e207bc037407180e208540e78f6080e301c47b4406b891e2c44123806a80e308147ba406f805e088c13d8f5c80db01b40d58447178501b6229843f17a901ae5ee801f035500be0178f671ebe087c7b6402f805e3dcc1048f80805f08041208f78800700bc00140698362000a01cc0390005019e0a18002803b0074001405981ae000a00ac0150005010625e8002807f0fa4001403da236000a01dc4e3000500d628e80028057139c001402982c2000a013c4610005006e22e80028033151c00140178a86000a009c5410005004628f8002801f1514001400987be00aa002c03d000a00ec78f4005807a00ec00d8cf8800706640078009000600d404e801108760574002802902d6077431c80188023004404e85fb002e00d40048003038e09d41678013032204fc013851b033e054c0818173057a05ac312801980ca174c14540138022000c01a81c704ea0cc404e85fb002e074435d815d0031004604e85fb002e00d4007800900220bac0ec81d102ba02ec00c80050a36025407d80a11caa01d2007c0e5001302742fd8017006a000c0088333001e006401f80411876002435b86ab0026019c02c8342802702742fd8017006a000c007803f003230ec35b86ab0012010419985db0686004c02c4067800e135a031c1f71e51016603a82390271010e8bd903c806f08ec10a81cf1a2500a601480358046058a019c72304b61ca2014c00302ba00fc0ae80190bea0ccc0c7804306861acc35b86fb0eae08741b0843706dd008e0af800f800605740078e7f004600a4031817d02d5003e007815f0046029401984210bb60272019c023005245841b1835f205a3f9c03183130c5900a60af815d004600a4114916101e201d4019826b013a075c0c581cd062606fc0f287170d56013c09c403382be05741148075010a003c1708d088053057473f8023001e1b740af8075010a05740008cfb005209ac0f4400f82be05740078075010a000411480370c2e057c236800f82be003c04e402380b2008a018d1430f45008e0ae815f0002008c14b82b7055217f4248402382be01cc03185fb002e198c0ae82e1000208a424880310bea00d421e80330e321a7c01183c703b2454c2004023806201cc08c80670bfa008a033cd0906fe3a2201ac3b3026e00d408c8e0d02b23a22031c15f013901460f1805080c3101402384a521210106020801880bb093413681aa80b7016c7b38d15044e3d7202dc05b0036084c7b9405b9a3e0814694403d807a3c9a02accb7043e32c2029cd3304423dea026c04d00a6088c1198d3280a734940fb8f7a809b34dc7c582271efd012e0258d251a66081468d404b80963dbc1138f628097006c1098f7a808b26ac07a802596ca03dc4b0400b80160da42c285711cba16241f8807504da34bc696809b004a199404b8489050e09544b0400b80160fc4234861701260132021c299008303d406c401982c6066404e81c1000609841fc808d003207b405d834f086e14dc3808691069603fc19c8268803307040018261013e00641fc833103da02ec81c86eb0dfe10dc1a74005811a02640568004807f0364130403d99fa084c790403b844e081467b40398b961c3a002c0390b52001c3df82c5000a057401d8012800b0574002800b1ab100ee1af84e502e214942ca403980ea02146404035868e10fc0eb4031800e119a013c0e502d217ec00b8663004d004e0b185fb0026005a011c18b087e0ca2009c08d000e06d404680030cc6009c0098022801f057401840078062057401885a900fe117c2318003011a001c0138319067e003c048847500e600d467f803903aa1cdc06f8cab03d6139400540398006071c23a8073059200e40cd8ce2807301cc2fd8017220e036c0d38097021a430c15d83c6806b00c4231845f000e023403f802706321b541c2400f8062118c22f8007011a01fc01384390bf6005c00181c7007245dc007803520fe00ec039822b04a2))) (q (q (ReplayFast.packedGroup 5 0x40058755009207ac2d9909a801b0034014803b0002001c00a800b05ea056c325875500ce0aba006c02900760004003801500163fc41bf80670c961d1a001c007002a001400588010f7212741f680030012005c1b28796800f00140068029001600fc003802500b2016c013803d009a3d9c00f802a800b0104822800b002200640028007a08a05bc03280350042003a002c033008e00bc323801d008208e403a8005208a001c014800b1a42342c253811517ae0b4c5d04005802209fc002863500720682002c00b0022006400d8041208a002c00880190062178c014800b011239fc002402b805601aa009c02b00250136015846e809700ac0b34049805617e2023c02b20f500be008800f005e00d2022c02b0599010e00580fc806b002c01a403d8052013a01dc02b04dd00de005865a805b002c016865a806b001c32d400d80560032016c00b005a0bd402f402d8016001c0ad904907b245f2003c00b0c9e41141788029009e021401a90450c9e001c0058009002e056c01f84050a0a03b40b783670705001e01180290016411432780850012032c003803f081e0b8401b802d04e207ec8974037800e0be4365802d8012103c003802c806b00d43918007208a193c0058036806b001c822864f00160214004803f082238c419e8034806f00a401ac26f00ae018a018c37b0c3602ac017c4050b0a141424a82ee801f003c0428008801f003c005802e805b00b4031401b80360212013c029004e002c01a8015215a00d4013803105ea000a01ac02b001601d401381ab00ba016400e80350472411469491430e5215c485487b9005e0bb474786470c9e047c0db4027800e11a40038029003a06ac01180270cea2f0c29b801516ea04644bb83150872055c01a800112ee0b9c5028073044a328c0218b3101e2024405a87d50c7a0424034915706ca065a013cbcd17320cb400381ab13360c1c00e843905a6114408c87130e321bec34f879105822d541398109004e2a7c86f8a26806b2f1433a8c18805700dc015800b000e00d401e805a806f00ac0058007208a00da01ac035000e00ec00c403f88d2001e30b8006804f011c24480951335001e0038045007e003c01380290002018a013c007004e43ca023c489153d01160039044807f001c042402d80ae0124044402b800e002c2d48f3705ea45f4001400d801a10e4012c00b007d0036011802900da009421f8439005630d44d0830900b230a400681e7173d00ae2298025804a00a403640258356111c03b400b8ca2002a009c133004a19d4174400b805641140158085001e00b4015803b008a003c009857108f242dc34480550046) (ReplayFast.packedGroup 2 0x741708113004e003c01682f5002245dc0e480cb001100461258489063e012a007c00d0bee05bc7f88002801b001c00a80050052003401b800f2132008c0088113004e20043dc8049000200ec05480470b66388414e8489008900460038015001a00dc01482e0801f056c0148007002a003401b803b05c2)) (q (ReplayFast.packedGroup 1 0x3411685f702de0bd4001815a800300340b78007002a00a40008005006e010c319863b021e004c0288e4e800b003432580290002001c00a80050016) (ReplayFast.packedGroup 0 0x230002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28644 : (runProg 6 (evenMask 217) (s28644,get4 s28644 0) p28644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h79 h80 h84 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have u121 := (R u127 (R u124 (R u123 Z3026 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3031 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3032 123) 124) 127)
  have good : Claims4 f s28644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4295 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,(R (R Z5361 u84 84) u91 91),Z1131,Z1131⟩,⟨Z1949,(R Z5774 u107 107),Z1949,Z1949⟩,⟨(R u64 Z2854 64),Z7107,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4527,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1316,(R Z5456 u103 103),Z1316,Z1316⟩,⟨Z2150,Z6719,Z2150,Z2150⟩,⟨(R u64 (R Z3288 u63 63) 64),Z7332,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨Z495,Z4703,Z495,Z495⟩,⟨Z1500,Z5555,Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6824,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3577,Z7582,Z3577,Z3577⟩⟩,⟨⟨Z927,Z5146,Z927,Z927⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z5661 u91 91),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u113 Z2554 113),Z6954,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3764,Z7797,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4354,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1171 u55 55),(R (R Z5384 u84 84) u107 107),(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨Z1973,Z5807,Z1973,Z1973⟩,⟨(R Z2892 u128 128),Z7160,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z291,Z4562,Z291,Z291⟩,⟨Z1347,(R (R Z5482 u103 103) u107 107),Z1347,Z1347⟩,⟨Z2178,Z6743,Z2178,Z2178⟩,⟨Z3397,Z7494,Z3397,Z3397⟩⟩,⟨⟨(R u12 Z569 12),(R Z5084 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1532 93),(R Z5587 u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2358 109),Z6849,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3632,Z7645,Z3632,Z3632⟩⟩,⟨⟨Z990,(R Z5168 u103 103),Z990,Z990⟩,⟨Z1831,(R (R Z5685 u91 91) u103 103),Z1831,Z1831⟩,⟨(R Z2654 u60 60),Z6977,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4435,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1206,(R Z5408 u84 84),Z1206,Z1206⟩,⟨(R u8 Z2037 8),(R Z5853 u107 107),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2991,Z7208,Z2991,Z2991⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4607,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1383 u59 59),(R Z5513 u103 103),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R Z2212 u59 59),Z6768,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3489,Z7516,Z3489,Z3489⟩⟩,⟨⟨(R Z692 u16 16),Z5104,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5609 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2474 80),Z6887,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3674,Z7690,Z3674,Z3674⟩⟩,⟨⟨Z1006,(R Z5318 u84 84),Z1006,Z1006⟩,⟨Z1853,Z5715,Z1853,Z1853⟩,⟨Z2757,Z7011,Z2757,Z2757⟩,Z4139⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4488 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1229,(R Z5435 u103 103),Z1229,Z1229⟩,⟨Z2070,Z6401,Z2070,Z2070⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7249,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u1 Z408 1),Z4659,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u91 91),Z5533,(R (R (R Z1460 u76 76) u84 84) u91 91),(R (R (R Z1460 u76 76) u84 84) u91 91)⟩,⟨Z2279,Z6803,Z2279,Z2279⟩,⟨Z3530,Z7546,Z3530,Z3530⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z5125,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1750,Z5633,Z1750,Z1750⟩,⟨(R (R (R u113 Z2521 113) u115 115) u121 121),Z6909,(R (R (R u113 Z2521 113) u115 115) u121 121),(R (R (R u113 Z2521 113) u115 115) u121 121)⟩,⟨Z3721,Z7735,Z3721,Z3721⟩⟩,⟨⟨Z1095,(R (R Z5340 u84 84) u91 91),Z1095,Z1095⟩,⟨Z1869,(R Z5738 u107 107),Z1869,Z1869⟩,⟨Z2779,Z7082,Z2779,Z2779⟩,(R Z4167 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4307 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,(R Z5366 u84 84),Z1137,Z1137⟩,⟨Z1956,Z5784,Z1956,Z1956⟩,⟨Z2859,Z7118,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z226 65),Z4535,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1328,Z5460,Z1328,Z1328⟩,⟨Z2156,Z6724,Z2156,Z2156⟩,⟨Z3320,Z7345,Z3320,Z3320⟩⟩,⟨⟨Z505,Z4716,Z505,Z505⟩,⟨(R u29 Z1504 29),(R Z5562 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),Z6831,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3591,Z7606,Z3591,Z3591⟩⟩,⟨⟨(R Z931 u84 84),(R Z5151 u107 107),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1819,(R (R Z5666 u91 91) u107 107),Z1819,Z1819⟩,⟨(R u113 Z2558 113),Z6961,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3794,Z7805,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4383,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u119 Z1178 119),(R (R Z5390 u84 84) u103 103),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1984,(R Z5819 u103 103),Z1984,Z1984⟩,⟨(R Z2967 u60 60),Z7177,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z295 u72 72),Z4574,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1355,Z5489,Z1355,Z1355⟩,⟨Z2183,Z6751,Z2183,Z2183⟩,⟨Z3433,Z7501,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z579 12),(R Z5090 u91 91),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1536 93),(R Z5593 u91 91),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),Z6856,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3639,Z7654,Z3639,Z3639⟩⟩,⟨⟨Z994,Z5174,Z994,Z994⟩,⟨Z1835,(R (R Z5693 u91 91) u107 107),Z1835,Z1835⟩,⟨(R u124 Z2671 124),Z6984,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z5420,Z1210,Z1210⟩,⟨Z2041,Z5981,Z2041,Z2041⟩,⟨(R u124 (R u123 Z3081 123) 124),Z7215,(R u124 (R u123 Z3081 123) 124),(R u124 (R u123 Z3081 123) 124)⟩⟩,⟨⟨(R u8 Z359 8),(R Z4623 u103 103),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1413,Z5517,Z1413,Z1413⟩,⟨Z2242,Z6773,Z2242,Z2242⟩,⟨Z3496,Z7523,Z3496,Z3496⟩⟩,⟨⟨Z696,(R Z5109 u107 107),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5615,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z6891,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3680,Z7698,Z3680,Z3680⟩⟩,⟨⟨Z1010,(R Z5323 u84 84),Z1010,Z1010⟩,⟨Z1857,Z5720,Z1857,Z1857⟩,⟨Z2764,Z7024,Z2764,Z2764⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4498 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5441,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6451,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z3183,Z7265,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z441 65),(R Z4675 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),Z5537,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6809,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3538,Z7554,Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5130 u91 91) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1759,(R Z5639 u107 107),Z1759,Z1759⟩,⟨(R u49 Z2525 49),Z6919,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3729,Z7742,Z3729,Z3729⟩⟩,⟨⟨Z1102,(R Z5345 u84 84),Z1102,Z1102⟩,⟨(R u45 Z1885 45),Z5745,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2783,Z7086,Z2783,Z2783⟩,Z4173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4329,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,(R Z5371 u84 84),Z1144,Z1144⟩,⟨Z1963,(R Z5794 u103 103),Z1963,Z1963⟩,⟨(R u119 Z2870 119),Z7122,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z247,Z4540,Z247,Z247⟩,⟨Z1335,Z5466,Z1335,Z1335⟩,⟨Z2161,Z6735,Z2161,Z2161⟩,⟨Z3335,Z7372,Z3335,Z3335⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5076 u84 84) u91 91),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1508 29),Z5568,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z6836,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3613,Z7618,Z3613,Z3613⟩⟩,⟨⟨Z936,(R Z5157 u103 103),Z936,Z936⟩,⟨Z1823,(R (R Z5672 u91 91) u103 103),Z1823,Z1823⟩,⟨(R u49 Z2591 49),Z6966,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4404,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u119 Z1190 119),(R (R Z5395 u84 84) u103 103),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1999,(R Z5828 u103 103),Z1999,Z1999⟩,⟨(R Z2972 u60 60),Z7183,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z4594,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1359,(R Z5497 u107 107),Z1359,Z1359⟩,⟨Z2187,Z6755,Z2187,Z2187⟩,⟨Z3439,Z7505,Z3439,Z3439⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5094 u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1564 29),Z5599,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2381,Z6863,Z2381,Z2381⟩,⟨Z3647,Z7662,Z3647,Z3647⟩⟩,⟨⟨Z998,(R Z5181 u107 107),Z998,Z998⟩,⟨Z1840,(R Z5700 u91 91),Z1840,Z1840⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6992,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3888⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4462,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1214,(R Z5425 u107 107),Z1214,Z1214⟩,⟨(R u8 Z2045 8),Z6055,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u124 (R u123 Z3088 123) 124),Z7229,(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4635 u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1418,(R Z5523 u91 91),Z1418,Z1418⟩,⟨Z2247,Z6794,Z2247,Z2247⟩,⟨Z3506,Z7528,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z711 80),(R Z5115 u91 91),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1712,Z5620,Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z6895,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3688,Z7709,Z3688,Z3688⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5330 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1861,(R (R Z5726 u103 103) u107 107),Z1861,Z1861⟩,⟨Z2771,Z7045,Z2771,Z2771⟩,Z4154⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4507 u91 91),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5446 u91 91) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2083,Z6601,Z2083,Z2083⟩,⟨(R (R Z3208 u125 125) u128 128),Z7310,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z459,(R Z4680 u107 107),Z459,Z459⟩,⟨(R u29 Z1477 29),Z5544,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6813,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3543,Z7569,Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5134 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,Z5648,Z1763,Z1763⟩,⟨(R u49 Z2530 49),Z6946,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3738,Z7751,Z3738,Z3738⟩⟩,⟨⟨Z1116,(R Z5350 u84 84),Z1116,Z1116⟩,⟨Z1931,Z5757,Z1931,Z1931⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7090,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4342,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,(R Z5377 u84 84),Z1148,Z1148⟩,⟨Z1968,Z5800,Z1968,Z1968⟩,⟨Z2878,Z7146,Z2878,Z2878⟩⟩,⟨⟨(R u8 Z263 8),Z4555,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1342,(R Z5475 u107 107),Z1342,Z1342⟩,⟨Z2173,Z6739,Z2173,Z2173⟩,⟨Z3392,Z7490,Z3392,Z3392⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5080 u84 84) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1528 93),(R Z5575 u107 107),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2338 45),Z6842,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3617,Z7637,Z3617,Z3617⟩⟩,⟨⟨Z962,Z5161,Z962,Z962⟩,⟨Z1827,(R Z5678 u91 91),Z1827,Z1827⟩,⟨(R Z2650 u60 60),Z6973,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4426,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1202,(R Z5401 u84 84),Z1202,Z1202⟩,⟨Z2030,(R Z5841 u107 107),Z2030,Z2030⟩,⟨(R u124 Z2986 124),Z7204,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u8 Z307 8),(R Z4600 u107 107),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1368,(R Z5509 u91 91),Z1368,Z1368⟩,⟨Z2196,Z6759,Z2196,Z2196⟩,⟨Z3455,Z7512,Z3455,Z3455⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5098,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u80 Z1644 80),Z5603,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2435,Z6871,Z2435,Z2435⟩,⟨Z3654,Z7675,Z3654,Z3654⟩⟩,⟨⟨Z1002,(R Z5313 u84 84),Z1002,Z1002⟩,⟨Z1849,Z5710,Z1849,Z1849⟩,⟨Z2749,Z7002,Z2749,Z2749⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4479 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1218 8),(R Z5431 u91 91),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2049 8),Z6355,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u124 Z3098 124),Z7240,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4651 u107 107),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u12 Z1425 12),(R Z5527 u91 91),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2255 12),Z6798,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3512,Z7539,Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5119 u103 103),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1734,(R Z5627 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2509 113),Z6905,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3715,Z7718,Z3715,Z3715⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5334 u84 84) u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1865,(R Z5732 u107 107),Z1865,Z1865⟩,⟨Z2775,Z7054,Z2775,Z2775⟩,Z4162⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4518,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),(R Z5450 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2133 u107 107) u121 121),Z6714,(R (R Z2133 u107 107) u121 121),(R (R Z2133 u107 107) u121 121)⟩,⟨(R u64 Z3284 64),Z7314,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4694,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1485 93),Z5549,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6820,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3569,Z7573,Z3569,Z3569⟩⟩,⟨⟨Z906,Z5141,Z906,Z906⟩,⟨Z1786,(R Z5656 u91 91),Z1786,Z1786⟩,⟨(R u113 Z2550 113),Z6950,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3760,Z7776,Z3760,Z3760⟩⟩,⟨⟨Z1121,(R (R Z5356 u84 84) u91 91),Z1121,Z1121⟩,⟨Z1945,(R Z5766 u103 103),Z1945,Z1945⟩,⟨(R u119 (R (R Z2836 u103 103) u115 115) 119),Z7099,(R u119 (R (R Z2836 u103 103) u115 115) 119),(R u119 (R (R Z2836 u103 103) u115 115) 119)⟩,(R Z4270 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4296 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1133,(R Z5363 u84 84),Z1133,Z1133⟩,⟨Z1950,(R Z5775 u107 107),Z1950,Z1950⟩,⟨(R u64 Z2855 64),Z7110,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4530 u107 107),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1321,Z5457,Z1321,Z1321⟩,⟨Z2151,Z6720,Z2151,Z2151⟩,⟨Z3317,Z7336,Z3317,Z3317⟩⟩,⟨⟨Z502,Z4704,Z502,Z502⟩,⟨(R u29 Z1501 29),Z5557,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6826,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3578,Z7583,Z3578,Z3578⟩⟩,⟨⟨Z928,Z5148,Z928,Z928⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5663 u91 91),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u113 Z2555 113),Z6956,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3765,Z7798,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z35,Z4362,Z35,Z35⟩,⟨(R Z1172 u55 55),(R Z5385 u84 84),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨(R Z2916 u59 59),Z7174,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨Z292,Z4563,Z292,Z292⟩,⟨Z1348,(R Z5483 u103 103),Z1348,Z1348⟩,⟨Z2179,Z6745,Z2179,Z2179⟩,⟨Z3399,Z7495,Z3399,Z3399⟩⟩,⟨⟨(R u12 Z573 12),(R Z5086 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1533 93),(R Z5588 u91 91),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2359 109),Z6850,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3633,Z7646,Z3633,Z3633⟩⟩,⟨⟨Z991,(R Z5170 u103 103),Z991,Z991⟩,⟨Z1832,(R Z5688 u91 91),Z1832,Z1832⟩,⟨(R u124 Z2665 124),Z6979,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4438 u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u8 Z1207 8),(R Z5410 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2038,(R Z5855 u107 107),Z2038,Z2038⟩,⟨Z2992,Z7209,Z2992,Z2992⟩⟩,⟨⟨(R u8 Z354 8),Z4608,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1384 u59 59),Z5514,(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨(R Z2213 u59 59),Z6770,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3491,Z7517,Z3491,Z3491⟩⟩,⟨⟨(R Z693 u16 16),Z5105,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5610,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2476 80),Z6888,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3675,Z7692,Z3675,Z3675⟩⟩,⟨⟨Z1007,(R Z5320 u84 84),Z1007,Z1007⟩,⟨Z1854,(R Z5717 u103 103),Z1854,Z1854⟩,⟨Z2759,Z7016,Z2759,Z2759⟩,(R Z4142 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4491 u91 91) u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1231,(R Z5437 u107 107),Z1231,Z1231⟩,⟨Z2073,Z6405,Z2073,Z2073⟩,⟨Z3158,Z7250,Z3158,Z3158⟩⟩,⟨⟨Z429,Z4660,Z429,Z429⟩,⟨(R u29 Z1468 29),(R Z5534 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2280 124),Z6806,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3531,Z7547,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z5127 u91 91),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1751,Z5634,Z1751,Z1751⟩,⟨Z2522,Z6910,Z2522,Z2522⟩,⟨Z3722,Z7736,Z3722,Z3722⟩⟩,⟨⟨Z1096,(R Z5341 u84 84),Z1096,Z1096⟩,⟨Z1870,(R Z5739 u107 107),Z1870,Z1870⟩,⟨Z2780,Z7083,Z2780,Z2780⟩,(R Z4168 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R (R Z5367 u84 84) u107 107),Z1140,Z1140⟩,⟨Z1957,(R (R Z5790 u103 103) u107 107),Z1957,Z1957⟩,⟨(R u64 Z2860 64),Z7119,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4536,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1329,Z5462,Z1329,Z1329⟩,⟨Z2157,Z6725,Z2157,Z2157⟩,⟨Z3325,Z7346,Z3325,Z3325⟩⟩,⟨⟨(R Z506 u76 76),(R Z5073 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1505 29),(R Z5564 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6832,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3593,Z7607,Z3593,Z3593⟩⟩,⟨⟨(R Z932 u84 84),Z5152,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1820,(R Z5667 u91 91),Z1820,Z1820⟩,⟨Z2574,Z6962,Z2574,Z2574⟩,⟨Z3795,Z7818,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4399 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u119 Z1181 119),(R (R (R Z5391 u84 84) u103 103) u107 107),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1990,(R (R Z5823 u103 103) u107 107),Z1990,Z1990⟩,⟨(R Z2968 u60 60),Z7180,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z296 u72 72),Z4575,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1356,Z5490,Z1356,Z1356⟩,⟨Z2184,Z6752,Z2184,Z2184⟩,⟨Z3434,Z7502,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z580 12),Z5091,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1552,(R Z5594 u91 91),Z1552,Z1552⟩,⟨(R u109 Z2363 109),Z6857,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3641,Z7655,Z3641,Z3641⟩⟩,⟨⟨Z995,Z5176,Z995,Z995⟩,⟨Z1836,(R (R Z5694 u91 91) u107 107),Z1836,Z1836⟩,⟨(R (R Z2677 u84 84) u115 115),Z6985,(R (R Z2677 u84 84) u115 115),(R (R Z2677 u84 84) u115 115)⟩,Z3877⟩⟩,⟨⟨⟨Z88,Z4452,Z88,Z88⟩,⟨(R u8 Z1211 8),Z5421,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2042,Z6033,Z2042,Z2042⟩,⟨(R u124 (R u123 Z3082 123) 124),Z7216,(R u124 (R u123 Z3082 123) 124),(R u124 (R u123 Z3082 123) 124)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4627 u103 103) u107 107),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1414,Z5519,Z1414,Z1414⟩,⟨Z2243,Z6774,Z2243,Z2243⟩,⟨Z3498,Z7524,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z708 80),Z5110,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5617 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),Z6892,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3682,Z7700,Z3682,Z3682⟩⟩,⟨⟨Z1014,(R Z5325 u84 84),Z1014,Z1014⟩,⟨Z1858,Z5721,Z1858,Z1858⟩,⟨Z2768,Z7037,Z2768,Z2768⟩,Z4147⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4499 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5443 u91 91),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6497,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7266,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4676 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z5538,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6810,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3539,Z7558,Z3539,Z3539⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5131 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,(R Z5641 u107 107),Z1760,Z1760⟩,⟨(R u49 Z2526 49),Z6920,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3733,Z7743,Z3733,Z3733⟩⟩,⟨⟨Z1108,(R (R Z5346 u84 84) u107 107),Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z5748,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,Z7087,Z2784,Z2784⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4330,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1145,(R Z5373 u84 84),Z1145,Z1145⟩,⟨Z1965,(R Z5796 u107 107),Z1965,Z1965⟩,⟨(R u119 Z2872 119),Z7123,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u8 Z249 8),Z4546,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1336,Z5468,Z1336,Z1336⟩,⟨Z2166,Z6736,Z2166,Z2166⟩,⟨Z3337,Z7374,Z3337,Z3337⟩⟩,⟨⟨Z510,(R Z5077 u84 84),Z510,Z510⟩,⟨(R u29 Z1509 29),Z5570,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6839,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3614,Z7620,Z3614,Z3614⟩⟩,⟨⟨Z941,Z5158,Z941,Z941⟩,⟨Z1824,(R (R Z5674 u91 91) u107 107),Z1824,Z1824⟩,⟨Z2628,Z6968,Z2628,Z2628⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4415,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u119 Z1193 119),(R (R Z5397 u84 84) u107 107),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2001 u55 55),(R Z5830 u103 103),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u124 Z2983 124),Z7185,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z300,Z4595,Z300,Z300⟩,⟨Z1362,Z5499,Z1362,Z1362⟩,⟨Z2188,Z6756,Z2188,Z2188⟩,⟨Z3451,Z7506,Z3451,Z3451⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5095,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1606,(R Z5600 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2383 45),Z6864,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3649,Z7667,Z3649,Z3649⟩⟩,⟨⟨Z999,Z5183,Z999,Z999⟩,⟨Z1841,(R Z5703 u91 91),Z1841,Z1841⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6994,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3889⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4470 u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1215 8),Z5426,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2046 8),Z6081,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u124 Z3092 124),Z7231,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4636 u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u12 Z1419 12),(R (R Z5524 u91 91) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u12 Z2249 12),Z6795,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3508,Z7531,Z3508,Z3508⟩⟩,⟨⟨(R u80 Z712 80),Z5116,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1723,Z5621,Z1723,Z1723⟩,⟨(R u49 Z2499 49),Z6896,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3707,Z7712,Z3707,Z3707⟩⟩,⟨⟨(R u29 Z1050 29),(R Z5331 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1862,(R Z5727 u103 103),Z1862,Z1862⟩,⟨Z2772,Z7046,Z2772,Z2772⟩,Z4155⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4508 u91 91),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1254,(R Z5447 u91 91),Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z6603,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z3278 64),Z7311,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4686 u107 107),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1478 29),(R Z5545 u107 107),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2302 45),Z6815,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3563,Z7570,Z3563,Z3563⟩⟩,⟨⟨Z883,(R Z5136 u91 91),Z883,Z883⟩,⟨Z1765,(R Z5653 u91 91),Z1765,Z1765⟩,⟨(R u49 Z2531 49),Z6947,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3756,Z7769,Z3756,Z3756⟩⟩,⟨⟨Z1117,(R (R Z5352 u84 84) u91 91),Z1117,Z1117⟩,⟨Z1936,(R (R Z5762 u103 103) u107 107),Z1936,Z1936⟩,⟨(R u119 Z2817 119),Z7092,(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1154,(R Z5378 u84 84),Z1154,Z1154⟩,⟨Z1969,(R Z5802 u107 107),Z1969,Z1969⟩,⟨Z2879,Z7147,Z2879,Z2879⟩⟩,⟨⟨Z267,Z4556,Z267,Z267⟩,⟨Z1343,Z5476,Z1343,Z1343⟩,⟨Z2175,Z6740,Z2175,Z2175⟩,⟨Z3393,Z7491,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z562 u76 76) u91 91) u107 107),(R Z5081 u84 84),(R (R (R Z562 u76 76) u91 91) u107 107),(R (R (R Z562 u76 76) u91 91) u107 107)⟩,⟨(R u93 Z1529 93),Z5577,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2339 45),Z6843,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3618,Z7638,Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z984 u84 84) u91 91) u115 115),Z5163,(R (R (R Z984 u84 84) u91 91) u115 115),(R (R (R Z984 u84 84) u91 91) u115 115)⟩,⟨Z1828,(R (R (R Z5681 u91 91) u103 103) u107 107),Z1828,Z1828⟩,⟨Z2651,Z6974,Z2651,Z2651⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4430,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R (R Z5403 u84 84) u107 107),Z1203,Z1203⟩,⟨Z2032,Z5843,Z2032,Z2032⟩,⟨(R u124 Z2987 124),Z7205,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u8 Z310 8),Z4603,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1374,Z5510,Z1374,Z1374⟩,⟨Z2198,Z6761,Z2198,Z2198⟩,⟨Z3456,Z7513,Z3456,Z3456⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5100,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1646 80),Z5604,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u64 Z2449 64),Z6875,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3656,Z7679,Z3656,Z3656⟩⟩,⟨⟨Z1003,(R (R Z5315 u84 84) u91 91),Z1003,Z1003⟩,⟨Z1850,(R Z5711 u107 107),Z1850,Z1850⟩,⟨Z2750,Z7003,Z2750,Z2750⟩,Z4131⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4480 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1219,Z5432,Z1219,Z1219⟩,⟨(R u8 Z2050 8),Z6367,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7241,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4652 u107 107),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u12 Z1427 12),(R Z5528 u91 91),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u12 Z2257 12),Z6799,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3514,Z7540,Z3514,Z3514⟩⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R Z5121 u107 107),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1735,(R Z5628 u103 103),Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6906,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3716,Z7724,Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5335 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1866,Z5733,Z1866,Z1866⟩,⟨Z2776,Z7057,Z2776,Z2776⟩,Z4163⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4519,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1304 u91 91) u121 121),(R Z5452 u91 91),(R (R Z1304 u91 91) u121 121),(R (R Z1304 u91 91) u121 121)⟩,⟨Z2136,Z6715,Z2136,Z2136⟩,⟨(R u64 (R (R Z3285 u60 60) u63 63) 64),Z7315,(R u64 (R (R Z3285 u60 60) u63 63) 64),(R u64 (R (R Z3285 u60 60) u63 63) 64)⟩⟩,⟨⟨Z478,Z4695,Z478,Z478⟩,⟨(R u93 Z1486 93),(R Z5551 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2310 45),Z6821,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3572,Z7575,Z3572,Z3572⟩⟩,⟨⟨Z907,(R Z5142 u107 107),Z907,Z907⟩,⟨Z1788,(R (R Z5657 u91 91) u107 107),Z1788,Z1788⟩,⟨(R u113 Z2551 113),Z6951,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3761,Z7777,Z3761,Z3761⟩⟩,⟨⟨Z1122,(R (R (R Z5357 u84 84) u91 91) u107 107),Z1122,Z1122⟩,⟨Z1946,Z5769,Z1946,Z1946⟩,⟨Z2840,Z7101,Z2840,Z2840⟩,(R Z4274 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4298 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1134,(R Z5364 u84 84),Z1134,Z1134⟩,⟨Z1951,(R Z5777 u107 107),Z1951,Z1951⟩,⟨(R u64 Z2857 64),Z7111,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4531 u107 107),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1322,(R Z5458 u107 107),Z1322,Z1322⟩,⟨Z2152,Z6722,Z2152,Z2152⟩,⟨Z3318,Z7340,Z3318,Z3318⟩⟩,⟨⟨Z503,Z4714,Z503,Z503⟩,⟨(R u29 Z1502 29),(R (R Z5560 u103 103) u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z6829,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,⟨Z3579,Z7585,Z3579,Z3579⟩⟩,⟨⟨Z929,(R Z5149 u103 103),Z929,Z929⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R Z5664 u91 91) u103 103),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,⟨(R u113 Z2556 113),Z6959,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3767,Z7800,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4375 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1173 u55 55),(R Z5386 u84 84),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1975,Z5812,Z1975,Z1975⟩,⟨Z2946,Z7175,Z2946,Z2946⟩⟩,⟨⟨Z293,(R Z4567 u107 107),Z293,Z293⟩,⟨Z1349,(R Z5486 u103 103),Z1349,Z1349⟩,⟨Z2180,Z6748,Z2180,Z2180⟩,⟨Z3401,Z7496,Z3401,Z3401⟩⟩,⟨⟨(R u12 Z574 12),Z5088,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1534 93),(R (R Z5590 u91 91) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2360 109),Z6851,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3635,Z7647,Z3635,Z3635⟩⟩,⟨⟨Z992,(R Z5172 u107 107),Z992,Z992⟩,⟨Z1833,(R Z5689 u91 91),Z1833,Z1833⟩,⟨Z2666,Z6982,Z2666,Z2666⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4442,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1208,(R Z5413 u84 84),Z1208,Z1208⟩,⟨(R u8 Z2039 8),(R Z5858 u107 107),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2997 u121 121),Z7210,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u8 Z356 8),Z4614,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1385 u59 59),(R Z5515 u107 107),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R Z2214 u59 59),Z6771,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3493,Z7519,Z3493,Z3493⟩⟩,⟨⟨(R Z694 u16 16),Z5106,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2479 80),Z6889,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3677,Z7694,Z3677,Z3677⟩⟩,⟨⟨Z1008,(R (R Z5321 u84 84) u107 107),Z1008,Z1008⟩,⟨Z1855,Z5718,Z1855,Z1855⟩,⟨Z2762,Z7017,Z2762,Z2762⟩,(R Z4143 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4495 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,Z5438,Z1236,Z1236⟩,⟨(R Z2077 u103 103),Z6415,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u64 Z3169 64),Z7257,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4666,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1469 29),Z5535,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2282 124),Z6807,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3533,Z7549,Z3533,Z3533⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5128 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1752,Z5636,Z1752,Z1752⟩,⟨(R u49 Z2523 49),Z6911,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3724,Z7738,Z3724,Z3724⟩⟩,⟨⟨Z1099,(R Z5342 u84 84),Z1099,Z1099⟩,⟨Z1871,(R Z5741 u107 107),Z1871,Z1871⟩,⟨Z2781,Z7084,Z2781,Z2781⟩,Z4171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4326,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,(R Z5368 u84 84),Z1142,Z1142⟩,⟨Z1960,(R Z5791 u103 103),Z1960,Z1960⟩,⟨(R u119 Z2867 119),Z7120,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u65 Z232 65),Z4538,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,Z5464,Z1330,Z1330⟩,⟨Z2158,Z6726,Z2158,Z2158⟩,⟨Z3328,Z7348,Z3328,Z3328⟩⟩,⟨⟨(R Z507 u76 76),(R Z5074 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1506 29),(R Z5566 u107 107),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z6833,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3594,Z7609,Z3594,Z3594⟩⟩,⟨⟨(R Z933 u84 84),Z5153,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1821,(R Z5668 u91 91),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6964,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3799,Z7824,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4402,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u119 Z1184 119),(R (R Z5392 u84 84) u103 103),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1995,(R (R Z5824 u103 103) u107 107),Z1995,Z1995⟩,⟨(R Z2969 u60 60),Z7181,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z297 u72 72),Z4583,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1357,(R Z5494 u107 107),Z1357,Z1357⟩,⟨Z2185,Z6753,Z2185,Z2185⟩,⟨Z3436,Z7503,Z3436,Z3436⟩⟩,⟨⟨(R u12 Z581 12),Z5092,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1554 29),(R Z5596 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z6858,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3642,Z7660,Z3642,Z3642⟩⟩,⟨⟨Z996,(R Z5178 u107 107),Z996,Z996⟩,⟨Z1837,(R (R Z5696 u91 91) u107 107),Z1837,Z1837⟩,⟨(R u49 Z2687 49),Z6986,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4454,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1212,Z5422,Z1212,Z1212⟩,⟨(R u8 Z2043 8),Z6035,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u124 (R u123 Z3086 123) 124),Z7221,(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4631 u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1415,(R Z5521 u91 91),Z1415,Z1415⟩,⟨Z2244,Z6776,Z2244,Z2244⟩,⟨Z3500,Z7525,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z709 80),Z5111,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5618,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),Z6893,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3684,Z7702,Z3684,Z3684⟩⟩,⟨⟨Z1015,(R (R Z5328 u84 84) u91 91),Z1015,Z1015⟩,⟨Z1859,Z5723,Z1859,Z1859⟩,⟨Z2769,Z7039,Z2769,Z2769⟩,Z4151⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4500 u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1251 u72 72),(R Z5444 u91 91),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6535,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7307,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4678 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),Z5540,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6811,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3540,Z7567,Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5132 u91 91) u107 107),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z5643,Z1761,Z1761⟩,⟨(R u49 Z2528 49),Z6921,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3735,Z7748,Z3735,Z3735⟩⟩,⟨⟨Z1111,(R Z5347 u84 84),Z1111,Z1111⟩,⟨(R Z1920 u103 103),(R Z5753 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,Z7088,Z2785,Z2785⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,(R Z5375 u84 84),Z1146,Z1146⟩,⟨Z1966,Z5797,Z1966,Z1966⟩,⟨(R u119 Z2873 119),Z7137,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u8 Z261 8),Z4547,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1337,Z5469,Z1337,Z1337⟩,⟨Z2170,Z6737,Z2170,Z2170⟩,⟨Z3339,Z7378,Z3339,Z3339⟩⟩,⟨⟨(R Z511 u76 76),(R Z5078 u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1510 29),(R Z5572 u107 107),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6840,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3615,Z7635,Z3615,Z3615⟩⟩,⟨⟨Z959,(R Z5159 u107 107),Z959,Z959⟩,⟨Z1825,(R Z5675 u91 91),Z1825,Z1825⟩,⟨Z2647,Z6971,Z2647,Z2647⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4422 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u95 95),(R Z5398 u84 84),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z2002 u55 55),(R Z5833 u103 103),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u124 Z2984 124),Z7202,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u8 Z303 8),Z4596,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1363,Z5501,Z1363,Z1363⟩,⟨Z2191,Z6757,Z2191,Z2191⟩,⟨Z3452,Z7507,Z3452,Z3452⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5096 u107 107),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u64 Z1624 64),Z5601,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2384 45),Z6866,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3651,Z7668,Z3651,Z3651⟩⟩,⟨⟨Z1000,Z5185,Z1000,Z1000⟩,⟨Z1846,Z5708,Z1846,Z1846⟩,⟨Z2734,Z6995,Z2734,Z2734⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4471 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1216,Z5427,Z1216,Z1216⟩,⟨Z2047,Z6207,Z2047,Z2047⟩,⟨(R u124 Z3093 124),Z7233,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4643 u103 103),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u12 Z1421 12),(R Z5525 u91 91),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2251 12),Z6796,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3509,Z7532,Z3509,Z3509⟩⟩,⟨⟨Z714,Z5117,Z714,Z714⟩,⟨Z1727,Z5623,Z1727,Z1727⟩,⟨(R u49 Z2505 49),Z6901,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3708,Z7713,Z3708,Z3708⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1863,(R Z5728 u103 103),Z1863,Z1863⟩,⟨Z2773,Z7048,Z2773,Z2773⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4514,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u29 Z1255 29),(R (R Z5448 u91 91) u107 107),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2096 45),Z6641,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u64 Z3279 64),Z7312,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4687 u107 107),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1479 29),Z5546,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2303 45),Z6818,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3564,Z7571,Z3564,Z3564⟩⟩,⟨⟨Z894,Z5138,Z894,Z894⟩,⟨Z1770,(R Z5654 u91 91),Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z6948,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3758,Z7770,Z3758,Z3758⟩⟩,⟨⟨Z1118,(R (R Z5354 u84 84) u91 91),Z1118,Z1118⟩,⟨Z1937,(R Z5763 u103 103),Z1937,Z1937⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7095,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩,(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4351,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1169,(R Z5380 u84 84),Z1169,Z1169⟩,⟨Z1971,(R Z5803 u107 107),Z1971,Z1971⟩,⟨Z2882,Z7149,Z2882,Z2882⟩⟩,⟨⟨Z281,(R Z4559 u103 103),Z281,Z281⟩,⟨Z1344,Z5477,Z1344,Z1344⟩,⟨Z2176,Z6741,Z2176,Z2176⟩,⟨Z3394,Z7492,Z3394,Z3394⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5082 u84 84) u107 107),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1530 93),Z5579,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),Z6845,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3619,Z7640,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z986 u84 84) u91 91) u115 115),(R (R Z5166 u103 103) u107 107),(R (R (R Z986 u84 84) u91 91) u115 115),(R (R (R Z986 u84 84) u91 91) u115 115)⟩,⟨Z1829,(R (R Z5682 u91 91) u103 103),Z1829,Z1829⟩,⟨(R Z2652 u60 60),Z6975,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4431,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1204 8),(R (R Z5404 u84 84) u107 107),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2033,Z5845,Z2033,Z2033⟩,⟨(R u124 Z2988 124),Z7206,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4604,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,Z5511,Z1381,Z1381⟩,⟨(R Z2210 u59 59),Z6766,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3458,Z7514,Z3458,Z3458⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5102,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u80 Z1649 80),Z5606,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u64 Z2452 64),Z6884,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3660,Z7688,Z3660,Z3660⟩⟩,⟨⟨Z1004,(R Z5316 u84 84),Z1004,Z1004⟩,⟨Z1851,Z5712,Z1851,Z1851⟩,⟨Z2754,Z7004,Z2754,Z2754⟩,Z4135⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4483 u91 91) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1220 8),Z5433,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2067,Z6369,Z2067,Z2067⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7245,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4655,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u12 Z1430 12),(R Z5530 u91 91),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u12 Z2260 12),Z6800,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3527,Z7541,Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z5122,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1736,(R Z5630 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2516 113),Z6907,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3718,Z7733,Z3718,Z3718⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5336 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1867,Z5734,Z1867,Z1867⟩,⟨Z2777,Z7060,Z2777,Z2777⟩,Z4164⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4523 u103 103),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1307,Z5454,Z1307,Z1307⟩,⟨Z2144,Z6717,Z2144,Z2144⟩,⟨(R u64 (R (R Z3286 u60 60) u63 63) 64),Z7320,(R u64 (R (R Z3286 u60 60) u63 63) 64),(R u64 (R (R Z3286 u60 60) u63 63) 64)⟩⟩,⟨⟨Z491,Z4696,Z491,Z491⟩,⟨(R u93 Z1493 93),(R Z5553 u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z6822,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3574,Z7580,Z3574,Z3574⟩⟩,⟨⟨Z908,Z5143,Z908,Z908⟩,⟨Z1789,(R Z5658 u91 91),Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6952,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3762,Z7779,Z3762,Z3762⟩⟩,⟨⟨Z1124,(R (R Z5358 u84 84) u91 91),Z1124,Z1124⟩,⟨Z1947,Z5770,Z1947,Z1947⟩,⟨(R u64 Z2851 64),Z7102,(R u64 Z2851 64),(R u64 Z2851 64)⟩,(R (R Z4291 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4306 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1135,(R (R Z5365 u84 84) u103 103),Z1135,Z1135⟩,⟨Z1954,Z5779,Z1954,Z1954⟩,⟨(R u64 Z2858 64),Z7112,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z5459,Z1327,Z1327⟩,⟨Z2154,Z6723,Z2154,Z2154⟩,⟨Z3319,Z7344,Z3319,Z3319⟩⟩,⟨⟨Z504,Z4715,Z504,Z504⟩,⟨(R u29 Z1503 29),(R Z5561 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6830,Z2329,Z2329⟩,⟨Z3589,Z7590,Z3589,Z3589⟩⟩,⟨⟨(R Z930 u84 84),Z5150,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1818,(R Z5665 u91 91),Z1818,Z1818⟩,⟨(R u113 Z2557 113),Z6960,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3793,Z7803,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4378,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1174 u55 55),(R Z5388 u84 84),(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨Z1976,(R (R Z5817 u103 103) u107 107),Z1976,Z1976⟩,⟨Z2965,Z7176,Z2965,Z2965⟩⟩,⟨⟨(R Z294 u72 72),Z4572,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1354,(R Z5488 u107 107),Z1354,Z1354⟩,⟨Z2182,Z6750,Z2182,Z2182⟩,⟨Z3432,Z7498,Z3432,Z3432⟩⟩,⟨⟨(R u12 Z575 12),Z5089,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1535 93),(R (R Z5592 u91 91) u107 107),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),Z6853,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3637,Z7653,Z3637,Z3637⟩⟩,⟨⟨Z993,Z5173,Z993,Z993⟩,⟨Z1834,(R Z5691 u91 91),Z1834,Z1834⟩,⟨(R u124 Z2668 124),Z6983,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4446 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1209 8),(R Z5419 u91 91),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2040 8),Z5864,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u124 (R u123 Z3080 123) 124),Z7212,(R u124 (R u123 Z3080 123) 124),(R u124 (R u123 Z3080 123) 124)⟩⟩,⟨⟨(R u8 Z357 8),Z4615,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1386 u59 59),Z5516,(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨(R Z2215 u59 59),Z6772,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3495,Z7522,Z3495,Z3495⟩⟩,⟨⟨(R Z695 u16 16),(R Z5107 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5613,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u111 111) u128 128),Z6890,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3679,Z7697,Z3679,Z3679⟩⟩,⟨⟨Z1009,(R Z5322 u84 84),Z1009,Z1009⟩,⟨Z1856,(R Z5719 u107 107),Z1856,Z1856⟩,⟨Z2763,Z7022,Z2763,Z2763⟩,(R Z4144 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4496 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1242,Z5439,Z1242,Z1242⟩,⟨(R (R Z2078 u72 72) u103 103),Z6449,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u64 Z3173 64),Z7259,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4667,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),(R Z5536 u107 107),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2285 124),Z6808,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3536,Z7552,Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5129 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R Z5638 u107 107),Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z6918,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3726,Z7741,Z3726,Z3726⟩⟩,⟨⟨Z1101,(R (R Z5344 u84 84) u103 103),Z1101,Z1101⟩,⟨(R u45 Z1873 45),Z5743,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2782,Z7085,Z2782,Z2782⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4327,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,(R Z5369 u84 84),Z1143,Z1143⟩,⟨Z1962,(R Z5792 u103 103),Z1962,Z1962⟩,⟨(R u119 Z2869 119),Z7121,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u65 Z233 65),Z4539,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1333,(R Z5465 u103 103),Z1333,Z1333⟩,⟨Z2159,Z6734,Z2159,Z2159⟩,⟨Z3333,Z7370,Z3333,Z3333⟩⟩,⟨⟨(R Z508 u76 76),(R Z5075 u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1507 29),Z5567,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z6834,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3595,Z7612,Z3595,Z3595⟩⟩,⟨⟨Z934,Z5155,Z934,Z934⟩,⟨Z1822,(R Z5670 u91 91),Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6965,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4403,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u119 Z1187 119),(R (R Z5393 u84 84) u103 103),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z1998 u55 55),(R (R Z5826 u103 103) u107 107),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2970 u60 60),Z7182,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z298,(R Z4591 u103 103),Z298,Z298⟩,⟨Z1358,(R Z5495 u107 107),Z1358,Z1358⟩,⟨Z2186,Z6754,Z2186,Z2186⟩,⟨Z3437,Z7504,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z585 12),Z5093,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1555 29),Z5598,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z6860,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3644,Z7661,Z3644,Z3644⟩⟩,⟨⟨Z997,(R Z5179 u107 107),Z997,Z997⟩,⟨Z1838,(R Z5698 u91 91),Z1838,Z1838⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6989,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4455,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1213 8),(R Z5423 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2044,Z6039,Z2044,Z2044⟩,⟨(R u124 (R u123 Z3087 123) 124),Z7227,(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4632 u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u12 Z1416 12),(R Z5522 u91 91),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2246 12),Z6793,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3505,Z7526,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z710 80),Z5113,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5619 u107 107),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2496 49),Z6894,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3686,Z7706,Z3686,Z3686⟩⟩,⟨⟨Z1042,(R Z5329 u84 84),Z1042,Z1042⟩,⟨Z1860,(R Z5725 u103 103),Z1860,Z1860⟩,⟨Z2770,Z7042,Z2770,Z2770⟩,Z4152⟩⟩,⟨⟨⟨Z141,(R Z4506 u91 91),Z141,Z141⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5445 u91 91),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2082 u72 72),Z6579,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7308,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4679 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1475 29),Z5542,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2300 45),Z6812,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3542,Z7568,Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5133 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,Z5645,Z1762,Z1762⟩,⟨(R u49 Z2529 49),Z6924,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3737,Z7749,Z3737,Z3737⟩⟩,⟨⟨Z1114,(R Z5348 u84 84),Z1114,Z1114⟩,⟨Z1924,Z5754,Z1924,Z1924⟩,⟨Z2786,Z7089,Z2786,Z2786⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4334,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,(R (R Z5376 u84 84) u107 107),Z1147,Z1147⟩,⟨Z1967,Z5798,Z1967,Z1967⟩,⟨(R u119 Z2876 119),Z7145,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u8 Z262 8),Z4548,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1341,Z5471,Z1341,Z1341⟩,⟨Z2171,Z6738,Z2171,Z2171⟩,⟨Z3341,Z7489,Z3341,Z3341⟩⟩,⟨⟨Z512,(R Z5079 u84 84),Z512,Z512⟩,⟨(R u93 Z1527 93),(R Z5573 u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2337 45),Z6841,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3616,Z7636,Z3616,Z3616⟩⟩,⟨⟨Z960,Z5160,Z960,Z960⟩,⟨Z1826,(R Z5676 u91 91),Z1826,Z1826⟩,⟨(R Z2649 u60 60),Z6972,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4423 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1201,(R Z5399 u84 84),Z1201,Z1201⟩,⟨(R Z2003 u55 55),(R Z5839 u107 107),(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨(R u124 Z2985 124),Z7203,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u8 Z304 8),(R Z4599 u107 107),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1366,Z5504,Z1366,Z1366⟩,⟨Z2193,Z6758,Z2193,Z2193⟩,⟨Z3454,Z7509,Z3454,Z3454⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5097,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R Z1627 u16 16),(R Z5602 u107 107),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2393 45),Z6869,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3652,Z7673,Z3652,Z3652⟩⟩,⟨⟨Z1001,Z5188,Z1001,Z1001⟩,⟨Z1848,(R Z5709 u103 103),Z1848,Z1848⟩,⟨Z2748,Z6996,Z2748,Z2748⟩,(R Z4127 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4475 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1217 8),Z5429,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2048 8),Z6353,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u124 Z3094 124),Z7239,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4644 u103 103),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1424,(R (R Z5526 u91 91) u107 107),Z1424,Z1424⟩,⟨Z2253,Z6797,Z2253,Z2253⟩,⟨Z3510,Z7533,Z3510,Z3510⟩⟩,⟨⟨(R Z722 u77 77),Z5118,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1733,(R (R Z5626 u103 103) u107 107),Z1733,Z1733⟩,⟨(R u113 Z2507 113),Z6903,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3710,Z7715,Z3710,Z3710⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5333 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R Z5730 u103 103),Z1864,Z1864⟩,⟨Z2774,Z7050,Z2774,Z2774⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4515,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 Z1267 29),(R Z5449 u91 91),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),Z6713,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z3280 64),Z7313,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4688 u107 107),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1483 29),Z5547,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2305 45),Z6819,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3566,Z7572,Z3566,Z3566⟩⟩,⟨⟨Z905,Z5139,Z905,Z905⟩,⟨Z1782,(R (R Z5655 u91 91) u103 103),Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6949,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3759,Z7771,Z3759,Z3759⟩⟩,⟨⟨Z1119,(R (R (R Z5355 u84 84) u91 91) u103 103),Z1119,Z1119⟩,⟨Z1943,(R Z5764 u103 103),Z1943,Z1943⟩,⟨(R u127 (R u119 Z2828 119) 127),Z7096,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩,(R Z4262 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1170 u55 55),(R (R Z5382 u84 84) u103 103),(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1972,(R Z5805 u107 107),Z1972,Z1972⟩,⟨Z2885,Z7158,Z2885,Z2885⟩⟩,⟨⟨Z290,(R Z4560 u103 103),Z290,Z290⟩,⟨Z1345,Z5479,Z1345,Z1345⟩,⟨Z2177,Z6742,Z2177,Z2177⟩,⟨Z3395,Z7493,Z3395,Z3395⟩⟩,⟨⟨(R u12 Z568 12),(R Z5083 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1531 93),Z5582,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),Z6848,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3620,Z7643,Z3620,Z3620⟩⟩,⟨⟨(R (R Z988 u91 91) u115 115),(R Z5167 u103 103),(R (R Z988 u91 91) u115 115),(R (R Z988 u91 91) u115 115)⟩,⟨Z1830,(R (R Z5683 u91 91) u103 103),Z1830,Z1830⟩,⟨(R Z2653 u60 60),Z6976,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1205,(R (R Z5406 u84 84) u107 107),Z1205,Z1205⟩,⟨(R u8 Z2034 8),Z5848,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2990,Z7207,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z343 79),Z4606,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1382 u59 59),Z5512,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2211,Z6767,Z2211,Z2211⟩,⟨Z3488,Z7515,Z3488,Z3488⟩⟩,⟨⟨Z671,(R Z5103 u91 91),Z671,Z671⟩,⟨(R (R Z1654 u95 95) u128 128),Z5608,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R Z2457 u16 16),Z6885,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3672,Z7689,Z3672,Z3672⟩⟩,⟨⟨Z1005,(R Z5317 u84 84),Z1005,Z1005⟩,⟨Z1852,Z5713,Z1852,Z1852⟩,⟨Z2755,Z7009,Z2755,Z2755⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4487 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1221 8),Z5434,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2068,Z6371,Z2068,Z2068⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7248,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4656,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u124 Z1452 124),Z5532,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2263 u60 60),Z6801,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3528,Z7543,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z5123,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1749,(R Z5632 u107 107),Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z6908,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3719,Z7734,Z3719,Z3719⟩⟩,⟨⟨Z1091,(R Z5338 u84 84),Z1091,Z1091⟩,⟨Z1868,Z5736,Z1868,Z1868⟩,⟨Z2778,Z7061,Z2778,Z2778⟩,(R Z4166 u107 107)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4526,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1315,Z5455,Z1315,Z1315⟩,⟨Z2145,Z6718,Z2145,Z2145⟩,⟨(R u64 (R (R Z3287 u60 60) u63 63) 64),Z7321,(R u64 (R (R Z3287 u60 60) u63 63) 64),(R u64 (R (R Z3287 u60 60) u63 63) 64)⟩⟩,⟨⟨Z492,Z4702,Z492,Z492⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z5554,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u109 Z2314 109),Z6823,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3575,Z7581,Z3575,Z3575⟩⟩,⟨⟨Z926,Z5144,Z926,Z926⟩,⟨(R (R (R Z1812 u103 103) u107 107) u115 115),(R Z5659 u91 91),(R (R (R Z1812 u103 103) u107 107) u115 115),(R (R (R Z1812 u103 103) u107 107) u115 115)⟩,⟨(R u113 Z2553 113),Z6953,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3763,Z7782,Z3763,Z3763⟩⟩,⟨⟨Z1125,(R (R Z5359 u84 84) u91 91),Z1125,Z1125⟩,⟨Z1948,Z5772,Z1948,Z1948⟩,⟨Z2852,Z7104,Z2852,Z2852⟩,(R Z4294 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28644 ok28644)
