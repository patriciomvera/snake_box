import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s41125 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 828743699055116308) (lf 90117)) (node (lf 1035927981531652258) (lf 1135007169977540662) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592305) (lf 8855446056262632734764) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 1062939682415673380) (lf 1892455) (lf 1892455))) (node (node (lf 1677795333) (lf 3457357) (lf 8781397866791225835556) (lf 1677795333)) (node (lf 1433647) (lf 1144037459110920259) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 7896125296833490157620) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 1130531063778312272) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29138736029715) (lf 3359103) (lf 9002893904764476096550) (lf 29138736029715)) (node (lf 134702591025317) (lf 8265006119719660945432) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254355) (lf 9371954901322555981888) (lf 65426915254355) (lf 65426915254355)) (node (lf 2007157) (lf 1044909887320686600) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 864785697394393132) (lf 9076861041537218084932) (lf 101715094446217)) (node (lf 499763) (lf 9371810767442782191646) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 1130538755527983112) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054572732) (lf 8781587004781436207116) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1335443) (lf 3391789) (lf 6789140491931134230550) (lf 1335443)) (node (lf 7046832165) (lf 1080971125838446656) (lf 7046832165) (lf 7046832165)) (node (lf 11953940561512599404548) (lf 7527091332868290822190) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 137999850078246) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167751181) (lf 3211609) (lf 8560118002699601379364) (lf 5167751181)) (node (lf 131403384971431) (lf 7526983234382605828120) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 9371954894725486215220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 6124958618387998687240) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 30238650343447) (lf 819744752580083736) (lf 1071957873766367280) (lf 30238650343447)) (node (lf 65424633258023) (lf 8855401009271242670104) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 9372026965513663807564) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 6051207673089068548108) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777367054) (lf 1144008874291871788) (lf 9076861061328427384936) (lf 10551960982613777367054)) (node (lf 2056383) (lf 9298167906335885885470) (lf 2056383) (lf 2056383)) (node (lf 6510288977) (lf 1062934733606715404) (lf 6510288977) (lf 6510288977)) (node (lf 8523620417) (lf 6789140487533087719438) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 891795194289455126) (lf 13221568645)) (node (lf 11745468587) (lf 1135019267223158860) (lf 11745468587) (lf 11745468587)) (node (lf 15503777927) (lf 8265060175009817395246) (lf 15503777927) (lf 15503777927)) (node (lf 7449960491) (lf 10402594864) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593097067773902854) (lf 3162467) (lf 936838888352776228) (lf 9961593097067773902854)) (node (lf 62126769446957) (lf 9297933715856727310360) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712333) (lf 963870381587415094) (lf 1712333) (lf 1712333)) (node (lf 62129856913457) (lf 9076473698983914684424) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118208171532423) (lf 1134990677302861848) (lf 1044949469739221040) (lf 118208171532423)) (node (lf 135801968418983) (lf 9297933719155262193694) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844770111562) (lf 9372026971011221946454) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 16577781975) (lf 9076536751577721241612) (lf 16577781975) (lf 16577781975))) (node (node (lf 123158188507288) (lf 1135002774548742190) (lf 123158188507288) (lf 123158188507288)) (node (lf 8389107757) (lf 8264952087519248678956) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130494775867523092) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 936826793187737614) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 8781541974282720559126) (lf 2617434119)) (node (lf 90673421238059478307651620) (lf 1080981565829988419) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127557309087880) (lf 9372026949020989390894) (lf 127557309087880) (lf 127557309087880)) (node (lf 132507057873069) (lf 1044936279022436408) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1712271) (lf 3195253) (lf 882796790993518630) (lf 1712271)) (node (lf 31339638579221) (lf 7896017195049270280216) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 7896125303430559924288) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074449) (lf 936823494652854280) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31337759285257) (lf 107212987547678) (lf 7674737348549831868472) (lf 31337759285257)) (node (lf 3825655833) (lf 9297969747952281223198) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 828747552714588168) (lf 6510321741) (lf 6510321741)) (node (lf 16510779576) (lf 1071933684510490636) (lf 16510779576) (lf 16510779576))) (node (node (lf 125906229436549) (lf 1135006070465912884) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341879) (lf 9371810775139363586092) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 747687708499165220) (lf 7047258149) (lf 7047258149)) (node (lf 3211535) (lf 675621311187435540) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 1071938082557001748) (lf 77978150488493595035746308)) (node (lf 3288653861) (lf 918839882200670272) (lf 3288653861) (lf 3288653861)) (node (lf 12953559225) (lf 9372026947921477763116) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 1107975678689460260) (lf 7047274535) (lf 7047274535))) (node (node (lf 1122437) (lf 3457359) (lf 891802890870849572) (lf 1122437)) (node (lf 26941189316623) (lf 1135039060579942512) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 9371864822732938641460) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1062977065811017832) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 3506559) (lf 8560226090190170095654) (lf 99516071190675)) (node (lf 134702322458773) (lf 918817892102406168) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254295) (lf 1008918473160114252) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549875) (lf 6124958620587021942796) (lf 16980549875) (lf 16980549875))) (node (node (lf 1269907) (lf 918841537910636588) (lf 9076861042636729712710) (lf 1269907)) (node (lf 1007679) (lf 9298077834343338311710) (lf 1007679) (lf 1007679)) (node (lf 8523604047) (lf 738675560435449868) (lf 8523604047) (lf 8523604047)) (node (lf 8523800687) (lf 9076861010750892507148) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 872488965) (lf 3408175) (lf 738672808166719510) (lf 872488965)) (node (lf 3825606665) (lf 1144019869408149568) (lf 3825606665) (lf 3825606665)) (node (lf 13758931077) (lf 8855256906177794457646) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 1130533259983028262) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11610988677) (lf 3342681) (lf 7305793448880598712356) (lf 11610988677)) (node (lf 1071961176664260774) (lf 8855148807692109463576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1712209) (lf 7527136373262611120182) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 666607514862911496) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650327047) (lf 918817891968114712) (lf 107758045659184) (lf 30238650327047)) (node (lf 93696104730989123407855654) (lf 9298167903037351002136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 1135024762163740750) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 65428660084791) (lf 7305586270103599759372) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12819095695) (lf 819750794189783086) (lf 12819095695) (lf 12819095695)) (node (lf 2056363) (lf 9372080983420424912926) (lf 2056363) (lf 2056363)) (node (lf 123709958095056) (lf 1130493675953225742) (lf 123709958095056) (lf 123709958095056)) (node (lf 7584096321) (lf 738668410120208398) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 1062931982679670806) (lf 11074183301)) (node (lf 15772016811) (lf 117658683621454) (lf 15772016811) (lf 15772016811)) (node (lf 13356277897) (lf 1008901980485697582) (lf 13356277897) (lf 13356277897)) (node (lf 16040943819) (lf 129752774836272) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480971) (lf 3211625) (lf 9002947946860493013028) (lf 10671480971)) (node (lf 3691421747) (lf 7084333434206809341976) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 1144014369366589494) (lf 16175079633) (lf 16175079633)) (node (lf 7584194665) (lf 7674584199774221926408) (lf 7584194665) (lf 7584194665))) (node (node (lf 7895918115861830975622) (lf 1144003925751349272) (lf 127550328864816) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 7084333437505344225310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 9372081019704308629600) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 7305658327697637818380) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 417827) (lf 864790095440904244) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 7084369473998944649260) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 828743703551475732) (lf 1990887) (lf 1990887)) (node (lf 3514795) (lf 7231952417295469838350) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 9076734915458884042774) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 1135024766928781398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 819754093462863924) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 891820488761327684) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114358739894408) (lf 3252619) (lf 1044926379994775590) (lf 114358739894408)) (node (lf 64325255864341) (lf 9371756720948718764056) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443482309) (lf 9371864829330008408128) (lf 16443482309) (lf 16443482309)) (node (lf 1085498367919587536) (lf 1098953083654111240) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330428896601853558792) (lf 1008893184392585246) (lf 8781587028970692018232) (lf 10330428896601853558792)) (node (lf 4362543129) (lf 819741998834958366) (lf 4362543129) (lf 4362543129)) (node (lf 761933) (lf 1130512367248523272) (lf 761933) (lf 761933)) (node (lf 1024123) (lf 7674674273965792755724) (lf 1024123) (lf 1024123))) (node (node (lf 1026919682161262724) (lf 864791194952532022) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575607) (lf 8855355984270085161004) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 137999715532836) (lf 7852564517) (lf 7852564517)) (node (lf 3391763) (lf 675621313871790100) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 9076626827968315326484) (lf 1335429)) (node (lf 3825606695) (lf 963875879145463872) (lf 3825606695) (lf 3825606695)) (node (lf 614467) (lf 7527082325669036064814) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 137999849750566) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3244369) (lf 1062939679261065252) (lf 11476770955)) (node (lf 61026049810471) (lf 1144052854756982908) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 1135006070466002996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324303) (lf 1108013062084804712) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876933) (lf 3244417) (lf 1044926379995103270) (lf 10268876933)) (node (lf 9002839869819446395028) (lf 9298077831044803428376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8265105227498765598796) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 639588118806249484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 156136825651220) (lf 963877534184423468) (lf 8781695128555888640080) (lf 156136825651220)) (node (lf 1564861) (lf 1080950779504345118) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 85221546786828) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443547838) (lf 6051207674188580175886) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 747680004737122326) (lf 1409392645)) (node (lf 10920940896786848202788) (lf 112163272900684) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 13758931077) (lf 864786791201767470) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 101165472088112) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828891447050372) (lf 3473755) (lf 9076680879959936892964) (lf 918828891447050372)) (node (lf 3288719405) (lf 6641602569237720039448) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192781) (lf 8855301946572114755638) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341934) (lf 6051207670890045292552) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 84023517546408279781031942) (lf 963853888912908312) (lf 1098986069003108400) (lf 84023517546408279781031942)) (node (lf 93696104730988573316399126) (lf 9372080980121890029592) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 189122443157590) (lf 1144037459110920270) (lf 189122443157590) (lf 189122443157590)) (node (lf 13798700558169410289718) (lf 6789140486433576091660) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12953313433) (lf 918841538044854318) (lf 12953313433) (lf 12953313433)) (node (lf 4362575925) (lf 7895990184446622285868) (lf 4362575925) (lf 4362575925)) (node (lf 827427) (lf 882790748645785614) (lf 827427) (lf 827427)) (node (lf 1729451533659799616) (lf 9076536752677232869390) (lf 1729451533659799616) (lf 1729451533659799616)))) (node (node (node (lf 1105927) (lf 3473723) (lf 7305739397988488773654) (lf 1105927)) (node (lf 26941055131661) (lf 123158389325902) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638077637) (lf 8265105211006091182126) (lf 15638077637) (lf 15638077637)) (node (lf 68727060930637) (lf 134150821412912) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745353871) (lf 3178861) (lf 1071946878650351652) (lf 11745353871)) (node (lf 12148170899) (lf 8264925054926368129048) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 9371909859828724056118) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 9002749773083725561864) (lf 7584194609) (lf 7584194609))) (node (node (lf 7896026205551422750854) (lf 878296495940796446) (lf 1062977062656868400) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 9371729702649489375262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 698139315229851656) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 9076545758776975998988) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 963869287243235380) (lf 1466531) (lf 1466531)) (node (lf 1135012671898681516) (lf 9297978762848117375020) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925315) (lf 1062934734143586324) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 882783598196326414) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 9076870023447705403414) (lf 11208351879)) (node (lf 130303739076749) (lf 1080987066810892384) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 9371765743541136310324) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 1062957274601717828) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10109185075051545919507) (lf 3449251) (lf 7231952430489609371686) (lf 10109185075051545919507)) (node (lf 93091568025198314593337364) (lf 7896026202248525037592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134155184259268) (lf 1135012667535769664) (lf 134155184259268) (lf 134155184259268)) (node (lf 1990771) (lf 8560117987306438590472) (lf 1990771) (lf 1990771))) (node (node (lf 10268893333) (lf 1134996726899245086) (lf 8707908139066776682552) (lf 10268893333)) (node (lf 12416639157) (lf 9297978755151535980574) (lf 12416639157) (lf 12416639157)) (node (lf 16980386013) (lf 1044920334828765192) (lf 16980386013) (lf 16980386013)) (node (lf 2056435) (lf 8560172032700990390284) (lf 2056435) (lf 2056435))) (node (node (lf 3154436103) (lf 963870386754863158) (lf 3154436103) (lf 3154436103)) (node (lf 12819292335) (lf 1008900880974069804) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 891802896575283236) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 7305649324896429572116) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 8560226080294565445652) (lf 1335431)) (node (lf 7046897703) (lf 1008911876090257472) (lf 7046897703) (lf 7046897703)) (node (lf 1663171) (lf 8855247898978539700270) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 891803996086911014) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020005387) (lf 3408215) (lf 7231952429390097743908) (lf 3020005387)) (node (lf 91277957880799342247591950) (lf 6420178589958019465240) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 61028331806791) (lf 9298122882434240004148) (lf 61028331806791) (lf 61028331806791)) (node (lf 110621361578709332567834670) (lf 1130538762238869612) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 774702703288090648) (lf 936849882931986480) (lf 1237015)) (node (lf 31339772796967) (lf 1080947480969461784) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 8855446073854818779212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007269) (lf 6124985642184786214924) (lf 2007269) (lf 2007269))) (node (node (lf 1288063580368977934) (lf 1080958479508570156) (lf 9076861048134287851600) (lf 1288063580368977934)) (node (lf 2056381) (lf 8855401012569777553438) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 891797947766325260) (lf 17114587295) (lf 17114587295)) (node (lf 8523849825) (lf 7674521152677973508110) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 747680007421476886) (lf 4630814725)) (node (lf 3020251147) (lf 1008918479804039244) (lf 3020251147) (lf 3020251147)) (node (lf 12027736546106338197510) (lf 9298023799943902789678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908965) (lf 108862053597232) (lf 1908965) (lf 1908965))) (node (node (lf 25840603750407) (lf 3408225) (lf 8707755005684329529380) (lf 25840603750407)) (node (lf 7583703087) (lf 774702704026288152) (lf 7583703087) (lf 7583703087)) (node (lf 1513271053890756686) (lf 8265060179407863906358) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856946257) (lf 7305586267904576503816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488019) (lf 1008913529116033048) (lf 1062958370958917680) (lf 100615985488019)) (node (lf 101717107859607) (lf 7084324430306089467934) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 8855446079352376918102) (lf 778333) (lf 778333)) (node (lf 16577880247) (lf 738667310608580620) (lf 16577880247) (lf 16577880247))) (node (node (lf 1581209) (lf 1008901980485607470) (lf 1581209) (lf 1581209)) (node (lf 4094074925) (lf 6715425585324827770924) (lf 4094074925) (lf 4094074925)) (node (lf 942115) (lf 1071941932995690510) (lf 942115) (lf 942115)) (node (lf 3219847) (lf 8560036925811680657422) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 8707691947592964833302) (lf 4764803079)) (node (lf 59926672416805) (lf 1008923975214694486) (lf 59926672416805) (lf 59926672416805)) (node (lf 127557309087940) (lf 8855446057362144362542) (lf 127557309087940) (lf 127557309087940)) (node (lf 68726792233005) (lf 891813891691561016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9597722761) (lf 3244399) (lf 9076843009546522525732) (lf 9597722761)) (node (lf 16308920467) (lf 6715425574329711493144) (lf 16308920467) (lf 16308920467)) (node (lf 1990867) (lf 9298239977124063477814) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 747672310840082440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48929945346069) (lf 864780749256523806) (lf 7674728341350577111096) (lf 48929945346069)) (node (lf 3825655861) (lf 810734799580200990) (lf 3825655861) (lf 3825655861)) (node (lf 1728667) (lf 747682759421771784) (lf 1728667) (lf 1728667)) (node (lf 16577798329) (lf 936825693676109836) (lf 16577798329) (lf 16577798329))) (node (node (lf 29140078338053) (lf 1008913530995081268) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592287) (lf 7896071249239915102252) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 1130504671606538262) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 8560226076996030562318) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 7305658340891777351716) (lf 13356032135)) (node (lf 1062944631225090188) (lf 1135030262339436640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 8265006135112823734324) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1130531063107223622) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 3391869) (lf 882796792335859750) (lf 14161207443)) (node (lf 99517816152213) (lf 9371765728147973521432) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269451923604) (lf 9298122889031309770816) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443662547) (lf 936823495189987336) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416393367) (lf 783720904101576748) (lf 8560226106682844512324) (lf 12416393367)) (node (lf 12953526453) (lf 7896071241543333707806) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1071941932593037320) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 8781541968785162420236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100617059360903) (lf 1008913531129298998) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 8265105209906579554348) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 1130517866685792292) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 6789149498030877360148) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 882786895388868628) (lf 155653)) (node (lf 1035923583015338118) (lf 1144014371850010678) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362543153) (lf 9298167914032467279916) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 1130533259848810532) (lf 7449944167) (lf 7449944167))) (node (node (lf 1188963496369373188) (lf 3539277) (lf 9002758795676143108132) (lf 1188963496369373188)) (node (lf 26941189349415) (lf 1144037463741677664) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 8265060178308352278580) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 1062963871671484496) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3556941843) (lf 3383707) (lf 9076680881059448520742) (lf 3556941843)) (node (lf 134702591025301) (lf 8855301930079440338968) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587159) (lf 9298239982621621616704) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329415221) (lf 1062924286098604040) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12416393353) (lf 864785690951942188) (lf 936857580050448454) (lf 12416393353)) (node (lf 499755) (lf 7896125284738862252062) (lf 499755) (lf 499755)) (node (lf 6376054863) (lf 698136016963354636) (lf 6376054863) (lf 6376054863)) (node (lf 1139548160517701820) (lf 1044912086343942156) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3457325) (lf 7231862349700968775702) (lf 1597587)) (node (lf 3825508361) (lf 1135012670153392192) (lf 3825508361) (lf 3825508361)) (node (lf 1459221259480481796) (lf 819750794927980590) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 1044926383417786406) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 3227993) (lf 8707691955289546227748) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 711652309242986520) (lf 131404458746023) (lf 131404458746023)) (node (lf 100948774286038799349235726) (lf 9298239976024551850036) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 8559928836122088685576) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836387863) (lf 819738699561877528) (lf 1098979471933243440) (lf 47830836387863)) (node (lf 65424633258007) (lf 9298122867041077215256) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 9372081008709192351820) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549813) (lf 6124994649384040972300) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546511) (lf 1144008871808360492) (lf 9076870070726705397868) (lf 10671546511)) (node (lf 1466539) (lf 9371954882630858309662) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 1130533258238197772) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389533793) (lf 7231862345302922264590) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 936831191234248726) (lf 10000375941)) (node (lf 11611234443) (lf 1135019264605519939) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 8855355985369596788782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 16845045808) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3195235) (lf 8560226089090658467876) (lf 9961593105863866925062)) (node (lf 7583834161) (lf 9371720692151699734552) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 1008906378532208694) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584211025) (lf 6125057697579801018376) (lf 7584211025) (lf 7584211025))) (node (node (lf 118209782210711) (lf 1134996726496591896) (lf 1062963868517138480) (lf 118209782210711)) (node (lf 135801968418967) (lf 9371720695450234617886) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827037) (lf 9372081014206750490710) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 747674507178983436) (lf 16577781943) (lf 16577781943))) (node (node (lf 303139) (lf 1135002771931029550) (lf 303139) (lf 303139)) (node (lf 1024061) (lf 8855247897879028072492) (lf 1024061) (lf 1024061)) (node (lf 1876163) (lf 85222083657748) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1044913185855242254) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3522881) (lf 936831191771381782) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 1080981571400237142) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127557309071496) (lf 9372080992216517935150) (lf 127557309071496) (lf 127557309071496)) (node (lf 139104127639757) (lf 1130531062167699512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155209) (lf 3309941) (lf 891803990382477350) (lf 1155209)) (node (lf 64324987412517) (lf 8264952076524132401176) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443400389) (lf 8265060184905422045248) (lf 16443400389) (lf 16443400389)) (node (lf 132507057856721) (lf 74772696662024) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48929945329673) (lf 963859941058854942) (lf 936849883469054008) (lf 48929945329673)) (node (lf 4362543157) (lf 9371756724247253647390) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1130504670667014152) (lf 8389402717) (lf 8389402717)) (node (lf 135256306679992) (lf 1107962482066325516) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 810742502000967812) (lf 1135014320561684532) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228243487) (lf 918828887218683948) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 747687706351681572) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 6789077440436839301140) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 7305739396888977145876) (lf 1106053)) (node (lf 3825524773) (lf 105564055650368) (lf 3825524773) (lf 3825524773)) (node (lf 106115624304824) (lf 9372080991117006307372) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 1130538757407031332) (lf 7986864231) (lf 7986864231))) (node (node (lf 1253513) (lf 3539279) (lf 936838887815643172) (lf 1253513)) (node (lf 61026184060967) (lf 1144046257687216240) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 963869282075787316) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 1071984265065775208) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268876947) (lf 3539327) (lf 8707800042780114944038) (lf 10268876947)) (node (lf 6936804533563976614036) (lf 7896125281440327368728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 1080976068271784012) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007283) (lf 639588116121894924) (lf 2007283) (lf 2007283))) (node (node (lf 1269899) (lf 94568939372588) (lf 1044949469739286608) (lf 1269899)) (node (lf 417835) (lf 9371864810638310735902) (lf 417835) (lf 417835)) (node (lf 6375989279) (lf 1130493675819008012) (lf 6375989279) (lf 6375989279)) (node (lf 115457101795695841518534718) (lf 6051198666989325418510) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3440943) (lf 8560027923010472411158) (lf 1409359877)) (node (lf 7046897713) (lf 1144019866924638272) (lf 7046897713) (lf 7046897713)) (node (lf 1876165) (lf 9297978763947629002798) (lf 1876165) (lf 1876165)) (node (lf 1908841) (lf 1071947981182058534) (lf 1908841) (lf 1908841))) (node (node (lf 13758472325) (lf 3359067) (lf 7674728330355460833316) (lf 13758472325)) (node (lf 1071952929991475342) (lf 9297870665461944008728) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 864791189248278582) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 6789068426640514777096) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 47832447049751) (lf 83568118751256) (lf 1044942872669356080) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 9371954879332323426328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 1144031961552699470) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975031351) (lf 7674521151578461880332) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966841503) (lf 864786796906020910) (lf 14966841503) (lf 14966841503)) (node (lf 2056347) (lf 7084333445201925619756) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 747682759824424974) (lf 843877) (lf 843877)) (node (lf 1729451534465237088) (lf 8560027918612425900046) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 1071939182068629526) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 117653516173379) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638077639) (lf 1080959575597367342) (lf 15638077639) (lf 15638077639)) (node (lf 16040943787) (lf 138004547862576) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3228009) (lf 9076734923155465437220) (lf 11745222795)) (node (lf 3557187603) (lf 7527055291976643887128) (lf 3557187603) (lf 3557187603)) (node (lf 1843409) (lf 8265105215404137693238) (lf 1843409) (lf 1843409)) (node (lf 62129722695761) (lf 738665111585325064) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551489900690) (lf 1143997876692082712) (lf 129749620555824) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 8264925058224903012382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 9372081028500401651824) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 7674593209172499939340) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 864790088998453300) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 7896026213243641315372) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 1130504671472320532) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 7674674275065304383502) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 1071939182068957206) (lf 11208302727)) (node (lf 95119232770189) (lf 1144031964036055126) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 8264961099116549947444) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823949) (lf 891820486613844036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 3277175) (lf 1062940778772693030) (lf 1204243)) (node (lf 64324987297813) (lf 7084369463003828371480) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832672917) (lf 963875879145553984) (lf 14832672917) (lf 14832672917)) (node (lf 132507124990160) (lf 7305739390291907379208) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10330573028832560988180) (lf 1008913529518686238) (lf 9002947957855609290808) (lf 10330573028832560988180)) (node (lf 11511056563710617616408) (lf 7896026205547059920926) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1024093) (lf 936833943771676680) (lf 1024093) (lf 1024093)) (node (lf 1040507) (lf 8560117989505461846028) (lf 1040507) (lf 1040507))) (node (node (lf 8412526040113556504708) (lf 864791188510081078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 9298077842039919706156) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 828752501791981604) (lf 6778560549) (lf 6778560549)) (node (lf 3162391) (lf 6125057704176870785044) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 7674728321559367811092) (lf 1597573)) (node (lf 3288653833) (lf 963877535526600768) (lf 3288653833) (lf 3288653833)) (node (lf 680003) (lf 810743595673223214) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 828753601303609382) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3342673) (lf 1071946878650023972) (lf 13624254603)) (node (lf 61026049777679) (lf 1144052852273938499) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 1144013269854961716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 1130538761970434152) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147957909) (lf 734173610880778264) (lf 9076861025044543668262) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 9371864807339775852568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 8855401037858544992332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 8559928838321111941132) (lf 16980549861) (lf 16980549861))) (node (node (lf 156136825651212) (lf 1008900885470511148) (lf 9003056057440805912656) (lf 156136825651212)) (node (lf 1548467) (lf 1134993975838097438) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 137998104920076) (lf 15101321375) (lf 15101321375)) (node (lf 1148555359906676926) (lf 675618012652552206) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 6789149499130388987926) (lf 2483134469)) (node (lf 10920940896786848202760) (lf 963882476215304259) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1630279) (lf 7896071250339426730030) (lf 1630279) (lf 1630279)) (node (lf 1908967) (lf 101163324604464) (lf 1908967) (lf 1908967))) (node (node (lf 1171471) (lf 3539291) (lf 7674737337554715590692) (lf 1171471)) (node (lf 35737416622125) (lf 6715389545532692463640) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791076940) (lf 9298023804341949300790) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1144045712696983726) (lf 6124994647185017716744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 118207768879251) (lf 1008889885857439768) (lf 936857579513495600) (lf 118207768879251)) (node (lf 101717107957927) (lf 6420241643651337650206) (lf 101717107957927) (lf 101717107957927)) (node (lf 189121973370904) (lf 1135039055815114830) (lf 189121973370904) (lf 189121973370904)) (node (lf 13798732086115580952630) (lf 7231862344203410636812) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1581215) (lf 107214061289518) (lf 1581215) (lf 1581215)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 891797947900542990) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 747675606690611214) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 7674674279463350894614) (lf 1006706695)) (node (lf 24741897609229) (lf 131948912164931) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027366537) (lf 8855401021365870575662) (lf 14027366537) (lf 14027366537)) (node (lf 68727060930605) (lf 135250333057072) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 3309933) (lf 1107975676206186532) (lf 96217938911371)) (node (lf 16308936883) (lf 8855220865286147522584) (lf 16308936883) (lf 16308936883)) (node (lf 5839151123) (lf 8855446061760190873654) (lf 5839151123) (lf 5839151123)) (node (lf 62129722499121) (lf 747672308155727880) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 783713201077731358) (lf 1071984262045827120) (lf 1253401)) (node (lf 9076653868811560468630) (lf 6715425577628246376478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 698140414741495816) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 828739301008605196) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351717) (lf 963869282075697204) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9371765739143089799212) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 738675561106538518) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 8560172033800502018062) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 747687701318516772) (lf 13355835527)) (node (lf 130304812884109) (lf 1080987063388209219) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 7527136372163099492404) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 1071964473856475204) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 3187075) (lf 7674674288259443916838) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 8264961083723387158552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120960373522580) (lf 1144019866924728384) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986913395) (lf 8707691939896383438856) (lf 7986913395) (lf 7986913395))) (node (node (lf 84122774184073) (lf 1134993975838007326) (lf 9076861034940148318264) (lf 84122774184073)) (node (lf 106115288719513) (lf 9371765731446508404766) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810637) (lf 1130531058946473992) (lf 1810637) (lf 1810637)) (node (lf 2056427) (lf 7674737324360576057356) (lf 2056427) (lf 2056427))) (node (node (lf 6912598055) (lf 963870381587324982) (lf 6912598055) (lf 6912598055)) (node (lf 12819292319) (lf 1080958476085739564) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 891802894427799588) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 7674584206371291693076) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 9076861015148939018260) (lf 1597575)) (node (lf 7046750217) (lf 1008913531800387648) (lf 7046750217) (lf 7046750217)) (node (lf 1728707) (lf 9297969756748374245422) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 891803993939427366) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167489035) (lf 3424599) (lf 7305739405685070168100) (lf 5167489035)) (node (lf 91277957943850287122169870) (lf 6641539518842936737816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 9371909858729212428340) (lf 44535523106831) (lf 44535523106831)) (node (lf 110620845065368920025317422) (lf 1099009161364930670) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 17044108140563) (lf 783715955561054232) (lf 101160975794224) (lf 17044108140563)) (node (lf 31339772698647) (lf 1134990677303214104) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 9298167931624653324364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 666609713886167052) (lf 16443547829) (lf 16443547829))) (node (node (lf 1288081172555022350) (lf 1080958476085649452) (lf 9076870055333542608976) (lf 1288081172555022350)) (node (lf 1564851) (lf 9298122870339612098590) (lf 1564851) (lf 1564851)) (node (lf 1144037465621446814) (lf 936833944040112140) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 8523849793) (lf 675618015336906766) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 9463472261) (lf 3473717) (lf 9076545764274534137878) (lf 9463472261)) (node (lf 3154468875) (lf 1080976071694614604) (lf 3154468875) (lf 3154468875)) (node (lf 12027736550504384708614) (lf 9371810776238875213870) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974505) (lf 138001997414448) (lf 1974505) (lf 1974505))) (node (node (lf 43432789794823) (lf 3440993) (lf 8781541981979301953572) (lf 43432789794823)) (node (lf 62126769446959) (lf 7895981166252251250712) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756684) (lf 8855355989767643299894) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856946225) (lf 7674521149379438624776) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171532435) (lf 1080953530968047640) (lf 1071965570347876400) (lf 118208171532435)) (node (lf 135802102669479) (lf 7895981169550786134046) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 9298167937122211463254) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 8560027917512914272268) (lf 17114783975) (lf 17114783975))) (node (node (lf 1843353) (lf 1008913530592428078) (lf 1843353) (lf 1843353)) (node (lf 499765) (lf 7084360466799689891884) (lf 499765) (lf 499765)) (node (lf 106994141370981130044981282) (lf 1130534357884059662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 8781397854696597929998) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3408193) (lf 8781478923887937257494) (lf 1543626759)) (node (lf 59926672416781) (lf 1008923970718318659) (lf 59926672416781) (lf 59926672416781)) (node (lf 114362498449544) (lf 9298167915131978907694) (lf 114362498449544) (lf 114362498449544)) (node (lf 110016382146554406048989228) (lf 936849887965347896) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171597) (lf 3285391) (lf 9076861023945032040484) (lf 1171597)) (node (lf 8929043885775664726162) (lf 7084360455804573614104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728659) (lf 9372026953419035902006) (lf 1728659) (lf 1728659)) (node (lf 7583965233) (lf 8560036922513145774088) (lf 7583965233) (lf 7583965233))) (node (node (lf 31337759301641) (lf 864777994370547742) (lf 8560172056890246201400) (lf 31337759301641)) (node (lf 31339772813337) (lf 7896017198347805163550) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 1130494775062216712) (lf 1663131) (lf 1663131)) (node (lf 16443580601) (lf 76971719917580) (lf 16443580601) (lf 16443580601))) (node (node (lf 88255274414894044026257412) (lf 1080962877555081268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 8265006130714777223212) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 891797948437413910) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 8781587005880947834894) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7674593222366639472676) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 1135030259721961539) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344237589254090412032012) (lf 8855301945472603127860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 1062958374113345606) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 8560172046994641551398) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 7527136356769936703512) (lf 103916265447589) (lf 103916265447589)) (node (lf 134155184144532) (lf 9371909865326282195008) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577880243) (lf 8560226073697495678984) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 878297596391964716) (lf 8781587035567761784900) (lf 101715094462601)) (node (lf 12416622745) (lf 8265006123018195828766) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 1130534357481406472) (lf 6510338135) (lf 6510338135)) (node (lf 139104664527069) (lf 936825694213242892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 127005875364007) (lf 1080963977066709046) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 8855401020266358947884) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 90170356072484) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 7231871355800711905300) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 936830091722620948) (lf 90119)) (node (lf 1035927981061849222) (lf 1144014369366499382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11806208975238779568176) (lf 9371954890327439704108) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986815079) (lf 1071946881670430756) (lf 7986815079) (lf 7986815079))) (node (node (lf 1122439) (lf 3359055) (lf 828752495148138532) (lf 1122439)) (node (lf 26941189349391) (lf 1135039058432458864) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323589) (lf 8855355988668131672116) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 127553751547992) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3556974613) (lf 3408255) (lf 7674737338654227218470) (lf 3556974613)) (node (lf 103915996881045) (lf 9298023787849274884120) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 9372026958916594040896) (lf 65426915254343) (lf 65426915254343)) (node (lf 1675407238955417700) (lf 9076861008551869251592) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 828746454143238280) (lf 918828887084204067) (lf 8560226107782356140102) (lf 828746454143238280)) (node (lf 516147) (lf 8265060166213724373022) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 698139315498287116) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 8707908114877520871436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 7305649325995941199894) (lf 7158066364012550996100)) (node (lf 7046897701) (lf 1135012667535679552) (lf 7046897701) (lf 7046897701)) (node (lf 1679557) (lf 7896026214343152943150) (lf 1679557) (lf 1679557)) (node (lf 16577781927) (lf 1130531060959739942) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988683) (lf 3277145) (lf 8781478931584518651940) (lf 11610988683)) (node (lf 131403384938639) (lf 7895918115857467949080) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 9372026952319524274228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735727) (lf 5534689829625983565832) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447000599) (lf 864780748853870616) (lf 1107986671322202160) (lf 47832447000599)) (node (lf 65424633159703) (lf 9371909843336049639448) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917328870719638) (lf 1008923970718318670) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547829) (lf 675616913140924428) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095703) (lf 810743601377476654) (lf 9076897092324469669996) (lf 12819095703)) (node (lf 1466523) (lf 9298239963929923944478) (lf 1466523) (lf 1466523)) (node (lf 15101321425) (lf 1071941932861472780) (lf 15101321425) (lf 15101321425)) (node (lf 8389533761) (lf 7305649321597894688782) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 82469278056470) (lf 11074117765)) (node (lf 15772000427) (lf 1144026466477916236) (lf 15772000427) (lf 15772000427)) (node (lf 14027382981) (lf 9298077843139431333934) (lf 14027382981) (lf 14027382981)) (node (lf 15906726091) (lf 127553751547952) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961593105864873598986) (lf 3309923) (lf 8707800041680603316260) (lf 9961593105864873598986)) (node (lf 11216124835161333678124) (lf 6641611576436974796824) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15101206733) (lf 1080963973643878454) (lf 15101206733) (lf 15101206733)) (node (lf 7584210993) (lf 738665108900970504) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782145159) (lf 1134990677303123992) (lf 1071971067906097200) (lf 118209782145159)) (node (lf 135802505322663) (lf 6641611579735509680158) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 9298240000213807661152) (lf 1810643) (lf 1810643)) (node (lf 16577650871) (lf 6789149493632830849036) (lf 16577650871) (lf 16577650871))) (node (node (lf 319523) (lf 1144009973803499566) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 9297969755648862617644) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 137998641790996) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 1062927584633159694) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 8560226081394077073430) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 1135024764781297750) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 7084369478396991160372) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639725) (lf 1062950677531951160) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1712269) (lf 3162487) (lf 936839987327270950) (lf 1712269)) (node (lf 31339638464533) (lf 8855247886883911794712) (lf 31339638464533) (lf 31339638464533)) (node (lf 14161584277) (lf 8855355995265201438784) (lf 14161584277) (lf 14161584277)) (node (lf 1085498367919587536) (lf 1044909887320358920) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 48932092846101) (lf 963857187447791646) (lf 8560226100085774745656) (lf 48932092846101)) (node (lf 35737953542169) (lf 7084369466302363254814) (lf 35737953542169) (lf 35737953542169)) (node (lf 794717) (lf 882790748243132424) (lf 794717) (lf 794717)) (node (lf 16510681272) (lf 7231952416195958210572) (lf 16510681272) (lf 16510681272))) (node (node (lf 1026919682631049378) (lf 1144013272338382900) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341871) (lf 7896125292435443646508) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 1130494776941264932) (lf 7315693605) (lf 7315693605)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 828743701202665492) (lf 1138821)) (node (lf 2617548809) (lf 105558351306816) (lf 2617548809) (lf 2617548809)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 91269867372582) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3178833) (lf 90165859450916) (lf 1006739467)) (node (lf 61026184060943) (lf 1144046255204073539) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 1008905279020580916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 1130534363923857512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12147925139) (lf 3178881) (lf 8781587019075087368230) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 8265060162915189489688) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 1135019264605536332) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662517) (lf 7305550241306580729868) (lf 16443662517) (lf 16443662517))) (node (node (lf 156134677839884) (lf 107213927071788) (lf 1107999865461997648) (lf 156134677839884)) (node (lf 1007667) (lf 963857187447881758) (lf 1007667) (lf 1007667)) (node (lf 8523603999) (lf 747682759690207244) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443678942) (lf 6789068429939049660430) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 8781388851895389683734) (lf 2483101701)) (node (lf 7046832137) (lf 1144021520621748288) (lf 7046832137) (lf 7046832137)) (node (lf 1613957) (lf 9371765740242601426990) (lf 1613957) (lf 1613957)) (node (lf 1621357445551800420) (lf 1130534359494672422) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13758734477) (lf 3391835) (lf 882795692824231972) (lf 13758734477)) (node (lf 1071961176664260750) (lf 9371657641756916432920) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434573) (lf 7896071254737473241142) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 7674512142180183867400) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517438318590189256710) (lf 963853888912646168) (lf 1062957271447273520) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 9298239960631389061144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 1080987063388209230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390102) (lf 6125057699778824273932) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 8191210140077751713934) (lf 864786790463569966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 7527055302971760164908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876645) (lf 85221681004558) (lf 876645) (lf 876645)) (node (lf 1729451534465237056) (lf 8781388847497343172622) (lf 1729451534465237056) (lf 1729451534465237056)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 1098960780235505686) (lf 13221798021)) (node (lf 1417261) (lf 117660831105102) (lf 1417261) (lf 1417261)) (node (lf 14027382921) (lf 1135002771931119662) (lf 14027382921) (lf 14027382921)) (node (lf 9224444023324234301610) (lf 130852286480432) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480967) (lf 3260777) (lf 1044925280483475492) (lf 10671480967)) (node (lf 7717953587) (lf 783709903281045528) (lf 7717953587) (lf 7717953587)) (node (lf 1974481) (lf 8855401025763917086774) (lf 1974481) (lf 1974481)) (node (lf 62129722695729) (lf 8560027915313891016712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026202252887867526) (lf 774708756708950046) (lf 134148203937840) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 8855220868584682405918) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 698134917183275016) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 747674509863337996) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 918841538447507508) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 8264961094718503436332) (lf 16980091061) (lf 16980091061)) (node (lf 1892515) (lf 891797948303196180) (lf 1892515) (lf 1892515)) (node (lf 3383707) (lf 8560117990604973473806) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 8781695096670051434518) (lf 13355786375)) (node (lf 130303739125925) (lf 1144031961552699459) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053954476615417994) (lf 8855256909476329340980) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823917) (lf 936856485035114564) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 3309943) (lf 1098969576328527910) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 7527091320773662916632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443482261) (lf 1008911876090347584) (lf 16443482261) (lf 16443482261)) (node (lf 132507124957392) (lf 7674674271766769500168) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10330573028832560988168) (lf 1080953531370700830) (lf 1044936275599753272) (lf 10330573028832560988168)) (node (lf 106115288719541) (lf 8264961087021922041886) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843421) (lf 1130517864806744072) (lf 1843421) (lf 1843421)) (node (lf 2072827) (lf 8707691942095406694412) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 918834384642531382) (lf 1368103) (lf 1368103)) (node (lf 12953575583) (lf 9371864818334892130348) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 1130504672546062372) (lf 15906709733) (lf 15906709733)) (node (lf 3277079) (lf 738671705970737172) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 7674737328758622568468) (lf 1138823)) (node (lf 7046832167) (lf 1008911876090232867) (lf 7046832167) (lf 7046832167)) (node (lf 1614019) (lf 7896017207143898185774) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1130504672680280102) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 1098968476816900132) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 1144052856904466556) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 8265105214304626065460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291503) (lf 1071986464089030764) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147925125) (lf 711652308504789016) (lf 882806686598234160) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 963853888912998424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 9298122895628379537484) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072821) (lf 8781289767206029213708) (lf 2072821) (lf 2072821))) (node (node (lf 1279072875734794252) (lf 1008900880973979692) (lf 9076843033735778336848) (lf 1279072875734794252)) (node (lf 1548459) (lf 1144001175227056158) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 828747552983023628) (lf 17114587351) (lf 17114587351)) (node (lf 9408965512754617893054) (lf 6789077437138304417806) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 7231871356900223533078) (lf 4630618117)) (node (lf 1400875) (lf 1008918477656555596) (lf 1400875) (lf 1400875)) (node (lf 12027736550504854511682) (lf 8265006131814288850990) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145189) (lf 138001057775664) (lf 16175145189) (lf 16175145189))) (node (node (lf 25840603750411) (lf 3318163) (lf 891802892078989348) (lf 25840603750411)) (node (lf 62125695688749) (lf 7084324427007554584600) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271052884099148) (lf 9371810780636921724982) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1974385) (lf 675614714117668872) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879239) (lf 1008895936929988632) (lf 108857557303344) (lf 118207768879239)) (node (lf 105015777091751) (lf 6641602572536254922782) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549291054346977304) (lf 1144046255204073550) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 17114783987) (lf 7305649320498383061004) (lf 17114783987) (lf 17114783987))) (node (node (lf 1843359) (lf 963865983540813870) (lf 1843359) (lf 1843359)) (node (lf 532541) (lf 8855220876281263800364) (lf 532541) (lf 532541)) (node (lf 843811) (lf 1044920335231418382) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 6789149494732342476814) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 828744800714293270) (lf 1543577607)) (node (lf 59926403964941) (lf 131954482479182) (lf 59926403964941) (lf 59926403964941)) (node (lf 15637979273) (lf 9298122879135705120814) (lf 15637979273) (lf 15637979273)) (node (lf 62129722466349) (lf 138005219033136) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 3342701) (lf 8707908128071660404772) (lf 96217938911367)) (node (lf 12282388627) (lf 9297942723055982067736) (lf 12282388627) (lf 12282388627)) (node (lf 12470512451469747699730) (lf 9298167919530025418806) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7584161873) (lf 6789149491433807593480) (lf 7584161873) (lf 7584161873))) (node (node (lf 13745439023113) (lf 810737553727979550) (lf 1108015258624950320) (lf 13745439023113)) (node (lf 1515577) (lf 7084360459103108497438) (lf 1515577) (lf 1515577)) (node (lf 1728715) (lf 738675560167014408) (lf 1728715) (lf 1728715)) (node (lf 16577896681) (lf 882782497342357516) (lf 16577896681) (lf 16577896681))) (node (node (lf 3557138469) (lf 1008905283517022260) (lf 3557138469) (lf 3557138469)) (node (lf 4362592311) (lf 7527136367765052981292) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 85222217875478) (lf 1990851) (lf 1990851)) (node (lf 3260681) (lf 7674737325460087685134) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 6789149506826970382372) (lf 11208417415)) (node (lf 846771849111306380) (lf 1080987068958376032) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162573) (lf 864790089736650804) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 1044943975603830854) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 3219847) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 101716973740197) (lf 8855256894083166552088) (lf 101716973740197) (lf 101716973740197)) (node (lf 134155184259220) (lf 8265105220901695832128) (lf 134155184259220) (lf 134155184259220)) (node (lf 7852679251) (lf 9076626821371245559816) (lf 7852679251) (lf 7852679251))) (node (node (lf 101715094462613) (lf 1144003926154002462) (lf 7674737355146901635140) (lf 101715094462613)) (node (lf 12953526455) (lf 7527136360068471586846) (lf 12953526455) (lf 12953526455)) (node (lf 2072797) (lf 1062934733338279944) (lf 2072797) (lf 2072797)) (node (lf 2072701) (lf 891789697939456012) (lf 2072701) (lf 2072701))) (node (node (lf 3691307015) (lf 1008906383028650038) (lf 3691307015) (lf 3691307015)) (node (lf 17114325175) (lf 1135001672419491884) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 1130512369127571492) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8560027921910960783380) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 6125057705276382412822) (lf 1204363)) (node (lf 3825606693) (lf 1080969474624847936) (lf 3825606693) (lf 3825606693)) (node (lf 1613893) (lf 9371756733043346669614) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1130512369261789222) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020005381) (lf 3539287) (lf 7674674287159932289060) (lf 3020005381)) (node (lf 91277957943850287122137102) (lf 6715326495137909162008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 8855446060660679245876) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 630578717843881992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 30238247673875) (lf 783709902542848024) (lf 1044936275599491120) (lf 30238247673875)) (node (lf 65424767508519) (lf 1143997876692172824) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804653068487) (lf 9371954907919625748556) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007221) (lf 6789068428839538032652) (lf 2007221) (lf 2007221))) (node (node (lf 1288081174635470870) (lf 1080971124496269356) (lf 1108015258624950360) (lf 1288081174635470870)) (node (lf 1564843) (lf 9371909846634584522782) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 85221547114508) (lf 1843297) (lf 1843297)) (node (lf 8523751521) (lf 6125057700878335901710) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 828744798566744086) (lf 10000343173)) (node (lf 7181033515) (lf 1080976068271767619) (lf 7181033515) (lf 7181033515)) (node (lf 15503909063) (lf 918829986730311726) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 114359611818032) (lf 1925227) (lf 1925227))) (node (node (lf 43433863667727) (lf 3514795) (lf 9002902910864219226148) (lf 43433863667727)) (node (lf 4362477613) (lf 8264916047727113371672) (lf 4362477613) (lf 4362477613)) (node (lf 15101206733) (lf 9298077847537477845046) (lf 15101206733) (lf 15101206733)) (node (lf 7584211049) (lf 675614716802023432) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782145171) (lf 1080947480969371672) (lf 1107994367903711280) (lf 118209782145171)) (node (lf 135802102669463) (lf 8264916051025648255006) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 9371954913417183887446) (lf 1007709) (lf 1007709)) (node (lf 17114783959) (lf 8781388846397831544844) (lf 17114783959) (lf 17114783959))) (node (node (lf 15101075609) (lf 1080959579020197934) (lf 15101075609) (lf 15101075609)) (node (lf 8389107765) (lf 810742496161595436) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 738675560972320788) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 828740400520232974) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3440961) (lf 7674728322658879438870) (lf 2617368583)) (node (lf 59926403915789) (lf 1008923977362178134) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476048404616) (lf 9371954891426951331886) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 139104396091627) (lf 1130517868027969592) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171593) (lf 3309935) (lf 9076870031144286797860) (lf 1171593)) (node (lf 1482805) (lf 7527082313574408159256) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 9372080996614564446262) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 9002758780282980319240) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48929945346057) (lf 918821190502998046) (lf 8707746009480191049784) (lf 48929945346057)) (node (lf 4362543159) (lf 8264952079822667284510) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956932425629850) (lf 85221278351368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16510779624) (lf 1044912086343614476) (lf 16510779624) (lf 16510779624))) (node (node (lf 99517413499013) (lf 1080962874132160564) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309039) (lf 8855301941074556616748) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1044920335768289302) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 9076861011850404134926) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3375437) (lf 747687704002871332) (lf 1122313)) (node (lf 8707709974640019669132) (lf 1135030264486920288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 9298023803242437673012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 1098987171132375110) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 3506557) (lf 8707745999584586399782) (lf 1220629)) (node (lf 103916265447573) (lf 864774696573861912) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 9002947931467330224136) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268876937) (lf 810742501865848876) (lf 8707908145663846449220) (lf 10268876937)) (node (lf 12953526425) (lf 8855301933377975222302) (lf 12953526425) (lf 12953526425)) (node (lf 6510338127) (lf 1098963530357309448) (lf 6510338127) (lf 6510338127)) (node (lf 1139548161054703836) (lf 8560226075896518934540) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 127005338427527) (lf 1080963973643788342) (lf 127005338427527) (lf 127005338427527)) (node (lf 9371810785588483047582) (lf 9298122878036193493036) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547813) (lf 1044925283906158628) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 7674593213570546450452) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155659) (lf 3473695) (lf 81369766428692) (lf 155659)) (node (lf 8486322024707295297670) (lf 918839888039215168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 9298239971626505338924) (lf 12953575609) (lf 12953575609)) (node (lf 7047274567) (lf 1130534359360454692) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778629) (lf 3408207) (lf 882795691481890852) (lf 10268778629)) (node (lf 61026184060971) (lf 1135039055815114819) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323533) (lf 9298077846437966217268) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007367613317292) (lf 129752774836312) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3556941829) (lf 3441023) (lf 936839987864404006) (lf 3556941829)) (node (lf 134702859460757) (lf 9371810764144247308312) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106488855) (lf 9372081002112122585152) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675403390463279156) (lf 6051171644292049518604) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1302683) (lf 918828892922937388) (lf 9076734941847163109446) (lf 1302683)) (node (lf 516139) (lf 8855355976573503766558) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 698140415009931276) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 8781695091172493295628) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3359023) (lf 7674584207470803320854) (lf 1089541)) (node (lf 7046733833) (lf 1135014321366990912) (lf 7046733833) (lf 7046733833)) (node (lf 15369609413) (lf 8264961095818015064110) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 1062940781927301158) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758472331) (lf 3293529) (lf 9076626836764408348708) (lf 13758472331)) (node (lf 855780147877691534) (lf 8264852997332330070040) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644899552838074382) (lf 9372080995515052818484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203773485231) (lf 6124985639985762959368) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327059) (lf 864774695835664408) (lf 936856480001851440) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 8855446045267516456984) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 1080981565829988430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 6789077436038792790028) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 819750800632234030) (lf 14966579351) (lf 14966579351)) (node (lf 1400987) (lf 9372026940224896368670) (lf 1400987) (lf 1400987)) (node (lf 15101305041) (lf 738675560569667598) (lf 15101305041) (lf 15101305041)) (node (lf 8389402689) (lf 7674584203072756809742) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 1044917583901753366) (lf 13221601413)) (node (lf 11745452171) (lf 1144026463994478659) (lf 11745452171) (lf 11745452171)) (node (lf 15637995717) (lf 963865983540903982) (lf 15637995717) (lf 15637995717)) (node (lf 15906726059) (lf 138004279394352) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961593105864873598982) (lf 3178857) (lf 8781587017975575740452) (lf 9961593105864873598982)) (node (lf 1466419) (lf 6715398552731947221016) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 1135007169977630774) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 6789140484234552836104) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6715326495144419672198) (lf 1135014318682636312) (lf 1107999865461932080) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 6715398556030482104350) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 9372026976508780085344) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 7231871351402665394188) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 352291) (lf 819754099167117364) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 9371756731943835041836) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 828747553519894548) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 1071934784022118414) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 8781587010278994346006) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 1135024762163740739) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 7527091336166825705524) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1071957876786708536) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1712265) (lf 3211639) (lf 91265371078694) (lf 1712265)) (node (lf 64325255864357) (lf 9297969744653746339864) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443400341) (lf 9298077853035035983936) (lf 16443400341) (lf 16443400341)) (node (lf 132507124990184) (lf 1062924286098276360) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 48932092846089) (lf 1008895937332641822) (lf 8707800052675719594040) (lf 48932092846089)) (node (lf 3825639449) (lf 7527091324072197799966) (lf 3825639449) (lf 3825639449)) (node (lf 8389369933) (lf 891797947497889800) (lf 8389369933) (lf 8389369933)) (node (lf 16376463544) (lf 7305739392490930634764) (lf 16376463544) (lf 16376463544))) (node (node (lf 1026915284114751620) (lf 1144013269854871604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523341855) (lf 8265060173910305767468) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 90170355744804) (lf 7852564549) (lf 7852564549)) (node (lf 3326223) (lf 7674521155976508391444) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 8781478922788425629716) (lf 1204357)) (node (lf 7046750245) (lf 963875884313002048) (lf 7046750245) (lf 7046750245)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 91267719888934) (lf 7986798663) (lf 7986798663))) (node (node (lf 2885787659) (lf 3211601) (lf 1044925280483147812) (lf 2885787659)) (node (lf 25841409253391) (lf 1144046259834699888) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 1080962874132250676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 1099005862830047336) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516071190661) (lf 3211649) (lf 9076734924254977064998) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 8855355973274968883224) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003799) (lf 1144026463994495052) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549875) (lf 7674485122781442850828) (lf 16980549875) (lf 16980549875))) (node (node (lf 156136825323532) (lf 963864884029186092) (lf 8707908152260916215888) (lf 156136825323532)) (node (lf 11585104751533025017898) (lf 1008893184392675358) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321431) (lf 1130494775330652172) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678910) (lf 7231790287708884205582) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 9076536757075279380502) (lf 4630585349)) (node (lf 7046897673) (lf 112161125417036) (lf 7046897673) (lf 7046897673)) (node (lf 15369609413) (lf 7527136368864564609070) (lf 15369609413) (lf 15369609413)) (node (lf 16175145191) (lf 1130538757541249062) (lf 16175145191) (lf 16175145191))) (node (node (lf 112711552835717) (lf 3440987) (lf 8560172045895129923620) (lf 112711552835717)) (node (lf 1071961176664227982) (lf 6420241640352802766872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192783) (lf 8265006136212335362102) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374702) (lf 666607517547266056) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 84023517546404981246148614) (lf 963859940656201752) (lf 1071964470836232240) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 9372026936926361485336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 1135030259721961550) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386258998) (lf 738667307924226060) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1302681) (lf 918829992434565166) (lf 1302681) (lf 1302681)) (node (lf 1548349) (lf 783720898397323308) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 828747553117241358) (lf 942181) (lf 942181)) (node (lf 1729451534465105984) (lf 9002749776382260445198) (lf 1729451534465105984) (lf 1729451534465105984)))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 1107967979624464406) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 123151745400899) (lf 26941055131685) (lf 26941055131685)) (node (lf 15637995657) (lf 1144009971320078382) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 138004682096688) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3309929) (lf 1062939679261392932) (lf 11745222791)) (node (lf 12282405043) (lf 7895990173451506008088) (lf 12282405043) (lf 12282405043)) (node (lf 16175079633) (lf 9298122883533751631926) (lf 16175079633) (lf 16175079633)) (node (lf 7584194641) (lf 8707601867903835865096) (lf 7584194641) (lf 7584194641))) (node (node (lf 7896026205551489900678) (lf 774706001822973982) (lf 135247849783344) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 9297942726354516951070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 698136016694919176) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 8560036924712169029644) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 107214463942708) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 8855256905078282829868) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 1044920335634071572) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 7674728318260832927758) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 9076861016248450646038) (lf 10134610055)) (node (lf 130304812884133) (lf 1144031966183538774) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 9297978767246163886132) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1044942876092203076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5570224147) (lf 3342711) (lf 1107976775717486630) (lf 5570224147)) (node (lf 93091568025198314593337380) (lf 819738700300075032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443285653) (lf 1080969471202017344) (lf 16443285653) (lf 16443285653)) (node (lf 132506990739664) (lf 828737104132898824) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10330573028832560971784) (lf 1080950779504255006) (lf 1062950674377670712) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 8855256897381701435422) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305037) (lf 85221278679048) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 7674728317161321299980) (lf 2089211) (lf 2089211))) (node (node (lf 3691372583) (lf 100060793167926) (lf 3691372583) (lf 3691372583)) (node (lf 17114341567) (lf 963864884029276204) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 882795697320525860) (lf 16443580645) (lf 16443580645)) (node (lf 3326231) (lf 6789140490831622602772) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 936830092259754004) (lf 1204359)) (node (lf 3825524745) (lf 1008911880586788928) (lf 3825524745) (lf 3825524745)) (node (lf 1630403) (lf 8264952088618760306734) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 882796796832153638) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3359063) (lf 1107975676205858852) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 6346391613663047041048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 8855401024664405458996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 1108015261108060268) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 810731505810817156) (lf 774708756306296856) (lf 891813885987192880) (lf 810731505810817156)) (node (lf 1499191) (lf 1008889885857792024) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 9371909871923351961676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 6051198665889813790732) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 1008913530458210348) (lf 8781713142954398154832) (lf 1302559)) (node (lf 1548443) (lf 8265105202209998159902) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 882790748511567884) (lf 14967038111) (lf 14967038111)) (node (lf 8523849841) (lf 7231799294908138962958) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 7674593214670058078230) (lf 4630683653)) (node (lf 3154485291) (lf 1008918473160097859) (lf 3154485291) (lf 3154485291)) (node (lf 12027664488512300269574) (lf 8855301942174068244526) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 107762541953072) (lf 16175145189) (lf 16175145189))) (node (node (lf 43432789794827) (lf 3375457) (lf 8560181053094384680996) (lf 43432789794827)) (node (lf 4362477615) (lf 7527046284777389129752) (lf 4362477615) (lf 4362477615)) (node (lf 12396716473473078771788) (lf 7896125297933001785398) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946281) (lf 6789077433839769534472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782161559) (lf 1008889885857701912) (lf 1044943972181000240) (lf 118209782161559)) (node (lf 105015777091735) (lf 6715389548831227346974) (lf 105015777091735) (lf 105015777091735)) (node (lf 189122443157528) (lf 1144052852273938510) (lf 189122443157528) (lf 189122443157528)) (node (lf 16577880279) (lf 7674584201973245181964) (lf 16577880279) (lf 16577880279))) (node (node (lf 15101075615) (lf 1008901984982138926) (lf 15101075615) (lf 15101075615)) (node (lf 8389140541) (lf 9297942734051098345516) (lf 8389140541) (lf 8389140541)) (node (lf 876611) (lf 1062934733740933134) (lf 876611) (lf 876611)) (node (lf 3195139) (lf 7674593210272011567118) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 8560117995003019984918) (lf 2617319431)) (node (lf 26941055082509) (lf 138546787237955) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077577) (lf 9371909855430677545006) (lf 15638077577) (lf 15638077577)) (node (lf 59930162339885) (lf 882806692436803640) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 783713206178758790) (lf 3162479) (lf 8781695104366632828964) (lf 783713206178758790)) (node (lf 16308953267) (lf 9371729699350954491928) (lf 16308953267) (lf 16308953267)) (node (lf 1761491) (lf 9371954895824997842998) (lf 1761491) (lf 1761491)) (node (lf 7584161841) (lf 7674593206973476683784) (lf 7584161841) (lf 7584161841))) (node (node (lf 31337759301653) (lf 819741998096760862) (lf 7305793459875714990136) (lf 31337759301653)) (node (lf 35737953558581) (lf 7527082316872943042590) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 1130493675550572552) (lf 2056403) (lf 2056403)) (node (lf 16577896633) (lf 891789696731316236) (lf 16577896633) (lf 16577896633))) (node (node (lf 3020201989) (lf 1008905279020490804) (lf 3020201989) (lf 3020201989)) (node (lf 4362592303) (lf 864785691690139692) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 828747553654112278) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 936826793724870670) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 7231871364596804927524) (lf 13355901063)) (node (lf 1062952877763674276) (lf 1135030259721961507) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 7896071253637961613364) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1044943973456347206) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 3375485) (lf 7674728331454972461094) (lf 12013723795)) (node (lf 101716973740181) (lf 9297978751853001097240) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154513055892) (lf 8855401031261475225664) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577896691) (lf 7674737322161552801800) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893321) (lf 1144001175226966046) (lf 936856480538820676) (lf 10268893321)) (node (lf 12416639129) (lf 864777995108745246) (lf 12416639129) (lf 12416639129)) (node (lf 16980353229) (lf 1130533257969762312) (lf 16980353229) (lf 16980353229)) (node (lf 8389566573) (lf 8560181039900245147660) (lf 8389566573) (lf 8389566573))) (node (node (lf 88859811120685952352403462) (lf 1008906378532118582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 1144008871808450604) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 936838892849070116) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 747678905225494548) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3375405) (lf 738672805482364950) (lf 1335435)) (node (lf 3288637449) (lf 1080969471201927232) (lf 3288637449) (lf 3288637449)) (node (lf 1459208065340948484) (lf 7084369475098456277038) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040911047) (lf 936839992360697894) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167489029) (lf 3178841) (lf 828752497295687716) (lf 5167489029)) (node (lf 91277957943849737030778894) (lf 7084261376612771282968) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197523471) (lf 9298167918430513791028) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 6051171642093026263048) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830433718291) (lf 810737553325326360) (lf 1062950674377408560) (lf 47830433718291)) (node (lf 65424767508503) (lf 8265105198911463276568) (lf 65424767508503) (lf 65424767508503)) (node (lf 122609976533143) (lf 9298239989218691383372) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 7305577262904345001996) (lf 16980549861) (lf 16980549861))) (node (node (lf 1288081174635470862) (lf 1135001675037114412) (lf 8781713156148537688168) (lf 1288081174635470862)) (node (lf 1564827) (lf 8855446048566051340318) (lf 1564827) (lf 1564827)) (node (lf 6510338129) (lf 1044920335097200652) (lf 6510338129) (lf 6510338129)) (node (lf 8523751489) (lf 738668407435853838) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 882787994900496406) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 1080976073842098252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430036103) (lf 7896125293534955274286) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 138002668585008) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 3539297) (lf 9076689887159191650340) (lf 9961448981879698046982)) (node (lf 7583703085) (lf 8855211858086892765208) (lf 7583703085) (lf 7583703085)) (node (lf 16174948557) (lf 9371864823832450269238) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 8559964864919107715080) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488007) (lf 1080971123154092056) (lf 114355115524144) (lf 100615985488007)) (node (lf 100617327796375) (lf 8855211861385427648542) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 9298239994716249522262) (lf 1007711) (lf 1007711)) (node (lf 17114783927) (lf 9002749775282748817420) (lf 17114783927) (lf 17114783927))) (node (node (lf 1843393) (lf 1080959575597277230) (lf 1843393) (lf 1843393)) (node (lf 499757) (lf 7896017206044386557996) (lf 499757) (lf 499757)) (node (lf 1925349) (lf 747682760227078164) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 882783596853985294) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3473729) (lf 7674737329858134196246) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 1080981569252753494) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127556637982856) (lf 9298239972726016966702) (lf 127556637982856) (lf 127556637982856)) (node (lf 132507057873101) (lf 101165472350264) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026924169) (lf 3482023) (lf 828753594659766310) (lf 14026924169)) (node (lf 31339638579237) (lf 810731501045317656) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 918839882334961728) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 828737101985349640) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 48932092846103) (lf 86866653634590) (lf 8781532985775163473976) (lf 48932092846103)) (node (lf 35737953558553) (lf 8855247890182446678046) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 137997836484616) (lf 1810525) (lf 1810525)) (node (lf 135256306679992) (lf 1062926485121531916) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 125906229502117) (lf 1135006073083625524) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309023) (lf 9298023798844391161900) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1062934734277804054) (lf 7047258181) (lf 7047258181)) (node (lf 3162383) (lf 6051207677487115059220) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1677795335) (lf 3391821) (lf 8560036937906308562980) (lf 1677795335)) (node (lf 1062952877763625100) (lf 1144037461594194016) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939107644646129676) (lf 9371810779537410097204) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 1044949473161969744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677893651) (lf 3539325) (lf 8781532975879558823974) (lf 1677893651)) (node (lf 101716973625493) (lf 7896071238244798824472) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 9298167925027583557696) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 9076734907762302648328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416393365) (lf 878300894926897196) (lf 8781695121958818873412) (lf 12416393365)) (node (lf 864792845495992472) (lf 9298023791147809767454) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8523620447) (lf 1107970729612066824) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703804) (lf 8707800028486463782924) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 819750800901554310) (lf 1135007172595253302) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1581121) (lf 9371909854331165917228) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1130531060825522212) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 8560036929110215540756) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p41125 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc418b832520f607349154421a16649643198455218242ac210907b259e427227bc4f70a8a13ea210c40f039a081418b83472196183c28280e31e6e00d406e8fa700be4a94439887911ea22d443488ed0b661cc42d7842108ee4aac86248a7806e14cc45088a711ea22d443488ed084616bc3985259a13a496494cd2cf20f5496694c90b3204e4304283909d02be18cc31d81cd040a080c96d8b2101c6422c16182bf15fe496455d52e1878e09d294cd0b3204e4304283909d02be018c970907b06364a62970d0b3204e4304283909d02be18cc03181cd040a0c5c94cd29925bf03b496ec12f0a661fbc42b88a8a5b71d1429452d9a54614aa96bc43925ab030c969c7e310e94b462df86aca59f084484552cd87460a9a965c0dd1f4d4b2601b80ed084604bc43392c791e61faa95fc879257e1cc2962c33d02950bde17e82f707594b0e31f865aa56f172c2e680248fdb1aac399c7350bb10d1602c92a486830d041a283ac8e5f430c96192b7213a4ae43ad90c92182432c0e6861b040a48bc18b90270fda42cc399815d00aa1cba3f6c15d0c1e1fb2961c75925754b0642b88eea57f22d447652bd839a0812437c02f0a561c143e0c7c110dd1cbe017852b0e5e020a95dd2b72139237643c869b116a237295cd07b0426422a3f6c059081e141c21d887110ee23cc46d87cf0fda000e0418003025d4ade114908aa56b190c34052b386760812958c40d005e108a957c6430d5948860ba9220a55b1b7430a86aca5571e1c3c490c70dba483a92fc7f710051cce22390aa8e5f497c43445b38e6616cc39752a9805e14aa953c61b245d4a96207860f0a0a10ea951d1e710e54a862a7848ca53f18743a9929d8b9e1aca295c40d0bce108a294c5290a9a14aa94dc4d70a4d17ee37b85fb0bb14a660be8ff2a52f183c288843a86a3069c93e434f869e0e6c1a85295817e205640a87e391d21f8a949c00f0016051a948c00b02910c5646d87ec86230c541c98310a3cb01e48f248c38b761cb446188f511cd4a3e9478c7d07822eea947c3b707620ecc5e2414f8a92150c1fa87908297053c00b814aa51b1cfc34c528b839601140f1528986ce0d641b18aea8d0f03cc08b46838d0e16fc341479387320e443c95287897a15bc24b482391be208a942c23705354a0e2ff81ea89cb13942ae5281953e2a6c1ab8a9ca4ff0fc41a4527d81e6052293dc5f723a949e632186848d6f450c8a286b72281081e3128206a4ef0fac8ff485592160e3c4328854a4eb0cac939c907108723c4421527189b21bfa937c11709e949b647a88e0a4d70bdc08b5269839e090c01252678c2610e62078438a4cb0b3c1d65263839a18842ec52618c4201ac101525f91ea1f42419c8e910654976929888ca4b709041535259878e238a92bc1c3101a076a92ac40d084110d62078434a4a723cc43852518a96156c247524f881a177c210524d8d5a09041d6524b8e461e0223dc4650ac211ea924c59907f61e4a923c573084a123a922c76f0b2a1d443c8524387be04840ce524187c602f40cf523f8c7612fc377523d8f8a201291dd23b1a0233f43cb8cfea47748ec6a3879b1a8948ee3cf87a51a9148e65938b290f4a2c023c1c5770f0548de3b687810f061bdc2fa85d8a46b072c01f85fd060207a23dcc0090f721eda236c64908d9110e03b8442a4671dbc39a87910a9a1bfa3f9c8f10fe5110e20b85210c46110a918c3f90f2948be0e68339040948b61bb87648d330fd43c744e98f121a62271c4e309d21572915c61b040948a616b83aca44f15cc24952258e3a1d8a911c2cf06954886079814c8f2b1dbc3ca484991b621226ddc4150396013401248e3848209d246bc8f311ad1f063e088e29b7336ec6dc855ca3c322d4437480f8f3e2b0a3e1c7c3101d02560c58094914b236c4524801a3c2200290fc61f0c4e0aa290ec56b0aca300a90dc5810b162fc290cc3eb0815480e9018800a42f128c90ac7c7100d484e2fc8680a4231dbc3c9520f8c861aaa906c7a316fd482e3b782070c4218943ca52098c4a0812903c1cd040d48160798146a407240c45b52018216044401251ff84820ab28fec57309e547ee59787a3166147e631191f7882e110a8fac4170c4e110a8f9c1cd0c4e081a8f8c56f097a123a8f7c86b0fbb23a43ee4885920622128f6c56f091d24464748910a3d70f348f4c76d0f05479e47a8868a3cb189c10251e3916e225e481889691131fdc45c47c78f8e2222410c8fb1041478648188f68f8b1f1444d480d90de22d440651df878e47128eec53323b721a447a88a0a3b320e447887f88f1f1dbc3c751d790d223d446451d58c8619fa8e9c2410551139e273855ca3a317242e786aaa39f16f42df86aaa39b1f2447e51cb8c9e47128e4c3810655471e0e781d107594716120827a90230f5440851c390b61fde47d87f6a3830f2c13a51bf90b620de47d8836a37b106420d855ca3770d5419551b9859e230612083cb0759218e2b581908f9b1f3444b851690230b2419546b191e62042357c6af0b8e1ac23e5c7cb10c520c63e588308f6b1ed446085ba905b237c41648279206209a8dbc4d709e923e647d88f8a36b21648d9c903100146c64848809917a2022480c903120146be1c9834aa35b0f2c13b47c98f921ff28d5c565076a06428d4c4670919469e32683a70ab9) (q (ReplayFast.packedGroup 6 0xa4c46fc49d1895236e2829096918b153427a48b5916a423c108907e916b08641159072916718841014815902a07da458d0890db242da456c317029522ae0e6920a912b1dcc8d3430782e20c1a210c6bb08410d460b883508bf710542fd4865881e4a5a07ac0f524d5215e3b6924a88f712ac23d47798ed21de20edc1c303b5107e206841e90230d5c40841f7838a07da21dc40f08751e2e3b5878a886f103c21b484790ca211a405c86510151ffe43287fe8fcf215c3f347d790ae1f5a3dfc8b50f7d21e645a88789103237c440481b91be206a41cc8f11071213647d884c8f7b23ec3de40f191f603c243fc8fb10fd213e481884e907f240c41f489191b623aa11fc8e9047d214e474889089ab23d426a47db91ea1f6a3d9c8f30f6516ee46285ba8a8322cc2a0485191621502427c8ab0a812136456854089ab225426a438f90a60e3a40ec84f071d1fa6428838e8f7b21341c7423f903a08fa078c7e901e100263de80088f771eec00447b38f6600223dfc7bf001143062e7867ea167184c032849b08711fae02f87eaa157072c941509d839a4982845c77124e1409e03292668f2716443c9446d883211b23c1c76d0f053fce2c5924081f7062407d46ff8ee21bfa125c1cf04951e363b7878c8f231dbc3c84203839a080a100c1cd040107ae0e581ea83d3072c0f441e5839607920f3c1cb03cd07fe0e681fe8c9b1dcc32647818eda1e023bfc76d0efd1df63b6877c85b7074416d41e38396078a0d6c18703591e163b687849f4f01d49044f3780ea4a9a764c3f5248937e63b792489bef01e48f9486980be01947ce420587460e741a54003800642cc102805f10d109fe26b8522800709fc00192f7257e4272183c3070d0d23963ef886690d34bb47d347b78b5a1a6a211c31711c109fe21192f084f309e41ca827e8847430476490270846016c96544239d924bdc10287b70892108a3dbd2f71d92073403582050c4e080c8f2833506660c5c20b92fd2196409c28480030c0a37dc6fc87b7089242ac20685df25be3fcc01e88691f4e422c07192dd1e6e4bcc1d6808d006a431c12386c1004a18b407585b890d3081420b8ec925ee01ac0e6902700060a94065908b218e009436080eb0c5a4bac09747b7a5ee3b240e6820523ca0c5c97e90cb204e142400181811fe6470c20685df2591108e00190ab0bbe103410281cd1d924bc48f283172182409c97e90cb0a1218140718f3701ba00d47d3808d0846046c86485b99192231c47a88f30f6e239400485b90e61108e764820500da038c79b80dd1f4e023401a80030bbe10340e6862704060a0405f87e111ea21a421151c3889242aa84ed2c1213946e604680c2a0f700dc8e148ed8c8619f2467d2a3087122f60d28146840b4bd410247fd87e246e2396c7fd071e22f44294205a0f64bc41028879116a233c476908b1d92000c85992fd2196430428286071d9201ac0e680030dae1cb431690c70b5e188495c8730a5e701ac0e692610c420a8415192f8840b3b2497e90cb00d6073497d8153000642cc303840f08764a5c27e9027067208140ff862125e6431a97ec06b2565206642b8818a5f74bd4764907b00d642cc86092f12566432c438c505254a21c4479889f0a65432631690c921154be6102833307594bde83d92f5a116085400147ef864a1fba396c6bd0f1218b42d7872ca5e70a040a5819701a23e9c3f5849f10ea1f8c06352318b2a48c2960c22b21151fbe097873125821fba904c1cd068e4822978d09d211608ac00152ef8f7221ca976c0dd1d914bae96388c6a5bb0bf408b80eb25b94ba639885af0c594b9e0b18082a5cb0a040a58197018d4b8e0e6833b0c4a080296dc87111e61f3c04152b3839a4aca8e1c40d0bbe108a457d1c3080913ae20788ae89cb13ac2724ec99d92422a967c40d0845081e03a81cd068e081a764cec9045a000a95fc1cd257d4b0e2b685a8915f141c21d489b8a82226c47888aea57f0ce48f252bb80e647da959c62525654ae618b8204a1931b5c00150c580f247d2861c0ed02b204ba477c57309e923662f38706914f065c0a447df91e61f7a425c8e911b1108612d85e308ee4b0a096c90310960e3a001d0c308420144096807900ee01b483d90271d92229c3ac875b2182432c864815d064a184428486f30e6223ac47788db10ae1f543f78002914f01b403c90c51d9104b62108051218642cc453812d00d201ac813907b0c261d643ad90c12196432428392a50de60c9495f412da1861084764812d25714aae1e58312825b3b2445390b300a201d40389027025a43040ae85070eb21d6c865852921920d1430786f310f221c431d88b511e62c84476889f0e5a1e7429a5299893e4b543f5412da166409c7648fa72182141c0a9812d02fe3fca096c02b01da04b404148a7a13a229c0359298a4b317b4915c6430dba1a023f5c60d093e10e2096c7cf11e61fac3eb885710f61f4447a87b7081e10ec09684370b6a02dc00450c5a0f6085c84e48a7a5763b22397c40d02ca229a210c72f1d92430c227842091c307348f24815902a030a27dc745069d10863978ec9218642cc21087590eb6430486590c90c1e141437984fb204e4a9c83d8065254a21cc43c887111ea22d447988e111da227c39684552156179c38287990a6113ee307840f00c64a5c43c88b511da) (ReplayFast.packedGroup 6 0x11cc7d390bf0c16422436384b5111e22348f388d711e249522d6d0ad0a0e408a060c5ab00061f9424d805f119a4bf407180c121b23cec307808d087221d43f180c30502427486b828d211d030600187e50936017c303843910ea1f8c46681830b5601ac8e180030936017c303843910ea1f8c07192fd1162236c02f86070872494c4638877112221d442587e325fa01ac31685ad0b5e1a6c0608621213a4af41408317018602347a092830e61030602f843910ee224445288750fc6437479e90d1205a141404687310a66048406048db80be181c21c9253118e21dc44888750fc601ac46d90971e5e18b404685af01861cc4140831703fd22c636c88b11e5e4274046828101852396046847311c942de237867c9fe30fa420548f3806a11cc479492d90461fa2479c4b5111e22348f39253241523c62d6869a919b1f9402f8003093616ac03588cd219a423c0718f3b011a233c86b862104064af414080c30fc621d421b92a50a0e43641a3902a919f017c3f5828d25a923363f2805f0006126c2d5806b0c0e10e443a87e3119a233c31080e304060a04061808d1e5e08ac79848cf8006126c02f8607087221d442988b111592336478909e91631b6435f90928fcb16ac035800311e64bf40c180e311ea42dc85a8459116242fc79a8605011a1f948eb8621257a0c5c19c902500b64ae44678ff109de42f42ee86f30c5a1cc444888cc919f00c40768159218624b449892488fcb16ac0718f35011a422400187e521760a3446788ac8fcb4bf485f860500d6188484e92bd05020c5c19c902500b64ae406187e50fbe224446392e8a3df0b5c84548f391ea23ca8dcd0231e66016c8dc44ed85420eb2273c2490bb1031e2fa8766818b13b42734005818e001406251d7a3ea49c28e1c33925ca07fa34dc28d0d3542062e3867c91eb16ac03591f4919f180c446885311ae232c34d85ad0c5921a695c9024903342d422790cc8b6b41ec8eb862c8b5716ac7d485ab1f3a000c2da8fa510d23e7c36d82151f56168422a8fa301c63c1c01a84730976223c44691e724a614ac9528faf0eaa3ec22dacf9f089e08547d545ab903241f4001881920e616ac02f849b011616d480e8507086e21cc43a87db0fc6214c467845501c623d283cc71d09e123d683b8f2d2386023401a84b501460ad406148cf8b56000c40c808b20e616d480e850720e6126c02f843710ea214c83f86d9115916d603480e30b6a115447a907e8b6b3cb402f849b20ee470c01a9301083e16d446748f580be126c30386d9087221d442988ad8b4212e240cc5ab00be000c859887b1032184c47a828903ee126c43a87e3018e022c456812b02422c52456c5ab00be000c859887b1032184c47a8289093621d43f180c3011a022c45692ec91eb16ac001808b11ea407c83c908d0a0e115484390b310ee229484080e3216621cc8f38f2f006a14ac8f2c75b2129420680f908502be4c2a83cc5ab000642cc43a87e300be126c83c82890186085404680e31e7541e684685ab0006022c47a92dd0a0e42cc43b88a50b4214c247ad0b310e6071402f849b081e01a407191f31e5e065c046927d02923fb407588f4915b22b406345ab800616ac8399079089e01b4224908120fe038c83b86d923863cb425a92a7218d229e2f1808d006a096c358c0a323de49522d5c0030116021497c91e508aa42a420690b521120a2402e81c501c63cd4046803508e6229c81286db0b4212ec447888d23ce1ee43ef86b124aa02fc2d5812703ed229e79a8473006a0234206841f10ce1f7c3d988a7017d4be6227844901c601b498e82150512017497c90af1e76023401a847301861f843ef87db111a028c15f84b4a63b01b484790871e5e182484790c723ce23242ef862d0d7e4c1c849531b832e4c662ce81c0915b065c45681f6a62f056429953158a6e4c4e8ed841ea41300dc29b88a1113e479c9299209259d4c464528876a6134a942829308a61f47443a9530d8b42000a985c5a10a694c2643b88a50a694c1e30f91f6a6070c0c2785301881a0234239930126054c1642787f4a607219c20f53018fbe1ecc06088a781d6229a97fc56d09e54bee2b7848ca10312748fb861f21014be624e91f70c3e435a472c0c311ca107a97bd02520463c8424d805f011a11cc920d24101854bd608680faa18f00d486352f18eb2425a976c0e31e41224e8468509212d2056309828910291f9e1c88352896f030c25b87e711254bae28890d2a5bf40a4282902ea5bb40748158215203d4b2e2a685a8916b22d48509075042a4212964c5ab24a94b062aa848ea573141c28490bea54f214c435529790161502941cf210a0e3ce2938c49d093642ea935c72b205d499e2cc81aca4c316442d4524f88d20252925cdf11bea1572924c3150011491624d805f23e649147d3861b04060a0406387e10fc6479c43a84390b56183c8588f4108e64952922c05f09363cb483b91c3011a0304920c7e10fc6479c43a920ba4aa48262d5843891e723cc84d51f380be42cc43a87e30182031c04682891e5d479685b9079042a42228e1cf2d08e641da8d7c6070871469e30386d90872432e92e84b8a19346bc20550c788e6493a481c7670dee1d9247dd0b502ca3fc247ac0310f71236e46d908c91e7422411590b691e308ac84648eb893612647d648e98d7e))) (q (ReplayFast.packedGroup 6 0x187498747e9859207bc3f4882d052d21563b5872b05922152856c0970c9e09ea854c1050321215642a878aa13b0fac156506f85c6099a816c0d10559409630d8200a04720c44454fad9f5a05a280dc8810ff53f762fe81e49f63220423e4faf883a11e27d6c7f70fe13ea602481e29f4b17cc0f24f8b97e602846854f8983ca078c2de800b040521b629b88a5006e21b49674f4182e649f2799c165006e47749674f058be623ae01f81e68497092c1d6435180e20d42473c3fb0b321e4224bc5910f21107e473841f067e125c889433f80e20cfa24bc49711d63c12783c12d103e099247dc02b259d239e8aa85332226125c1098f048a67125c7828fdd00a623ec8d088e722e63ccc79b875b20de46947a0901b02aa020c8ce87d10faa479c45285330a56141c7834f4191f64684473917322aa125c7828f411e4301247904f41843e436a783cf0723013cfe2ff804d0b5d3cf603a922e861301242fe830903d13cee58c84ab164d3ce644c851288db147c8fb4093812611b22edc24d0bb6079a125c64b04953cd623e888110a104be09784fd23ed3cce24b8f05004e00b401590db20363c862f98f1785fe07a2783c44723113a662f5925491e3119c32648cd859e0d3220fd1a3092e3c14466841f1f120114478441f91f64684013800b092e3c148aa82130452087c889917321b6186c79b804d00924af4837918120360c5c02a815501da020c3e887cf23ce4b1c097841f2332112c8c485072339107e24b8f0511ea4624225919908e6107a6fac0750d3523ee24b88fb1e0936a6313820291f708b48aa47eb80521faa47ac60d00b200a424c92db08711fae02987ea919b125c78288cd11e3436c10f9154919b125c78288e722e6233488988eb84264552473c4971e0a08a48aa48cda346455424b8f051d323a5c11691a10be61a6c79b81e900a201e4038906f05fe46247ee901b005605543f5d2db0fd520662fe81e88d630b3c1f8834c892f3a6474b86b121b600fc40c806d119a125c88988e111ce189c10187fd03ce17f43b1881911ce125c889837111c1239e46686b121b600fc0f485fd092e444c4738762892f233424b91a091cf206403686b121b600fc0f485bd23ee11242fe92bf09ae13c4472c5430a4d236e1e591c4919b113c40c48c7815a1242458c03f00d61a6a456c5f303cd206640c9189115a021435890db007e455474c8e970952116434d85f3222607a4458821122e522c645691810d62436c91a82ff234a406c2f38037259e219c92990b301ba3f72456c6b121b600fc8aa8e991d2e17fc22a845303d2079c8d09199079603747ee849b01c63e241158215011a45cc88988cf25e6468a425c49b234d1ac68aa86b108aa08848d046b1a30200e42f5915501ba039c0718fdd23323e2412b8473011a1ac240cc0e72331203640692ce8d37186c2f985afa57a080c0f487fd03cd16b62ff81e88b570e7413d44ed8bfe079a275c03f03c5125e10a9154892312442a38496883f00dc20f4351854a1884903433f854a22ca18ad2df0a0e4baa098c3f30699030603184ea800b1c242ec4001800216ac00188f51f4a022c0028f9100c63ea428380c125fa3ec4432887510ee214c18a88a502623eb44758f9f0d8e22b2098cda91b4e01ac31092f3257a0c5c8618f8b007a04c2183c0eb022d04c617e8409022e14c4075859d026203160cb81c08183000447a8fa5000a3e447d485070006022c7d0815f1f423e7c1158fab0c762c8436d8f9e800b022c00088f51f4a36a46d385ab00d63e9c0718fb11e0e183c7d48505000a186c22a8f3704064af47d18fa1062e0fc419f80350112001c7d7872f1f16031418384ec800f1bcc2958731112221b2002c0010b563e9c7d888f51f4a000c7d4850500d63eac7cf86d9000a23ac3768d26800b3eac31092bd067208ac7d040018b56030403580e30c36080c1408455089e000c2d7849b00be00142d680011e720234239803524810006035861b04060a04071849b0b5a017c95e83170d364a0c790843710e621d443b91e70fc60c540618001000e14ac09783511e7d1a6e02f849b011a00d406192f70fc6141c43a84368b5b017c2d691b925a610da1a8c15f0eb63cc2002c5af00be000c24d85ab018201ac04580e30c36080c14084551e6e3e9c0028f3921a6023430792d6800b017c24d83510d3649f40cb8005248a1f8c01a8875254a3d0234dc05f09361a6c7988f1702ca1684904469b80be126c2d9435180be3ccc858808d25aa4a92062c06b039a00f4079835124fa061c1568687072a0ea4123830d004a106406245b3806a23922d7c5ab018201ac04580e30c364af418b820308aa113c3158003103242a479a8473006a16bc8eb82a12112229c85c86dd0c861aac3c3873f217e1a6c81292b90b66239c3f2d1e7083d1a6e2f6806b01c63cd46fa8df10c36080c95e83f11e6e0cfc84d83ad0d3600f434387fd079a19fa2d7c455089e42a403580e31e6a000c239808d0c36080c14085af054242243f2902500b6030c3ef888d0db612d23f2c06b01c6113c79a8455215237d46f8862b1032186c10192bd07e2000c79b8fa7067e426c1d680890d360c1c3b0469b806a11cc47d85a1262916be03580e31e6a000c239808d0c36080c14090bb0b5e409402d80c30fbe223425a86c7211116be0718f35006a) (q (ReplayFast.packedGroup 6 0x21c15488d5043e08b41148951092a1aec15680270022004c1cb827b04b610843da88d108ee262c2258e6891a3154c2ac88d31cae39a495f92b30a4e47d23dace6f08ee2fa407086e8884310844a68e6e88431834207825b0c7e186c4ce8deb1cae17cc2f1842108ee176446889850de21ed24cec61b074a156479b92b3133a17cc5f1c5d9175b4d1c37f499d8aa610cc2ac852d1bde374c70484770a222f924a8c01100260e942ac804d1bfa2eb46f548d5874e0e7c04382a90a96154c2ad8559112a037c0088013074a26744a8841d11aa088410e8d711ac22eb630d85f1256617643ad86fe92a326746a683a701be0e7c04382ad12a2009c4a68d64933b0e9c1cf808712f70374156495181ba35e246ac8d5009a01046aa48d59aca00fc6f745e58312061c0a9816102aa37ac6e98339028d021e4a880870bca196a3e1c04b1b79196e6aa9353045a080c30d8dfc8bcb021c4a89353043e0884101861b1ae1021e4a880871b1208841048d9f13123632043c54b0ab6037c0208495072e0e9c13d8951133a4d3402080871bde11dc5d6828b12f63782043c0410442082404384771cde262470b40878412179401e86bb0c7e009c32d88d50f86021c4bd81db156e04146df499d9c0a0884104899c92a3037c01f89511af2084c116899d9c563a2c4c4c61b040525462a5855b031606246dd849501be00fc1cb83a704f625446a682131b1a080c30d822d1b3d25460c5818704b6254423b8bad12f6035c6dc497b975a154c1cf82030c4a1e545f6869717c525466b282131c2e080c30d822d1cdd253623b88d38bc6108446991e124a9037e1cb83a704f626344a68397074e09ec0c4839f031639b44ce934d130e254415682a9039a009420a8989082a36847008e7108e63a0c06f821f1ae925469a68189031625ec4a88e950516389c0e680250b96080a4a8c97b0316061c06b8189031636e40e68025082a25429a6d359269a36824cece6d129a0e5c1d3827b0ab606241cf854b0316125420a8025039a0aa49ab8db912f64d644ce8da0a6b3095c12d8e009b7336e414682891c5536e62ad85530a9615646d5828b1b714d5e0c5818701ad39b64a68397074e09ec2ad8189073e152c0c581871c9236447268de726b2097424a8415004a07341548e0d12f60a4c06b8dac929b0e5c1d3827b0ab606242a5818b129a39246c88e6d1bce4d64249935709294d666f3825d0312062c4c3847508ee38f471b9357882a00940e68e0d08a64d3e1068d5c9cdb0e5c1d3827b131926766c68d831b120a2412c897a931b06240c5898c929b4d3c1cb83a704f606240c5894d04b2096c6c4898d83ce072c2e18024929b0e5c1d3827b133a4d3c9ab854b0ab612544a68987131303844c549878312062c4c389890049262e4c5847508e2365a4c5cd9b08ee39b24a6c3a703120e7c0c58187054e25ec4a88025131625349ac898692a3061c4c6898912a24d6605e8db108ee360a9abc397074e09ec4ce8189031636ec9aad35108aa4d4e9a98209043e35629a9cde1042635529a8d351044208546f053519bfa0824711534f872e0e9c13d899d0312062c713934f004a072c9a8534f872e0e9c13d899d1c4e4d3c9a8c2091c014d3e2e181e6933b156c0c4854b0316073401284150b8612544ce8da1269e079c700534f882a39c412b898908e63a0c1108e89043e115c6ba499d8a96156c20a8495269e09644c49351133a08846cf499d8a96156c20a849504b226249a88d9708e226746cd535184b2105423b84751cda0884737899d8dc21b444ce534f8b8610549a7825b131211dc0f38deea69f079c6c4497b8312062c4bd897900494d3612c8d8886431e2c1908296a69715d49a4c3cd10ad4d1e18081e4a68b02840c9465f8cbe19ac2ec534389561584050819320364cb29a0c5f70bea13c299fc5970e8a050c293533d9086217299dc7730c9319242ae5339839e073415353378aca42a299ac71d09ed4cce09d814100494cc62bf876b0aca2132997c24705594cb62b0920aa65719a432e85d8a6531c4439085d8a64f15ec2bf8cfaa64b118c22d861923ed4c8e318843d08b109a62aa854f0a4d098e134838304c54ad636f92b4a63f0ecc159931ea6430fe4157c73d0b2a1e42155c2af073a0aaa98fc23704c94c76352930aa62b0814154530f8b224c2e1fc9210a603189410052f9879247a297bc5450a4d46c62c683e70e5646c2979c07103fd4bb60f78296a04720e417744a58bf2079a14dc29b20461292975c24f05d94ba619c807524094b96939878aa36304ac3c591b10341207e096881f04c14b7e38b830ca5b74a0c14d52d58bf20792969c73f0f214ae63de8841064d4a0e404882ea4ff07bc14a51cda48247340ca5271857e0754130838b05dd49260968834a48b08dc15a8264a48319642b38778a45f1a94946520b88ca11f2904c1f924fd481e33686610bb146761e7919ca3e710cc29151dd8152029401251d7859e0c3a8e1c54f092546e61e785710f0146962328478a347044c27a51a1908620128cec571217546663108200a3131a941fc82a9230301c41565173841a43a28aac1f9019e0a9a889c58b017a068286ec27521b717e40f450d989ae149286bc1ef0651434623284a4a17f044c18750bd81fa0c3a85dc67123d142e633980ad04f542ce90a84a4a163) (ReplayFast.packedGroup 6 0x108400985d886d7030401983a703120e5c0c582751b760dac4248d9f1cde00a474282130452284c7118e611d22188419f92bd1e7a36d418b8ddd00a6057428480830fa21f3c8f392c70a56430c74783091b9d284e10982291c464acc73049858dbe4aba424c849009e154c30a86df0c860e7c6de4849809e190c36f8397074e09d42fc854b0eaa1e04260867c86d700cc060804f072e0e9c13a818b031236ec0e5854b0ab235c41b5898500490dae2258d670c2a062c0c48dbb0bf21b7c2a585590026284c6ac92bd03d20cfc1b882dd1a9e017c1b5875509e10dae6b083171ade359c0c48553073e0e942ac81871afe148c1a68505254a0524531887702a60b0c424836a9427004c6b78d670bf21b7c2a9855903d24adc6bf85230a0a298c161821114260de46b052b78eb24ad61088d60818300cc11680c08bc317dc2f051e18b9e1a12467c08d093e233a060c0c11add36f63c886aa818300cc0c4818b018236f46b28dbb1c8308846aa4dbd845a00ca47dc04b0d0d178624292b4818300cc116822b0bbe35346b08035044208546aa8d59018241ec2958d51061235f2060d2b31afe18142a9855910ce479c92988c90c5a1b046bc86211e7a354c29380c123ee359a043c64324c500ce0198e45010e38c46de80331c8a021c71888fb0396178247dc0331c8a021c71888fb0312062c0128415082e38de073845891f700fc2f0c2251bcd021e01991e10bc206240c58183010e009420a841708bd17868f08e410066391495b8e0d2566394c9738dd50a1217840c18d5c8bc317840c4818b044e379c6dd80491c6e370c47d91db262d4b9e0c485530ab2061c19c8151257e148a8f0c0331c8a06240c391e10292051c19c833d1c1a4adc2ac85530a46105c0c4818b004a072c97351e18312062c8f09303082a4d3401281cd1c194c0e2a5855909e606242a585592606045a9a6c0331c8a06240c58dbb25cf083c6f351e19c8200cc72291e11c1a4ade107821b1bce00fc6ae51e1a3c238e431385530ab2495e959922b8a4e47da8fac2271bcd47860138dd51c8a181c060806310e621ec8f387d723c235740ae8082a3c3010401e8e3720f6370a2f0c5df0bc238dc0268de69d2b077413a4e6d80b2015c02a8e391c1a4afc6ea4dbf845e089c7188f171bcd021e0438e449b7b08bc6ae4087839607346f3820f1c1900ce6c8855b0312152c0c580870066009420a8e371b7a38f424784731c8238f42a9854b0b52168451c4dbd9b22062c0c480870066009420b8e3908ae357402c84151c6e390401a8dbd17c638c40b3808297c710542a585590eb613c2019c0331c812eb638a878080672eb46ae8033089e38e2019cbad1aba36440e58de7006607347068be310ce082c71884551c6e14ac3ad8e5097c7073470680650c26072c6f38189030e494c06092a50876375472984fd02a20cf41058e30975b072c6f381cd041a3832214c18903164ada043c04f0bda36441d383970026004401380870112357472084290dc613045d685c70c36186430b86811c1a38e4729827500ae0d14024887b1b861f5c9734bad9aba38dc26086e30bda112c5f18e390c8603845d64dbd8fa21f3c8f3925325520d1472887551ca52eb602c8dad011a36b41d3839f1c9a0ab494c820305263832214c0871c6e02246ae80110026013c2f68d911c7a49442398429175a1b743218be38bb219f437887750e123944437c5e710dd2eb6726863b1c7a39042a9854b0b5216843618d188853022407483a7073e062c0c386150c360aa406b40df8b8e1a12043c04f1b220e9c1cb804d04ea012c6e180411aba39040b180411aba17b42148451088e38f471c88f524563932027c0df010e013c2168e36809f021c6c88e4901be152c2ac841d009e09746f38985809213ca027c0df009e01244ce404f8a96156c20e8495010e364472484770bc6037c1cb83a704f6379c4c28d5d009e2eb46ae8de7044638c25d6c17f08ee061c55b820d1c1a4ba46ea815d1c8126166f38027007a370c4c282e5020a38c40c18ab6933b10744534985a4ae4952043c0df010e26140448d74930b021c1cb83a704f626144c5c22d1d11261610f8e010be6084c11481e51c4e399430d83712579021e06f8089010d1ed604680a2810f037c04387b5131603846a788951309262e6b7825b072e0e9c13d855b0aa6152c2498d6b08ea16a42d08be6930b10b46b2495186f60c2a3dacd4d008200f445340878f6a021c1168d9f0c2a367c1cb83a704f6084c10f82291b1a36246ca92bd0be60dc40f248d58316061c06b82a5042636323dac08701be1ed446a822d1b6a4d5c152894d8426388a46ac22d112a39bc02688d3843e37f2468cdbb08b91ed610f87b4914f152c2ac84f28f6b1ed403e935301be0e5c1d3827b0312152c2ac818b1b7601242f98229114e4d1c27c48a78426384a3dac229010e185412d8397074e09ec0c4818b067e4af43da8dbb1f4a0dc46d78e57112b11dc45347b58c2a4af41cb83a704f6154c2ac8deb1e6e4acc6e98e091bf6149c284815d06ee2aea210c3a50ab24acc5d6408781be00440098397074e09ec2ad8553073e152c1d28559112a021c15488d5043e08b411488d10842381474587b51ccd23461d285591b12367c6ca87b58be6186c9598be28843152c2ad80df0aa6156444a83a7073e)))) (q (q (ReplayFast.packedGroup 6 0x105424780c100660e7c1538423096a36e492c93508bcb03040038033009e156c1d38189073e152c0c581cb1b7600fc2478429004a04bc1b582a7084612d46dc92af0d6a1b742f28dab1c2e1ede24d805f11e5179614482151b6912d64d889b308e6126c6d844239b1a360c201c49b051226ca1b5c0dd000d04be20b800700663664734847301ba105c70c83a7073e0a9c6d982891361030670f8007006606242a585590316085410482111cfe000c72d8dbb1e4248d427c402d81ae03a2003c007005a35ac019812f0312062c10f87cf000500b625a802d084600cc0608007025e0dac02784030f6e229c2398d990bca1f0a453ce690932126c7398db10c861b7430a86ad054a084c70b47b7884612d401684030066001c23780c1025e0dac027855b074e06241cb85530a9615640c58dbb04ea49643db821f24951ede24c87b68f871f0c6cc402d8312062c0168dbb1b2d100e25a812f08063664019800701820dac453860d1b4a235407448a780b210e4109821f045221ec6c68d891b2a1f5c7908f37010636140aa8d868807100c25a8033000e108c23780c1025e0dac02783a703120e5c0c58dbb04ea496431d8f8b0d8e1ede10f8e04896b108c23780330182001c097836b009e0e9c0c483970aa60e7c0c581871a9a359c2398d651b7609d46aa925904ae35e424c80e92422035c5fb82a90f1235fc10e92b31ac1108e02780330182001c097836b0ab606242a5818b084635344538d551b76123c6b284b50c2a1b7432181cb1ace1ab43db849b1a9e0a946ac86db147e284c95a47b78dba1b6c68544b59ace00d40c581871af21b1c24c860d119e12d46a7888f111a035c8f388d705021edc92a48a78066108c6a6812f1ace0304003836b009e0e9c1cb85530ab2074c12b8275043a4d4c6b081cd0c363cdc9598d530a5a35fc288899114262fbc24c8d78884700cc003812f0312062c211821f0f9e36223e1c4991b49179624d88d51b05108e019821f084600a40198007018204bc1b5855b074e06241cb85530a9615640c588a704ea492c02c822926a636f446881cd1e6e4acc43d8dd30a5a38243eb8511010626445f285e5004a1f0c9284d519ce635446d848a7800e04bc4534d51867e385a453c18b03121f3e6dd845a896b1b1c24c84b4884700a40198007009e0304097836b0bda156c0c4854b0316093412b84230fa21f3c3e991e724a6214c45388d11b76123c92c818b031236ec6a886c7096a126472c8e69268e14ac73e4d519ce6399c29593471d3523462ad85530a9615649258deb00b24d4c79b92b31ba6219470448a7845200ca211c033000e0304097836b0846016402b80551c32376c79b865b84523962211c03304ae00a400380c1025e0dac04182130452108c70c8df11cb23cdc7908ddb02aa3732211c033057e08a41098257000e0304097836b009e06240c58423096a223492984390c02183420184151b76378470288a71bd5108e019821304ae06240c584990936100c6dd8de11c0a196c1528da68807001c097845a86d735c40c4818b043e23446fe412f806603042018d710316062420b836b039a00940138627043e37f40248dcf1aa23774211805501da055404187cf258e04ba6a8d2bf0841100e1b58007009e35442014d9b8e121bfa6a8c5ed082e190c93186dd0ab6152c1d2855911c2111c39c848f0dfe1c2433e48a7839a284a201c36b000e154c2ac844708064afc95985272649100e31d8033000e229c2ad854b088e123c1cb8553073e102c2d484030452396c7338e571cbe11cc36385a11a3125360a981c08807152c2a985a91b3636946ca8d9d0d8e100c2d08cfc914f156c003854b088e123c0198d4d1ad635e46b286c708e618ec6b08397073e102c2018ce486d725346ac836b006606242a58559031608449a988a71ac1284e2f683a50ab2190c2ec875b0eb21bfa4a6c36b006606242a585590316084c11493531c26229e6dd8f2109e51cbe384878086d70304019894d1ae1001e1b580c1000e35c401985530ab2084c1148a131c46398431392bf24550dae060800706d639d2210c2291cc10dae060800706d63a2c6cf8033119e03846da400786d600cc02783a7072e1b8c210827521863534453844b1ace35e4306818b031236ec6b28035074e0e5c1cf88cf1ade353c9ab82a9257a0c5c0038d7f1f4e1d643a28d530816358428386c5080633da003c505000e35f43ad83091ac21cbc6a848a7831606246dd84290092229a861c03301c20dac952861b0c32430a952c03301c20e9c1b5839f055a112c10190c384263a3e6c68e2b1c32233c6d54d97805200bc6cb44218982013c37183970a961a0c3c080e1084136f610f82291bd5108602786e30bda1a042e3845108420dac01983a7073e0ab4109822904061d6c709442180660dac02786e3084226362608682884335e42f683a7073e152c2ac8421131a0aa46de93471e4213e26dec6e3131a35641458d61072e0e7c20586c5080630da4c6c397074a186c7d2898d257a1c5c0248371061d10861cb854b1aaa08746b0875b0f010dae02786430dbe0dac6de8420805b00b40148d889d0b4b4c3554dbd8bda19fc30a83970aa60e7c2a586ab0f021d543c84421809e0dac0608033084235c2424d3290f0110863218213043e08a47118dfd1cc2073431085f9131a) (q (ReplayFast.packedGroup 6 0x7342f683a50ab2394c46a875b0c161e2471c852d1ca21bfc20785110de617a446148f38c3607345f18a129187230c537863d0bb123669a98e0d269e379a453cdd71b5e396472f8d9502ba1faa3a8c75106a51f063e088d88f9f17e413881e68a670214019c0e701c600ca226c511188d100e30e86ac809f013c741844d1c02100c6ba84571d1208847244403880611362998309089a3a240278e831d0e112c73d84571aea01642998dd102c61d54438841e8a671f3c2ac854b09e111363e7854b0ab213c40278e830a6635d42268e7b1d0e1f3c73885df246a39941848dd11e66086428285071c4e3a5c7d38dde8f9f013c74184531aea11447448533845a392203dc0e5000d013e03d804f01c6368203dcd7500f6100e700821f1c9103660c4818b039a01e4012407b809e36842998e271c9201ec06c88f280f7013c6d0818b008a062403d8e490396009420b8e7b0a66389c1d3839f1b6e0a9c201407b80f6377c4bd8e4880f71f3c2998119114e01ec6db497b8a66389c03488f3842635d203dc0b3010a01ea3e7c06d1aea14cc4bd8e268a67013c6d080450a6601ac6ba8e4911e617cc0f487cf04523992479c98b1ae914ce453818b0312072c0278da1008a009420b84a91cf636dc24d8dbb1c92038c6ba82291cca4acc29988f31e6e1172479c4171cf6154c2ac852d1bbe144452648a7809e036c6d0404f812e013c6db88f3114e35d44bdc2131c9123ce7138071000d229e0278db7012e229a027c09711e635d44bd849b1cf601b4027497b92f6389c05984a90ab6152c04b8493074e0e5c1cf827b1c920a9c1448c3d01422eba4bdc8f31aea025c035804e91e702cc254809700fa03a246acf370c36154c2ac807924ad234603a833903fd233e2c6819e914f019c0274895a54e4952424c63b0dd920ce72682131c551f7603c8da88bcb216c20244b5896a38341168e22896b084c10d8e44885308a47094041800e002c6ae80411a9e01c42f28397074e12d42f280070082353c039807100de35646ae83a7073e08446b087d91af20aa4145875908511f6600c801b0c2a284a2f2c0070082353c03884239ab2108c6ae44299aa635646b38553073e0e942ac8d7f06a614b42888325184901066ae80070082359c03c8d590846357400380411ace01e41d387d900160e5c2f285ed085209d43e781e88fb34ad46ac47cf8a9615643e1cf21058917966ae80070082359c03c83a700160e5c25ac27b085322b49a94041808235ba211c2151ae1010605980e9000e108c6ac80751aa6141c2a98559086614946a68d5d074e0e5c0c3804105020a346bc842904f635d412d8b3b017a2fba214c6211309010600384231ab201d46a985530ab210cc292804103f210a42838d4d1aba0e9c1cb818704f635d412d8bcb1676048455d81b917b20b0c2668bfa88530e9c059839f055a001c03a8d4d1aba014400584b50852095c2528d54885317846a98507086610a492c845e896b0e9c059839f055a1b7c321800703fa01d46a985071a9a014400c800b00360e5c2a5824d04ea17e40f48429109219f2214c46f090a359401a87b50fb21f74929886b259210ea020c00700ea354c28385530ab210cc29280411af2127c6234041800e01d46a985070aa6156421985251aba18840208d71099a314c95786cd1ae901063108d4d00823572211cd5d000e002c2a5855903da4d4c10a82111ae235842f98f2103d20b1618084f481831cf4291404188a21b846b292af112a35d2003c03301ce001a019c04f0182108c3108041006639fc25a92bc8067001c060804108461884019804f257a0b142fc803f03d208ac1b88e5a858b01040198221000501063e185e50182108c3108203050210a43448007039a01040f682c51cd23544303805f011a126c96b42c58316062406081cd0f9e00942e187c30066179436c84230c42080c14092bd067e10a400383970aa60e7c2ac818708e6431c435808b044220cc42984bb0b3a07041ff840b058a4acc79e836d049a14b40f580008f9f022400347c38182001c0e681890316105c3e145e5809e03042ad854b000e0734020848f0846188495e84b5067e10a40c4818b1cde11cc2f28417004a00f44ce45e59b6a06240c58e75093628c43e144b58c42190c2a9839f096910a606084230c42013c3218553073e4af42148d9f096b1b74742442980660304211833f1b06188495e8007039a013c0c4818b030e10a42fc803f03d2009420b8d990936017c8d3859d0456022c0e0836d1b2910a61108d888847001c06083a7073e12d401f8429084512d600380c1096a156c2a581cd0082123c02783a7072e09d40448189031600942e185d10dda1a0225ac00701820e9c1cf861b084725ec101436b8e8a0d32060c36b074e1794019804f073e0a9c0608db926a204be32192ac818300cc25a839f074e0a9c21183970bca09d400380c112f2095c0508df1135e112492840c1800e0304020c1890316105402080248183030421180070ab606242a5818b091e04bc3e1c089004912d62f284b50065108e2f28033084612d66c682091b11108e1cf83a706d60a9c2ad8423072e179413a80c1000e00cc2a59355091e12d423980890312062c0128987145e095c24d8da6896b37bc6d88e1704ae126c1448bae88470dac1cb83a70bca09d4027855b0a96) (ReplayFast.packedGroup 6 0x11826ccc6a90d4e3662724c73f029e1e02722c67304f114b66fc869d0a5939068de92369c7b364431282a89c73074c1864351812e064a103c20706a23552715d0df204a4472713c66f0f05388e0f78c5a9c3f07446cf4e1984820fe4352855b1b2218948e9447788ee456270bc73f02320d32706c543238538263b98245075938161e581df0e360c32700c63b0ec537f639388e69bf71b7c13b4df183be1c6c188480190021de26f7c12b0b0e10146f0d1b50339377e1c58291065137760c482d11181035614a838b0661034e06a80d29bb707bc6eacfbd25e6437a6e9d31f1ba3208c3fd4dcf8166122213ec3cb0cda077c13e4dcd80ea080a6e1c63b0e7e1d926dfc4ed061535962b98d649b7b109424848ab8c8609da103c207115601c42444dbb90b246cc7f98d2c9b7316f4968435186a222ac03a81ac9b6f07bc86f4db583de0d7486f4db387460e541d384e69b632c7c0958aa69b5f0e8c1ca830c81a7034c0124dad95e6332c0918b6c9b570b4c37f47c18f8200da6d2c30d061e01240f34a7194e229d42ec4d979b2e36942ec4da98ca62f9a6d3c2d30e1a48ca6d2c7a514e1368639e92309b3f0b440124d9d8e361d7a6ccc3cb1182471c16985d89b2f1e9453a4c3d8ae6109461e84f09b2b3fcc1f192da8e9f1a9437647498e9e1d226c8c2a91b0e0ab2273d1c709ce0eb26c6c3d907aa2db26c4c045115936161eb8d849b0f01c495e4d8587aa309a6c1c2d3075935fe20a841708b135f609581989af30eb48e382450bb135761e58d5c9aeb077c13c4d71a36a10126b7c46308b201b48fb4d6b80d607fa6b3c38b052d3596212848c9ac3239c2018df89abb09dc6acc2f5075935562cc83fb0f29354e35485d88e931d242ec4d5187b2067a6a7c3f3075935360958587033930f62aa848c97df044c27b4be5848246b25f1c42509ed2ebe2ec8a6f03f60d2a537c7390e861762098c2cf026129361e581df048209da40ac69f0d461762032c065102928be1df9342942712ac99649b3877642a226ac41309a908fe0e3823e93630efc4c247d3879a1f4a3e8c3c30fa114ae01c8e98806f00dc295446d8c3e11b20bac17525d126be0348f40933b0f0492049918be607a24c5c06310c9036620b80d889db01342764987809a42aa4c2c569268925ee2b488af268923ce39c87430cbd23562c883f50f21234e2b784c30b51230e89f815d2085229e38e84f490f71a946fc4833873a0e4413b47ed8b0e048c0ce47e3a39210123ecc5430a9a1c748d147d38e2e1dfa3e8c56b03251f0e1ce83910ce609ea399c73d0ec1196e33d87828ab70fe4352878e8a671cec399452d87f616646fc87910d421cca244c3fb24cd0c661ea82b3046e10141c783190529120624084890ab90cbe2fa8086865b0cbc1c2832c890b162c90b819a82e701a407981730299028e0c4818b01451136321861f0d5510a6242867c8843011c23143a581b6001a051c1cb008a0092028c5f708b9013e02780418852010425a83a50f9e001c03c8029885201041d285f90f9e001c00581e7049a10840f4830105fe12d4038807500a20e9c2a9839f0ab214cc1168e751b9e367c6ee8db500560554051802911aa0ab4745852d1d220a3422640a3811a39d42fc83970a96127c24d8e8b014639fa299c429008212d41d287cf000e01c42fc800b03ce093421081e906020bfc03a8051072e152c71c8dad0ab6370c6c88dd5011a127c24d802b02aa393471e80a38106190c36f87d10fb61e0485b80a2874b0e948fa8e44874b08b44694041885214cc0208d5d1ae21f3c72040298c8610a41d28559096a18842108f3d0ab608b410f8e751b6a37746fe80590bf21f3c0038d9f0036002c014808d24c607a417f83011b9e1bfc0aa92e30502030c3f187d30105156e21484211baa38e47228e6d044e181c6f384390bf21f3c43d80071b221f5c0058029010636fc0aa8dc288431084117822d1c6110862108e44885317b42ad81cb0f9e001c00d87c30c2e10a432186dd0fd910a62ad87cf0a66010441984291c9a08a473344298a66156c3e780411066001c21480790cb601c4453849f0fb1196e32d8e38914f36bc1148dac8fb31834299855b0f9e010441988a70052001c028843910f61f5c3ec8082914f36441148d948fb3156c3e780070a660104419842900e201e43ec88a70452056c6ea48338eb21f0e3e187d98a66156c3e78041000e01d403b806f08521f64419800700a2230c1098d911b5a0a4c04692991c71230e7478e0c90e30dc41bd814a8f8718cc2ad87cf000e002c2f681e90a9615643e185ed0ab61f3c003800b03d2006c299804103960e9c1cf83a50ab20d34214807104020ab432185d90e1a1bfa214c87108523832438c213042e38c23e7c0450f9d156e29988d90ab635746aa821d1ac23cdc299821d1ac2354c2a9839f0a9615643ad87590a4e35bc6be8d7f0f22142443886e30dba35ac2d48d790b421e2469e48718a6635bc28485530a9621c44798d6a90e3112c2288d671aca018c432803925b1156e29988d90ab6154c2a585591186379c6de8f371ba601543ac85271bf638240ae85090c7625ec2258871249525ee6fd85530a96000c479c5a90db6168469c48c38446087c71888f3118623561d3839f25c6460495948c3873e154c47992111c9a3cdc6ea81c30c36))) (q (ReplayFast.packedGroup 6 0xb24939c3df2341435e1f0872b26be49cc86b54458aea13c21c7c71d217d0b9611b838e85bf0b7c17281949df7083c77d54438d1251061f0935ea87f165c94d543d83aa3002a1dcfdd25aa4a2c4c38fa9270550e67ee92d50efd50de1f0858d02424ade95b819ca86b1d140a4543387924f961f493e4a8630f245d6542f87620bc2a16c357198550ae284819ca8531c04a125427982e0d5c61354258e4e1d72a0fc737283d508e380875ca8431cdc3a09206a83f1d0432f541d85060c9a73ac805108639d2a0dc3df07ce335aa0cc23707721ef273ac2c906b639d2a0bc3bd0ef14a762e4929ca82b0d6c17842e390421ef41718260a6ff1d143b04da99b52346c60186551a8936a69bf86511b514dfe9bf8c00a827334c6a68d388e5f0f3c397541186ae35c2a07c3cf075950363d28c5a90230d5c408540b84ea190c2fc867ca8131cf494d5407a676100aa02c35b0655500e04b8274a8030eec41a883d025a1f249ffc53d13654ff68ec89b2a7f726cc1ee93f985921cb29fbc3bb0dfb04149d089b289bf1bf426f82daa7eb0b5c1a542ef85920bba9f9c79b1741138627086fea7e30f849af872b024a49d2972c3e125ca0cc29f7c35b05d94d7e2c2935ea7db193c9f5c7010ef146fe1648357237d4fa61ab8cd48cb70f3c32d53e78e8a1d929b5d36b14f14f961ba840a975b15d45d653e38d1631229f0c3d507b6335a9efc12302d54f769e98532a0471e7c68e481da04620729e9c57727a54f6e2c38d3ca7b31c543b053d7846a07b415353d587921e029e9c67527a31c4c3be40058aee1e0c3c086630cea00129e7c6190bb14f361c9834ca4971c543be52458f3e3282496c3f324950b9617282e1125a097a16fc3b905bd37469228dd1130943261f4873f21914f2e0f680b3054d4c0e98187f8a7930d5c66b438f87ba1a342c2885485bf1fd43fd812d10460e2c16f825e849f093c1c753c787b210129ddc5f927754f160fc82a6a78709048e293c184ee01144c853bf85ae4ef6385908aa77700fc0f453b98c9e1bba14ec1051d2d0a6614e838705314ede3a2813709f61f7429453b58be609e26dec4bf1b794ece3bc93b18e021d82408d33d10214ebe38c870b1aa54eb686b933da67a10129d5c7190ecd4ea696a911e807b00f408b4d4d87be35329d3c79f19ad4e9630b8752a74701342d653a18ff220e417651a18256161c19591a1033946fe20291bf05dd4e7e41c8804a73b4e746358363195d4e761ac835d18f14e6e47e87c913654e6638c85d8a72f15ac1e190b70fa14e5613d8277008a20629c9c04500860c2a9c8d25f13614e3e1d982609aa71a9c6a9538d8e2e495a3c2c3cd258e1e129c5c30f00920c329c4d2c70efd4e1e2c683e70339233e1f388cea70b10c408a91fca70715cc24a855509f14d8e9b1803f061542f638e90bc9cdb39b4657836116014e062a681aca6ff196468c537d887a11829bdc3d508094de62f985ef06214dde2fa8684a6eb04940908b96a6e7135c9b8c42523f9482609f9208a6df17d433f41e183c20c428dec62f23794db603a82aaa6d7285c3cd8a7ea6d3073c0e682a88f2b16543ca5367a23e421412e8f52a6cb4684193536386164ba40f3536192d62a0c73989f8a6bf1cac3c5535d859e1c6c3868baea6b73b7c0aa903ca6b3135c9abc573084a13c29aac13f027200929a9d34500ea0a9a9a7c3c524314d362b991b69b071dc46c15347808601141885345855a0a9c9a1c621257939062bb87830cc63902996c79b16554ca60f78ff6a63f137c2ae4e17859e0fd470b5317900a4c0e3f9816a9cf70fcc73d4e398e0238e2969c3f525a54ba618585fd061d4b9e1f9834aa5b701dc0a64d4f859e353a96ccc030f36301296bc23724814b462b386510ef14b26404838e84ab09543de52c7861a17e46d252b7900a1fcc0b452b58d124ace484878a9ca339443af52ad9ba20992952c5f923a94a662cb81aca4cf1cfc1a652578c761d9a928c5730919492e2cb8143035949063478d94a46f374412f5231844a43a285bc7ff216d48ae1f7840aa3eb0f8c1f28ba2a3931a843c751c38aae152427942638ff6208c13151bd8c4a1d7a8b9d1bd211e45cc77251bda37a086c113907280cf019c03582a69c831db44738df90b32187472041ff83fe437a6aec76d0796357413b854b06021e12855c3cb05ea42aa8decec5041e3b4a8d6c3cb0e4219dc3bf51a7845208b410990f490c70f0c43151a389ba1cdc3868daaa30308fc3dd50c3859e0d2285bc8ff0ef142ae13683aca1533ef46b1822b1ae53ef66af8e35045e391a7d6ce351c22085c6af4f8b874609d27a0d2731cdd3cce07e8df09d371e5c5414e998d1e34c274bc3c31f5a218a17cc2f907593a4641f87f490db17ac4364e8f859e1cfc1a5406980d20532745c7270f153a268cc93010f1d3a1e15682a70c423a1603592bc9d0746841984d9987f2366273fc73f11cd39f61fb88c0949b19b45264e7b8e8a050c1a64e7582420caa739c58d248539c69808df703fe01d42944e59859e38143fe87711cb139be092872b0659398607e8e609cdb0da41ae8af2840f16641fd82069c47388c66a4e6987460c4a733c3cd1c4d399633887d29cc3025c0c64e5f915e063272cc2cf0ffa0fc43b98bae9caf1c7408983109ca718743a94e518e4e1a243c54e4d8c76) (q (ReplayFast.packedGroup 6 0x10a43638d730c2a35ea300c3a10c021b64363950b2386363c44a46018742470c44a93a30c023ef472346018c2a1b0c72743a18c02470c44a863f0742312c7258e470f9e18546c98e4f11ea3eb47908dc502c6390a625d1c3112a18fc1d08c4b1b1f1854a814c4b8c02084c7128e291c5a1f3c1148d8f1c2a23d47908dc102c638821d0c3a90742357c6ad8d730c2a0aa46bd8499051618c462546cb9f7a4e8a31fc62b23864e8c7de94a48c03470c2ff81cb29f6180431f90270d9635a2813cd5f1ae635b4a8046cba9f6180431f8d731abe540430094fb0c7e35cc36591c30c9e12a444a85ff082a1dcc3b8876f24c618943748d7b1b02237624c86b98f1234d231fd1c309da193c1d4839929f918068e194fb112a180431593cf0c2a186c35c84551ad2357c6bd8d5b0c7e126414588dd204d542638e8766a9f7193ca7d91c3112a18c4a8254fb80fa12a48e188952a1253e435c84610aa2155c30a86170c36148ca8594fb0426390c71d8e550932141469354fb8aa2155c2918e1d1c421264a7d8d26aa17393c1098e2c8d731b4c35c8e470c2a393aa84c62b00fa12a48e193a30bfe072c2308d6d1f79541e78b84f49f7b01f41d483ab07423bc41168fbcaa0b12a4377550384263892a80c2151ab5470e2a48557238613c2a7fc22d1c75470e18491c2a35f017c24d91aea9fb038c13d4d7f8c7635faa7dc5051c5d478e8f185a29e2f012478b54f9a79e072c2ff8d6d1c4a084c72354a59ab608546af53cf839617cc9e74d6d8ee61dc420b94a48d7f1b6435f8e4e88531dcc3b686b50db21b346b684291aed4ac62ef92b0a79f1dcc3b88417279d22563b98771039610542ff85d88bc711c42f18895097553de1bc9218a58315cc96084f8a9eb0f641d882c9080a516442c54f38b1a0f947f9869710124acaa78c4c70ce61baa96bc0bd25ad36663b78d9890af0f342b88856a9df0fbc3c853178242490c1ad9316a9db0f2c4608e090d59226e233849283b7226c28d40398072076aa75c79f194d53a615e8404a9cf1e84652543da87a3272a72c0fd09ed538e0ea8367210953862aa854709e1537e2b692cb09e1517ea2f8c9ca9bb08a41119090a9b715cc278406b80d6080aa6cc74511c1535e0568278a9ab0fbc1e2840aa9a70f14a4f840a8c170f243bf44e98c1613a2a68c56d236d533e431925f033953364d9925f0fd942fe167836f217d532e337924aa7bb492c473866327b953261e48e26a98f0fe43c754c583aa000aa61c63308b1530633188f0a97f02f48595241817a4902a5ec3bb032152ee0f181e5001616f495e4e8f86e23a3aa5cc3711b85212e02f884aa1530ed48545449879e51226bec3df1af94cde1dd933689c30b64270446d80ee11b21d3c3a7009e193c1cb827a863320bc18c47e987ba1fa242ac3e110a949c61dc927092f70efc4bd54b787c2307aa57d4af100552d6110820922113b6676c91a6a967520445b54b1877e064aa57c7f7293152b61c8834ca1530efc8544e5786f6395a00ac015001602c2a55cee1041a4392a54c57f0b0215ec5ce54a787b21fb2a52c6270bb1528e7d38522a943089c10691089e033c048a48ee3045e446aa4fc39b07220c32a4ec209043e3b5a8b6c1cb22d9526e22e8415084e17627ded17305f6391c6af821b1c213bc67788fbca5eb0e8c1678d90a1530f0c5ef44db89b64bd26a7c1871a9d3bc68548229045a398a10ccef1043152661da8192a2db073c13b4f7f84b2095c7bf4f01a2da08a41158f00a2db3bbc116916ca92f3b8410b90e4a92b17bc2f9830ca9270f8c6165491877e0af44bd51a7a11a439c1068ee29de3469c778821504563b52778d1a71db6084477851e18b82478276cd4911db208247655491843e084c83e548f9a9a283a055c0ab00494bd616892f4a91b17142e98684a91717e447540df8b7a037aa44c39b211535e61e58d7888ef11dc8b3498587822612a43ccb31a9a33e2a42c2b722e53566901819c85f70bec6ac4ee587460e5418942198432437c874822f1da50866a428ee504323b7aa42c21b042e4472038c06f00e2430aa41c5f70d0952068d992429b3f471c6cf83aca8ff07bc879547d856e2edaa3dc3d5065151e6873831b208951dea398ee302c2401aa3ad0451dc6055480348c391863b82a39d11b1dbe058c80045138af6144aa38d25f1a9951661f19458a7331c2c9cc4e4187f63902925c5752495098e050865504c626c2852d0a50f12429aa37c3db07b22e8aa36c3910f21374605086551ba151ae0f79030a8d3353464a546787c61fb2a32c2b128c90d0e0c383430359359e7398807105a1a3415c81ef1ace516aa32c237052d518e0ea82bf1fd9518627692d525161242a2fc367164d51767d49000a86f0b24082939f28b60834a1b539f85920eec0828e73273e0bb2a2dc3e702424d947395459a36620fc0968199051e0c9aa2bc2c9283151560ea901ea8a7412496a901e86670eb419982a69b5b17b42fa875e8497092c6d64e7587be39d2a28c5ed23a94dd63d28c0286870d0c1d64db18f4a2e82125d3751b61007600e82d504954fa69f48c9ea88f0fec73f82af02990d0e1a1944690230f54408544f86fe51360c19172a8970744010801902920d4aa24c6770e261dfa720c1870ede471c72051a187be0d6416491a0a88f03dc37d82daa6bf) (ReplayFast.packedGroup 6 0x106e2b28ef0882b200c060c7f7266d004e510931907de29f40098a210046045c20a841b09e615941f7894708160f245108e1d055e25842b98a31127e25fc778852f0182298a4bfc3c912fe278a4a3ca210046004c08b894729de150c20a841b09e5251e3ac8e14927f24fca188946944f0dd470c49478f46251a510ce1d144e28846258a88944f312c51087a90372289a7f8c3ff03813f9606e81d500013a362978e8d294d3b461fc8ed09f7b1a242504fbb87f60aba31fc0030c76152631f85489f5b3a347f949618afa16044b04ef18b46222499b4e8da406168a71fc3f506ea1cfc70cd3cd27c936561f194cc97df0f14541c3ef147d29f61e28a3e94eb0d840ea8a5d85924fda528c36d29a928fe1bc840a947304140b54a1b812e52c24fccff308ca02f425590b28b5f0e842d749d98e3a2fba4ddc3cf0ce21dfa4cbc3cf217525ae1eb84049273075415e908483d738740f5483da45e38622eac2b30b8708dc2d3c0bd1b29105e256920a83d729d40f58a1b0f4a312c53e436b85861012101c73f27b107ae71f85d10b96170c011801b00261754746836b1376105c0f58a7106fa0dd408b820313f20ae499441eb9d1a008c00981eb0b4e045a0f5c4171d1a27641ba89f905920df420b835506d626ec74689d9077638fc2e5801b03d60bb41ba820313f207bc7fb82210c763ffa0f5c939082e0dac4dd8e8d13b2170c009883d0f920dd40f489f903d60f7411a940083d707ac1e38e8d13b20eec71f827704ea19c404b8a7d0ad606520f5c41706d63a340f54373a4920bb20f5c5c3002607ac4cb89bb13b238fc2e580230036080c0ea82b120e63fb40f7811706e627e220bc41714fa0f2474689d9077638fc4b58a390ce24be42af8a3f032128e620b8a7d07920dac4dd8e8d13b238fc2e885cb0b86008c00985d514e2102c52886ad03720fa43478939022e27e41ad900e92d7105c53e83c906d626ec4cb8a390baa170c2e585d114e20ad42058a5107da4b5c4b54a3986d626ec11b841714fa0f2474689d907765324915840b14722a0c1e983e913621dac9fc89f8947f1fd48d9922b27ca102c54189f907da25ac2c69243037224e220bca5106d626ec71f88630fea46cc7f98a3e86d70dac5418a5107d63a344ec8e3f0046006c00981b312d6162c20b840b079229f443187f5236606e449c8117248627e47648a5d0292048c1b38fe29da31a9415644179d1a3b441aa836b150629441f589d91c7e105c011801b055e0df41ba8a5d029a06cc49c89f9024a160c4b582c9262e3f94282927286d70fac74689d9037206cc49c896b0b1a0f9c1b5835506ea50dc4fc436b9d1a276471f840b07260f2453e856b299e533408c812114ba0dac4fc4ed18046004c74dc17f022d3a4e1f782ae9d1f04847f14e8d882a4cd40898e8d269629f2746c939078a38fc43187f523660de491593e503664d82740c8e7038110a6205839b085138fe71f893901fa105408284f70e3a276273cc36d1fe138ee1e28e3a9cc715dc9a44e5d8e2e0f341874e4f859e0fd49334e43a12a420c1098ed09c7f38fc5108a7c9c7f03f420a841b0aea13ca71dc2cf06da0c3a71bc3e9069138a631d86ee9443106471481b91436169c3d18a20939f1c9c29449cda366066a4bfc3c7078a25fc4e689cf1c5b19645174e29883217442e585c30baa1e9c3d285a714e138861fa8e8e9c3b105c20a863b099a116220cce150c76312c20c4a958ad2533203dc55300f616a2516ca2d093e12647db4a2da21a126c7dd4419945a1dbc00d8419145a2a3e2c892c2945b2a3c70e8a950f4a06fc5164e1d8f2e1e7c0df8a26951f2a24547879b037e288220cc07b0831385620b84151c6e117a6e2c58f0a4537062b892609b1f0884104911091eb23d489a4d818b1e14926bdc3eb24b535ce2c785a89adb038c13c45a58b4a28843d08a8e8b4b1ea42d24c4b8e2a312a6b4c3c7243129a62e885cb0b8617545348a711d3629f2534ca690f3a1e645444a69951e1e8c54a40c18f3a1e8c54a80c114d1312e20a841b288916963ce8a2c8183165406044198832106c2d245a7882e105431d808b08bd16962d385a50ab929561e294f68183105c20d80c0947f06cc4b54a31947e28c42588a54947f12ac2578a3e88431554928403b8076108247ad14f0a22411246ec6050b6b177c2da46cb8c86191c15646bf8b7a171c340406982f601a231fc2210a92089488c4549a2ca08748a044538ae24f521d0c3a108a6152472e8e3f0c7e08ac7404549a3864e8c2ff85490aae0c04a83463fa38618cc44a46018e82148a229d1c327461c748e185ff0a92155ca8391c308a2114c77843a1a3860e84300862b2a124e8a1d0c3a1238617fc2a485570c7d1ae61b892248c030e848e185ff0a92155c300863fa46a541a300c3a12386115472388952746398c1088e250c4a4892214c71d061d0e868e183a108521804a7c91c3112a39e430d8e3b04263872300c429074253fc0e591c30bfe35b431586cb0853470c1d085ff039635a49e79026874310a42548773238610543b885ff0742498c44a86250c361dbc3768601045a3a3474986c711b9180625486ed0ede391c7278e550d7e2372214c4a90ee6470c20a87710bfe0e8493188950c4a186c6b98d7b1b021afc24c86ed0ede1ae21d0d1c3112a17fc1d086011abe))))) (q (q (q (ReplayFast.packedGroup 6 0x247c6eb80211b8e07340e7801903a206dc1d683ed07d6051c4aa81ab134906de141876d13be1dbc0db89e48507247c00c8021028e25540908dd8835704840f790328353073c6e381d100420044a5581171bae246c0828dcb075a07347fc83bb059200640d582830352051c7f18121024a0c944ba944512c506a61e981cd1ff237241fb83fb035227147c6828f05121ef42f2428385060fb41fd8a288507006401081471fc604844ba83ef12b106ae48d810500420044a5581171bae073c6e381d11b960eb41e981cd1ff2072c7f78dc907760b242e685d70f0e06ac5d6828310c61e643fa87f9236604b441c8e7305e21c04709896729a21d4c3b04e13839a3fe41f683f7035226ac1478f8c850700640108a2307da051c747897083570f4c1dd81050592073c0e5879b0f421e7c0d587f5106a21644d9818d285e10142af80970e02095c3c08275133d06ae3cd83ff07a60eec08282c9236604b473981ab0ff21fdc41c885b285e101438082831c261e042b881c107ee26da709c97107ee27020d5c9b30ad22eb44b88a7914822a140d588d29237371c70989251236471c3b7876d1c6325243cd89429237384c49283d507760b246eb8021039a0064718894907f60fe40a3891312362eb44a18769281224bc0958d4d29ea200c3de8283206550262ca9408a88b1cf48084e319c2624943cd8bad1285384e20583ef1292384ca1889429c271e640df8934836f06dc3cc89d49bd737ac1ad8357124937ae48f835f1391375e1ac94ab06c2247a6e3d4ab288a008400c8187028e004408b8dd71242271c1b381051b8d375e0c38deb123e25541b081211bad37ae0e681cb06b2384c6f582091c6151161cf8187039a006401081d1288952ae0e881cb0e3a0c32a52c97d020a245aa4ec5912639522e2c0858d0b1634c2a22c349286b50d41a5540585925012a10c73b0e6a470c925541f86ae4d7a326c65d283e48442a1854f23d20e54326541f87220e748f485470c991a663a48698a7f312b4868533987620b0c1b18404874b06240c58025074a4ce279dc59d27f23cec58753f9895e12c458453dd855a021c15353698bb2498c30a845881a70ab49b480d2a7ab4c0c43153cf8ada10948f8855509e54ebe65887a7275d4d569aa87f4a78b0924a60539987b60f5c66d939918511d3639d86a9298d1d1e3a687470bb14e660d98cb1035e2bd49cc88e70e7a33329ccd399275f4e2466953998aca1e9c66c9399266e4d2c63653998a5e33142c189fb0fea1fdc8d988b9294e168c5b784ab11ce37e465d873527a6354a9c9c2e3282d436605e8c288833090415391c5083209d247dc4f511f613c2816c5710b1e16a438a902d088a43629c4c56d26c316449aec4cb0b514d568d98ff2a66b52fc7f9426f867235aa136c26d04de0eb2999c56d29be16a42a688fb09e90c6e18f831b21dd0c76827831d20614cae3c085430a961e448e38532a6531d1409b8528a6130f3438b9388a523171c1b882cf0b9216f45d7526989da522c2485267879e1cbca2491e90cca176246ac73f11a9498e321861f0bb1496e31d875ca4932eb49258393072248cc3c786a1238548b639f922c84ff163c13f4d598b0235642d1401380264f726bcc0131af1387e0098e1e9b3f004c6cf523180264e62912c01326a9488e009941ea417004ca10400580260012903c01326b9354e0098d52a407004c9d740d38026034a6ccc0131b31139e00984e69b67004c6d9452d802614b272cc0131cb11d2600987488a67004c29948f3802623ca043c013010d0cbe009832ea403004c9034baf80262eba40ac013102929be0098a6ea3bb004c99951cd802648028e1c0132655197e009865ea35f004c8ee5111802649a287ac01324c5176600985d8804b004c01250cb8b2a1cf43c64e4ba19646ba6f6c3712445364e0798171022d358e1d08d931ac608746ab4d938742087c1148dec9b170e846c58de91b26097472550bb80b24c22841c3a1044208546f24e25a832216a6d1c221041238926bbc3a11aae09646bb4d8b8742368c6c58e029b47096412b8da29b17096c6c54d5b8412087c6ad4d5f874238446f4820d1abd40b626b84f080e3004c1f88241059e1ff46ee818b074e4e4c012807127891e561f787949c3b0f0c05091cc8b5b013427688db0b59169634185f7091d02ae00980a70155106600985f9010d028e00980a3000d07ae0079290802710640f580130b4929a61b786b08b4b29a420c81eb1c3a1692813c0d107ee47fa807c3f720593ffe2c8878c919b0fa446645cb87de172a7f4c3eb23a53b9e26688489aff03f40c84a699afe133453448cd86da2332767cee72122428c1148ece9dcf3b9c779821f223d3b9ea6e821d1dcd298e1f387ec916b22d4531821d0442082487a4a6394c6082c9184ef18c761d9276dc3ef0f1d35fe6bf8a69837e50c45344e7984ba095c8a14a6983d6004c53449618752258270cc0ad091d3856001949d2955374610f820904423b6a625c3a104e92a2683a908504263b1a531d0df041e4472518cd71294d28861e28e7893c702cc04b80e892ff039413d4961874209da4a3c3bf04b6064a2e8c3bf1ba1172e1e4840a80471954517401b82c23fa2009c01307f60abc0098e7f1c3a004c1fd8599144217442e58023003605340d68df901a21ab249fc52f095e) (q (ReplayFast.packedGroup 6 0x38be0e881cb25550d269c483489c23133c5474d71a806064a535c35d1ae1280e34485a692eb06d44b84349869206ec4ba8369128525d63cd834903760da44a4434983760a0c2e681cd003200842eb81d112ea1d4c1b894ab07220d240da814892eb0a0c01080191c2205340e681cb1c5e0f2c4ba89ff14ca2a444a1872b024a40bc81d8209209d25d614181b503a2072c6e3879b14d6280c4a48975024a161ca6780fd0e3a0c4a717c3b51c5e06d46e38e550f3625244d08e4712e939564a1899f12e2391e15e8a309c5f29943cd8a6a9c2307341b8926f069d382e2c092429c0f0acc2024325830e0c92701c7f513611d461f981cd03a2050c3a84dff856625ea6d1c6a50551362e4ff8a652486534429c8d7e85270a4c14690e49aef07340e783f720b128fe3cc8a2294771ea43d08a8a93bf1e944ff49a58f4e277a4bec7a70f422a42192c76f07f6471a18ec7a314390c6e0f78121206106ae0d5831b063a40f218dc3250636437a0d5d1250636413a003c00703560e441bc94aa92ab280c3cc89f4922f1e5c53845b383aa41ca204c697017a46c20d5c00707d60fa41f783ed07a650c40d5899f1522277c4b889ff138208dc3b583b905921ef44018e730372250a0d5c1ab000e0fac1f483ef07a61da420485810b6627944d08a03138a0ef411b82c90f7a200c0dc9243129116ce3cc81aa881306ac00383ef07da1e644ba41aba8620a0c00383eb07d20fbc1e9899314fe27d44db89d514f208dc16483bd0ed604b43fa856b136606e449a40078b66001c3b6876f050606ac4cf89a10f32264a0d5c007039a072c0d5864f1b16038c6af8d5b1aee084c6f241ab800e16cc141891703561d64204876d0ede072c4be8a9114f2277c3ce878903aa2554542497d800e16cc141891706ea06ac3ac840906fa1dbc4be89e51406252453f856314e925f62e985cd0b8a175c0e587990f2e1e244ea8a7103aa255670186dd1c0d245e0038399081516ce0038399147d10260e681cb1caa382c1048e2e835707340e580331c8e37a41078e10806707340e590831b4637fa003c011039e00640e8801f00660f241d6804f000e193c3c180b0806716cc0d581cf0032074420480328b6706ac48b85b3123626644cf83c505061e8c4c9491b8c7607340e588b48b6706ac2d981cd039622d432780e308aa115c31d849112362a1432a8a40923719643298a3a922f073c00c81d1006700cc1d641ab8b663b7420483c50356245c4be41ab878a07340e7801900423a3c74e80db036606e448b82a71236247c4e38955134a051c1b081aa9d1f07340e5825d04b63a3a74ec1cd03963a7412c8a8904223cb274ec1cd03963d0c74e820d1e5d3b760e681cf03a2072c46c83ac8b67013c2d991c69c87390c76e90ed041a3ba282cc0d1054d3fd683e821521993fae0e681cb1fda3fac10a8ff49c6f428c88f82571ed916ce1e281cd0396102445a905926b606e40d980e701ba038c22a844f0b660d9c1ac891b124116ce0108011022e07342d981d5294a38da2d9c1cd0396000c7d09085213641d4798909909360a2402e85b2a6b70f14204891720b13a3e7628a89042e41ca48bc409078a004401081b90366045c7478916a5cf2a24753cedf041a437a48bc0190042246c0a389169d1f07340e58e8f151208441148ec29d1f00840088117039a0754104821f294a3a9a48bc91706ce4d6c7475059837206cc0e581cd116a255448f85d30b8a0064010891b0c76271c0a3867f06c2048482c4041839e07441e3916d00820eb233dc67b079e45b276ec21f04123b72937c1cd003200840e8814925ce053285ac91313a22a4249dc5d30b9a1e4449d878c9ff3288c50e8797145137ae0e681cb210a437c106808b1dbd246e0e68019004207441f494351bd5245e0e5892112360d641e3908503aa245a7c6c72b24e5269e1ea83d7134d3a3e0e681cb06ce2a2471bd00104123fe2718c4c9109137ae0e681d11c6d376639594049b8f0f641ed897493a31e7c542493b87f21ab2489c79b0f4a2a2a141c913037606fc14189d1128624942b68dc70b2216a426787a51275371e718892493a30a0c08289c913be15b46f5828313be27242c88e8e922706ec0da81bf050627444a189251226218c3fa91b3051e24bc6a68dd893a306ec0df81b50042004408b828313a23e34511895910c61fd48d9828f1b8e283c46a87ed07ce28a27c6c1b51f1a25c42b6879b12ea16442d484cf0f4a25b27c6c3d907763e341478a65294e533440185690fee29040c68097279d0a3e2b6828e9f1b0f643cd856b299a132c7938a8f14d53c9e2c792c293a30a0c4e4895513be15b443187f52366529c4e8858f1d1f1e942d484cf13b5384e39e925a9bd71e6c4f24dd98f36248446a89489baf0d9ca1b4dcb897a16a2434c4c90b510c5618a8869216937261ac836313d1371ea4789e889f704dc27d45e586aa271c0d483c91bd50a0e0dd85710022008414185a90a9a1c5493742838e2a0a0a147c58f26b90a0e2b885d30b8a1df48dc84cf098a1a020dbc715236d06a66e394ab035206dc4e48283238e1dbc3b6828f13c90a0e14181a9295606dc4e483fb13ca2eb4147c79b13bd0a0ea5581a9123e375c0108011022e073c00c81cb028e25540908fe3204241540b18eb701c640f413a8f2704ae52920dbd4ab0352) (ReplayFast.packedGroup 6 0x73c00c802103960a0c185837b06e2051c2c9944713f6234c1a480b11c5e0f2c3ad82750637038c8b940b18ba61714008801f0d0a02c49b58981140e3d7a185c283006e073400c802103a2072c45a830b0622244c1c8875506960d2424b89fb0636234c2c9858f02a10c6e008801f01624dac52240378396073401b88b506361d5c18e897d10d2239ca2781cd039622d41bd81c0863b0c6c38e8282863700dc0e581cd22e622d40e781d1063a0a0c16e831306e224d41c8834913d203740da82a712b20c6c4d5431d8396073401b9173116a25f4434944f12fa07340e588b506f603b606e89d4806f07340e580ed200e42348739045041a082c771911b0eb61154227914d225244d401b8759229d03b60e681cb01da3fb47fb820b20021d6c3ac863b1b8d03b60e5831d203e1d448f2815901da1d64030c1cb039a41cc0308893212e184437987ee8ea3072c84289f5062242541748750863b0c744fa894383960c444a182eb0ea30a0c3a849f5839a1d541a781ab13d227fc53f87a713e9250e0e690ed0416448a18ec1cd03960c7477489430eb6390a4a1c2eb126b413489889430f4e0d2449a513186f629fc3a8504d924a0dec4e44ee982b2058c75a4dc783a2072c6cb8ff905061644a368312863b115418e886d8e0213da18ec4550eb618ec8269131063a056443647518ea22722545c9d5147527462c791f6934f269c4e849c59516371c6bb89c4951728a41f383e512b235dc4d5486987ea21a2542c1cf03964b840034a07944619645034a7f934a0d2252fc71526b129661ff89fb947626947fc49db86f64c224eac01900422a140e048699d921cfc73f886892cf1ea44b389f514b229c44ea496d943a297c4ed89fb12da29c61d88ee89477174c2e685c50bae28ec5388a1694f30d8ca484a7194fe1e7c53849179516174c2e685c50bae29fc48b8a789b2f174c2e685c50bae0c7450b8d9714f128d64c9897b1469374e0508dd31361511650e8a170962281a9b5c9810142281a548c58f11a52a16a238488863b2a143d3831c950b288c3d48a8492fb25f49b54a8b95162a443ce8a8495171e8c3cc8a8aa05f52ac1414a3f86f20a0a4bec97d147e28a2753c1cd03962a248178ea68a4b135c94d94d90a4950de276804909ed50d647094a2a85f0f240025301a3324c043c652ef8dda190c3774e1f83ba387a4c5c0ed25de262a34dc0790d3550862ff8f16a8231c743b0540f8e720b5c1a64e618a9e15349238e6126e123162d4817f11894f9e2ba8715249619a432e87810eba0e4c317908b0bb14eae31c93aaa79f159c23285408bdf17bc2f6877c86030c0440c52a3801e002c0a6403793164a8c01b53b7831246bc1d3539f8f421e64582535da74612429adc0fd032915262a48002a5ef1c7492b52f5a51a0ddc39f869d0d4248c43b052dfa842492638a9248a01b40340aa8eeea5af0fc41d182d727b939e673c8f58a37f0ec48df520786e2481a136c3a104d938762b48e1c9cfb061c73e407b8a9601ea955c2b525ad37d61d08df48d370e8434d503b879a40ea727c6dd28a113ee1bb84fa836f15d40db4d938086364a6f4c3711c9d00e62f580389b670e746d948b1874222c24b0c39912c137961d08de49aaf0e846ab4861874237a2171c3b905c50b7e1df82de8633218418c4d6787ba359a199c3f1066503561ee80d4975f0fc45d7401d83120072172c3b905c946fe1ea91bea40f0fc490348558b0a2152937c39b25e942ae1ad939e90230ec44084f3f874242aa72cc3711cb1377e1ee8dde912b225479f42fb87420bea1c7c37b071d471e1bb93e6a1930dd48644db3875236ca8e0c5950e8e1e428c0c2d70dfd21a60e881cd10d126de1a489b69d1f0f3c7474e45815a3912866c1cf03a21dbc1f783aca16b1db4a075075a0ea35ea841c56b039e072c3e889b3012e47044e4507d87f20eb283ac0db04e93fe685a8ff893bf27ec4ef89e8a07707440e592dea05f07340e58ed59512082410f8ed4808301040034ee987b250446a64edd8e4e507a74ec357059250ba747c67122d925260e681cf129139561ab897a9b9322bc0c94a3b947628a43ce8a1c9b470e1c4bd49c79b9227241ae89c6948b07340e58f2f1e86082c7a949c587b60f5c4e24a41a89a22d24e8c9e907ba26aa36fc6df0555269642b8282933f0ddc9db4975876a15a40c84971820a4f524a4c3f91b45244e0e881cb07960c2a434d44b06ee0d2a3a8c9a513a907d60f781f523010d2643483490b1e00440e5801f050652ac1c883cb122625243a8899f055e2a443cf8a8511a62904058948d014225c44ff835f1eda25ec12c8f3092e307340e8874506952526141886929560f2c1c88349055e25243cd89a09293244c141886929560f2c1c883490b1e004400f879b0f4a0abc54588d3148a02c4a46865901420da47b64913850621a40dd94ab07220d244a1879b055e2522434c9d103760d244b8828306e2244c293c58f003200847dd81470a4e1514434893a92e327444ba475187b20f6c1ea897115221d444ff497586aa06ec1a4858f076a0064010828306e227fc1ea8975080a0b0c54281b5099e051c6c5d2f70b5125d614181bb12860d2427e83b510b2216c8d987f70e3a362c4ba49d186921cf44898a9113a239541a44913922639562b68e4b899235ca723c49b1c95))) (q (ReplayFast.packedGroup 6 0x904768855b01b61cec39a81a904f520564d98e9128091fbe208841310991d462b9871529c213c492884d90cc600823a4c63b097e118a3a3cf7f1cf11a6633991de8cf71d643c8465f848e0252024c049132117ee1fc91d28bcb034415545d98bea19140104007800e50ba2ebc00727cd174e00392de8b9b001c9db45c5800e4702299c00725e914b600386988a4f001c9244457800e498a203c0070e8d0e9600393688693001c9334325800e4a42038c00700e102ae00380aa8027001c009431d800e526a18dc00724610c2e00392248607001c9114301800e482a002c00700090bf6003920685d7001c6a94283800e480a0e8c0070a59073e0038e58839b001c3a441cb800e14ca0d5c00711e506a600392008303001c5d74177800e20520a8c00714dd051e00391dc81db001c8e640d7800e470a030c0070cbd010600391ae804b001c2fd4021800e176200fc0070049006613681e6802301341804007828e00440108061000e2964434801f134a01041ff89c701ae06bc6f5801912cd035e003802114b221a41ff89c70022018402081af1bd625b400cc7590b2a24ea008c0070042296400f8011039e00640e882bd056e0b0c4de899907f20e9485a40618042007c0038a59008207340e781d10396290415e82b705864d444de899907f242d2020c0070042296400f89a507fe174c0e08d771ac1001e010801f00c2001c02080dd134a2a2a020c041004201840038a1d003e07340e589a501da260415f917313f61d64740404180c2001c492801f134a03b40bb4007803e1db40038a85078e01041f4840701c63a9c81d85e503520d9c49040618372007c0108a1d02a607340e581bb147621a404580d702fe05e482680ed13020afca3181d522e6040c80f875b0eb2018472140ed803e00840e681cf03960f3c33d8275288a039470a40d79d4e40ec4e340b18d2e170a019c36929210086010801f1d1e001c01989810162022c31d8147124a27240ea81051fd5008605880110042022c0a38116806707340e580ed0162060c1aa801f1d1e26940198007099a051c31d837f0dde21a433780d680670af401940d79d1e001c4e2863b099a054406b81cb0f4216844f289a103aa42320a8c9a51d1e28d20a3d34b003d035e0e681cb2282000c10790e4816302c400f8e8f000e26940a380d7142e054415889ab1aee07020bbc007003e07449848ea706ce272206bc01f1d1e26940a381cd03960af406b4151839607348b9801f02a2168470a86e3249505460e681cb234d051e0e681cb0066035a058c1cb039a02c406bc63b22e502c600f8e8f037600cc15e801f1d1e001c0e881cb13b627240ea80b10426085431d8ecc816307340e58ec3045a18ec83f4033800e26044c982b70f4225e44a489a0803f007c0dc801f000e0f1c8b6864f009e43340a393e502a2245c06b81a90c7600cc0584147837e007a06bc01f037e035c00f8a85003206e40718ea7000e0f1c20583ed00420fa40a381cd039622d48b6864f009e43340a881ab06c20d643aa94d3123d05464aa89fe81af007c54281cd03960c6c00f8007078e45b4327804f219a18ec51f89168163101c020403784220874761401f806e007c0588349039a072c45a80d713020afc31d8a1c81af0a0c1e5902e816307340e5830b003f007c05880d7003e00dc2e685c50032175c0e8828302a21dbc4a483f9143a0afc03d8d791301054601b801f01ae0a0c1bd82dd209a35dc1b88a2313d228a41f082830b9a006401085d7039625640a381210b1a39cca67880301fa1fdc84187d10e3a53444c08257141e1d4c93540d7803e0d24058c97d1292365a00fc037003e0adc4e087a7136d007e01b8a23135602c40a98377037641344be81af13d20b2450b89a70ad60f0c0e789ab03960ac44c087690032008400f89590b0205dc3fa88f7297a1f4404b827504f20e4432782af0ef2283c0a88a0b01ae0bac09580bd1f2105de8d9812d050a067a058c037056226045118925016225f450b8869210627a41bf87f5079646cc1928e0b12b102c649281cf03960ac44c081cd003200841418371079627a413a81ef036a038c4ac81470242407410f8eb2806f05dc0588037039a072c17e88690e7a0c746cb863b22e606041bf83030eb90c7639e886905060dec29342fd9ff202c42668f2712f905de0e681cb116a05dc31d89fa82ef02c42ca873d123624ea076c63b116902c60bb8355016203b4141837b06e20bf4497896314ca29244f88a0f076e162c1ef8405236a490a17ec177016203b41418871006e0dc41bd835501fa29fc0e681cb141625644f489250b160f7c095901f2062083495b40ed82ee00dc0e681cb05fa45cc0c080ed12f905de2e6801923ee02c40e681cb116a05dc18e82fd039a006401081cb0c763fe446a815113be51e41ae8a0f0a0e407c1059030863b07340e588b5063a18ec7fc81cd039622d47538457151d0c760e681cb06170bf445a40b1839a072c05888b5036a0bf631d8d9682ef07340e5908921c6082c88b40b1806e02c40da897c81630044010832505fa3a6a01bc1cd003200840e58037016225f4434817707220abc0a8814d11ce0c2c0bd875922e50c2e0e681cb116a1d5418889c7210a250c800417790d200640108325028e0c2c4e3817902ee3a9a185c1d103962542058c037039a) (q (ReplayFast.packedGroup 6 0x265a4dcc569081a1044050847f12d3193c92549378f122144540892914321e7c539879b299629ea494c789126e1e244288a810ed6104c2088a4f0b12277c51b8569125215043fa880b036625a47f98e73136626e44fb89d706db0db49a749df8f1221445408a4f0b121dac209841113d203f408289d7078a277c53d856b125215040d987f5101625a43e888cf0f2e3fcc7398097016629cc4dc89f70d32131c1b682cf26c603a24efc78913bd27a63c488511502293c2c4876b12ce29ec4efd4c913be29ca4b3c4130822259a4efc78910a22a04a18879714f52726218811693571e2442889ab150124a63c48851150224a44e449d38d7e4aba428c78910a229ec2e98a73286228645d683cf132a0b041c88715072648cc2ba934913ae492c4e98a5b13d225a41ec8a7113ee1cfc9468a4f255626e44ef82eb146e36b41aa897a93d31e244288a7b0ba629cca188a19175a0f3c4ca82c10aea4d244eb80131cfe28dc4fb89e587aa39524efc5750f021df41c986750cc60734296908b05d5275634480b3094d274e3c4873d0b2a1e441c88851175a29ea49ac69d0c9921463c48a4f10a20fec2cc879124221c9c39e868913a6296a428c78912d2293c3c4885114320f642b58769082610442c5884f109a24d442c88031fe626e41fc811907b21e241578a5b025627dc39f8de90ab6275c99c8a7290a315ac3ba87690f12104c20784111d26296c4ea89690b0e213c428884d0fea1f1c4018a4f0fa235347f9809713ee26e4969873f06ea4a340a78d690ab6153c3448995094226c42548a37091e49ec24949d58f123a4c52d8df911ce1a243938a4f13a715ac3b48413081e10442c1885103b61f1c08c8dcf094d076e2b587690826103c20881da926f06e449b49c9836625a2494c41308221dac49449c7a42a129a0a3c597028e06b228dc12b1a9a48f428d43038c761d94181923e8e9310943a449b58f4226d2495ca4b0a5e24aa4e2c4250982538424749c1882610444bb8a05252e490a4dec9150a5e25924dbc3fb055e292a4d6cff3135926d63ce8a1e9357162452749a794ce3a4c51249a58e7a16543c48a7b081e104498e90cb11ce295c4e189530d1225cc2be80bd094e48540cf49a1881e10442be84a093331a8486540cd881e104425784a081930334064801e93271e9c3d08a92931f12bc5064897912e1c9c289498183de0cb24bec11927992556209840f12a925e690a84a092330f8c48c496d88ce00824b3c8630ad64c1228ac413081e14524b1c58f253503b6076801f086213ca4afc6eb0e1205da4aed02d0e2a23ea4a9c3d707b2254a4acc2b307ae22ba4aac7ef1e71253e4a28a67123e25ca494c58d109d247e2c38921247a529a457c3b506ca22bc4d94919817a247a3c4c94f125224643c481b50f3e25da4a7c929099624643c481b51b822562494c1b512521e24708896e92531e2449481b512bd24a60da894f0f1225dc4948972929f1e242098411036a25bc4bb919d0ed616244a794cb12aa25724acc7a512e525462b885a892870b3c73d49298f36246228ac7ef1132145248cc1bf12312476440847e92331e240da895a8f13247448c8789099637044a1491d8f1224742658dc0923f103c208858b242e067a48ec3d9099624643c485710376252c48e87ed1ae629b248ec919076a06ec4a584cb0f1215c440187f70b524d2c73089e7148e04144ba4919899606ec0df87890ae216a42c7854f123a0f9c48c87f52366247c49487ed142235943cf866f14c124a6493879f1aca19bc49e491983761e242b885a9123a2544494865b123125460dd81bf0f1215c42d4858f123a0f9c4a888050f8a25642c68413081e28cc50481230f3e146c51e87270bad25663c485710b5206fc32d8e61076a0efc4c14951923e1fb432d8a11131e0ecc730491992320efc730491f92521fb4519491d8f1215c426585a90b1e247c2c6876b081e104448e868b095a128444385690fdd247e3c484cb0ae216a42c7858d0ed6247c9a48950923f06ec48f49558ad24c144d849518b1a0f9c3b58413082215a442789350fea048c4d989d2923f104c208893d0ad246744278e031231247648e81bb12552476525858d07ce1dac091856912691e2626587890ad62474793891f0f1215b42d4859114da048c2bc8769126a0f644a1491f9e4e24744a88121024627cc2c687890ada16a4525891f136a154c2a88769082610442b583c3109e1fd44d98e6113a628cc3fe89b1131d25462c683e70f121da42b58935882610442a0892f901606723c4c789051e299a48dc58d0f151e263c4938915251e2648e81230b0e1674209840f08221dac1f387ed1006201c40287f70fde1f1c3e2855f0a361e2452b84a10952246c2d483b50ad23984521491d837624d44a8856d0ed224bc2c8891d10061fbc2b38dcb125124764aa83d9123a0672497c92f12a1247646a891d124604ac4984955837e06ec4934951837625124a4c56f1b95250e0df8a2a9277022c0c249358b1624aa497c94b037e24ba48ec2af07f2247448f892a925f1e6c49349258826103c0958515113a202c6a649218826103c0918514923f247c2c5841308221da42b5884c923f200c7f9491b94f606fc5124917879a1c5c72449139b1e3fd2135c26b05f50116120839305aa09dc8e28045003d23ce120939490d3) (ReplayFast.packedGroup 6 0x3343dc45b9819a16e24d0c79b18ad263e121830a8993132493049838f4a1e6c6a04979a3663fcc58a49778242533a4b9c6ed0c5e36424b7c3c727c9259e1fb81ac92c3132471440af87ee061c33983cb0482293446d8d8312c202bc0bb8ddd01a525962b784bd24c1256e22c86231add25563248cea929715ac4d949458f4e2bfa49ec3d5184924c63d187a719ed24ae1b0947e924f1e645924925a66e325a491c7990f4e33ea490ccf90f42350a48cc79d1a8524364868d42922b162c692490d8f46350246bc79d0f3234fa022c1a9008923360598d7a8fdf193c6e947ad8e763ffa3c4c803100a1ef4421941c8c93162c324471f8cb2374a214c3790851192634780bd1fe648549fc463787921f4c38b864f061a074c13345b786ce075485245a58afe146e25584651fe602f434b90b28a2b39d4921451386f637c207bc0f7029b01d40a644e98c3a4abc3e944879de218ec37789030dda18740d4441383c63f74a1b4411a74613da207c6230b490e362ca84d70aea1db43be91e90e3e0e441cb85c50c9248421c4c7451199076e38e9358836318dc37740cd836203341c481db152606e44a5838d0ed21e242b289770b02259c4e080fd020a279c206c71d1c750e360d981b083b70e243c481b10f3206e40ed87ff0f12251499b89e1082610449988803144228040d98e7312e50e26a1881b083b71e242b2841308221dac2bf8540836303341c487890aca104c2088a2b0ed615fc3cc89b5109e28943fa85752996265c50489b1130503363c481b10f460e2420680cd2862269a066c38903621e243d1840d019a14bca1881b9128903362068789019a12bc28a40cd881a076c3c48565071a168c39388b71db6221434480cd0fdd0d3e197834e881b289420685750e2a4d2c5d6924b13960f3c96a898303aa0afc00182631412121c4e2440d931e1e221c6c7890aca104c20791e30a25076e0ed878883630e243c481b103b715ec2c0857d136e256c74989648363076c1c68317071206c420684e90ed20e2427e85d3134d13a61c48787071a076c18b81b1081a1da43d6890d11ae1fbc28d84e912b650c44b9451b942250c453344e98f1216dc4928d4d0a36168440389190f8e13a44d047ef941a1456a188a56881b1e242b2841308221504405840d1d260abc4ad8a0d07f226b2206c7890aca10442098541101610346a6895b03721e242b28915137a049428a440d92ca284492181b9126106c67dd88e710f6074439d82070c72169420681b1036628420d8c7890aca1fbc4438df90d12239c39389550b42268449581b114191036206840f1cd639dc2ff8e1b041e37ca2d2d1f7088601cc24441db871a0e243c48a1f1d2629842bd85a50e4e146c4b7892103b650c45434921824a06c449e451b8f1215ec209840f0a3516963c48389143e3a4c530857b071a103c20888e71db625bc34489251a9a294c2d08978871b0e243c48565082610441c687690eea0f0c491873f25a639fc764928d029e153c2bc8689109e15043f787f51016221c44c8193012e24846e18a1f12de294c7f989a1095626fc2548a3d1ad238342d291d492431e241bb8375124e28444ad852f1241264e18d875f0c6a4efc010492387120e341e187690f121594209841113d63a4c4f989ef0af6213c3fa8193012e264c297892293271e242b2841108263a4c4f9857b109e22dc4aa85a30e4e12a425594ef13da153c92349238372248a1c6c38d13d650c4500438d881e104439f92d31cfe4a342bc8689071a264c5438a570ab6270c7f980bd138d26563e384a69327255ca188a1e92af1cfc969854d12a6053c94686a10d3a035c9e8802092a70b5c6cd438d92b650cc4b943898f121e9c3d087a9071a0f641ea8389132625cc73f8a0087130f541ec8389132a254c4fe8e7f12dd254e1ea83d707b2254c4ab887b1351254e73f873f0ab6254a4cac7890aca10342098411151a2654536857b0aea492ca65884f132e193c523887d1372268a4d5c63b238d0e363c487a90f421e9c4ca838c934b468c3e9871706f6035c4cdc7410ec1253e3b693490fa60f3438b85450a8619a432e932b03960e6c37f878d0d42035a48fc37b27190e363c487a90f421e9c2b2840d08220e345498a8d0aea492ca6589970c9e291c4d180a1123a26c21c6c7890f4e1e843d4838d123e2eb42e9934b24960f3c49e8a6113ba193c4cd894f27b24eac0e5866314a628bc51e494f8ba62eb41e7899b06aa0ddc4fe9491057a28f4538801312dd247e3c487a70f421ea41c683b5150e299c4a2853314020d7444b89e10592247c393941f12e621ec4e182b72759247e3c4857b11ce156c4b989c314ae24942d08918912f0dec97b438d8f12054c4ca891f112e0e34533835f0a5e280473f894e923f1e242b2840d08222a4c546857524964d2ca6589970c9e279c52389a3266e028448ec91d0ff50e360a987890aca104c207889714ce14bc2bd894f11ce39fc3938a010a262554092889d071a211c19548978f12104c20785d3269629844ee852f123e4cdc4b787f5112e239a4cac995055e0e445d689a5150d26565498a8d126f492c2eb86690cba24a63a087370041214607e81b68f1326ac3c4892914322144540876b082610443cd879f14f629cc49b8a370ad2213c43e89949373028423f49958f1226e44ca89d78aea)))) (q (q (ReplayFast.packedGroup 6 0x407430087a10f4e1ea468f90cd1a451806840901d0f4218047af8d0e8c03407430090811d0224dc3d487a11e762e1c6218d211fe6432c764880723661a2465d882d10b20d7c5055081a03a180425584b121021e843d38d331a6e433631d85950e7a1e343ae87651d92266434e90c19cd60dfa840c601096212ac80e87a11ebe24dc69a4f5f855e0e445d64e819ebe3a0480e87a10f4e3eec6914f5f9d0240747dd87a10f523dfa740ce810c0212ac80e87a10f4e3eec69b4e819f76158430084b10956407425487a1189e34d47af863b1d014076840860120fa40745328a5994b2432a80ec4ab203a40b285ac105299d42ce255902c97af26c45eb5081926e4202841c4ab096233ba840c60120fb41f467284ab19dd41f625784b119bd41363448ee694170f5c15b81ef1416101281dc63b284540be65a8799196540b6679879919e140768658cf10f4633bc52cc9990d3a2962803c93719dd3fe64d88be09fef192457e46018c024c627fac9b316a915f62be858116ed3ce61af8dfe9d370acc55f4943936226cc5dd46019d363ce43d087a70c023eec63146019d361e9c3d08f3907ae3eec6918b310ac2180460582b312f622bc1af89428c03294c2cb86009fd70ed41eb88bf0f963e4615b84049287329c4a18cdc9e733a6c7dd87a10f523ce449b8c609e733a6c3d487a11f763ce47bfc9371a413ce674d8fbb0ac21ea43d089eb1e723d7e1eb8b1d17ee0acc6e988af0c9e1f4c6494f39926e25a46044ec393622aba75acf5f18713a6e74d8eb519e23eec3cc8cf29d6b3a6c7bf8ec31e7215f42cb8fbb09ae3ad43cc8e2d17c13ad62328d0717be26c43fa8901110a3ad27bfcc391f763d7e3cc8c3a9d873a6c7614f399f762992771c7a319c93b0e2cb8fbb14a61806266863b0c013ad61f286970f16128439391f29d3724dc74d8ce50f3a3eec6744e9b926e3a6a759ca2f1d4f133431d93b89d373eec74d89eb1d4e25a64b48a2e9d4f2f743ce8be09d3733bc3ce8cf29d231e7463d49fb8f7227ea747d39f160d38a62668e289d0319c43774e7999ca1e746744e77981219446054e75a93e39ae8d1871b004139a61dd928e9cbf42a40c94045848201126f8cdf10ddd39664cf8e709c87165476493009c771f7497183390a5138be9f28e70915737ec0014629887a18cc314474186361d8a356c8ab0d5918a63a086289c3715cc21784f29c2315f48684dfba96a37ea701c61f151d37ee872820f228122ae12288aa85af0f9c3c5404583f2011405183ac808b0b5c0fd80449be7056c8314df18bda4ed26f5c5432541373e10c87dd08c128de9578a370d59372e13d8a6d0cf9371e47284f49227244c84690e7041e4522300c4d70dda365c30f86009b874f0413d4d8f8cc2363a6cbc6ef25de363e1808a3386361d72108ca33292e08a41084d799a661e6469a4d77925235ce18d876095031d9454087669aa71e6468f4baf84820f1c86e91de944751dca39816702ca3aa2366c5bd2101137e2ac84de8d833b8c0af8eb48d6f1adc35d918f0d82465a35dc6bb0d9a4642033c3eb04820f1c9a292770016019c21f8461144637ea549c63b08c210f4547c6ed25de1aca546cb510f322d3a545caf70f322be2543cad70f322b52542c7a319b908461088ed6950317f44944a7f943a1d720aad0171df205548314a7b82320e22539c79d155129be494876494db09ec2fc82748aaf269c51244df8aae137c1d64a6995521e8c5554a4fa486308a23cc4650ac211ec527847894cf0b24082941494cb339c3cc8ce894c331fc3cc8c7c94b7266449a802094b30c6c7094a5394a61ea43d087a71a95295e6cc930a94a7294c3cc879d1a05294e68287a31a0d293e04b91ca949715142a1843d0c01292637686eb0c5e06a2523d0f50409291638d86350ecd290e33b87d28c47188c30b846094830f6c1ea8b7284fb39a413e4a3f87aa0f5c61144a38afa119425584a2947b135c99f4a178e82285a51dc189263d28de122827a946b1dbc120907c94673bb48798213223116fe2de85c10b7e0b6c9264a2b8f4e347a514c33f1451250e1b8894291cb15144724a29859e0d4a512c6790cce0082511c9912746117a17cc3a105f1287e1ed83e5296d28763198639004128669d1881909e1285e26b831b125210bca6d4a1189ba1bfa507c13714d128360f7832694170e0c14b4a0997021e645bf4a078d4a3682502caad0f322aaa500c9fd13ff2e9c3d18ba893fb1e643ce8ba493f721cc21d49f7a3f61e643ce8b2c93eb072c3508eda93e705dc37549f1a4964f64331815093df0d940828e5e93db12f4212845a93d70f3c5d649e98ad222ba07bc0f7054d279e4aa8b7893c317445ec48f3879e19c447989ba8c9b1a94326931d0a86156c39d873513ba035c9e849dfa892072a4eec1cb298d1cbea2483490e5e0bac39d94c693971e7c68b49c78e6a0baa4e1c68f250919de33b8665004127064e087a90f4235024e0ccf70f3a33ea4dfd3ab039526f61dd81929373170486049b784820f1c8ef82750bf23c5c20849b59fe633aa49ec3d7127926a62c089a8935b1efc2dd49a98afa2e3206ac1ef0532035434487271db5269e3b8922893471e7c5ce498b87b60f645ce40cd819a262a0fac0cd03e91eee06687ba8013033400447b3819a1eca2ddc0cd0b751efe06687be8f73) (q (ReplayFast.packedGroup 6 0x29f43ce8ca3266e1fd48d99243270e25f466c406780ce146c23e943107d629f47498ba916c221bc5b883e1209a4642437c3eb14fa2d8499b87f910721fcc3fd8881020a0eec2b0896f0e8a0dd49f28b41072602841a68119172611ec1b381d502d24fdc17982cd10dd019e28d847d00ce50c42c083eb14fa3a4c65393370fea46cc921912319b9019ea1880669b1f0754266800280cf160428d83eb14fa11f42b091f300ce478c3fa91b324862f447598cc680cf158423e851b07d629f48f983c723ba12ac6c788cf016618ec03351fb916e22e48d987f7248626cc63751f392de1d141ba93e507260d3408c938710061fdc8f1c9b313622f128eeccc71bae324270ec5810836168ca598c6c93ff25fc2d14671879248641f58241137619c44ff93949abb20dc41082bf05c649c24ffc6711ab9264e5108ca688fb146c1f587751d2611f43cc87a313fe29f46528581020a4cdc3fa91b32486336c1ba8d6918123874380937e88fb146c3cc8e93132611f45a18e2f8cb228bc5ca447d94aa3a4c3cc899316c64cdc3fc88390ff622042b083c7048225bc6b48e2f16e60d541c28b95060a4fdc23284ab0eee074ca01847c9327295474985610b02472c8e687f52366264c9218bd30cb228bc66449938b020fac3a2837527ca0e4c1ca834b069a07ec08c819b01660ab434f8992a39b26cc4d88bc69b1f200c43f8479083a1334714863b2646363a8e5cee71c5218ec3518d8ea38f332464991c382420f7c85a51c1916e22e48d987f7248626cc6384a3b89622e42495c3dd03de5192300ca3b003d146e3008e930c0250c428d892b150f2a1c63187a318c12a1e3cc879d18bd24ae28d8a870c02470c4958c63036625bc5468c2d0b020f7c09094cf020a13348e08c1ca387180428d8a8712561e640d9896f151a30ac73988030fee4cdc2668c1b23830de4243451b8aca146a8d3c6591a95146e30094310a35465e8d990809b2f3fcc64947c19a421e8c691451b8f82146c3008e931626348c89883e30b02365c65f92430242200ca6787f7020a10a41e28c889b2f0fa43a2837527ca28841c98d97191110a699b8863191203f421447c18a36180474987c1232e06cc4ff51978c023a4c3e089f70a36465c8d351af9362028495651a7a34e352c2e88c0aa34f0f8c2c087a3181208dc4d8906f0fea32948d98a212486336a837c3c10cb21da44d880a10fea1fec9cb812d104641ba8cbc3e31d2627dc8cb8d4b0c9234da8cbc3c727ca16043d18cdb2486048440187f711f2465c1bc8a7d07360e747ed5197936632923e0c6011d261f048cb81b31409465e3e086011d26146c4958e93036625bc5d48b7307ba44d4717516da17a218a717c96f03660f1c7498b63077a2dcc164835b0ed24cdc9fb87f50ff61fe40e9812d110220e411a830504ea1ddc04b8a1317291f06300851b0f82180428d8e931c762c723e0ce930f82093449547c19d261f04773868913f234da3e0c3e30b023a4c717892b0f8244d61bc84cd090d3f6e1e194cf0fa203f404b830f27da09ea71dd04d13f11f067498e3b0b02490c40188f910fe1fdc1f1812110160f0ca679337192612ac26687c09c7731c44d987f523663fcc6644e2f9d260fa44b7874506ea4f945108393178e365e1a681050232533a549c4ab083527e62c089f892ff12ac69b47c188ca384499a86890dd6193c3bc91a50aff1bd43e0451b8a361e743cc86010afe244ea188d1e8aff1804a1886010366146c300897f0f322e24300857f17d60ac405891348aff1e642d084a9171218043c38d0d29e61c9c31d8ee7090e15fc547875d0c420de440c8912944f04640908cbd07d21d14513497f8f0e24ac266863b1c523b9c2438d97060218842bf83790eba2064455451b8c0250c428d86010f3a1e644bf81b313f925fe2d28d328a371804a18851a925713347ed451b9c76146a2bfc4cd01122a4a28dc6010f32146c495857f17263acc5a0457f87ca1dac2d28bf5046e26c41df87f5236604b47399387058e331c08c83e90e8a0dd41a6451b8afe1e643c38b1b0a362812495c96f078e0f948b68b9316e212ac34b919116c20de438e8a7d0ec20e74717830112fe24aa8c8c57f266e1fd43fc890110721e2c182863b285145b64b785a5198e39cc0908803100a1fdc42189b319220de438e87610e4e453e1b08980a29b0f943b59456a293193c5175135a8623432891c745224525f61ba93e50e8a25f2898c1b31715448e1ba8ef09fb718ec71480df151d293e5278acc9aeb2d6499b8aa2852719b46ba428b9fb60a4c7e0828b1f6d1c963108dcc83c31c9408a81e0a21b194432a8ac0a1cf0f2438b87d31cca29f41bc839b258d18c631886eca1bb26c45a150d193622cfa866c9b11571420658e8ad71fe62ab27edd145221a0a247ed4e3b83661802515c7a9145527162b989c49c231da49e740198bf200626ecce3b1ce1299e2558e108d771b4c35d43058776299a17cc30505f127d62e389f494830f846ec495394a648ea479c3d914811a6e73288f2864b1ce44a940d981b21a6a0fac3f10649071e0e381f4a03b0d5ca7a431987660c621d2c6430749359e1b08d669bb304946ec40d387ee034a038c3cb00e13a362c38e8c98430f5c1ea8c209d030acc4574d0f87ae0f6c1ec8b5098870f5c1ec8b4c94170f549cc4601a102) (ReplayFast.packedGroup 6 0x4c465a8d070b4622e445d87f70fe61f4404b836102da01f42669063034603a217cc067131e06cc93893270a5e1584903879924ee31f445b89010e3a04c465994410d12409c61c8697205904c61e5818707e60dc416791d727160c347048e0505f2054409852778a5e42cc20d5271924633e28eec12512e12a4e0928814931f275c4c780670b3a2a4c0e08067295225bc4c991c18a5e15848e08a5524ce22dc2d184ab23ba2e4a933d1b3107e298c5b88a4116c1264e2978561175234dc09184ab132547062978561238222dc2d184ab1726331c7738a630d12471e4048909288147068d9890114c62d3c5b88b930d2e5102549d4a90ac233e46a18b9b12de333c92188030fee26cc64c8a5518aa1694694498f80ce1e64a54898f24cd25c61ad8970931f14bc3cc8561131e2a4c4fe902d024612ac6ac841b07be31fc0388cb4952714bc4b78a5523822e545498b62a38314bc2b0916d0956471a8b6d1c10b45263e29787990ac2263c4fe8c3b205a048c1f184ab1ab1263e2978561078e25bc4c785a309562e5462791c7024649ac1f18a7d06f2200c1cd839d0fee23e47ed498f92de0f1c45b88b923661fdc935898f14fa0de41cd916ca4d7490ca4987eca4cf52a467d8b9d12de33441ef8121299e041431d8c9b06f254224c9cd5908360f9c1ef899319b949961af832c96672d341608b32829b0fec0c3876f0482377406887fd0912053415352638e121e3435080208527074433686350dde0394149525187fe4c628c4cd4d17912f7e5ef87a317b93736864873f251a38fc310855b1b9928361ee8a0c94530f2c3b787170fa65124332932a80831dbc1fc8ddd04820f2c7689189019617340208e951b3d21a61e3886883bb26cc5a941cd8ede0f2c6a7824307ea0b3c0c38e0903be07740e6830b1aaa28a4244524d93662d7a924c105182548fe4d98c8aa47b26cc64c523b87660ec45e35231945e34aa625c3cb0482312c73e498f93662d8a3c2c3710f0904c64c78130a44b0ec415e81d5271e485e1c582ec9b5f353c1b88647242636ba506c36114193fa60fd8fe8a3d714bc9ef51c191721fdc4d991c116c5452666787a3199944c669487a31a4d401e4d98b5a9eff16946754eb3864a035a6c1cd8302ed244e2eb83ab8cd219740a841cf9c5218c4977866901ae24a4384875c80e3073c1d580708a370d94759406780ce146c99089130f421e9c3d48f7f1a45244e28d932100ce244c73c893714c93b8e4d98c729d670d7c6334d8f9dc6339a513c1d5057e194c8484913944e019c74989130f8350c43e0491380ce289c3cc879d1225289e28d8a0700ce289c589879928622c42513c51b00ce289c5038a55191244c499b87f5236616049219123197d289e0d9851b00ce29543cc94311712289c6438415270d284e4d98b56939f12c425590830f4234d2340c6810f521e745834681965e1e845814479945e2c7216dcfbb12a5019e033851b07ee034494c814102761a0423c859d2642254c16d91ff00820f3c8e88418871b15d49a0838c8d0306cc03344df8d121a7c26f46458c8a2f843d38c0a8c8b1e843cc8bde89bf1e2c18d942488f3146c03381b3140e11e426f86450f4e24dc7598d368c8b33cc517864f0cb2492c683460b82ee3b9a26fc4df0f421ad4759900689bf1e643d08eb319e111e61fb80d1253205040d9892d140e137c30587a708f224dc605460b940e11e45f044df87ee034494c8141036624b43d0879908f224dc5ef447984824d12194c6551a050b6e3b68597030e135c2ba87150aba23ec27891eb0bee191434040678a36019c16d8329153e1e843d48aad140e2aa2194c2db00ce3a4c5028aad0f3a24dc55442db8a364c84033847905b627dc59787a928622c1a16dc2db160e1e9c598851b0d362b0c714914916390b6e28d92170ac20b6c56180a113621fec4408a5515d20ca41e494391b1d0ca65618b310cb2284c58e42db87d609043388d6916620d541ba837907862be457483df0592003c04b80db032635ec9a287f503da238403a883f139e0ca2007c37906ea0f1c1f583a711c6477c5d789b704da003c38582da88f3019c3d0879d08f227dca188b0288f31e84033851b08f2137c55a8e2922922bf226fc79909be12aca188b1a89bf146c52a879909be48941e494392722182a914c7f71361182e1e4921928664e1c46781190166182c334865d125214a447288e10f021b7c3ad88aa8c174be4305875711c948963cc84df1d662c6a26fd431158111e623c869b273d11e612087990b0215841f58d69078e19c458d8a5512de12ac57384df24461fd443e89bd297a11e404b80fd083a26dc5d784f30eae4a4c472522387ce46cc4809387119e046405992771af61a2447089cf0f15366e4d88abe89bb13746cd521789562c7290ad21517c21ea460452158f421e745ee4a858f3a2a12905c3f124c9481e85985a28c631a8c31852038f3a32d2900c6a31dcd07f60fe82aa947712ac51d51f38556038437651918196033c00f404587420112033c0672631282650487a10f522e9a504cb7d0f3a2e024feca090f421e9c5d4486f86e21ac2038c37100e111f632a8a1280cf146c23e8e9300ce21bca1889fd175121bea18858107d629f4749886f1a96329c99b87f52366490c66e837526fe35a47ee8c0b12fb0afca71486f8b02))) (q (ReplayFast.packedGroup 6 0x12ac6268bf5147e3ce4663497f916e22e441f87f713622f444bf8bb684fb18d433695050a5e15ec2b085a3083622dc45c883f0fee25d4a4c80fd012e27fc38d81df079609f24ffcc6f183625fe092914e92e321ec62a8e7f07ae333c1af8b8d1bfe2ff2498c9b124be529a0eec7a70f420ffc2b08d430af614bc92881dd0c8a24c44d8494386ca28e2498c7f7117227fa0eec7a70f4225fc1da852f0af61e9c3d085610b46106c45b88b9117622fc653883f0fee1fcc3e5871d293204c404b8cdd06be0f5409284051fd605b41098c63064e0b1c625414d9c12019c0a68fef03ba12c42b089310af614bc2d188b90fee250a0eecfef1c1207742b0806719ee2f742bd852f12e13fbe4f5814c947741f420d414d9c1207742b08067121a15ec297814d17be25c64d887f7117228ea0a6c2e71c1207742ce895311ce1c9c033890d0a5e15ec73f856112e212c43d185a3196622dc20d8125107e31f40a6914f187125c61738e0903ba16744a98067121a14bc73f8d03196204944b88c7b029a30dc2ce89531cfe32c4486852f024a239c393857b0ac228ec45b883f229d3eb65178d269c1306cc1734a3ba0fa168a173c59d05ce2616a1881c092632f640118cea91af48345be42e783ba235c1739318921b24c467c42e7930a019c486852f0af615841738e090fee22e451d85a29c1343443d18e0885cf24341f78fad14fa0b9a70ed28d1c421c946f442e7896212ac091852f0ac238746998bf3191e0efc3fd94cd10460e1c1734fad8a5e15ec1f785610b4622e43fb8fad0f4629f48f14fad87de29f4297857b185315842d188b90fee106c4d88bc2930b019c486852f0af615844b78bef130a30a43fb88b90b4612c45d28b5f23ba2dba614d24d0f464cdc5b049858a5e15ec2b08123130a15ec25584b11852200c3fb8e1d896212ac2b089b3191d30a69218cc4930b35642d183e307be26143d191fb14aa30aa4c2cc2914aa3872486c3ef1af224347d68561130a1e8c5fe80a12961261669f898517f53eb63fa87ff236623fc4c9873f06ea44c43b087011f5a1e8c0118bfc9f5b34fc4ce8bfa921b35e42b0896f14fa264c92f890c9af32e643d18b9a932716049219148921b24943d1923c91af019c0ee890d1f5a52a47f78d7911ae12c44c994311a09264e4c9856114c6200c3fb943112874d2c4a148d78ac2401c2d188b90fee3fe486e83c90246235a803c56113263fd609183e71ab13fbe0ee89eb12193ebe08293029f5b14bc6bcd4311381264ea188a08921b019c17c94a91402048c297859d12a615844c98c230956168c6ac88b907ce1fdc4d8890d1811308e6bc879d0f4634da4c9ca01024614bc2ce89530ac20f1c4868d790956235e6ac83d327ca29f446b490d8f3a1e8c4c948d79ab20f9c8b642f991ae24320eec2f903ba37e434e806711ce103c61181ca9aeb0efc32c8237056246ba611c635099a10ac22c4c1391ce37e434e81cb0c6a122407080dd00a301443774b8d91ce1cd46fc86a1035238a25b4c3c30cb208dc8d7457d878e48aa0eec2f90b3a07745f781c083bb15f417c859d03ba07025acc58123850776a188067171a052c623852f0af615840ee84a90956304c5c98b5923ba2da2609cd751826308c92493169aeb0f8c3f688030fee53344d88bbd149f18ec7738e2925de1a840d4831b0e6a1d720eec52f0af615842d188b7117246cc3fb8a4f1aea07740928fad169e25c45a24fad8ac214bc2bd85a311721fdc0ee81250a5e39461f78e8903de40e26bac52f0af6490c7f9841b1819293e45c87f7116e46cc2bd8d7528ce293a5c6cb8d188f1a947734b8d8ac22e342558561171a11944d48c471c76305461291c318a9311e80387fb099a18ec7738e2911021a843278faf1add2e36694923f19822e346458c470ed20f0c3fa812106b60b24a2c457d85f2019c2ce857d144207024c7c4ab1f5915f62b08dcd0afa1cfc946855b0d12263c2978e510b4612ac5bb8c751b2a30c2728c8b7117246cc3fb8ff50fda0f8c4d98c0e931f2de467589f918650be617c8067131e06cc728934b1fdd481e7d286eea16728bc6754fef80ce0be44c781b31ca21c5431d891306fe1d9a728d3270ac2191493880a1077e14bc0c987f71172481a717c1d506ce3fba4c7c2f9131e4c625a8c3cd0e2e1f4c1b882cf258d244e489924a931f50c4033898f295215847288e2f14aa0de453e8a2107360f4c9338b4317522d4432c80a1046e4e5c38090b2a4cf14bc2b0812324d6356440184ab0fee47064d88bf69c5f47045a18e2f17514706297856124ce45b425592772382200a93bcd4d1991499e297856127ca0ebc93384ab17ee048c8e687f50ff646cc41187ed070e324c69b82e7814219649cb8267020a0b9c9ea52678a5e15842d188b923831fdc8e64e519a862ffc32c9230931f1e64a54898f1ca228848e050b3877e0f14a69830f03a603f40c787fb1046099a728c52f0ac21e6485985a30952499c728863b1c524bbc9bb5267a4ce1fd48f14e518a5e15843cc90b30b4612ac1ba8b9307ce298c40489090c76394477350b3916e22e48d987f714c638264d88b40931f2ff45cd89b107ce1fd48d98901270e382c08c8ccf06ea4f941f48393069a1c9c826878a85f3275c17c8067131e06cc938932724ee31fc2b0871d026232d4092852f2166) (q (ReplayFast.packedGroup 6 0x235499083f915662aec76e849697eb1e7c0da885717ea2a5c5588ac311aa4c845598a7115752fd60da88570caa0ecc6228bf511aa46bc9408da2988b0ecc2b883d9188a10141aa8c4b261e0fe4353849703961c4c2f78766989719543cf8569136202843fd8881082e2c72622d22910b530fe2b4949898531fec2b480a108ca12b47d84c21836a2ab2609c4190e2a46e25fbcff316112fd654f879f15592e2e231861908b52d6688a911908e63d4a51dc1b3154d106651d8b29161a159c593865108321e5c5958b59157a2d9e05089b10ff6220420b8b1696b33a4c58f83ef164e0f1c0d9896f14fa102c5538af315c60d542c38d4d05922c5c403880b24e611942568e110f8e1c9c2858fbd1db528ee0df8419947648e420c8b6714ce2d9c5818afb16b20f0c46a8aeb0ca2159c3b4932115fa2bfc23284ad0b163534401887f11f221348d292d109a21074380856d09e12d9e3d28b67036a2aa25b3cb0f16ce2afc32c8abf11aa2e2c9908dd315a52e2e57a8b211a9a200c3fb8d9a96cf235457a8b0f0ace0edc5c58ad316ce2fae1ea91b310b22e561ae8f909717235457a859107f20904990930f0d4e1e4459081cb0e4e3534a0f880315ca1fdc1e581df1ae1106691c8a93160a28ec91c8b2d162210643418ac1221a0b0446a8b1b032e2bdc3248ad526422c8c0a5812b209110665828a3b24722cb41618b11165a2e2c0cb88d515ee16441fc9321261e1e4458d8b2302961cd4256812b14e2410c57380e101ca0f2c20c4b8b95aa192458d4b679fe62c625accff715912d5e39e8ffe952706d45554a67836a2a7a51fc1b5154128ee4c58b07165e28e63d28b309317262c3cb879f1609262e581879b1659250e31a80209093311413e8bea905705b40a68067109220ac515852f0aca262c4ff8a390f5232ec09289432696321251cc5650a5e32a40928943269631ca4c5d2d30af239fc515852f13fe245c51c87a9170e262c6424a39947631ca515cce10f52344a4ffca2b1b1d262e2978565299a106c1ec907c905705b42e98067131605b4473840f0e4e21ec0a68e7f13fe20ac3d383b5184232f4622899786be0adc99e914e90570534424806702da262c73f88e7081e27fc393887b195230bc4cb882b1086453a4a1c9b30ff21fcc4dd8943195127fe08c8c129317212498c48bf8246273a424d431036605b41f78a7d00ce05340b688bf0a5e15944c5812513762d5c1ef8d5913fe12a471488490c76190c3508a331ade10ac0e549bb86b6273a4c5c067029a05b445f852f0aca26ec4c58a1318cd26ee033814d02da22fc2b28dcd13fe14bc4dd8a1386ce273a4ffcc870f4632124e7cfaf136526ee08c8e3e917f0fbc68a8b830f4616046898a7d117e32049468e3f020a1a9408c94cf07c630fa4cbcdf910f62e343448c2f12562f524c5c12502462d9a45fcd15196e2e0c5ac8c808a5b16f4350852c8f831cfc6aa8e210c420b3c0c383f50ede53b20b6c14d02da22fc69087c10f5233a23e0c8bf029a05b43e048bf82da053445f89478f4239e2391c7171b5e1f4a136c7d30e46191c186826d242522fea18814d02da22fa492c0fd081922fe3ce8d5282db15940b6814d0f421e9c69188bf2696322245fc36513ae2fb40ea82bd27ee0e1445741dd8fee251a0b6c56502da05340ee81b3269629920eec1dd02da05340d98a6519d231cc77187f5107e29044898ca88853091c00f41dd82da053403381b319c105b62b2814d03ba05b45ba8b8b21ce1e645c4416d83ba4d2c0ee816d00ce52a40a68a65078a295451088bf1a4649ac40187f7085122fe0918a630f3220146228cbd10861cac8a741dd82da05340ee8b751716284c5ab87990fea2e2441f943314822d9a0eec14d02da07742978067295222fc6748c892866041498b8cbe917f0f9ca66943118e50776091852f03ba348c644810506ce4f520eec3e70f325334643416d80ce053468b8ce10f3250c468a414d80ce05340ee898b0f521e9c4cb892513764d2c73f852f0af6239c39387a90f4e158466c812502da168c2558d3282db0ed41af83d5116e22ec45f883f0fe61f2c196816d042610124ddc8e70e4e158473f89bb139e37e4473861d13d6492c92c8643039617dc2548d6e939f14bc2bd89eb185126ee6518cd907aa2a4a492c067029a07744c5899711ce1c9c6fc868907f61ea43d38d3f1cfe3334505835f124a28a4a488bfa924b15844928c970fea20544428119091202cc5338d26932f49440a6498b87fe27041ff859d12a61ea43d0898b269632924c5c3ff0a5e15ec4e7841a91130d941d8840483bb22242e981dc926324d44cb89bb2892277c2a19262911327fc4c584ab0952019c0a681dd111224c429787a123821fe43fb87f310b64d2c5fb8369192609f44a18c4f023204941fb80d1199228e40d6498b829a1e8403381dd126214bc2b0857b0b4622e43fb89ff131528e671486310a9a3aca4c5d34b0ac24732498c7a113d62ffc4b48d2a9113019c0a687a1111212ac4ff898b172a24c45fb498b931600cc5ff488980ce52a40ee814d0f4215844ff8a390a5e3a342d1888921b928e6a548b9d17fe26c43fa91b32486244c66849ff93d607724bfc35f04f925c68da827d87660f5c70341dd829a1e9c03381dd24a2239c43d872712e239fc0e8827d0a5e15ec2b0897f0b46) (ReplayFast.packedGroup 6 0x308231bc4cf0e22148c57c835d15ae0adc31b83b707b2065c350452385ae143433686610a45143616b86eb0dde1a7431a81cb0a1a0082388c63707b2065c46a8ad7056e1c441aa836315d21c7e1678e050e3e1984714471f82a25042388c8d5076e1a86202919710b118de1ec919d15aa2cc446a83b5056e2c6c57b8a6b1fe5148e0e581a90a1b125c1cd93bc8a07159c3b484650b163fcc40188f9109a1de426887010dfd03361da82b7080a033442c43198f362a4a094c09f083204a4a4e850315f62c4c18c850315f606d4550857110ae2b747258b0b1226175c76e8aec8a07133c2818ab50a1a2c142b38659136202843fd9397110218dc57e450d836a2a7c2b88e4b13622bfc3fa91b31a9a244c5754503a93a140c561850d0f362b02286c503036a2a5c2b888571c962ac455d89130bae3b7455945038a461a843cd83db036a2aac4d887f50ffe46cc4809387119e15b405981b5155616342b4876b099e392c5918b1b08ca1504287850d0a061e2c344849d2306431415546a18a46215c1ed949114f20d744898ad88ce30b247c64523899e52742b489b101421fec3ff888111fe148c5988659133a2c7431bc70108ca11fc20e94de8a4752744d887f5236606d455683d9099e15c458e858b033e02cc2918a7915d1148e1e6878123d21c84388817701ae1bb430d82aa86331e6c58842d78d421eb2094c09f08320b5c094831915f613263cd8b128633106404f82d7025213240948d7506311326564879b15ad0c6655a879b158504a60da876902522bec55b8acb15422fdc46a8aed10120c6405e8b08825323540948aaf1d862a6456386590fea02848d993971a9a1c047098ace825304a446a85910e3e2a5c55984c915762d5c39e8e4b0d122ae42a284650b163fcc05e8523100e10cc4ca44c9876e0f5c15b835194d63532191c35d080904a655a8129153d0b5e04f81b5013e106416b8b0515822b545888aab07b20acc1918b3101622c6a191c2b311aa2bdc1ae897a85af132416b8afb156e2b2c5508b1305660d4216bc85705ae2a7c54b8aad15322a6c687823705660c8a16bc85705ae2b245578c2915890b5e42b82d715d22b6c55882b301622b7a16bc2d7056e0ec41f18363080a216442d91b30fee3fcc86644c98ae213221a8c0b116110c8e3b582de85af2ad4094c9b10fea46cc7f98afc819b46cc7f98b1a813f10645868b8d05ae027c3388b290ace0c8c0d98aa710d22cac4b783c724320f9c58b858b0786319c911800f0fea0d4204fcb8d03662b4455383e3161a18dc5948567171a106416b83c7126628ec5718a2115e60de45f78a7d16560e6c1ce83c30b1a2c5c2328ff30d2e02f4a798803100e1fdc47c87c7032606447ed84a7013e026c09480cc94772b4455385670ed20ef44b78af3059228ec595858d19262c5c2328ff30d2e200c99a87f711f226f423a941699272a9c3808b1729e63226393925a98cf2a9c2c68af305920ef43b48b1f0496353439594cf100649cc3fb88f90f7a0ba44de9417046a42b251dc96f15e62b4455383e3078e0fbc749922b163e092c0a58e8906aa35343c4946a8647295457142d788322e341918b0d0c6e06cc5538abd1652196405089b1272e1fd43808901162e162c31d8ee70eba1a24352872705ae2caa31bd43117190c8e5c68a3b157a2b4411b8b8d161a0f8c6338ae3078a0de45108a7d24562bcc1cd8b2b014226c41df876b0b1a1fd43fd91b3120204b44119387119e18dc1918b290f16196414691ae98cf0ee411b82b103aa3116050923713612e3620c8b01171a311434d883d265a2ca2622cc6715e62e345808b0d08322af4644887b1656324c571934b1889324e43d8b2b188a0b2443d8b2b0ed60ecc1ea89b10fea24040968235126e403ca218b1e99132c046448b2b0f362ca46338abd19122cac5868419154e26c43fa91b3270e24dc1254c89971a311c20c4c67971a2c045868419245e2cac633922f16562af46448ae30f362d445944c89857a48bc59583db06c625ea633c69b188b1e6c5944c2987b229e25c6cb01161a10645688c291652311438f8abd171a4cb2622cb01076e2a9c6228ad1162e3fcc8d9885916020f5c7368f90989f0f5c1ab82c91c4a09f2622cb01265a4a3439f86a10d3a18ec5194c2996022c3420c8c4f15e631141eb82b318ce2cac3b58c29056608dc1eb82de98cf253c72a8ae2989f2c044eb895716561dac1eb8b51157a2b8c625c23705660b7e2b480a105be25ea622c9d7157930a65718c138fde1f4a5b3d355136117862b48655014226c480d8416883310644f585e089d337e44738187235a366427445e18bc22c345938abd0caa15a45b34bf58f3e2caa2f0c1bf0832304c2f08b0f16062afc5fa885711aa2b9457a83d506ae366c4bd87f5056646cc56981b526422aa46a68b2097eb178455f8b03161e2cbc42b8ae507b629e23c9c2b3016117865fa85e1156a2bec2e88ac88bc32fd42f0879f16262eb492589d30f2517865fa885718522abc55882bb07ae0ec440788d515660d5c202885b0fee25d407e8bad0e2a492c27b87930bc23702614cbf50ba219545668c291d852fd65fa8afb156a19542b489b101421fec440841715f92fd65fa885715ba06d4550879f1626235499083f9092e2bb476e8b0a97eb215c0da879f17ea0b0454b8ab11586)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bd49ce87d313b619a41cd870f87460b4c9ee46f58c9a4f84a48438d994226744d28d3c85bf101c11d81d7013e0b7c1c68bcd0c9a1bd460245c58dba0aaa16fc23b03ae101c32693e114f10996344900e8477075c04f82df04ca31742e2823b123e305a11dc937184e0d5c1648c5d18a21cac939823a8b8b17145a88c168b8b0f6c53c8bb284cb027c0eb85c504ca0a6e48f8bc084cb027c0eb84070b8a0ed42b482df0e1e1dac1eb82b3046e028414d837b0fa6193c1328f07104a0b1c3e4935b1cb91c3e6028c1319411716203809f03ae0b7c2e28c050e1e2f3237ac3570de91c3e1ab81af167a1bd6338893717f1171616e840705370f5c159829a8a4f1a5c42a4407813e0dac0eb43ab835e2d721b5c37724960eac9ec42df92ae0b7c5d9836b129e305a1b5cd8514f10b7e4ab82df179a0dac1c6c1af16790dae1b5894f17810dae1b58bf906a324d41a8436ba83e1c9c29342df92ae361416f4351871a296c2e284070e1e522216fc2b3129e0a6e9ce897a847b25c47f9423b835e2d2a0ebc1d70476338c68c87a51a3508ee0eb809f047606bc5c2423b83ae338c68c902313d6075c68c8ce317ce0b041d983d9013e08ec6208713264232e41a88d1084772f9c9558d0883af0dac3c3895306d6027c0d7823b19fa2dec11e89eb03ad08e642894bc83af0a042b4858d07ce28543b68bdb126619542f094b1057e0efc02787f5235e098c8d98235047207540eb9387033e31e402d83cd2416030c65787e1024e1ee2127c5e119d908f604f823b035e2dec67e8c350c9233b211dc09f06d60f6c3cf89eb1802524453c835d193a334c16789da83e315a405094b10ff220e43e4835705920bb4127897a83430f6c3b5879f1802316411b82b31ba60b7c32788c081df0ae434784ad08ca19442b387690b160f8c9fc829b110e222c1c1823b047a21fc47c884d101620c420b91a525a2068414c80350bce1bd407781f103e626b2460c7d31939144e73f928d14062e7a087d3011b6d0426084810f003d0dae04f81af06d6144c67f8b7b19fa3404676856b0ca20f0c32484ad0b1630d45338caf07be4c8467a8d4d0256200ca67887f11f203f48d292d1083a21b2289c36b013e06bc2b48a431182351c5cf8d451a5a0f643b484650b162a4c62c824114ce334c9908d391a9a04ac40194cf0fee213407e8c3f012e0e9c4ea8c9d0a261f6452b49d59a9a201442188070f8e04ac1fc858b07b20d5c164941f064e1c9c28581ed298e27541534a939a5a35141da85691fe6200c8d987f710b230fc54982d719a52a4e7f9880311f2162c232928d0e7e0ddc344933508ea4eca460c1af1b622a4c324940d12a61dbc1fc8a670f4a0abc66a8d3b1a9a200c3fb8c3f12ea025c07e83a7156e327c46d85131182366433e85c724dd2ade6a691b310b20f6499c4a6786ee1cfc94686a90d4e35ca521c5690d0636a45338a4307f22adc6008b9f1a8a34b44d883d90ed211942c587f52366213c157819d1a72353428793af0e7e107a55bca930bc24dd2549c7a51a5d0dae1b58cfd19da17844f58bda86d70dac6a38d310bc227ac602436b93d60daa397c3f90e5e150c98587910d4e277a1b5c09f035e0dac6008b9f1a5a26c43fa91b31fe63164990871328250e3626b838c86d7027c0d78aaf15264c841b54aaf967a17845c7436b876a0f645498713155e17845fc836b17992ace175930a955f2fc4692899519852a4e54985d10bc23122549cbf10c922eca389d2d30e7e4a341bb854d0a861aa4353832500421c4c6d6877c94d74f246504a679a921e946a34a43948630046e98c5894871e9460185d118b5266e8d1871706f6266c5214a3fa4b21d723bdc2c112f50dae6a691b310b20d741b546778a8a199433b877b13be1bfa51dd34b193926765d18cd7180a2656a3889b0926702845ed46a196362c8c5558ad508122bda31bc6371d362c0a31bc2bb056a2ad2291c6a50ab61cec6c840cd926a277c473409f819a06fc04f44c9846e41ba20cc23707ba41ba094c23707c641ba066c09f083204a406684c9293a2c1c26781b5153e143431b8aeb0a462b6c773868902ee468c38f8afe8a472bac94486711e4e2bfa264d49d233a148c2648b108a471a843cd85228e430d741b18ad88a471a842b38769099e14340da949d163a2ab423283d90b16148c57c87211dce05dc8d1870d164a04ac6a694cf100603f442684d10f5b15b427a472195f20d7455685670ed2133c574837f05923c9c592814b24e604ac6a690551006140442646a1899e14340da949d233a2cc4555863715ee1c443508ee70d1205dc8d18b230e3f471c6a646a195ee2b9c3388f27164518de26785238a1a148c34f817702a24efa291ca490a071ce49df40cd813e106409480cd15f62c2451f919d1622140c264450d8c6a19b4377450391aa2bb48ce8b11076e2b2c18ccbeb1fe50b5e1eb8b94819b027c20c8129019a299c16b8b07233a2c141e185671592163457e84650d2e53cc7f993350e4e200c3fb88f90fa2496c23a93ea85af299c8ce8b050786133c56482d715fa1434327866d0cc206a40e585030736125a066c09f083204a48ce85230632467431b86a1233a03343cd871186ba2bda31bd19d0c6e1a863cd8ad48c6f467406683550e3e1e6c1b18ae6819b0f6c8ce879b0199148e26786370a46) (q (ReplayFast.packedGroup 6 0x2f045d982b7115e532c12941d7a996027a0d0c1d7034250c467e42f187be14fa172c3e702561cac93a944084732f6c4998f0683af06840eb823903662f6a11cc1d7036608e212ec25d1d32317211dcc5d03de335a11cc2391cc608ea11cc1d7035e075c0d98238849f135c47d423983422c0463c81d70472093c6718105000a34041fb80d119da1a2c15f81d505e20b94a3142f1834200146808ced0d163ea484991cf23a22eb4925839527b90b9680491cf03c908e60d08c7907722c040eb8c35056a08dc2e88ce30aee0bc4657835b05920f744609401120a0c1438085131a021dac34682e5025a33d43fa82390a721e2c26b872711f650fa289c57711ce4f4c3be866303950bc60d08b0118f2075c61a8105056a39fc68086af04ba07548048fa9212508ee0d0823a83af06844c281d703722f6a129c56917cd075e129898502a606e473181d684a726140d08513130a094c0dc81530342075c63c80051a020bc4657939d0ce2297c67a46f589821242178c15305e1146e0958e831a99144e0dc8b7a871b130461e4253930a06e41294321a23a3e94842425d8d1a4f8a129c1a1186a4aac676423b849e338a0d0c1a104ba346411d832104a62e7c1fb80d127a62eb4925839527ba4744807425384ba144c66983211a8e068468c857718020e341ed876b07660d5c16486711a7253a442c885b025a1fdc0db80fd031a0944129451384ba0c846a383db034234642bb8c010a3606bc59382bd0a26216c41088370e2a1e141b48c01080e327228dc25d034234641318ff086a70f541d9886e864309740d08d19000a08ea16fc5890d2e1dac4808827064204b211dc25d05be334c6008c5904760f5c1d981a11a3215dc28d8353164e09f442d88c114750d4e12e81a11a32300462c82df19a60d4c0d78b9e86a715dc1a9851b86ae0e3216fc25d1802316411d81a11a3215dc16f8b9f035e2c9c1eb851310b64d244108837193a0d94203c1052496193c91242df84ba300462c823b05be101c6a3451391120e369a48c9c86a736ec13e42df84ba316411d8c01046e144c696425d84ba06845f38831071909761da81a104ba0d4c16f90231cc615dc9f082c10e461bd216fc2df06a6097416081a1000a0ed465c83d50a350b7e1a9825d076a068416f90230aee4d246c282c1110e1c8e42d924506ca041412982c9274d0b7e391801305bd1c8e1a98d8504ba0b041da81a10a374d2c28d435385be068448a857726920ed412e82df0342245439189710aee0b049228365020a267437a8387070a0754176883b10460d4c925499d8e2a4914082885b0fee25fe0c68097138925c6068848907e639044738395068e0a9a391d34b04ba25c416f81a1122a15dc92283650e460f5c37a885b046e0b04457853d2496193c6ae49719cfe0b7a48bc3cd1c811e161678784922b39fc81148c1820a0b24129451b9906146c65c886f820a2224164886e85bf0b7c12e486f84a6216a24ac98725aa1252428c3db18b90d4e327938e84bb214412e886f06a5221e9f082c1080a1e7c535486f835e2fd2428c3ff03ae20c69e98bad0e2a492c1c983912466198c0e580210f1e18543ae42f184c6075a12ec3ff03ae15dc9a4879f05e209741ff81d7076a2cac650883104c6335a418c3d905820b241ab840510b6214412942f187fe075c2bb934905e119362c693da85e309741ff81d717ea1e7c16082631a7a3284171ca7119ad098e1bb93d313e109767af826284a720dc3fb8191031a0bb4178853d04ba094c171453f817a1a3c6be92832509098e1ff81d70aee0ed4131934907fe075c32680050a7d193616083d907fe075c2028859000a1932131c3ff03ae0014131434f8b0e2452131c26306aa080a131c3f507b20ffc0eb857705820ed4202885923661cfc96982630af20ddc0ce8119279a0d3a002c3f927a620c4002839310de0bac9e2802090df1c2491948318b8e1aa44ee4825a8d231aa29fd427255650b429f464da36620946a6864c904b31449558d24869f0fd439f8e49281e4a341a791e88e471e7c62e46f5858222243cf93491941193661392ab198514fe60b92ab1919098e56892ab162d06861ff846f03ae098c60081a10c9a351c1ed86f50a7e334a0f8c3b3020a07c237ac26318020ffc23781d7034219346a383db0eda29e464e83cd0e4519361ff846f03ae39fc6698a0b0a7f0d7ca4841a1980226c43fb885b0fea46cc5cf83d90fda34e429f8d47034239cc9c38cd302321d144378a79193914fe764932119a625fc62c4407816234b2131c3ff08de075c1318569071a0b7c73f8fbb11ce2f345fc872707aa049440a934b17810e363cf8c0484c70ffc23781d7071a098c3cf93e1080e335a136c8590a7e5202131c26307e6061c1c683ff08de075c3b6864d079a0b3c6a7837104d91936160865507661e7c6508569235e0e1c4574263871a0b0432683cd059e1c5c1b8830d03a6098a326d46f05820ffc23781d70f3e27a4650438d87fe11bc0eb838d058219541d985e1235e0e1c3bd835f1985101e1af877a871b39fc48b8aaf05820f642b485e1115e32321a9c79f17450b7e0a98ff085374b341a9423b85760acc60040d783ae027c11d840705be0a6c1c683ab06f61c5c3e989db0cd20e6c1d182d301ae05dc8de82a8871b19340cb89b10fea46cc1c688cf0166) (ReplayFast.packedGroup 6 0x4c1c6aa4293922e033414943ab89321462149c1b308061a341d58b050526274a346c1b308062ad43e08b050f462c0c0e88e7f1bf218d4575868907ba07bca3288290fee26c457d84c713bd100e415840305261f8a28bc38b1419100e73f81b30f8220ac2cc83fb030e167452d82db121a37e44738da70aca15ec29787e70e4e1cec20185732676134428b8d0319e232cc25781250f9a168a28bc52f0af615943d18cb1024a145c44c87c50fee22ec3e885a3012e12a434640c98912136c0644a5b93d220aa3e6c7cd116d06c625f81b094af366c5874a438f4632ca51bcb0513a71e8c58149a599de1e8c6784917835e245a4ceca530aee274a48bc0cd269606cc747816d0366294c263863b0e3a076c212895b0eb91c4638e8be2853f07b414f41318e3a04c2066c711019a26940d780cd0e222b1441589e9019a1c444ce40cd835e033244ec7a929cd1c862668916819b1c4444e8a370f521e9c51d882b15ba2b9473f83d7019a2ac4159872112f528ee643814d15cd28de44e8013113a1c443d487a713d2328a44ec711113a05b43d08ae8913b1c443d487a10f4e3294a658ca68e231c4444e81af10561e8456b8a370f522b4a51bc94f0f4e2b52501c433122f022c726438f87960e3a44ec711113a280c48b89858f522612501c9e91139274e9a48a52913b398c3d087a718c51f8e05683cb11ce37e430e8a368e23227438883ab0e221f064a783cd0e2e1dfc6fc8e4113a51c460d787e30e221e9c3e083d7076a280c3d488e7165a336469f8727146304944cb4a0387fe167416d47e38e221f8c41589f18f521e9c59647e38b320f5c1ff81870b3a1ea43d382db051a37e44738b2d19b234fc4f887270af614bc3f184d10ae6501a4f8c2b30576301a388c293035e1e9c4f483d71cfe20ac56082b70e2225ec58849e9898e074431a89df8cd61bba4d6c13909b5227644e89ac927320ac340489d835e0ffc3d08939113a1a0249cc3cd1c4e20ac49c49ad87fe26b43d087a714a627540d789db90562cc24eac3cb0ce6131c85c94f10dde091431786b2935b0ffc32281af0f421e9c598882b0e3a0da413e885b0fee46ac07e8be2934b1ea460c499d8f4230724c2c7a718bd25c63d087a7194d0e3e1bd871d071e42fc3b3876105a64e924b6c7a71945257e38e934c9273253c7328e630fa62b5c56187ef16252276731816c908f4d242bb882a8fc70d7c0928517113a1f2c42387e2833304843c4819905120a1495c4935a0b646648194933898e02b4339935d1c891a566d691d48d270f64518425187be1da46a688030fee1ef412887d0851b39fc4a940b58b1a1dac1f18237077226c43fa91b3120204b49c388cf058e0b341658119069a1c9c3c586950d260a3405a49158ad622ba460c3e32225221e266846290df36cc1544851899a11821b9c2c907ba0dca076c57301d920ee26394608dcf4b547d286e6904b0c84842862b09d63e2410c4495a51612523f3d2af0b7a4752301c60310511e161c293f68437086c7ce477d82564d946be4723859207bc6a6812b26c9180e1de876911f24e4a118c4250462491a14bc377030908c6233849126de27120f9c1f3052e180c118468d8922489c217896c8cdf035c4a9465d87261f9a32bc2c9103d14e60ea8b3c8a4f01dc0a444e9967a07545ae43cf8112021400f43ab9cca13a21a1d4751dd23f840ae8ea885cb187401041d983b20b0c15b8c5883b330d415c8cfc83af002c08b41a1879e1db41fd859911ce277c33282450686036c13d416b8a0a14440b540d793d64d2c0d094cb03ae06e40ec8bdb02a6035c5f341d98342075c0dc81d918f20b942038265182e328415e8c8d01620eaa172c1d7037231e40a980d7190507660eb81af03b108e61dc82370a4d07660d081d70bae1c9c925864f2996174c0ec8bad072a0e441b58937037214e45bd8ce319ea32bc1648239186a4e7417286891c7908e616483e70ed60ee411b914d10aa08e4401828d1af914e60eb81b902a6035c5c28d11283e32e2289c363127109962bb866f0efa1c24713839127a624d40e591c9004107660eb81b902a6340406b8d1c8173032c99740b5846e0ee48d78c45119e195c0ec80b9016a26b2129c3bf235d07c692f938683af50c412981a103ae2f6c55e8bc1179a0f5449b85d329962fe46028be70e5604940f841d784a606840eb8c7918d624dc2e994cb175a492c64a8ca119060e5432789b11ba61fd460b91b312022094a20826516b9075e0eb8253195e2c040d089370ba6532c67a8d0119c61cac09283e103e315a440a41d78382094c0d081d706ca24dc2e994cb175a492c38a93e107260e441ca86690a260b240828353056607c406882a727ba07b4845872728f621043fb93ff0a7107c69f08c5d0ed607c2289d3e11996335c65c85850ed626c428987f501a2403c48093dd0d123a2c8454539877220dc97587bc83e3144c0f88c4f1881144e6138c4b1971094ea19825284cf3a9c13344078aee19bc26393d312be1df2129c1a104a6070406883f124962eb432e866925ae0e540a893bd27b9094e1298c7917b6075461a82b1046e0ee40d08c452996338a129c1a112ae101c5d98c0507ca094a203c1a103ae0da415e81a112ae14e420385128a7332841ed897b2996320a289c88904fa2142203c85b106e20842034253957a))) (q (ReplayFast.packedGroup 6 0x38c365845d0bda19fa493d29503ed22b612083cb1d29100e03b84028d43091c927466589ae4e12187c0d9071203344e18665115a288449590e7124e0f8c1bc83c514fa0e6c545812b0af61c7418780fd299e13f43508b30925750c44fb4927940a2ab48738a72915b2fbc4e148478b8216f43a946659386288406c89c3019a0e244238a7d073620ac263866506f20f1438e94d327164b1c45686ee92330e0450648d796e61e645b8484797de13f40a588471056280446b8c228edb1db466c48d7824614bc05e871d1f36036c4e2476d8f32336a00dc01b1d7919961e28a7d073a42e2173c9f1146d076e4af87a911ad036606c81b901b2076c173876d21ce2fbc53e86651056245e4938b228eff2e6c3cc8b9c8edb03640dc82e703b603641e28389019a1db42b2877f0b020f8c5108bef122e1e645928cd106f229f4090839b13a5245e1e28b2317fa333c1df8e0b06f229f4401839b0fee42f40c847ef856251aa3bfc76d17361e645f78b9c8edb5324396882b12562aec4d889790fe90b9e1c480cd01b2076c3b681b905cd1c5e59087a316450b9e17387ef05ce2fbc3bf42e78e2e0ffc48b846f05ce2c843248b14922f196c396476d8712033406c81db0eda06e423783ff05ce2c842e88aba8edb03640dc876c8eff1e8c48c476d819a0e2406c81db0e2e1db43f787a30efe2ff23f7c3c51a7e1e645418d408eff4aac3d18d288edb398c4238b0a8e2f1c5c5c181b912551c5e7318d7883b7076c0dc80d88e232c743cc8b1a83b7076c0334629965a4aac58d43cd8562170a089c6eb0dda18bc03040d98712033406c862902261c4448b876d0fde0dec1e687a70f42350c15b8e1d1a52333c05e835d1bb50f361e687171cca253c3bf864f1ba61e845ff47ef829a25541e687171cca1dfc3f78aba92ab1e9c591476d8eda0f3438b8e650efe1fbc59d492b829a2a9248bc0cd0712036431481130e22245c3d38d14922f253c3d08d168e5b20ac585471196f23384372ce3b19d5044e31480d900ce0dec38e81130c76022c266893b1c021484230462981b20e2439686291cc61b943d38d291fe6200c3fb91ab01fa1c42372ce6319f2248c1f18ceb017a3fcc403882d0dc922ee31d808b08c21d9422181848dcb22eca5c8bd90dca32b2314c72d01b20e24495891713aa18a2495ce670aca24ac81689d51fe642a440187f714b51b9611b82b124fd18a63d087a72346399c1f189170c8a34dc11b82b3017a3fcc2e188070d1220b414a81ed0c7612fc31480610dc924ae8d189992196018434e81b100412146941892a8e5b03640668e670e5a2de43b6c7a717351cb6733891713f919961ce839121710ff635986150ddd03661c480cd12aa03644e08cf70f4e34fc73187d31456193c6e98bfb0cca0dec4158b2081b3076c033885101b2294c4ff90cb0d120ff43d3854b93f234ca1fec9f919dd03660ed806710a20f8c1bd91a30eda0f3438b93490fa6266c06c87330ece152c2af864f0d7e0ff490a85ed004208dc32383ad058e1cb43d08dd31a411cb66728d0501421dac1df872d032521461bd8a0910a2257e46b87a7174925563d4895f121a2de473189551455257e3d187a903b6019c4af898513fe1924678498580ce0dec3ce87a90e2e266c3998be10ba239e24afc37b11ae2824428c7170e651e367f98cee81df02f407746778cee0aec1598b3e8cef2df415a8b3889f72df42578b7687130e2427d86770372303a33bc4fb0f4e1e843d48c1b183a174c60c44fb89f606e41c444fb871213ec3d387a3112e30da332c717269228a43e994490a860e6c332867703961d7c30a878c89f70e249a5889712bd0c3631d885081b31c5c1e6837b059e4ca43a284fb27160c3406c876292bf261461c45638f3a30ea1c4c0cd07122d14562858112be277c5358c1b0ac61e8c3cc8c19183a3a4c60a8123098e373460683c31c160f7c40194cf0fee23e4549c0fd151b1f4404b889894d750c44af49df92be0ffc1c48ac5019a0b9c608495f87122b1460787a90f421e9c60c8c1d18360994415438993860f141bc838912be2b4c8738ad50f3248ac56b495f8f4650c456a438993860de41e280cd13be16041c4879917de257c62b812314fa0e6c1e989d3a17a533a4afc9df17de1e644158581144229f461683d30242533c07e895e8713270c06689d313be20ac4238379078a2fbc631838918aa28842638a7d18560e6c1ce871f21721a24375871d258d0e2663183c507124e1c40187f714fa0e742b290b9176e0efc52dcd7f12bd0e2608c8121071230aa4efc84706f20f149158a8c93a7211c5f78a869387033498c49178e7a2664865863b0d3a39ac3ae48bb8ce638a244cc4251b7a4fb496040cd835e0332149cc390f4630da066c0cd0526226445d81b3181d22ee48b81b31175245e0d98c371cc61e8c61c48bb9592053461748998366226414980cd14b62b2244cc1b3052603346078ac9187605b4731879918710a4e0d7829290530ad44e1429383660a4a3f3cae5029a3212149c7e7052603344148c7b11321e8c0098c7c90530334149882911332b6c0a68c72905327a43f3c1b30526033463f8e91035e06cc14980cd15b605b4a658a608fc731ec3ce8c7e8f9b32943cc8ca28f8322d427582188d1b2ba43cc8ae68a332f143cc8bc6852706bc1494403881e) (q (ReplayFast.packedGroup 6 0x14bc562c8f1099a18ec47381d10856256a00ec419149e0c3c45d8565158a131c49983d113d223c44dd801d16c92b1620c8a4f061e15942bd8783159223c45828e7f0ed230545758c1707ba168c45c89e51839293e43d8b510f0623c24ddc125137522ee0668c2e8833174c20c440f881e239a424cb51098e22ea20cc6750831128e70884ff0945106662389e5112e14cc20c8e69149e0f643d3857b110e0d545a491b3158a21644244b499a9a067c61580bd198d2b1640191b30fee21644d8947d0809293e20c8533112e133431d808b061a118c2198987130a16840018ac5149e2f540ea8c72958b13f46a68c191451293e40188070fee1f1c56289b1094602f45d54419988e10644f2c4cd149d10660d78533112e30bc4f28b7516fe2d245b28419167130f61bb8886985f2d543d38b6093cb1e9c5c48b4116e22d3c15989e4985b2aa40a68b869847308c6838c39229a32ca611c7690f3230eca2b8cb4984341148148209043e40e46b58ebc983b2b2456d945715691cee39d91c898330754632498f8ac2263a60bc4ab0f062bea60acafd029a337a169c2d3084a119c18d94e0939331f43d18c7a8a5b26743f1448da40632c21d2c425074a359200ec5730ede0fd494692d30a5a1a7400e854d063612344e484f498271ea458c4b8b8826144a566c50d03a12b2e56584ab15992a6e18780cd1535271605685d89277317c2578c4c9177022c05686730c760c3407486e900e64c1c27e80d91265176604584c1084a2714169849117161c2c2ec486d81fa21b2443d2570116221c27788ba8887022c186893b0886380250fca1f18760f7465a429789de0a5a4dec8f711fa46cc3e4819f13c626f246dc1af1a1d1df68d98d9687fb131c33983fd29e1062e0f782c906b21df209ac6731c8a20ec05688da81db1dbc2ca84d7281204cc09a818b01d91d462e987509823019c396477d87be1df2607c3f126290efe1df8c44981b14bc7fa49478f0e251a5fbc58b266923162b688c497eb0b9c91c483b926620ea5f8cf3b013d2e361ec8b8c915b02a4456464d8b0219321a7c581069d14b62e3852c89bb1cdc26e49f58b7a27d2415c389182d1e260a980ae861f0b7418740d985ba03620b6c15302d90536237814c8f07054c415463387ba1e22055c4c1084a08c422d80770155001e1e4800727a61e0c331863314dd2fae04588878c76221a4c2c08b099a2612194c65906512e561dc81d517292f5e90b825e977b194c6914bb78d1217525cac35905dd2c365bf8b0d1a052e361f383e31875261631d8f0106ee26125c1cbc3095e2ef25a8c4c70d4a156c39a8112968b0b249648d4c96670ab40fd8db2961b33c49558c3895731e3461b418b83162ae2507ca791a4126d64da8c3293bb2ce45be8b750ba22d223a7c6a50e9e283c2f689dc9617122c07446778cee2cca584c50920852b165eb8cde957315cc2ae846901d910be21782ea9563410c89f8507226510c6834918d0a0e461a088c111086213da3a8cdf91ac2190c925447d985e30dc61880a108f919d60458748871b1c54045838d084a13045c586750ea12abe95f8f3708bd29ce67c812b196529ae1ea8b7094b739dc5f64a37895e33ca514d18917b1283e35286ea8ec70dec8d1873d1b421aa435382eb1cd64de43b148bb899a22ea506c745141d051e47081472579274e037936c93531c344e9495f8a9a150c27a42f587f228a20fec76f07f237741e580ad03fa0e9c51a41fd8796090405682f5115a09ec53681fd003d25164a28b2291e32aac3d38a9e8f8b2c943d08afe8e1f2c444d88ac08d4312ac577418182ee0b3c1b881f5030201846d988f087571f141d5462599ba281c66740af85ba0c3c0578a552631008e41587a915f62ad40118afc88070efc95694b085eb091c0658469014e0252169c4c1248d07f6067870e83c315ec4d441478c4a14a2064d1a90d5502be16e830f028e2954064887b015e1a6c0b689ac828f4d2c16e830f019221ec0d989ad02da131c0a380d10e3a0fdc0f0837105ea257c26d842903fa109424641e1a6960b7418780c910f606cc4d6816d028e131c068871d07ee078435082d30806044a169c71d0b820b4c6d283951d0e1d22201c71d1ca61d82064c2dd061e06cc068934b0e3a0fdc2ce82e705b60a34529882b12be03246fc8da705d6100c31c842093e718e4a8449d582ee044a4d6d39f160e1e9c59844e5a05a1e9c3d08d3685fb07d438d870d05fa36cc030817711e10bd60c383f70e3a0dc4068814712be131c17a935307523b94910817303fa03a40d3848d09061392246c57329b6538424684d900c1108621284c108b10bd62b982f505fe0064276842109f1257e2b98431022a4a8c9c084f88d43034416789ad24121a8400f41e18ae610c408a81e112be275427c84d927b9051e332814693e34de46ce49df908e36724eac431022a4d1c9c149d38e360bac6fc49c3a43e4aea4ccd0c504312616230846311c213b476c497981c649a20a3c0d107ee4a640a0813b028e1a8605586a092bf0e8c1ca938a92ab52546d2494f87ee061c1208a4d0796360c81341b1897e18c403081b113e510a621493448a23418c288918283fb1a8c0fe492b877e15940c8467f8a8619fa365d0c50d960aaa07bc3a301ed1b2e15391d1239e187c6d9467f884a13042a78deb091e) (ReplayFast.packedGroup 6 0xddc101419187fa0a34006856509fa06bc2ba883113d61c549258bad13ba1afc1c883af255e48442a684f501fa06443fa87fb236622046a68a2908fa4aac65544a3872652b21fec00d094634141fe8cb1186e0a3467781af16fa169413189468947003461b828d035e2df41d5878c87fb003461b828d07ba06bc5be8d4d10060eac682876b269627ac63d945717b90eae40187f7106233944d889eb17b90a36006859d0aca0eac18782e70a5e0ff425187a918be328c4dd8d95051a3362251c3fd0a5e15942ce8c39139226ec6ca828d19650ff629785650b3a1e8c3d38c3718f626ec6ca8cb1051b0a340ed43ab801a16744a983ab07fa0a3494681db0d12175c25887a918be128c69944b18962175e006859d12a60ff49468689051a076c1d587a30f4e30dc67784a393f227144ff43fd801a06bc0ed802d1a9a46cc42c84a307fa128c258c00d035e076c1d58d03187227144ff86491349128e258800d035e076c0168d4d100e1f1c40187f710161e8c3d387d1186e025c2ec89ff134a15ec05e84a2896300340d781db005a35348d9885902560f7c2b28d590962175c1fec7a9076a0ff22ebc00d1a0612bc4d244b1801a06bc0ed802d025615941ef8d591a9a12c440145a386b21c8a258c7f7001a1f4404b87a70bb241f21d5c00d0b3a254c0d781db016212c494686890756076c58687a918be175469943ab8b3a254c94686890f461e9c1d582b1186d12c600680b1035e076c2b2802d1a9a200c3fb8e5f1362025c23cc5d913fd0ff616b8c5e87571e8c3d38c370b8633ba05ac4b10956420c3d38d3281632f7c3d487a7180d00b62ce8953005a1ea4521402da75e336200ec3c7098e42e405686730f86091470686ef081619ec1fe400f8aca3652006c01d037202bc00e9431003a06e4006802d12de06cc49987830aca1a345458a050776353440187f70326025c23c800f1ad100b626680b10f06007401681b3001a02d49f283931c5206c40d593bc8253048c50940b5816a0d9c1b086a0816b1594297857b016a04a43cc8c6f16c2324470581250e561c7c60683ab100904a62b2852f16c6329c638812307864f5470580fd10061fdc47c8a8c816b159429789bb139e048c46b40b1803a00b400681b909fa02c41ba81e90e221a3405a81d5107604a20f4cac30f322b02094c63b1c523b9c3e082a5218a0004585845c816b1a342eb84ab016a1e6456081d5145e000c3279206816b276c7168ac2816300740dc800d0366281427e814b03d22a2c34682c902560eec41d83590ce22cc456181d504a2407a016c01d001a188c1ba80b50aca00b41f493e5072614bc09481230f060ebc509838907c61fb440187f711f206440c980fd012e168c3cc8bc5056202c464845a39132329a094c7830aca168c5098119069a06ac71440b5803a06e4006862307d20dd40168a050d1a02d441d81290b4218fa094c68d02521e6456a898f158104a6561898f15ad02d62eb81290f322b544a080b5158104a64ed8ac302522b5a311c02d001a00740dc84fd029607a441d84790c46048c2978c208d4331c43cc8c6e8c4714bc2b288d71376168e5b1879916c111e65458a050d1a0d64338872315ad07a63c185d7151628146a688030fee1c3c4d88799158500b60d9801c801b159423c84cd003a06cc434850d0b4607a4006800b015200fc01645a392661e0c00e89f51b9a21a4100857d036606e42d185a1130d168e1aa857b0c4625c48d988b70b462b2c350872315be12ac56e462395422a8c54e8a99095607bc8834479988e133427e801d1b9a27d40dc81b30296188c41d84790fde048c29789f506d61cd476d86890aca250c509838917720f3463449438a5e250a3f7c52f04021fbc59b8b53168e263e0ea82b121191fbe2978565137604941c487ef166911e627e814b13ea08044c785a108f225c440187f711f2250c5274a618c761f021b5c06106d5293e2b28af707862a4c43149438256308223cca97153a2a644a18478931f08044c3c63b115525c66a68aef1fe62b1a4a1ca9b03aa2a5a350c6a115d91c8e1f187228c4713f431d8e291ade4bbca4145d796261e645884479856207bc839438f885635ba1b5c6eb0dde1a744a1401d8bae1e841c7801d2996275c92587830c9e0dac58984791585175e1b5838f29961e0c57d89d7156a492c3278a2f18290dae1c78575003a13f438a836b0bae133404592570c461d4c26c895982fe13d233ac1d5261a26121c7c01d071e02bc33a88b992e2298233ac01d071e26b43c1852f020a4cdc3fc87f30e9201f41b3816e871f007427e838f003a19d43d387a1194e22e40d789fd099a18ec0458ee71c521184977861f035228cc3938739283e337245cc01d0cea1e843d38959194d0e3e4ec8e57071e13b233ac675003a299444b801d14c2256445c85a1099a18ec0458ee70a1a118497784630c3e28cc216815103d2238470a48b9803a06bc4fe8a61077615942bd898709ca12ac2d188b90fee064c04b84cd09fa18ec045920108c24aec07449879d6a263c2724959803a19144c285a1099a18ec0458463130e5312478c4c71076531245dcd4d02560ec45388357059218ca20cc0610dd5007620c931b0ba600743d38419149e0c3c45d8565158a24cc4f488f1169e25645a04ac5883213f43c18ac4803b174c20c84fd003a)))) (q (q (ReplayFast.packedGroup 6 0x492c3318715015e04a4340857527a6080c2464129913a31ea011c00d0026294c1c6800d0026294c4f5924b0c9e485401187a11a4202d65178d34804700340098a5313d6492c32792151cf228bc67740138026003c1fc800d09fa02d43d18023036606e453e9431096228ec5b08c910a5e048c2b284af1ab20f7c637928d219238fc14181f924fa2f8a011c0b50f52004c007800d004602d43d48013001e003409489c918ea00143978c730bc22eea011c02305ce1e244e440b5801e1d3400983f9001a15ec27e80b5036606e453e8ae50fce2d7c0028ca307860a34636928d25a625bc86490c5067e19fa146c56505a6490a05ac013001e003405a81af14ce04a40588b5f000a1cbc1fe412987f2276472b8da70fb217fc55940b5815e02c400287e6816325b463d4013816250c40078013016206cc16e84fd016a0dd494692d30e7e4f9471f854d0a860e4c0f5868705064ef43af84f90be20baa05ac00f016206cc0068013016a1e8c3a6857b02520a341878af7127e331a187c3bb0aca3534169c8030fee064c04b82d2851b29a42ba8b7082531e8c1dd85650e9a0b741fc878315ee29a45888b1b1a9a17844018ac10fee09046b481931b22025c14189b6816b50c40d9874d05ba13f405a928d25a61cfc4b793e51c7e15342a1839303d61a1c0948283277a10bc27c41298f062c3c58c8b2d1c5a2afa05ac565016a0a3457a852f02510a361dd8565059215d46a68b2d10061fdc0c9809705a63534402884310061fdc4058b1902560f7c2bd8b0f17e2295c7088d591ad214048dd40b5955215d45b740b18026003c00680b1016a008e002872f004502d63d4857b05ce24fc4d240b18026003c00680b1000a1cbc3c18b0f157e25a458c40b1802600341739337020a15d43fc87f3016239fc0ed836723d502c665887a719b1004e0dc800f035e004c3d480b1000a1c4c397828d0e2a492c05a8727234232ac65485e117910a365ba8b770bc22ce2058c00f14ce004c3d4800f001a269425781af03b61e8c1dd85650af613f4016948714e60f7c4018807100a35643fb87c71086064c04b85d913fe119405887270a0a0a32058c2c906b20caa009c00f035e0034009872f0e26001438a924b0c9e02c405a8727061e2f3c6628a2f19750c3e6a6941f075502d63978005147e531a058cb3f172228bc5c34013801e00340098a670059004e0d7800d03b60eec2b28d4d10061fdc0c9809708f235344028843100e1f1c40187f7101604ac1ef82c90aca003c006857b016a26c46ac80b100261e9ca0f8d330e4e1414232828d9f7a531a009ccef1a061194708850109fe0cc425081ed0d1217ea007c0132862003c146830f001a106c2d1c7cd0f461e74653441b801a003c2b2828d13ee2a1c0098d95053f06cc500400f801e004c146800d1cfe25bc1ba928d25a61cfc2a1854f053e50cc1c4830f0af612c42d186950aca14bc3c1812307c606746ac880309522e0c3fb8a1b09250a7e00780132866003c009828d1cfe25bc006857b0aca0a7c3d185a50a5e106c257893b1b2a2e4a2d2ca69158218a456a429f801a004c146800f12de1cfc94683750d2a4b4c2a7829f0f0615ec297841b0952359214fd28d0d1239fc5348ad3157e2c6411b83e31fe602f440390c9105a0a7a007c28d061e00340078389019a16946368ad916a614bc1f181230aca35642578c688b4b004ca18800f09fa0a34066814b061e004c00684b10a5e049472883888b472d843d18b5e89632b943d18ae6801f004c146800d0b4a003c2588ac7168e13ee29781230aca284a258d43109f61e8c2ba8ad4801f004ca18828d0b4a003400784b10f4615d42d18aaa8aeb15942ba44b18b462aa42588ba4801f18dc3d18af7001e2dc231bc57b16de2bd466c862387c6175e09190b48b4b06cc00944fb95a6317c258c52f23b906461588190851b06e4009419183aa08dc3b483dd05920d6440f87771039004e2bd8191061e004c3d4879d051a2c1c63f82f18a5e28dc20d428d851a064400987a9061e003425882f1251a1a242d284fb0cb61e0c57d8c150c922a7a2d2c57b15920e2449f8c3089f713ec55a863715fa170c54f42f1861e16944f582f08b4b159456483890aea307a178c2f109f713ec5aa8c7525562eea27dc52f0aca15ec20d8d9509f50bc65758ab50c6e2bf41788a9e89631d44146401383220c3c146800d09621e842b2801312723184340889d0cb60f5c74092148027159418780131cfe4a3434485a515ca1f9c1c48b5f191e3a3432d85d51705169662185650b4a2b4ca668b4c8b4b15942d2865b0bae365431b8abf0b862c622ebcc43155219dc45745a58f0630b460989f9161d004e4f59319019a282c009878315a62bd431b8abf1caa2c3a2bac52f137512c60c8830f051a00345818c7b0a5e1e0c2b289bb19624f4c38a924b0cc6080e0a891ef14fd0646146800d03221ea43d0820318c21e8400687a9269627ac925889d242a193c1598dd31a42098c66d8a71035e28221fecc8518da26545e14203851a080c0c887a9051a00342bd8575106227ac38a924b175a1d4435f8391075e310c95792110a9a13d407e91ab0fea1fdc8d9885b07fa35340cf90d919890ff65b782d7169906461fe879d032200341468c3b035e282423eccf30c924aac73c865b2429064614681910407) (q (ReplayFast.packedGroup 6 0x196c90a80b11a0a30dc55c8803229a098c24640b18f3a11f42b14099802627ac00480231cf2004c90a802d93621fec44080a1005a25a4677402d8ac21e7432a841719e5008e0028f5f002500160098009001a270400280230f52325c06c87d31cc60bd43278a2b1f5a2fea011c005001a00244e0801318ee03643e98e6305ea193c51590b317b1001600680091382004c16e80050f52008c4188a2a8047008c0a68b208047008c629872f1a4e25a45fd4023804627ac5fd4023835e2e645b38d26800b003400489c1002633dc01180050cb630cc6758bd90d1e0ad43a885c316f1008e004800d19ee27040098a2b004630cc3978ceb0bc22f62011c9e10342279a009c009001a16744a980132642008c06c80b10f522722011c0090b3a003400982db03b616044a98ec9005a030404c859d0012254c00680132642008c3d487a718be0b6c0ed90cb0d12152c4ff402380121674006801305b6076c2c089531d9200b401180c185ce1054921402380460266004859d12a600340768012804700242ce8953001a004c990829305b6076c865868913fe27e44d24013921a1ea43d38d3e8013002401181910182004c0048023080e1a6c04c87a1001a326c68b8bff0fa6193c91840c18012008c0c880130012008c203869b01321e840068d1717fe027615e8a7903aa0e1c1df402380260034011809d00ce026405789330c8a22e4478883b057a07542d0908c813b0034009802301321e9c3d08009013a329c8d18146813b030404c87a10f4e003400480130046348c04e91cb0c8902763d087a7001a26ac31283d514f10266004800d013a072420380990322247c63b41c9813a004c45c80af00260034938809d1172468c004814786f62914305409d8012003404e84070132002404e81470323133431d81ce828f002404e869b05ba104c2668202813b004c04e89ad266e1fe441c800d24e2019c16e89330c8a04141dd856506ce075453a82f3205e1c043a2925a813b030404e412da5de2a02060c01305ba24cc322819111e102760098a650012003493889ab09ca40bc1dd809d0c8a090406081d31c5219b4180863b0eba1c2c0bb8a49025a0e4407288e2825b03849ee40c1802600349388009135640bc1648a6509ca12ac1ac83bb013a19142b282dd019a03f40608661060204b40a1d201063504b6208875d0dc6000a060c4d70026002412089ab09ca12ac06093a309ee13cc2fe870b272a20642a181770722002c8e99435028d03369d094bc818309e40728002813b0d6416480a103aa26c43fd87f9110220e423d8b9505da1074436409980ce0302004c013019a00243d087a70756004c00680d9019a0e34004800d01b2033418780671266004c49b83d7135a0bc43224009819a0c3c03380130b3a04b400480991d690026066812d061e019c2ce80090133389c0e083930e8a050c73d8dd90cb90026096800d01b2004c45c83bb061e004c4d6800d01b222e499b87f910721fcc3fd882310361fd441380cd00ce24cc3228237020a1d1418b883b11e20d9c15881d50b420bb412f816f070a072416582cd013a026403f81f30012224439890d2825b0334009812d126e3ad2096c00d01b20334009812d071b24dc45c412d861e004c50f800d01b203340338933126e04b21a8c1051c5d04b64d6902f0c8a0eec1648237266e1fd4096876b0ed2341a187c0cd00260d443d087a70756003406c80cd071a06bc1a8899f0026275c45c83bb0f421e9c66e89fd05ae21648d9830e871b0d443d08013019a267c00680d9247606bc1c6838916c631c416b877d10b10e3600983510f4203343d3838d075724dc631438d802603341c689370c890e360098351019a267c00680d91ce224dc3d387a119ba07bc0ea84131bc6313a1a8c0cd126e004c1a881af13fa139400680d91266004c5328e3b1d690d4600980cd133e3ad400680d91172287c32281af13fa308c401830f9fe61392066c00d0026008ca6580cc85e315947404203801a31dc33a8bd8832316844c240cd801a004c01180d902da1f1406687a111b6326c68b8a7913d62ffa066c013001a33ec6198ce1019a3dfc5bc40cd801a004c0b681af0f89008e49189208027311c00680d90026008c498826512ae0d44060893d18221e0c5788abb159e37fc1ab8ae081832bfc0a68ce08047003406c802314b2004c00680d9128a053406687a706ca315468a893317fa09f4060885a819b053467093370fea46cc4da89e916f1004e00680d900260e240668191126209941a88bbf1902322c5b38b5a8323003406c80130047296463b87a71931004e2e98a5900261e9c0d7800d173631540118d1510922ff469482b31fe6170c8d9868910b24a3413e8357199d008e3d3800d1c7634a2009c1af001a29645bc8cf918660f8c3b4801319c221245ec89b51006506416485331959004e3728c32801f0ef40c8400d801e008c1f58a7d0026003410182d3a862168a101c00d004606cc0dc8013286227dc27d8a008047004c0068a5300461ea43ce8203269631fa101c01300461ea43ce800d0af6080c17886808407004c0068a5313d6008c1c680130f521e7400692151cf204a62f08cf28047004c0068a53004602bc49c86810252196c99b8105242a1fec3fc88231072492c3278203051b0d9491242038026003452980231272) (ReplayFast.packedGroup 6 0x4ac45d941f299e316439380fd07f2531c3c8828312bd053e53380050e7e34b462c8ff310061fdc969928d029e48b43e888630a9a04bc04b80fd09e609e402689908207001464e83b71802040c66982c904a229c2081c005180232741bb8b8a813706ec0d78099013600145ae8c95191a14cc6358d4d10061fdc4f28005178226c46418b511056097c11e409b800a06bc0dd80990a6636343b4809b1996040c6888a7913ca2fe2081c00516a224cc6288c4f17f1026e00281af037602642998d8d0136040c4f28005076e1da413182c9117629c4a0f82510e4e156c5d94263800a29e45e64103800a14cc6c68a7913ca2cf204dc0050a660edc3b48103013632e416488bb14e20944620883d17cd026e00283b70ed22d44499825f01360b2445d8a7104a22eca04dc0050135097e002939c820700145c28b6d16a224cc5a58c4f1679026e6138cc3047a2f3204cc0050376035c04c81af013634ec6a48d451a362e840818377038f001406b8c9f126620ec2898c02813700140dd80d712a600140d7809903761e6c6508d3d17463474499883b180a144c15e837705c5026600281bb01ae026464f8d4901363512081c005193e07243388cd48137001406b81af174234ec1b18671187a335204cc0050ed206bca378569076a097c9ce879b194234f45d18d3119ae161c538941f08ca30a4164812b1a9a2d14a678803100e201408181070fee20dc42687c710861f44280850b064e026c0f68209038e0bbc32087010942026425480071db1097e00283770f36221c6a3424fa1be238488b42318ade3862101c9e30fa106de00281b683e7001496c41e9a91635420f0c00517b6075463c41db800a13a20e7c6dd1b85072600293e8836f4fcc5d141a98e7246020d0cd7d27960c9a0c8c7a50f362e9a0b6c3bd0ed20b249648d7c828f00140a3414d8ca619445ea414783aa2f3209ec0051a6104469d494e2821702b434c404584820fc44d3817704820fc44d391d303f601140d4827681db130411840d987b229aa066c0ad019a09041e3827b0cce09d453681fd07de072c3c88baf2746150c2a7800b091e03849a240cd87de03043548fe8818309041e391df074e155a05ad25f129502be25f80ae80130d5c00440678522019a057c63b084a256c77840ab8d4e0a0c4df876081330eec16e81d327465394066406785920f7c28d40238eca1d9c2fe81ca80271cf43b2400d87620d8c4b5400987624dea003c0dd00010016009800d0012001404c802300ce02ac05780070b4502ae0028099002600241bc82d281330264a1880048133004c0068009000a026401189f706ce4cdc08287f50ff246cc3f980c1016a1d141f4837512de4f941c9834d023204f40b4807d015503060098009000a382c14f40b5950a1db204cc00d000a06e40334013800a00348918005001a06e403394c9001202bc04c89330a321a340d980b510061fdc009892a816b02d43cc8c6f1c162d8205acc711c162d8a058ce1b11de1c2c4ea4099800a00348918005037202bc0068067107624cca64800901324cdc3fa91b3016206cc05a8e0b16861e645a040b597a21e645e940b181324cdc3fc87f30ff6208c3fa91b3020a0d9c1dd8565000a06e400680672992131c00481d514ea4fdc001838b070a167c2d0816f00fa06cc46b819f016603a404b826681330eec2b2800d000a06e403380af126653240048a8b03d20b241ac81d5019a004e07e9372801b0024002800d002650c417c402d877207541b382f280270014a18800d001200140dc891702da02bc49980b501324cdc3fa91b3002652a43bf9243005a0dd4263883b016102d65ff879917f902c61b381d50006168484f409999361e6464c402d99a21e64667401383660012004c00528620264011800500123a4c0068717015e00b499b81050fea46cc0588013036607846bc924322920dd49698e3f0a86153c0f58687092a38ba058c00d000a3a4c04c80230e2e02bc01693370fea46cc0d9896f132635e204cc023000a00241f78e93001a09944fa84c703662d442b28a7d03c20dac6e689330e6a518476d8e890d1202645df838916b60f34645409981322b3c6128a751761026604c8abb17fa2f2c8e18b3a813308dc0ea82b120e607bc5b585a7198100b664b87a3193100260028e93001a008c01694310012053438b402d80460014749800d0f061cb4a1880051d260fbc53e8dcd001a2bc45708b15164606cc552802d159e20f47168aba805b0f7c3b482c907762c542648ff313f22aec40188050d1215f43de88431db60d543938dde804706e4002401397f61e8c5fe40099a261e8c68a40058012004c002802d0f521e840118099113a26743e980af1336348432780b5242902660168009004602c434083650026026432d92150aee0ec43d087a9000a4cdc3fb885b04fa31840608a09057a4f1a060d3370ff220e416e859707ee034449681ad19b60c14380824e8163004c04c8023005a1e843d48005001206bc5048d35036e030407e8c6126aa46aa04cc02d0012008c49c81af14120f643d487a1002627ac5079214805b0024011801301321f8c002852d1272266c90a802d1cf1026600980050046002404c8a5f1271026600480230026026400281af141202c4060d3d30e2a492c5d681b702220e4c1c883950216464426e93dc8163))) (q (ReplayFast.packedGroup 6 0x1e8e164810527dd1e363d384148b970d540df81b324560f141ca878d0b9602cc768879d0f460d6c3d3c581017a20aa3d1c59d017a18da2e5c35524560f140df878d0366172c3d187a706b213fa3d3c35b0bfa1674749894b0b16092c4e687f48f470d5491583c5037e18a41b0854a8f3b19c405e86808f1b1254217835b0829106626384188b3311f414f8602863b0b0c3d281ef01ae254c18b878d26421dfc1fc835d03da1e842cc88e71bf2103c068873505d606b49a9831d0c720904073917309da117a18ec1ef01ae254c1ae83170f1a4c843bf87a505861e8447387351bf20bac0d784af0f3a12b432e831d084e19e446347a1876a0f546f78412863b1e9427283b50586254c990877f0e9a0fe41ae831717ea1a4c1a984130a5a16646fc840f01a226a46d386a7035a03dc9a98a1d063a0e54071817324d20c4a3cec1ef01ae1e941da82c312a60c5c3c693210efe0fe41ea835d0ede07b488c879906f62fd4092869320861014209885b0346239c41080f726a61d6473e8235228237ec27286c9271d1e66081837e8f1b123406b87a50d411e2635c90df06fe07049a582db12a61dfc47381250e4e49923c1c49b09651dc62f885f70ddd02a61e583ad1b3e387c05487708eff16943d285a28edb218c3b6477d88fa07bc30146bb8d761adc36386d9233d1dce83f82131d991dc61c98f8a8edb25d432e4751891a3fcc255473182fe35da397c23d095d170639c81128a5f218c3fa91b30ac20f6406b89530b4a026c2c38d4d06f6533c70b93ae861f17041b5428f815a19cc263849084bb14bc12e81b516bd0976297825d051e325a12ec52f0ada06ec572830f18f60ed41ec87ed10061fdc3978ca504ba2f0c4d88c85098a39842d4472fa6c214ba12ec9eb0f36328a002c00504b9076600281d88477001411d4539800a14e206bc00501ad027e002809e8e5b001485d4717800a391a389c00528bd178e00285e28e230014a1e424b800a092a387c00528dd1b96002941a8dc700146d446b9800a39b2354c00523e91a860028e228d3700146c24699800a212a25bc005096d1a360028cca8d030014553467f800a2af233dc00514ed19de0028bb28ceb00145a54671800a2b42337c00518b512ce00284b28cc700146a2465d800a346a322c0050f5514d600285348977001425d44b9800a12e2320c0050f6118fe00287ae8a6300142984537800a14da31bc005184d18a60028c6a8c4b001465c4603800a32ba2fec00519a917ee0028cd68bdb00145fc45d9800a34922e9c005172d16ae0028cf48b4b001469c45a3800a34ea2d0c0051a79167e0028b848b3b00145b64581800a2d722bec00516f515ee0028b9e8aef00145804575800a28522b2c00519fd158e0028ce28ac3001467e455b800a2f022abc0051905152e0028ae28a83001464a453b800a31e2297c005193914b60028c9e8a3700146504519800a2c7a27fc00515e513ee0028b2a89f3001459344f3800a2ca2274c005179913960028c0289bf001459e44dd800a2f9a25fc00517b512c60028c00895f001469744ab800a34b224ac0051985123e0028cec891b001462c447d800a30d223dc0051a3111e60028cd2885f001458b441b800a2e3a20ac0051919104e0028ba0882300146804407800a2e8a1fec0051a8d0f360028d1c875700146a443a7800a31721c6c00518090c3e00281bf19390116327866d009e011217cc241281647120b5c00519fe0a3c0028cff19f24e2467880051a0e05ac681868b071a2dfc1f382f9160a16143b58cff09961fb440188071012202c3fb87c712121e2c1d3856d19ce0c3c2d443a78ad212b423284a10a161502187c54f099610947308231215105ae0028cff02d606ec582416b800a33fc18783a719f205ac1d58d06874f00141d38e4b19fd05ae00283e719e2162c67f863b0fda200c403880510121fdc3e387f312120f3461c80bd0d2e53cc204872719661d9435c835518fa26cc082853b02d6129a1e6c63b1c62480426f43bf82ee36cc15643ab800a0e9c9b08cfe874f00142b68cfe871b00140da8cfe871320242c692b2869317b4476430f836a2dfa17cc005037633fa179cb7f0f2e2df2178ccf90f2e33da177c7710ee60082173c3b50d250b8e6858cdf0f4a3432169cb750f4a2e1a166c1ef025640c214fc1ef21d50a4e132827c852315c41a4427d87f2125a132c9c7261d098e1c885aa84a338dc12c825b1e61019e0028103035e2dec06b8cff0ed231e41dd8cf5186a0f8c033825117b608dc1318b45195d098e0028ced000a2f6c11b83e301ae33fc2b580bd0a6633f415a86530c0620a2128c005186a2dec67689e519fa001432489c519c5043e0028caf186a4e740ec810e80cf001408180d719fe34043cb8005020631e406b8cf5035e2dec61a8d0119fe1da41dd8cfd187a32bc39583e3168a019c38f4103800a06ec06b809b020606bc0d08c9f1a762e841288ab719a9094600283d90b0e035c64f83770e7e0d8c1619339224a21648d9942b223506863d2809a829f04ac8d9883f0341040e002809b0d6a06ec337409b800a06ec06b8099013634ec6a281af174214cc00283d901ae327c0e48cd526be0b240958d4d0e4e20142ad88431c460c9a04dc005013206ec0d7809b1a722e7c0028c9d04a2334c0a7810284a300142c383d90ed2) (q (ReplayFast.packedGroup 6 0x11c0f8836703aa3cc485280a10799009e1f8836d037235a420581b3037e0e4c1e4834b069a0a9408c80c9013e07ac3528573008e009c343820503e316042ab851b03e226c2102c351013d009e1b683f11ad206cc0df840b07920e4c1a681b9040a0d2c15280c903d615cc01391e11b5a4f72013c02701123b3a013c119013e1a94023802706ce14b432c8556804f046404f86a5008e1ad411286e1004d011e27284df0ab60e3490d83e72169009e0138303008e0e5c12c90990bc6000a1cbd1190bc64452181c25126cd089626686ee83d706e404f81bf036608940f181e503d63b248e742258d061b8c1158ecf08aa113c07380e30e8e0d9c20687e709b903261f8840b07260d2c1b68205054235a40fd82a5019220ec26386a50d6a11bc1cc8397037e06cc7008e2903620c0c31d86f9218a166c2a4848109761174447800723ce14ac3d49115044a44aa3d4c21d0442456a270ca1109c20522064c40b07260d341a583c9037e06cc0dc80c90ae73f747d2875e81931f34343927d009615cc76480c9241e1ea23e6c7e31d9243143a388110d2a1f32408c36706a2139426f85ed0ad6041445f90110a0a402a3a3c55b04ba105437e82bf0d2a3b3c8488fc52272039c071849b0e8d1f8e90787cd0cce0d44296825d0f2e146a3e6c54b09e619fc51384f88f5303940738ecf0cce1bf420687898f8613e237ec52d0ca60972333c4e509621e5c1c6440d86ce1032115c6670dfa424411590d48dfb089410e91508ccf447c8b8822121450a861f89154807f447c8b88221045a428c01f8ef2840b0a8410245d186ce038c206c25129c50a6e1f8829a8807281c20143e58cde3fcc8d98859076a4f1a1c1c56506d2198c16184af07ca104c4a9840d0cde49047f98383236621649e3440da642100e17385a287cb073433143dd839a104a1dcc3b90f5206521ebc473218e4a9c25d439f9eb63c6c0ac8f24863b0c741cf902102ba3b1a1cfc15f02ce3ac218ed029213e056c76542b5856a11f41f28410856b0f6c1eb83a6853f1dac3b483aa84f707cc25f420783de20aa0e6c7890366103423e81cd097e08dc18e8653056a035c35a856b0ba2100c2b1809701d907360d981cd063a1e243cb8410839b1e240e6840d0d6a081c6fc80d70fc5081e73f81b3081a11f4301820703de06cc13d831d039a158c32890eb01ca1b6c885427b863a06cc0e685630ca2103423e86b504f20a7c0d981af0aee0c740d9853b077a09e40e981cd0ac6159c73f860306b60b2437e41cd83661e2418e86b5081a02b40d7839f08fa123c347866729ae1f3443187f5104e07640e693a30982231a0e6c3cb039a09ec301823507ba4bb23e6c577020a14ec1e5827b048a358214fc1cd03b2180c103829e8ccf1ad41cf840d0cce35823c4c7a506391cd61b1854a881b06cc06b86b512a60c740d980d70d6a1e9416d8e7f11ce37e424787350d4e0bac50e840d097e17842b184c1084e256a206c0d10f890c763e681b301ae1594206839f076a03442448119035e13cc35a8e7f11ce37e43a685fd0e4e1cd435383d506be204450e84050a5a2164a84883f1e7a0c743c447cd81ae06cc3e6440d8366035c2b2884908190d0e0d180dd068521260d986b501ae159416d8e7f076a239c39385fd0b4619bc0d784f301ae15941eb8a309063163c4a848298f3e2ea240fc79719d120768298eed02ba458a33cc25d0f3e2ba2113c6791039086e10d8ea31f7208347d5421b84363a841078e9e8437089c10d481d884e4a1a405c00329423bec76b47ef8e3a1d722bac7a50bf903be24785610aea159423e80ef0af908c626282308fcf45748b384731ed91f8e6dc88ec88f715f406b87a5082511ae24787a5095d090e0c88ba481df03bc2b140a58efe1e942fe835d0f41025612180a5012a11ac6e5428d88f60a340df8ce4851b11ec26587e71a4211ec2b681b5170e16a423d856d0fc6027c2a6858f1a26529c4018821106e1e6c68f89eb0e2a492c42b8be909ea193c12e80fd05191f9e9c4847a8fc706ec23d47d9876a27ba15dc0d70cc50ad615a84bf057619da3e9c0d70f9b0b0c2b247c589120fec12093528f8713cc3cb84fa8f63159415d866e8f5f0e343cd84be881b1e7c1d5439f8366035c35a8952856b0ad4160847c8623035c27241bd837a1ebc59f41bd97f612c42c381bd17ba0f641888abf0246529c1cf880304ba215c60387690ad6533c2b6871d01fa13d4268854d109a16a42628be908ca2fca188c1bb096106f62588311037a2afa188c4b1073e09741e2837906220f4c205431189620e7c12e8857180e0de45fd812302a6161c0cb94cf01fa103438e814b06221d9c782801a8f5f06d4258439f820a0b740a9856d0f5e2fec26b839f18120f9c2c687b1299e257460347b1823204844b18745179d0e7e26b858f0ada1cf45ab82af281209fc30f839f11f64cec18d47af8ada1ebc60488d524c22f3c1ef94cd0ad212f45f447af8246161c08283bb07ce298ca6694cf100615a460387f717d21c544bf47ab87ce5332136c121001209b480e47a98ff61fe4411883917ad006e3d4801b02ce059475247a99d6e41540b18fe28193483c064465594b61ea432a8bbc8f53469c69047a7824604945b744b589861bba211c8d90846002c051442391b2264425a8422861b022c186863b1331) (ReplayFast.packedGroup 6 0x62c06240c18366032406083fc81930324246811101a20aec05a84790ac20f54062809b09f2122408c856b1bfa20520c5c4ab0b1642d2064c561033215ec0c580c8833303141d880b508f20f5404d84f906b60b2413681990ed20aea0c5c0b508f215841ea80c5013613e406b82bb05b6239c2d28727024a15ac40a40c584ba026c27c80b508f203141b08a55036615ec0c5809b09f202d423c848d03de06842d2814b28ce2014421914f1cde1c9c1fe8edb0d120de449a41a1816a11e424681ef036615ec1ef818b078a0aec04d84f906f23a4c1fe858d28b6533c16390bc8317026c27c80b508f204840ee40c584ba062c06280d712a6026c6fc81c0818b031406b895307f2369c4f982ea818b035c2b080c50b4a254c05a8479013613e4092835f091a068442c91b3107e529c2bd88e70e4e26020d0c0b508f2026c27c82bb0ac20edc1af83d503b210120c5c18b0b4a031606b80c505b615ea062c09b0189062e05a8479013613e409282bb0ac20edc1af80d712a613f41ea811111ce1c9c3ac8997091a03443e2840f09625244210828c8223070404dc18b0222432c04d418b8316035c0d080b506fa0dec2b0895326421e620c5c6af031606841be837b0e7a019a0c5c48d11ce15ec0f885950956169405e81a1016a11e41bd818b04b907c6473857b091a0aec05a84790f220fbc2b083b7063212aa04dc1b90ac206841bd809a834302d423c81b90ac20f540f881a104ba07e408882bb076e06bc2bd8323016a11e442c885b23661fdc6a688630b4a03f43b141f982a606e42b082bb03e212341db80b508f20d746da81ef05ae46646b58dd5049e216c8908edf0fee1fac3e841f1835e06e42bd81a104ba0aec2b081110ede07c41fc82bd096222b46ee8241232247fc15386a71b4e4c8487a8f330a5d07c60dc81d8834306e42b080b508f20d5c16482dd05760edc3b48111034206bc2bd940902324c84246901d0c661d420f1c8f910420f043bc8e3904c104460dc80c8818304442b040b581ae02d473f81b312a502d606082bb01ae09742bd81e312a6009c0dc8751016a13e20f1c57b01820aec12e8ec90b4a161c0f180270372123431184f883c73b242bd80c10ac20f642d282bb04ba06842b594cd09f1030606082cf01ae0aec0f1856112a639fc94692d30ede0fd46f48e210e7e12ac2bd86890c42154c2bc94ed1b4e04641ec84b1033a1754401848d0fee0bac6ce937901fa218a0f1ca5105760ff40dc81b309f215ec0f188030fee249443141e394c64e1c53d85a483bb06cc2bd41118f360aea060c3750182032606b8952818303041ba8560818339fc2bd80c10232032427c837104ba3b2415d83d90b4a161c85a40c987fe04dc1b7810281830ffc6f480c109f23b2408140c19bd2097473f857b07b20aec76485a5069e175a057c48f0b0616242d58fbb0821011e4e186ca808b1b148364027837e009a01fc2ef09cd009e013872706da07e406081b30e721d0c3a281b912de00fc2c0851b0a9615042ad864d07ce048c53181f110124ad420c403f8182009c3a2874327ca0e5415091f706ea25bc0dc81b303f2078c022836d0ad600fc26f81db0d024fdc1c5838520de02bc2cf403f8ad61d14326803f071a13ec2d081d5008d00fe2b587450e861ce4393803f013e19fc064883b03560754482908503ba428a01fc3e70ad604144a594cd0fea17b42ec91b3120200fc0ea88cf0f16127c84d40c192de07e40f1804501ae009c1b6874506ea199c0dc81b30f1203043cb82bf0ca6044428d40c187fa15ec12e80c10b4907e639f802683c70db40dc81b301460d5402280270e4e1ce43a1873f0e8a19340f1854b0a82146c0918a6307ce2024484878b0f2e1a246b487130ab610640f841e38c9a0fac1aa81b906ce13ec20583e70ad60ef40dc8769078e19fc06489050fee23e43e8886305d20b8412a877881930f9c04f878b0f2e1a2420c84f8818315ac3d540a38b020d9c340404581ae0db42968027037213cc08283670192028c02284e506ea00fa022c02707d60f1c1208d7b23a6036c065861d23be29b4060804511d9028e1d081f90676028c01f84e5078e09041a0403f849a4b547d28fa92516078c01f8f1d04b64002064c36d01ae14b40dc84f306ce04140d98413004e08941a381fb0676094427280c903aa198c81081230b461d2c18e80e30ba23cc403080a10cb90946013833b03f20f1c12082750b9a0d040718d631c69089606b822509ca0f1c1209074844b0db406b852d037213cc082824d044a198c1ba80c8844b0db406b852d03aa06e4279836706ea22d4544908501ba038c2e28250840b379443082131aad07ae2b880d6804f0dd401340478f0a5332013c02706da06fc06b804703d614b412e87971db6146a0f5c047037e035c0dc81b3004e0db46b481eb09f23b6c3e141eb87e207ac33187110af61c4c2b5894b27ee1fd4163838523660d343f681190b4a4e1c3ca83fc83d704141f880c90ae61e5c3c7897d071903262728367057e5174a714047837e035c0dc81b3004e303c0fd81f907e20db46b4878f08161b9c1c983af072a0d3484e811901c2037406d86eb0c9e032420c84e10e02011c29685810a3615ac4009386808f035c02384f30d0213ec2b5948b07ce26f4a0b4047808e04142db83ab1296476401640c9813e))))) (q (q (q (ReplayFast.packedGroup 6 0xb2c08084d301e102563d2809a805b04144a587f910724ec401640938ad61fdc0f188630fa2193c07e80971b7e1242039c073260d01060c581bf05ea07f4020809305c6024c0c581bf115a1dbc1fc8ddd2322090415382f503fa0f2c0208095015201d424482a123fe0be404b8569032a05ac06c8d33198e0ed4161835d1b910656049818b037e22b43b783f91bba464412082a705ea07f41e58041012a02a403a8489054247fc17c8097032a1f443fa87a523662ddc6558d4d264233aa0caccc517221f443fa91b3264235346934093831622b43b783f91bba464412082f503fa0f2c02091ff05f2025c04981950b1606840d1846503321da42b587d10fea213c26885910ede013c2b6855c834707f40c581bf04821dbc1fc82f5079601044568ddd2322025405482a123fe0be404b819503420694654858b0fa2068c3fa41a58f4a0a320d0c1950b16062c0df88ad0ede0fe46ee919104820a9c17a81fd0796010404a80a900ea1224150816b01b20ed40d08d1f197a0b0c1ae840510b2068e8d981a28343065417a818b037e05ac2c583f9048222b43b78ddd232207f41e58041012a02a415091ff05f2025c2b48c3f0fea1fec8d98881034233640d1d2430376027a0d0c2f503160fe412088ad0ede37748c881fd079601048ff82f9012e105c0ccc64f04ee077c1494195831606fc456876f07f237748c88241054e0bd40fe83cb008202540548075091201e415091ff05f2025c0f6819502d62dc45c48ba506ba15a413e872704ca077c13b864f0052105c51a887d058e20fca3d4195831606fc456876f07f237748c88241054e0bd40fe83cb00820254054807509120b4c020818b037e07f41e582f507f222b43b78ddd232247fc17c809704820a9c04a80a900ea122403c82a103da06645be8b6f06ba11941e1856b0ed209041e582dd04fa1c9c132873d03be2e6413b85830c9e00a451a82c728f621043fb887f11f221340ca847f0afe1de20ccc56b0ca2105c44187ff0fa1062e456876f07f237748c88241054e0bd40fe83cb00820254054807509120a848ff82f9012e07b4344809b14aa11ac0cc818b0f4a15f20ccc09b0aca0b0c99080a48317026c2b5818b0f4a158a0c5c7690b16026c32884ad08ca013c20b8f350f4a28d443e93210c060b1c442883f0b560f7c250812b0a160cc20a3c3df0242490c40188050fee210c3e883270cba0e042b481928153173405440e1876e0f0425f40c987760ed429d40b1828e18a2004c0d7019213cc04d889701ae062c064809b033213cc2d185fd0a5a15941ea81a1001207b4058865d14f21394070850d016e17242e781278e62041e2e785c9020e05e46bb40e18482038407286df04c60a9a083c4d70e6e1c2c6e340b78a1a05dc52440b1838e131c0bf84d7016100262fe852d039206bc2098a0705020b241ea80b70e4e0024193811911ca14a44708107126620ec27282bd0b65041e32e8569020e52f43fc883920763a72083c0fd236e02ee38587190c1500262fe852d095e281c1d58589035e104c1ea8841108a210c3fb880910ba07a40ce80090166046415e88e50a521394470893305561db434f86a301fa0c6c8db40b7895e0eac2c4829f0a5a0b241d883d50cf651ec420884510861fdc3de8809120e21740f4819d0f16002405d80b7024e1a4415e84e5047e24cc3dd81070ed906862b281c90cde068427281af0e5e104a0d0c66f126612bc32e846514b20eac2c48697035e104c7f980bd17ee201c25487c71406129a0ccc0d70316159406484f309fa040a0c5c0d7019204460dc84f28193035c05a40c5a5de24a205ac5fd018a15941af80b50826026c08885a303160eac064852d059241349f840c9876a41342fe835f07aa5104483890b10861f2c73784050d42253c064418b876a17f42d1812507aa239c43d8727132e19ba0b4cda706d5044605a8413018a15942fe8fbb022206940a081a3027605a4214934503160904272418b86be0f5415e949106a61974332852c82d3046425783ab0aca0ed42fe83d50cde0adc16b8859107e145c16f41118b2e17f408880d112cd04461d585650cde12bc34b8589076a0f5416b885912021e2c393943e818b02d406b81b3082503069fe8304816b026c05a80d70bfa030406b852d06b60b2409083df095e04141dd858b256e490c4018805106e210c3d1820d064d030606b85fd078a18ec0608a830755030609083df0b1a39cc402880910862424060872706f21d92060c36101ae453c196878b0cde07b434491f2816b026c06b816b0bfa02d4062835f07aa035c06085a30fda20148d9884310b2044415b82bd0cde20f4272411182420d7c1ea80d70806101448c866e8183035c503866f018212ba062c0d70bfa05ac1af83d5075639cc8d98859018a0ed420240c581ae05ac06280c9857a1392062c0d702d617f41d580d7056e19bc5268ee70d1205dc38f91a30b45030615b83e4816b035c0b5852d0bfa026c05a8787020a1914487926d01ae14b41d882c902420d7c1ea80c10fe2210442d8169064e084c9e340c181ae14b41d882c906be20dc74e82ed0bd2030452c85a281830d7c9af87290e0902d606b816b0a5a0ec42fe82c902420d7c1ea83ab0b1a39cc40291b31086216419393c7020a084c95b409b857602d423c809b09f203042bd812107be) (q (ReplayFast.packedGroup 6 0x3a4c0dc800b0a96027c01480d10496052c74480cd0cfe52ec15f945481a3009c07b40298d6a06e40e6800b0d02152c74990c90496052c014867f057e194c0ea9452805306e486484ff06b23a4c28c80d7027e1c8c338400b8d6a3a4c0e680d7005216042a0834f0ad60f0c091800b219218a49218803100e20143fb882d1086064c04b80d1027e1e3441582b901a9034620a80d70d6a156c2f080ed0aad002e35a81cd005216047498541024610540dc80d7218a03442ad82bf0ca64aac2f0882b0aae009c3a6814b257a361c8209049002e002c7c9849f1372045c825832f17c503460f68e93069e0fbc06b83c712de102c744862906aa03340a3809701a100a635a81b91d260fbc3b781cd01ae047c013874d0496052c09d88e1257a3a146c380170016045c0a083c7048203348ff8baf01ca00a49e1827727461172014c0290b7e23b20a0c1cd297605041a78173238602c20b9c1051fbd050629c84df057e407a09dc6b503723a4c0e6811f004e052c12580d7027e04ec29c84df057e041480f8fa91fc104ee1b3834f027504fe6bd80cd01b6034209dc56b1296470c85a87f5070a46cc9fb819b119a02c208fc1b91d260fbc0e680f70496052c744811f0cea18dc1a791c2823f0ae481881ef092a16742c583e3216903de94690c90e4a38fa051c4af255619ba002c6b5039a035c0dc87c301ee009c9f28a2106ea0f1c33386af000a0afc8908367014620ac2e1841481ef047c1bc80d703721f0c0e680f7075617ec203851b020a0f7c090948b299d047e35a80d703721f0c07b85fb06c2047c6b483a705721abc0029120823f1ad406b81b90f8603dc08f866681ef073406b879701ee17f4209866f1bae0fac53e852c823f0afc0dc81cd01ae0eac2fd84070ca604841b0856b207a447c53a9293094a146c38e94d281ef073406b87970bfa359c20940d184820fac1e391df004e0be43668d9080c30fc40dd801506e20b3c17e8061281e1ce42708075069501860fa8061030218d425a40c98b5a09e200ac01501a20fdc94c813b028206d449681cd0136133431d80c9007610a2060c0c128522052064c4cd01d202242144015836a073404d84cd002900ce3cd81f306d20f3415e8659034100b61d5856509ca19741ed8032802b0fdc06880f7036a073404d8015005a03a405a8e87048e136c1e740b586e24bda016c1b5039a026c068801501d20fdc07b81ad0a9a12240d781b301ae00b40b585ab082215dc29d894b0fea20fc5208603027202dc27581e1000d00b60da81cd01a2005407483f701ee12240d781b3005a002435c837f1d0e090427587af000e0af428980b1207a1504092854a805b0fdc06881b5039a026c0d980f7091206b400a80e90a9a00b43cd851b027202dc2758fe50f5d00b606b852d027202dc2758fe509c900561fb80d101ee06b42a68489035e06cc0da81cd0136035c04b8015023e0324016852d016a0eac1ed87d9057a04fc188402d81920fdc06881b5039a06cc0d780f7091206b42bc80e3002a00b406b80970136014408f854d0f36146c082851b0ad61e6409c80b70f5e075415e83b881930fdc06881b5039a06cc0d780f7091206b42bc80e3002a00b406b80970136047c2a8854d030e05ac2d584110a761f443fa87fb107e208c5208603019204fe05b81398e1606a2064c0d702d6032404b83d10f5e0784199823504cd00b606b80970136014408f813902d616ac208848f0a7615ac3e887f5120220fc5208603281e02dc94587af03c200b40018fa127ee1c9c24e83850f1504e604d805101ae04e405a83ab038e1974a0783db292202dc18841398f36146c09c8241054e43147264139a516144c3d7411f89e615dc3cd84fa80a3047c39a8576802b038c1fb80d101ee06b42a68489036a073404d894f02721a7c00a837121861ac486281510c6a014200ac09b027200540044139855a1bb41d183950c5e18d41df870d1b561d644aa4015812e035c3518e290c9e393c9cb8701027236ac0bb80610ee20054983845c8273393c72991e10916118a07bc0f7036a073404d80d107ee04e405c82470d3e1a8c1538339068e18ec3a0413981ee04e409f830b079e10b499240f7836a073404d80d701a20fdc07b8075218a4d4c95e9343048218bca6186e9084a037a07bc1b5039a026c1fb9059072a06bc06880f70366078c1bf863b03ba03cc0b992db08c1078e0da81cd01361794351869f0c760c6c3b341df80ee4c1a0eec18707ee073404d81af25461c7471480190625069e3f38f6508e23da20d2ce591b69068e330869d0dd506864bd838704a5066633984b4832b074c2ff94e505d906262a292ca82f7163c6c5410192261dd435a80091c62040406b411f86d20d9c29d41018e2a040408f80dd0c7637042b887810eba1d9c1c883950c3a4bf41538a8e823f047c334863b020215c42d4854d10ae118422b870912060c9422988c506fd047e31d86ef0203133c06b40f18c96291a06ccf9520a2415c34c905280d30ce403a92bd01b201a479b937c81b301a479b833900ea05ec13793431e7a0364a1a858f0b2e481406b85c70b7a4dc4318809b0cfa1adc35d86d50d9e454206cc4d700d3431479b84611e6e0ce403a817b00d23a14137814b2686062407c9027036a11640e680d70136403c37483a901be069c24040a9823e) (ReplayFast.packedGroup 6 0x413a052d04111ea142489e407f84820f1c1f583ac8037006c05240798c4e01e44e8401b80fe006a066c0031dda087c88c40ab80de4442054c6db0d864482052c01b201a05640ae8eaa81471b040b3815b2089004e00981671be5023e0aa808f02b2058c75d408fa02e3f9c0ae8eac8103020436b86d5223102068b286db223901fe0ab815f02b63aba020c47508ed00a636984710519008e2b4891d031d004e77c815f1d75001635a80d7000a028c0b58081097e194c070876912a6008c946804100fe0f7c0098029011e0fe43a6837b1b2214ec0f08235057e195a051c6b501ae00144a98023251a010486580a30102004c1aa81cd0f4a0c4416087a08147035c3bf85aa811f004c35a80d7000a008c4a98029298e1d6494690cb039a052c1258044810300a435a80d7000a254c011928d07f21d341208d9080531ad406b800512a6008c865801300522fd41bd806680531ad406b800512a6008c94690cb039a054c0a5824b0052011604086d70089020682586bd208d01fe00281cd08f500a635a80d7000a254c011928d219607340a9824b02960764812838320621e943be402380261ad406b800512a600a43ad87590c2a008c9908ec9055e390c0ec839b07220e74508807f01022fd41c187a50efa43b43bb90eb144a0d22040c37b025e370a03fc6b501ae00144a980231d92010499081d91c8600a434480131c9e01fc0b583830d4219bc1888bf51c1e43ac11b83b306f61fa437e407f8d6a035c002895300464c840148e4f03b2390c1578ec90f4a02042cc402380261ad406b8005039a028c01180130d6a035c00280290eb21d6c4a9837f00ce0fe43c8854d0a862562011c0050d6a004c06b8953039a0dc41bd887117ea092c1c187a50046062c0ec91990efa40c2011c0050d6a035c009837b17ea0e0c3d283710052073472784bf0ca60afc0114029800a1ad400980d7039a023c052807f06f62fd41c187a5015202ac36480288157004c03f86b5039a035c002808f014a0dec5fa83830f4a02a443880410afa04844a9802300521b54821898d0982062c07740a9800a1ad406b89532642390c3be80050d6a073406b90e90daa439426080ee80ff029404780050d6a004c06b895306fe02a405587a50b564c8439e8e590efa01fa055c0a9014a004c002837f0d6a023c06b89530b464c8439e8e590d4201fe3ae90e90daa1b24872807f21d502a627e80a5000a01040e680a90eba1c9c055857d234214ea055c013000a1e62054c0a5002600141bf86b501ae254c1418066814b001435a801301ae254c0e692d30e7e0ddc2a6854f17ea0e0c3d281390eba0a0c38c80ef09820e92047c0050d6a004c06b8953039a0764353808f01470ddc4a68bf4811f1ad406b800512a607643a682c3057e12fc120818b0a760c6c0b583bd264216ac1fc81cd0afa1b5c009835500820f7c09582c90eba053c39381cb106a0cac0ca8845101235f405993531d0e40ac10f8ebe80ff17d403f4081800a1e943298651097e158c05682628083001406b85750c0500a60a5824b208d008e0a5824b2091004e35a80d7000a0104014895300461cfc34a80130f4a3b242d592d3097e0afc3298081083e16ac824846d227214148a540818e7e107c284914a8047010400280130f4a00a425f86b5057e194c06b80230efa46648758e4f254a22d2011c041000a004c3d28029097e1ad415f865301ae254c1fc86a70102023c011822a811f18ac50e8da703c2097c1904081800a1ad406b895300821a9c0148e4f26de1d9a020c0050d6a073400987a50afa035c4a990cb0b564a34301812b07be00a425f82bf0ca603843b48041010211f429f848e81034a3430184bf07f21d346c880b9298e08d41d183950492072c040853b03c2195a040d2e90e36042496389d32091010600286b5039a004c3d2857d01ae254c86585ab251a180c09586b9008100a600987a50d6a035c0028953005211f41fc874d048202049468d908103004c3d280050d6a035c4a98029015611f203fc4c111d90106865814b207a1b1482d4029800a07340e082810d6a004c3d280d7000a254c02081d9005101060338ec90b2a043a014c0130f4a001435a848f0d1e07342be80bd0502035c4a98e1d0efa180c6ea8299105e20244608d7d063e16ac39e8e5921dd004e35a80d7000a254c0e6816b002600a403f80410cde1ec470e80a5034a17f203fc07f0622073406b80a3082501fe35a800501ae254c0b58311058200a400983f91b4e01fc2fe928d0e7e37a4175817113e101fe00286b501ae07344a9816b26420c5c05240298d6a035c002838317e9004e35a81cd01ae104c002895302d614b40098bf500524c84764866f0f6209b42fe4029800a1ad40e6801301ae14b40b58bf506ca0ec4209877f0fa61a4a009c6b501ae14b4002895302d6040c9908ec921960abc39980130cde1ec42fe81c90c2a0e443808e33189e46fc18881d30d59001606b8029000a0354088400581ae00a4066852d000a0eec0e68413095e162c33d878707fe0d5474981b906ea18fc2d1824b09e617f4487810507be0b2492192b7299a200c03f80810a7a1fdc3de80a90f72023c0c640d5839a035c0148413000a0fbc066852d095e162c20583c70622028c01385fd0a2a1c9c0558eda819b2fbc0024029800a002e1f781cd17de))) (q (ReplayFast.packedGroup 6 0x29f42a582c90a32002c395810b0cfe04ac27983c1085e160c00a868104963b9c34491b110aa4b9405993d682d3042c510854b0cfe027c0ea943b005e0ac401386708257027ca6480e08217038400e809e81e708146ad8d5e81cf025407380d31315039e0df809a812b01840058965013d002e0738061001619fc04a8671046e1a04076851901ae13cc07983ef14fa152c217879d021613fc6e680e081e715dc079854b0ce2035c27982370d0203b428c842f0f3a042c27f8bb7251903ce33882b30d0203b428c8005013652e4217814b09fe092c3ce8f9325e60b3204ac09f16a20382005c061013e196c279800b07220e741f7857721720252005c09f01e6026c32d84f300162fd2079c28f1c8a1cec26381692745039e03081b5013e024e1fd81cd0136074439d84c7061d01860308aad036a13ea030c09f00c22b0c27d856f098a02b40498b2f0ce653c40cc84930c2a119c09a86b28127039c58380611586027c32d8a3880c3027c27d80f3165e039c0698a91164a2c1c1ec858700c22b5c1d9812b15f2130c11b82bd16621da41268197163a42042d3823d017a200c403868906aa0d8c3de882d15d20b1c14a809303da0e442e0834a81e701840798ad680c3039c58382bd01a62cc41d983d909f6027c3d28b2f02e210141b1835d15d2018457c4171813e13ec0738b0701a62cc41ec87a5165e13145488b25163a162c2b5824d10b2216c8d987f7033e353472f80b315f2025c03080e915d251840ea800681e74aac58e40c985620322073c1bf09f5034e06b809f2696040432d93d303ca03cc0df80e706fe235433c809f0cb604040698abf02a7075415e802e81a7034c40740f3a862027c9e9934b0cb6079408080e702a62594079415384ba144c55f40f3813e4f4c9a5865b03ca0b0c017879f1586075457440e796062ad456d80d3857e03260ea802e81231e6c2fd40838f36146a03bc60d09321b1c0c040598192124202ac0551fad015e21885110a12141482f40559faa141c7cc40538f360e9a021c9eb0d9900be0738ec500564214017822f211d00be0738ec50086407c02a908d02ba014c84b88930e5a422429a84471152421c3eb802f0105014e30b908d01ce3b14021901f02ba18ec3aa909503360384843938908a2111c0018189211236040b9850716421b0c3679093241e4242015c043203e014c7f680e71d8a00ac02a908d02ba015c29b405381ce3b148468053211e010c80f815d0a6e22848f392b1210e05fc212809e80a7014c84480e71d8a010c80f908d02ba111c843819b23c9015e0ca88a880a7039c7628043203e0154846815d0a0e1cb429a9097113e494c21d86070eb2423a021c0e71d8a4234021816700a64212021c0e71d8a010c844817302ea116c260809e80a7014c021908901a6423c846850525e1014e021908901a6423c79b90730c26039c7628059030e4232021d08d01ce3b140ba908701a6423c4308de700ee112c001805302a6058c0b38fed210a010c797847300ad010e07980431b26007c04882f702e222f202bc0e702ea034c847844b00ee4c940738ec5211a05d4843802f0319014e84680e71d8a05d484380d3211e112c03b802f00a6062c041405381ce3b14069908f00ae41cc0ba908d210e112c00180531e5e11cc01790c5031b13f40c6405382ea421c0c980e71d8a00bc041805301b63e7a0c9d08d0faa229429b418b8faa229429a84fd264905d6069908f01ce3b148468425088e42240b9809f02ce42143ac9097068a14140d240d381a610940ba40d381a605d60738ec50c5645cc1178aaf2109034e0738ec50316034c84480e7088a18ac034917281a7039c762908d0c5605cc04f816302ce3fb4842804b01e645cc03a833911a205d49a1801f048e034a0c3c1a50875039e0c384492112115484786070326423407381a590ee229429840e78326039c0018435093603747cf4187830e421a0c6d3130a61061e0c980e7000603740718f9f1e5e11cc0d281872112113c0c6418780be126c0c38436834b039c00187b707ae4224227908e832713f40034173a11a064c0b98507203e3e9c839821702f242120b9c1a5210e01640a9908d0352114429a8173000506a6846908f0c0e14d4988843a82e7227c929843b086e05cc24d8f9e8327054c0c9908c834b054c8468193086601f420e845f02a642343aa909503374aa48ed8536832b1f5c04141938e5a425a0c7c4cb099a03820c0c1810871063636a908e831708bc8424187a4ba12ca0c0c87510a612e20b9c60d0c26424c19f907282e30cdc17b416d8ebe211c6d2415b8f361e7c0708593174a03dca5388030fee150c2a684cb076a3984146897501fa0414453825c82af03f445340f782ae0bc43cf80f682af350c4c18cfa82ab13b497d87cf23d9053e3b3876502721bb20a3ce3124ae258432181391de1050606b83dd001104ae0958de105ad04fe0458beb088e086209dc4bf0ac62da423e4025a5fe00943d641398dee0b92012c61d004904be7b98f7b0a0e3caa08fd0fb22560824857410b87be05b200ec10b0039040e1ff8102800f039c003400d856e003208bc6dd069104461e58fda821f0fe429141098f2e32d207bc9831a7d03be4d08c54802f005c0eb40eda712296407040e5857a0adc33b401380262072070c0050135035647a85070a0a) (q (ReplayFast.packedGroup 6 0x18ec7738631025605d4977875d05de1a140bb86fb00fd00f600a86290b02146c03085408067133404580330eb61bb497786a3063500ce0458027099a043c00283eb0c9e013c01989730dda0e8c1ca86350c5e1d649de803e8067022c1aa84fd0d6a009c00484cd021e00142b583c314aa06e41ff864f0d12190c36e875d0e4e24a450b8771013e13dc23180fd00fa00f407588631d2e1fd43fc87ff006646cc48087f311fe00ac0b787790a621c0c45088a309aa244432085890f1638441f086248117009c266810f000a0fac90c839512e6190c36e8071818e29ba013c071004e024c3a281371c02022c14b8bea8127009c18680718c7601c426692ef067607ec519407180e20ddc013c02700a102460a8877112b501c603887430d46303a038c3f1012201c431a86dd10dd01c61f88091099a01c437640918e724fd2038c1770bf222d2029c94b0057005428d86291ce6160200fc2b10599001600280d70056014402983b701c21334007807101221e6c1ae80930136101415e827b016e14342e485cf003e03a404b87d10fea46cc6a681270b41007e00280530f3604f402880e101ae003c1db802b01220d7426680710126026c20282bd04f604d41e684650a1a02dc120856b29161ad414f80b3019e032c0f488030fee23e4426897509a203f4057801f115a041c04c40af8ad60b6407d8119026605e408881028137216442d91b30fee080c0f4409381160142038c01500a6035c0db400f800a014c00780150f36101a007c0e1099a014c028800501ae02443cd813d074e02f411d82b706ba37541bd81a7001e09ec28687211dce38a494e845680a7038402984110b5600542be860300c3413438f4053800a014420887970136014c0be87210c7623840bf821880934e8c024846280a7225c029806101161334390851f0a3a06143ad92ef26fa28ca030c08b00c2108c079872117d604fc27181790eae09a2030c4d7286a1492029d1b70a8613dc266863b0856110c0bc80c5253500ce00a84950242106a002c0150382035c0b583ab000a00cc081879f1356026a019c0d702d60eac0028015082612bc01983110f261e7c337809b00a20dbc506830c80a300540e0403381ae001425780e1099a0f2c16780d702d6005420983ab06e201c4702866f1fe653cc40187270fee140c38e8a4923ae03c407e90b90ed900ae0288015835e06cc06a83550126014c0e6809b099a00ac0cb8141002a02440588061082215dc38e8033120a241c3fb884310c639bc07e85ab236e292c31d8a8e8067024c03080530e3a073404d80af0822005415a803319121e2a030c09301aa02c40158197028202441e1835500a600543cd83a700c21c7415b82d710b6217c3fb881b10c61f4407e809709ee0d0c0e6809b099a00ac00a80e900fa35ac11990e51f661c5c22490e281ab03540498053039a026c266802b025a277c05a412d81aa005401581cd01361334098812d116904c66fb8d6b08c103560e6863b013502c601581970282005411d879b0ef9024e01581970282014c0e6809b078606cc266801501ae1c7444b8acd03a2024c3b886b902e204ec34d840510b61fdca72876c80a702c40d781b3002a073404d84cd159a0ad4015825f1266027c06a8197028215ac1e1876900a611f4301853b08224fec164828721ae16ac738802b032e05042b580b1035e06cc12f81cd013624cc04f801501aa0ad402986030a7629740e9847d0ed20f0c9fd82850efa0dfc7da80dd1da9014e06b82b700a620aa06ac1af039a026c0588933099a00ac0cb8141002a027c0d9825f06fe2b3415a81a7020a2454800877d002e07fa058c1af002a06cc0b8802b04be073404d84cd06fe446441280d50162093c71587171ba902c600a81710056065c0a0856b03c202c434d88af040d04ae0d884d926ad044e673879f1a45042e9cd877881cb12f42b784550b52038c2a791f0816b4bbc0a740878366137a041c63710560e9c0d98dd70ce90146372870f0af900ce208848f0d2e11f2016c3a7215618da015c1b3025606cc0d78051013e00ac09880e1020200cc0164051802a04c401580e501c204041da82b5035e01441aa83710106101441d885b005e1fdc06a81d5243a26ca028c0e10262140c1f9863b098e044c37781ab0cd6021c6f687c08057038401580b50a7500ae16e813101c212fc0d78169002a11f4028883b03c2042c158802a82d303840808565026212fc2b18015056a132423e4131835e03840808a3d0262005415a81a9013e05a42d584110a76159423e85630b0a15ac4a587f50ffe240424786971c221e2c280850f142505a615a81010106014e082876d0fee216c4448169056e014a0d4c1311265069e28d879b0a75043e08786470e9d06968b9819f9ba24b7206ac54b03aa19fa052c0d50149020e041852c81230244301419b99de02f45be41298f4a1e5c5f0812919d106561d8869283274184835850520e106463cb825c831b0f9c3cb90b504b9062e0c88829048506061798b8082eb16f431c838e82e7268c5cc40418fce01040d3414d82d605345ee865306520a320b8c0e508fa0ac425f4169856e19ba095c12b0a660382095ce7f038100160028008821707541588824801703840b484ff021619fc2178519025619c400584090d020fb453e82390a9504ae0b484ff07d6) (ReplayFast.packedGroup 6 0xd5402782ef0df6025c2bc929f018223cc9ab8025013e037c028814104e209040718273075a11841519307002e03543cd812081ab03545ce81691a85035609281a48183133404388470c763b9c977813901a64d5c019810102d613340438ee70c3a18ec04b929f0af2394c37d884705de38a4327804f016a0d5434492ef004e034c036809f01be01440a08241004a09cc1d680fd07a603044bb8b80818304f40b54097899a033a043d25b0e02021c04b8101006638a40b5864f272d025e036925b0c760ffc3b2871d06fd021e04b8087004e014626680d30c76040403680331dce03542438689013e0d540a0814f00a205ac47981211a86348c5d48123294e15a4060880302de329a090c16d02421c7c2b48d14824305b40908e730e3e03044018d15193205be3fb816f12e905b65c48b9b28824fc448282c900e21fdc5b0815712e901460a78141099a121c1aa806d0c76035404f8ee70d1200cc06980510f3604f62b5813d16f251049f88905059201c43fb8b5502ae218a09ec3e10242163438f80c1299e05bc63b4051829e0504266806d0c76035404f803301a615ac0288cfb1702048c2c383df0182533c0b78c7e80a323cc09e814f02821334243806d0c76035404f8ee701a601445ce8125018201c45b188a707961fbc78b88e3253d053e26684870c764bbc7738e290066034c036830124b600ac30f90c080a301b431d80d5013e048406084cd01a6053c64d805102d304840a8c16f299d053e036863b01aa027c09083b71c52193c26680d30b0e529ca67880301fa23e40b4877882831334036863b01aa027c77386891c52193c01980d30202053c0a88567028232d45b988f302da33440918587299a533c638816f81fa05520b6c4cd006d0506069879b16ca0f9c2c6816d23662404531819d12360504656416d87861fd447b88630ef203f40b4c70101c10546069816b16e23374479856902a21fd44ba89b301fa31bc0aac071114d05462c691b31202298c0ce891b0282333a043c4cd010e00dc06f414f995232fc3cd8cbc81bf04047148ee701be478493c87530bea496a043c097010e153c2669246828f14c48ed92ce828b18ec2668e031dcd00e62f5880d0071050608c872701a104de8c591850a0e419209ac7a7199a04845cc403d807a03da08ec11d0daa1b3c09a411d826e047201ec03d0246007209fc07f00c104f60c7866d1be104ee4f5816a826f063c36486d1228104d636d9150823b063c8a186d7231d046e03f80d68137026c93e40bf817e046c08e8926817f07143df87b9102e1f840fb8121017d04cea42819b043504c661b82bd176904b61ed879b2922301a095c12b0f4a1e7c69b412b82d61e5c67941278f72204c0fb4113851a044608987a5103d043e25d92a70a5503962fc85ae800b03940024025804a0012083c1550009040e0a3800481e7360400240f1a5fe001203cc0790009039e8f6800481c31eb400240d79292001206ac1990009034e0c4800481a305ec00240cfa5860012065c831000903261138004818f4e2400240c592a2001205ec291000902de11880048163498400240af892e001204dc27f00090266999800481273704002407b80f60012045d4df0009021e4698004810747c4002407f8b1e0012038c56d000901b60dd800480d716440024067897a0012030c5a90009014e2b78004807f00fc07340518b1a162c695404380861afa01fc005037e1ad4069803d9316025201bcf27000900ce0df8004805b00142b68a18805737140024027836a001200fc06d260d00760c5818080370aa403982a6802b27b4002400f81ba0862005c0a32079001600280e08013002c017800925cd002e76a8229006d002610582231da5001600a800500160dec186400580120014076899f001d005600480508017002400280668013002c00483ef14fa27d426681a3078e143418d81cb004248cc76d83a3039e28ca004c6b50016034400483c30ed20fbc53e801513ea001410081b901da052c1258787012a172c00d859d0cea160404381db020a08dc1b9401b869e006c41585410ab6007c314401ba16a470c1f1863680173b9c0dc80050d6a0054344801d0016006c004824b004e0d541bc80830d5200b401585d30a82375c346402b802a1614015859d216a18a2015c1ef005500b600a84070a36193485a402b9e825102013c01d0036009c89a83c514fa0e6c31d871d02d9009e002801b2332133401383c708160e740e780330ddd009e0dc801d0016006c00291990d1200ac3e0401b83720074005800512de0dd45108a6107d24f941ba80270e8628840dc88b300d60d1c00b801a804f0e4c251872506950076002801d07d24f941ba87450726128c1a58145116500763448e290c861b74013801d06f201c2013ce290c86035c013913506f229f434280df0bf239d2013c1b9013e38a4344802d25aa009a019c8b527760862016ce2906021b743ae86b500120f0c2b58e290372027c32787010ef223dc47e91b30f92014a015cfa5004d00760dc80051076007401386710a96032433f4027800a009c043838d09d2375c2ad4027804e20ac31488510055009e00a80c903aa00b433a40059c52133435a864f004e00240878005037229541e1856b0066002c01e803f020a52f438090b6807f00cc01384cd021e0014327804f01ae)))) (q (q (ReplayFast.packedGroup 6 0xd4036809f031e002c032910721ca40dc51685070145019602f818f0c2602fc8219067093e0192060c18f05022624005828a815f0c5c02f818f01ba009c042806d02923cdc19b833d01d602bc06080c9017a0a0414580070d5d0326309860f221d03068f387b90b624b3a05ec81310e607dc21d91070a0a443a051c0070146349a05bc18f01a61d6401540b1806e26ba056c45b08c201c479082c52745029e23a84ba81470b0c675408387ae0054023407fa5fa034486240678c3e47dc076844c809301b401f809f009e1bb2004c0490011013e08d8463003e116201dc0d323f9005636c83d6801b063c0068007007e063c0388027006e0d5401980d300c215e40ba8015003a00f41b4836702d6013c281800900b2229ca8480fd022a043400594cf171a464401d4059832231fa00ac18f01a6001c01f807106aa1c54925934b13d61d9c278809925aa115400a80a2809f0d841b48109009d008e20e8022802b087418e400980b2002400a4059831e0024002842508b1013e1b48361196100ee15583f11665003e08f820f21c100262128009017a020a004c0e3001e0024033846309161bba007c00f015a002401980e300ce014c231803b084e120c0368027014e00fc02790c522e602c406d813302620aac30f81df260e36cc0cf82a102690026007800900f2035a004c447089e019c00480518eb6022a027c07f26fa10fc1778600801f013c27680ad009e13b4213806700a210f4220800e80a3014c0108a251135003e02780b7001e47e4008875c809f02dc007806700b216f421e8f1700a2193c3e7804f010615542348463030623ac1e793bb004e0b4407d8f3f066e052a028c06700a101660338059016e00842fc805180a21bd202cc05300b102de03380530c32111c2f9802100b3119c8d487cf01cd003e0338059001e373c05b80bd8a9e035a05dc3d722290166276897908c5003e03380ad00b2032451284570c4e003c15540b780ce041c22480b6816b44fc58491468163202c8b98dd10db21dca028c0e308c50116003828d00da027c0c782dd018e01446708ce9020a298c2c3812307ce533c40494cd19ce24242af924b0e2a034c66f8043013213c4345920f008a111c48d872703250146003828d00da027c0588051012a1e7c16089eb17d902c600389cb0519025e63e800704ba01c405894ea812b00cc048c007018e044a043c0fd020a097406988a680a30d940ca40498b9247da023c0470d861b548a94047a2821af48a2402d99e62f8468285e119d1002e0059259249601b404f800b006618ec0638113005a19540a6879b0f3e0da4048402d818e18ec0198113031e009c00e806d013e002c92c8047010e05ac028916f0eb200b402493d480a3031c31d818f0066009c00e8113010e034c036809f012a014408c803d005a05740798759089e3bca04ac1590091021e1ec808701221e7c16181a1181502460968d4a810f1e943cd94911811012607e8033031e009c00e80d302d601242c6815503190146063863b0066044c028863b018e01ce0198027003a0f644ba925f270e06742c5812b1a690146013801d00a205aa023c63b018e00cc013801d00da027c005925906d205ac023816502be014643187f523664e1c024c1291a09011e8a5821d0452433c7828f02805b0464068803c804b11942c584a1125e222a005c615017a045c0388025001611540449079005a35b2005c18f006e063c30a80bd022e0094023845b085a01c4019863b018e01b404f800b09ea229c3ad87551032288c07b8ecf0da209741b38049043e3bd477585051ddd012684f90a70a0a426a005c63b0c2a031c038818f00c2154c357806d013e02f408b8025008e116c31c82ef0d1213bc00587fd17ca42c478b87608017063c22d806d004e00cc31d80c701324e8c0058759007a00cc31d80c701ee029418a821f1d823ae42828ebc8017063c036876100260c74393803d003a03dc767800b010e1b3c10e821f1a960a7412e404780e218ec063818f0c2a111c83c84f101e2012418d8833048a04fc02386ae804b063c0694007899a001c006c06b019d001e04b84cd006e0244380802506e238a432780b50202001c006807302d631fc1e1805080e7003400380910eae38a42fa8701004a0dc41aa864f1dce009c1da807316c6326c04a94a70ad62002039c3b51c52193c0138101017601445d4858707b201ca05dcd4300a315ac085400d800e38a404885f50e0200941b883551dce193c266863b25de009c05a810100a20ed43cd83db012a02ec006814301dd00361da82b7001a22bc42d85690fee033c7308d14817700940138ee706aa0dc471480910bea001c08080b50c9e1c0402883b50f3602541ed8757099a161403980bb169e0adc00688af10b615a43fb80cf1cc22e22039c1051dce009431d84cd0246533495b855f00fa01842308079028a01cc236829a812b040464c8b610d26140c15b8177183501460b5856b07861de447b88fd23661f244a58c7714c62d52003c02506e202d4080806d013e0254499883b01820144003874881831e6c57381531581024601284cd0c764bbc92d8745012102d61ba80979c52495c2fa8102810f0f9c1c48a6280a32b6c0ea8ab4804b133401b84cd01a618ec080806d010e211c71480271dce4bbc05a864f02961a2430e8e530272) (q (ReplayFast.packedGroup 6 0x3e239800e80334afc03f4015831e038c0008449000a1b5400a80190016113c024802700da08547a682211e5a015478c815911ba3c8c0188f508073001c0334019842a3d1a00ac00b000a063c000844f0892012406e802700da005400c8fd104423e8c91a8055007200c43ae4019800a005436a80010892085402088cb0032214c05390fc8083000422490f90016001436a818f089e0124013806d044241dc91a805522023fec2ee81590c5a40d43028031220500660008449000a005410a800b0daa022446488cb24da214c11084b920ee127491a85f921b643fc880845705ba177437887068017001436a80010892038c036800d0016010400c8015042a43c2020c0bb1ea5006610a8f44801700140008449010a01ec0c780dd01c60224036800d00f223843ee80d700c20fc42a381eb0cbe02541e7804116b20b5400c822121320054798400580021124042807b031e038c044806d001a001488c8f6900ae01e431380d700c207ac11080950006039423b40058002063c002807f000a063c000844f089201240059107206e05647fe805991560156184808a801700140c780010892002c3ab808a8017038c10a818f224e44fc05a8f590bbe00d40a34005800211240c780dd01c6009c03680b100d200140188055038a182402e800b224e44fc7ac90050bbe41ec01a808d10ce051c3d984fd01d6149a02ac18f21ee43947fe910f0dae2372018c5212589002e0c786d7042a43dc2da8ffc800b063c7e082151f6d00060c780dd01a601b4006800508b200040058fc11fb201547e5400b8002063c002845901a601b4006800b22ca00c40028001031e002c036800d22ca01640348dfa80b30014000818f001601b40069165230a04dc02c875d25fa37ea02cc05f23161d5c8ca860f030d002e000818f000a1164069806d001a002c8b18055227d002e000818f000a1164069806d001a002c899916100ab0884018c003284248d4070400b831e00dc02f800b0002063c02a8057006201642838ab1042a40da02cc607030d00c6303805f011a063c013808500da02c40a4814b01d60c5c19e8059228e43948028505038a00c44fd40598c0e017c04686d7042a3ff488780310a0a10ec2dc88730c5a16c43dc405780da00340c79119042a43ca02ac005031e01540348fa70ec9015602f8001031e001422c80dd010a01ec019806d001a015488c80d90a0e028c24f91690442188444a800280ab181c000818f25fa015c0c3400b8002063c0028459010a01ec0718089006601b40068f691ee63d6410a8f4b25fa01a4068812f0146088424f80031f0217fc31085ae8003001406e80e3001600047ba8f8300b23c42000c18f01c60374002800b08421164042807b004e00cc0328f13006e3c34785806d013e02140c7805509323c5400082151e110006310889504420002032c06d031e038c002800b0842027c22c800d00ca3ddc7ab8f67042a3d2497e80691e52056478f84ef0eb90196036818f01c600140058421013e009c019849b00b23d7401b805480b31b5438b400b831e001422c8425000a037400580590daa1b6c89b849b1f850166028805913d6001c02d828c80b30144005800700da027c0c7802701a600cc006807d00e20184035803d003a01c40c7858b00ca05ac74b829d02ae0162032c07107b2021c95b405b814206f2028c18f006d002e0c78037031e001c036809f000a11640138033001a01f400586db014633bc5c885870246100495b802b80e2021a005c00700da027c0c780270066003402d811d008e17dc321804311da024c3554005831e03740448033000a00ac028806508e602440f585ef13d6002c09f81e70002043c29586c30db621ac89d8fc710a61e0a032c02b000a063c06e80e3004e00cc03b803700c901de03b8f0d0932002c78a4077893612740058f7880cb01b404f800d00aa016c361800b1ec1016e0038cef17220b9c6934055800e1b6c0518cef17220a34a538569295d0146015800508aa0374028806d001a455c7e4911500be01dc005915e80a311540c7805080733e3c0ac8f96805701b4002809f08aa063c06e80e3004e0214006802b22ee45d47e791271ede456402f808d016e00e4809803102b241740a4814b1e6e0cf4075831721ee03240e282890f7202f201cc455031e449c06e8fcf22ee001401380330162417428380a3093e002c8bd402b831e038c036800d00563da405b80dd1e1e3d647b98005006600e409780a3093e002c7c04039831e115401380b8805711540c780d301e201b4006818f01ba00e47e58fd7006a00ac0138f210162000402a85eb028d00e60448035005601b4002809f031e03740138085001a023406080652266460c8b080af20be016c0ac90151e4200040e185eb04ae4b3c01c886705ba0c1c3d940af80da063c0a4814b1e6e0cf40758317220a461c0e2805d0c22049a015c18f01a601b400684fd005602dc8b1875522d6179c0a34065831e1154002806d004e00cc006806522c602bc05cc0b101a603c2057c18f2232414c28380a3093e002c8b44065831e009c019806d00ca052c1bf80072696031c3ac805701ed0196042818f01ba0014060808d006a01ec0198317015e0194458898925fa0cd400080570386002c02f818f01720f3c07587b90fc221cc061843b093e183c8cd4065811a) (ReplayFast.packedGroup 5 0x63c000813f0076005c992400585820ecc036800d0d25000e002800300da063c00080108007063c001800108c1000e0008009000a002c036818f08b617c4007808f1d76012c79080630006070c07a80d300263b5c3ad861b0eb23bf477f86ff0bd2183c43286f3004221e431e85ba8027063c1048ee0801f00640c7800f08b500460068eec801f0cdc0c780691c2a4e8c0268f21002213b4070855901f2005417d80ab01d100160048013000a01f40c7846101a6003c0348e15031e02b2007c07d031e410c0478f21001d00660c7802700da00dc0a5401584d63622009c00900fa063c22d800500fa01b40c7821100263e9c03a80270136005472d9119019a08b40268df522c900560c7822902c24012009c18f208608a4829400580fa063c08c800500260022002c06d002a001408c807d031e230a00ac18f043e000c08c807d00da1184790808f0009002e0c780011dee0024005905f02ba460a007c21f0005002e0c7800f202a000477b800b0012364c8c1816722c201a417f8e14801f063c00480011dee058c8c1400b831e00040748009004e063c0008ef700da460c0b3815d02c6458482f901500de481419e809a801301b4002c007007d0006036800d031e022407180dd0002113c2248005001202047b5916522b63f342398035021e12ec850888f23ce1f6c92a85db0f69002600280010892113c042818f01c600cc007800b002a1bb4023828d0236002200ac449089e007a007c18f01c603740008019000a1124227800f1efa3dc47a78f130db60a24017804f002a1bbc0148f84805f3c4c0c78f7d0dda3e1c15588de802b021401c8000801f063c04280dd000200640028449089e005436d802f1fa643ec046805d051200c40078475093a45f401c917e80630014000844f0892063c06e8fd3006612dc24e917f003f013c00f80cb012100be00a86db08e600d425d87e5111d00560c780dd00020064002844f08920124013917923163f648848035011a071402e801520ca02c480c802f259e219c07f87b2805f17ac2f38003246a464a00ac18f02b2016480c400f8db611cc25c8fd321f62234046805d05121f7c061400b831e45047ae8473225500160c7808501c60374000800b0032005422480050daa009c2278049001e00bc1eb8031009e44a48018159207e11b403081eb012a11d401c912c8063063c3768056805f01b47aa839f1e3600c446e8f62801f063c07180dd0002002c00c8015000a11242278055005e003c37680570106010202bc2ab21c23efc474912e801f063c07180010016006400a844900aa00bc002844f009e007c09f81eb012a003c020c20f1e85))) (q (ReplayFast.packedGroup 4 0x114639934b0221000e002800b018e00340368009013e000409184fd0066192423284ad000610cc86284850166003c0168c3b04820aac00d868907a60092007c4ad000610cc00083e70d160092006c00100da002404f803319be33cc2b483e70f2e53340b5934b18e9002e06380050066063c005803719ed002e0c78037001200cc6708ceb19f617843cb813b17b10016028806d001a031c005800107b201b4004809f0066009c0c787a50f3e034c00280f7022200f42b48073299a03f40aa8096800b00041ec800913d64d2c0028d170ef62ffa002c00107b201b4004809f000a2fb454a8bc680170144036800b00120a34000809f031e031c6a094a710061fdc01589748017063c01b8009051a15a400083d900da027c00594cd04ba4d2c3c3806d0012027c019818f02b6033a005c78700120a34019818f00e203dc92580d313d61c54693864f01c213c402d846501fa008a000c00b004e001c0368009031e003c049924b01964d2c0628715008605cc04c854d00020384907801723ee000c230800d00221b6c0548759014900460078009004e001c9a589eb00160a3459f809d04b9003e01380070066031c00e400b8066009c0038b7d00122dd4038818f00c22ddc03585e1003a27ac59c40098012063c212871d01150026212805300da) (q (ReplayFast.packedGroup 1 0x48c2c380c700060a346778d050ad211943b583e714c65334401825d0fee21344d884d117ba27ac0a8816a8007031c0048001001613f400280330006) (ReplayFast.packedGroup 0 0x1c000806d0012027c01980050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41125 : (runProg 6 (evenMask 217) (s41125,get4 s41125 0) p41125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h42 h64 h72 h80 h88 h100 h103 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u108 := (R u124 (R u106 (R u100 Z2282 100) 106) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41125 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z7227 u88 88),(R u1 Z4 1)⟩,⟨(R Z984 u84 84),Z4507,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u64 Z1615 64),Z5499,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2575,Z6382,Z2575,Z2575⟩⟩,⟨⟨(R u20 Z155 20),Z3675,Z7497,(R u20 Z155 20)⟩,⟨Z1148,Z4707,Z1148,Z1148⟩,⟨Z1956,Z5619,Z1956,Z1956⟩,⟨Z2783,Z6608,Z2783,Z2783⟩⟩,⟨⟨Z462,Z3880,Z7594,Z462⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨Z2192,Z5746,Z2192,Z2192⟩,⟨Z2946,(R Z6863 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z605,Z4326,Z7761,Z605⟩,⟨(R u29 Z1469 29),Z5267,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),Z6024,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3207 u128 128),Z7012,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,Z7309,(R u65 Z31 65)⟩,⟨(R u20 Z1002 20),Z4540,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1735 u36 36),Z5523,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2614 113),(R Z6424 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3726,Z7516,(R u14 Z267 14)⟩,⟨Z1187,Z4928,Z1187,Z1187⟩,⟨Z1998,Z5646,Z1998,Z1998⟩,⟨Z2818,Z6735,Z2818,Z2818⟩⟩,⟨⟨Z518,Z4074,(R Z7639 u88 88),Z518⟩,⟨Z1375,Z5043,Z1375,Z1375⟩,⟨Z2235,Z5813,Z2235,Z2235⟩,⟨Z2990,Z6918,Z2990,Z2990⟩⟩,⟨⟨(R Z750 u13 13),Z4366,Z7835,(R Z750 u13 13)⟩,⟨(R u93 Z1492 93),Z5305,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u64 Z2452 64),Z6082,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R u64 Z3274 64),Z7084,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R Z7334 u88 88),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),Z4614,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1801 100),Z5554,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2694 49),(R (R Z6466 u88 88) u108 108),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3765,(R Z7539 u108 108),(R Z322 u8 8)⟩,⟨Z1216,Z4964,Z1216,Z1216⟩,⟨(R u100 (R u72 Z2069 72) 100),(R Z5681 u103 103),(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨Z2847,Z6777,Z2847,Z2847⟩⟩,⟨⟨Z556,Z4113,(R Z7661 u88 88),Z556⟩,⟨Z1401,Z5220,Z1401,Z1401⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5859,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u124 Z3033 124),Z6957,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4414,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u29 Z1509 29),Z5438,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3326,(R Z7110 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,Z7366,(R u1 Z102 1)⟩,⟨Z1117,Z4679,Z1117,Z1117⟩,⟨(R (R u100 Z1869 100) u108 108),Z5583,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2764,Z6510,Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3843,(R Z7568 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1310,Z4985,Z1310,Z1310⟩,⟨(R u109 Z2128 109),Z5719,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2872,(R Z6821 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z579,(R Z4224 u103 103),Z7697,Z579⟩,⟨(R u20 Z1421 20),Z5245,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2331 45),Z5986,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6978 u88 88),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z929,Z4463,Z929,Z929⟩,⟨(R u29 Z1566 29),Z5463,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),Z6350,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3384,(R Z7176 u88 88),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R Z7234 u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z990 20),Z4519,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u80 Z1644 80),Z5505,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2579 49),Z6394,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3684,(R Z7503 u88 88),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1154,Z4716,Z1154,Z1154⟩,⟨Z1967,Z5624,Z1967,Z1967⟩,⟨Z2787,Z6654,Z2787,Z2787⟩⟩,⟨⟨Z488,Z3885,Z7606,Z488⟩,⟨Z1353,(R Z5021 u103 103),Z1353,Z1353⟩,⟨Z2199,(R Z5791 u103 103),Z2199,Z2199⟩,⟨(R u124 Z2973 124),Z6888,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4336,Z7789,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1476 29),Z5283,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2396 45),Z6046,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3216 64),Z7029,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,(R Z7313 u108 108),(R u1 Z36 1)⟩,⟨(R u20 Z1006 20),Z4550,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u100 Z1751 100),Z5528,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2626,Z6432,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z285 72),Z3732,Z7522,(R u72 Z285 72)⟩,⟨(R Z1196 u88 88),Z4933,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2030,Z5654,Z2030,Z2030⟩,⟨Z2831,(R Z6752 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z529,Z4087,(R (R Z7645 u88 88) u108 108),Z529⟩,⟨Z1382,Z5049,Z1382,Z1382⟩,⟨(R Z2239 u108 108),(R Z5826 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3015,Z6923,Z3015,Z3015⟩⟩,⟨⟨(R u80 Z758 80),Z4375,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1497 93),Z5312,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6116,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3284 64),(R Z7088 u108 108),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R Z7338 u88 88),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R Z4626 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1848 100),(R Z5561 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2719 113),(R Z6474 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3794,Z7543,(R u72 Z328 72)⟩,⟨(R u29 Z1255 29),Z4968,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u100 Z2073 100),(R Z5686 u103 103),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u64 Z2851 64),Z6798,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z560,Z4118,(R (R Z7667 u88 88) u108 108),Z560⟩,⟨Z1407,Z5224,Z1407,Z1407⟩,⟨(R u109 Z2316 109),Z5868,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,Z6962,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4426,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),Z5443,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),Z6191,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3337,Z7118,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7375,(R u65 Z116 65)⟩,⟨Z1121,Z4688,Z1121,Z1121⟩,⟨(R u109 Z1906 109),(R Z5590 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6534,Z2771,Z2771⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3854,(R Z7572 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1323,Z4990,Z1323,Z1323⟩,⟨(R u106 Z2179 106),Z5724,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2889 u88 88),(R Z6826 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z586 u16 16),Z4235,Z7708,(R Z586 u16 16)⟩,⟨(R u20 Z1430 20),(R Z5250 u103 103),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5996,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6984,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z933 u84 84),Z4470,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1580 93),Z5477,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R Z6356 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3403,(R Z7181 u108 108),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7246,(R u65 Z22 65)⟩,⟨(R u20 Z994 20),Z4531,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6404 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,(R Z7507 u88 88),(R u65 Z226 65)⟩,⟨Z1161,Z4730,Z1161,Z1161⟩,⟨Z1973,(R Z5630 u103 103),Z1973,Z1973⟩,⟨Z2801,Z6666,Z2801,Z2801⟩⟩,⟨⟨(R u106 Z500 106),Z3889,(R Z7612 u108 108),(R u106 Z500 106)⟩,⟨Z1357,Z5027,Z1357,Z1357⟩,⟨Z2209,Z5802,Z2209,Z2209⟩,⟨Z2979,(R Z6894 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4348,Z7804,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1484 93),(R Z5288 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R Z6054 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3260 u128 128),Z7054,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,(R Z7320 u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z1011 20),(R Z4592 u103 103),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u106 Z1756 106),(R Z5534 u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u100 Z2660 100),(R Z6450 u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R Z298 u78 78),Z3738,Z7529,(R Z298 u78 78)⟩,⟨(R u20 Z1202 20),Z4953,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2044,Z5659,Z2044,Z2044⟩,⟨(R Z2838 u103 103),Z6765,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z538,Z4099,(R Z7649 u88 88),Z538⟩,⟨Z1386,Z5056,Z1386,Z1386⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R Z5831 u103 103),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R Z3023 u60 60),Z6948,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z809 80),Z4388,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u29 Z1501 29),Z5425,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2494 49),Z6130,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 (R Z3289 u60 60) 64),Z7093,(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3594,Z7344,Z88⟩,⟨Z1098,(R Z4632 u103 103),Z1098,Z1098⟩,⟨(R u100 Z1856 100),Z5572,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2748,(R Z6482 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z334 72),Z3810,(R Z7548 u108 108),(R u72 Z334 72)⟩,⟨(R u93 Z1286 93),Z4974,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z5697,Z2083,Z2083⟩,⟨(R u64 Z2855 64),Z6803,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z564,Z4196,(R Z7673 u88 88),Z564⟩,⟨Z1411,Z5234,Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z5962,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z6969,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4446,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1552 u78 78),Z5452,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2516 113),Z6214,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R Z7130 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,Z7393,(R u65 Z126 65)⟩,⟨Z1140,Z4694,Z1140,Z1140⟩,⟨Z1936,Z5597,Z1936,Z1936⟩,⟨Z2775,Z6550,Z2775,Z2775⟩⟩,⟨⟨(R Z429 u13 13),Z3861,Z7578,(R Z429 u13 13)⟩,⟨Z1330,Z4996,Z1330,Z1330⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5730 u103 103),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2893,Z6833,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z592 80),Z4246,Z7718,(R u80 Z592 80)⟩,⟨(R u124 Z1443 124),Z5256,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2358 109),Z6006,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6995,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z942 20),Z4490,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u93 Z1590 93),(R Z5483 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z6366,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3433,Z7206,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z7266,(R u65 Z26 65)⟩,⟨(R u20 Z998 20),Z4535,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5517,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),Z6414,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3718,Z7512,(R u14 Z255 14)⟩,⟨Z1171,Z4923,Z1171,Z1171⟩,⟨Z1983,Z5641,Z1983,Z1983⟩,⟨Z2809,Z6684,Z2809,Z2809⟩⟩,⟨⟨Z512,Z4063,(R Z7635 u88 88),Z512⟩,⟨Z1362,(R Z5032 u103 103),Z1362,Z1362⟩,⟨Z2214,Z5807,Z2214,Z2214⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6904,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4354,Z7810,(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1488 93),Z5299,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),Z6066,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3267 64),Z7060,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R Z7325 u108 108),(R u1 Z45 1)⟩,⟨(R u29 Z1050 29),Z4604,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1788 u36 36),Z5540,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u124 (R u100 Z2668 100) 124),(R Z6458 u88 88),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z317,Z3759,Z7534,Z317⟩,⟨(R u20 Z1208 20),(R Z4958 u103 103),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R Z2055 u8 8) u36 36),Z5675,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2843,Z6770,Z2843,Z2843⟩⟩,⟨⟨Z550,Z4104,(R Z7655 u88 88),Z550⟩,⟨Z1394,Z5211,Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z5853,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3029 124),(R Z6952 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4403,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u29 Z1505 29),Z5431,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2503 49),Z6154,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3320,Z7101,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z7348,(R u1 Z92 1)⟩,⟨Z1108,Z4674,Z1108,Z1108⟩,⟨(R (R u100 Z1865 100) u108 108),Z5577,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2754,Z6498,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z380 72),Z3821,Z7555,(R u72 Z380 72)⟩,⟨(R u93 Z1299 93),Z4979,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5703,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2859,(R Z6811 u108 108),Z2859,Z2859⟩⟩,⟨⟨Z569,Z4210,Z7689,Z569⟩,⟨(R u20 Z1415 20),(R Z5239 u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2324 109),Z5978,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3087 124),(R Z6974 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z900,Z4452,Z900,Z900⟩,⟨(R u29 Z1556 29),Z5458,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),Z6252,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,Z7146,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7492,(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),Z4702,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1945,Z5603,Z1945,Z1945⟩,⟨Z2779,Z6580,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R Z7590 u108 108),(R u65 Z447 65)⟩,⟨Z1341,Z5001,Z1341,Z1341⟩,⟨(R u106 Z2187 106),Z5741,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2927 113),(R Z6856 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z597 80),Z4314,Z7742,(R u80 Z597 80)⟩,⟨(R u124 Z1452 124),Z5262,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2382,Z6014,Z2382,Z2382⟩,⟨Z3183,Z7005,Z3183,Z3183⟩⟩,⟨⟨Z979,Z4496,Z979,Z979⟩,⟨(R u93 Z1594 93),Z5494,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),Z6372,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3454,Z7216,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R Z7228 u88 88),(R u1 Z5 1)⟩,⟨(R Z985 u84 84),Z4510,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u64 Z1624 64),Z5501,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2576 49),Z6384,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3679,Z7498,(R (R Z163 u8 8) u36 36)⟩,⟨Z1149,Z4708,Z1149,Z1149⟩,⟨Z1957,Z5620,Z1957,Z1957⟩,⟨Z2784,Z6610,Z2784,Z2784⟩⟩,⟨⟨(R u14 Z465 14),Z3881,Z7595,(R u14 Z465 14)⟩,⟨Z1349,Z5008,Z1349,Z1349⟩,⟨Z2193,Z5748,Z2193,Z2193⟩,⟨Z2953,(R Z6864 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z608 80),Z4327,(R Z7769 u108 108),(R u80 Z608 80)⟩,⟨(R u29 Z1470 29),Z5279,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2393 45),Z6030,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3208 u128 128),(R Z7016 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7310,(R u65 Z32 65)⟩,⟨(R u20 Z1003 20),Z4546,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5524 u103 103),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2615 113),Z6426,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3727,Z7517,(R Z270 u8 8)⟩,⟨Z1192,(R Z4929 u103 103),Z1192,Z1192⟩,⟨Z1999,Z5648,Z1999,Z1999⟩,⟨Z2820,Z6742,Z2820,Z2820⟩⟩,⟨⟨Z519,Z4075,(R Z7640 u88 88),Z519⟩,⟨Z1376,Z5045,Z1376,Z1376⟩,⟨(R Z2236 u108 108),Z5816,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z2991 106),Z6919,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 Z755 80),Z4367,Z7844,(R u80 Z755 80)⟩,⟨(R u93 Z1493 93),Z5306,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),Z6084,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3278 64),Z7085,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7335 u88 88),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),Z4615,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),Z5555,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z6468 u88 88) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3767,Z7540,(R Z323 u8 8)⟩,⟨(R u20 Z1219 20),Z4965,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2070,(R Z5682 u103 103),Z2070,Z2070⟩,⟨(R u64 Z2848 64),Z6793,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z557,Z4114,(R Z7662 u88 88),Z557⟩,⟨Z1402,Z5221,Z1402,Z1402⟩,⟨(R u109 Z2313 109),Z5862,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3034 124),(R Z6959 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4415,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5439,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2509 113),(R Z6186 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3328,(R Z7112 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R Z7370 u108 108),(R u1 Z103 1)⟩,⟨Z1118,Z4680,Z1118,Z1118⟩,⟨(R (R u100 Z1870 100) u108 108),Z5586,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2768,Z6512,Z2768,Z2768⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3848,(R Z7569 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1316,Z4986,Z1316,Z1316⟩,⟨(R u106 Z2170 106),Z5720,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2878,(R (R Z6822 u88 88) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z580,Z4230,(R Z7705 u108 108),Z580⟩,⟨(R u20 Z1424 20),Z5246,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2332 45),Z5988,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6980 u88 88),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4464,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5473 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z6351,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,Z7177,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z7239,(R u65 Z19 65)⟩,⟨(R u20 Z991 20),(R Z4522 u103 103),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5508,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2586 49),Z6396,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3688,(R Z7504 u88 88),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1155,Z4718,Z1155,Z1155⟩,⟨Z1969,(R Z5626 u103 103),Z1969,Z1969⟩,⟨Z2795,Z6658,Z2795,Z2795⟩⟩,⟨⟨(R u106 Z489 106),Z3886,Z7607,(R u106 Z489 106)⟩,⟨Z1354,Z5023,Z1354,Z1354⟩,⟨Z2203,(R Z5792 u103 103),Z2203,Z2203⟩,⟨(R u124 (R u106 Z2975 106) 124),(R Z6889 u88 88),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4338 u103 103),(R Z7797 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z5284,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2397 45),Z6048,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3237,Z7039,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,Z7314,(R u1 Z37 1)⟩,⟨(R u20 Z1007 20),Z4551,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5530,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2628,Z6434,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z286 72),Z3733,Z7523,(R u72 Z286 72)⟩,⟨(R Z1197 u88 88),Z4935,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,(R Z5655 u103 103),Z2032,Z2032⟩,⟨(R Z2834 u103 103),Z6753,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z531,(R Z4091 u103 103),(R Z7646 u88 88),Z531⟩,⟨Z1383,Z5050,Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R Z5827 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,Z6924,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z760 80),Z4378,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1498 93),Z5420,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),Z6118,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R Z3285 u60 60) 64),Z7089,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z7339 u88 88),(R u65 Z70 65)⟩,⟨Z1091,(R Z4627 u103 103),Z1091,Z1091⟩,⟨(R u100 Z1850 100),(R Z5562 u103 103),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2720 113),(R Z6476 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3795,Z7544,(R u72 Z329 72)⟩,⟨(R u29 Z1260 29),Z4970,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u100 (R u72 Z2074 72) 100),Z5693,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨Z2852,(R Z6799 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z561,Z4119,(R (R Z7668 u88 88) u108 108),Z561⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨(R u109 Z2317 109),Z5871,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,Z6963,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4427,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5448,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),Z6192,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3339,Z7120,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R Z7379 u108 108),(R u65 Z117 65)⟩,⟨Z1127,Z4690,Z1127,Z1127⟩,⟨(R u109 Z1917 109),Z5593,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2772,Z6535,Z2772,Z2772⟩⟩,⟨⟨Z406,Z3855,(R Z7573 u88 88),Z406⟩,⟨Z1327,Z4991,Z1327,Z1327⟩,⟨(R u106 Z2180 106),(R Z5726 u103 103),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6830,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4236,Z7709,(R Z588 u16 16)⟩,⟨(R Z1436 u60 60),Z5252,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5998,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6986,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z934,Z4471,Z934,Z934⟩,⟨(R u93 Z1581 93),Z5479,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6358,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3422,Z7202,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,Z7249,(R u65 Z23 65)⟩,⟨(R u20 Z995 20),Z4532,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5513 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z6406,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3696,(R Z7508 u88 88),(R u65 Z227 65)⟩,⟨Z1167,Z4731,Z1167,Z1167⟩,⟨Z1974,(R Z5631 u103 103),Z1974,Z1974⟩,⟨Z2802,Z6668,Z2802,Z2802⟩⟩,⟨⟨(R u106 Z501 106),Z4054,Z7625,(R u106 Z501 106)⟩,⟨Z1358,Z5028,Z1358,Z1358⟩,⟨Z2210,Z5803,Z2210,Z2210⟩,⟨(R u124 Z2983 124),Z6895,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4350,Z7805,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1485 93),(R Z5290 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R Z6056 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3261 u128 128),(R Z7056 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,Z7321,(R u1 Z41 1)⟩,⟨(R u20 Z1014 20),Z4599,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R u124 (R u100 Z2662 100) 124),(R Z6451 u88 88),(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z300,Z3741,Z7531,Z300⟩,⟨Z1203,Z4954,Z1203,Z1203⟩,⟨(R (R Z2052 u8 8) u36 36),Z5661,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R Z2839 u103 103),Z6766,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z542,Z4101,(R Z7652 u88 88),Z542⟩,⟨Z1388,Z5208,Z1388,Z1388⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z5833 u103 103),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R Z3024 u60 60),Z6949,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4392 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),Z6134,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3317,(R Z7095 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,Z7345,(R u1 Z89 1)⟩,⟨Z1101,(R Z4635 u103 103),Z1101,Z1101⟩,⟨(R u100 Z1857 100),Z5573,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2749,(R Z6486 u88 88),Z2749,Z2749⟩⟩,⟨⟨Z340,Z3816,(R Z7550 u108 108),Z340⟩,⟨(R u93 Z1287 93),Z4975,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2096 45),Z5698,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2856,(R Z6806 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z565,Z4199,(R Z7674 u88 88),Z565⟩,⟨Z1412,Z5235,Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z5966,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,(R Z6971 u88 88),Z3051,Z3051⟩⟩,⟨⟨Z883,Z4447,Z883,Z883⟩,⟨Z1553,Z5453,Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6238,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,Z7131,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,(R Z7489 u88 88),(R u65 Z127 65)⟩,⟨Z1141,Z4695,Z1141,Z1141⟩,⟨Z1937,Z5599,Z1937,Z1937⟩,⟨Z2776,Z6554,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z3866,Z7580,(R u65 Z434 65)⟩,⟨Z1333,Z4997,Z1333,Z1333⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5731 u103 103),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u49 Z2895 49),Z6834,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z593,Z4247,Z7725,Z593⟩,⟨Z1445,Z5257,Z1445,Z1445⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6008,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7001,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z943 20),Z4491,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u93 Z1591 93),(R Z5484 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),Z6367,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3434,Z7207,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,Z7285,(R u65 Z27 65)⟩,⟨(R u20 Z999 20),Z4536,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5519,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),Z6415,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3719,Z7513,(R u14 Z256 14)⟩,⟨Z1172,Z4924,Z1172,Z1172⟩,⟨Z1984,Z5642,Z1984,Z1984⟩,⟨Z2810,Z6690,Z2810,Z2810⟩⟩,⟨⟨Z513,Z4066,(R (R Z7636 u88 88) u108 108),Z513⟩,⟨Z1368,(R Z5034 u103 103),Z1368,Z1368⟩,⟨Z2215,Z5809,Z2215,Z2215⟩,⟨(R u124 Z2987 124),(R Z6905 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4355,Z7813,(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z5301,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2433 u103 103),Z6070,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u64 Z3268 64),(R Z7061 u108 108),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,Z7330,(R u65 Z62 65)⟩,⟨(R u29 Z1056 29),Z4606,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1789 u36 36),Z5541,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u124 (R u100 Z2671 100) 124),(R Z6460 u88 88),(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z318,Z3760,Z7535,Z318⟩,⟨Z1210,Z4960,Z1210,Z1210⟩,⟨(R (R Z2056 u8 8) u36 36),Z5676,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2844,Z6771,Z2844,Z2844⟩⟩,⟨⟨Z551,Z4106,(R Z7656 u88 88),Z551⟩,⟨Z1395,Z5216,Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z5855,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3030 124),Z6953,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4404,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5432,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2505 49),Z6156,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3321,Z7103,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,Z7349,(R u1 Z99 1)⟩,⟨Z1111,Z4675,Z1111,Z1111⟩,⟨(R (R u100 Z1866 100) u108 108),Z5579,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2757,Z6502,Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3823,Z7559,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1304,Z4980,Z1304,Z1304⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5704,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u64 Z2860 64),Z6812,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z573,Z4211,Z7691,Z573⟩,⟨Z1416,Z5241,Z1416,Z1416⟩,⟨(R u109 Z2326 109),Z5980,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3093 124),(R (R Z6975 u88 88) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z908,Z4454,Z908,Z908⟩,⟨(R u29 Z1557 29),Z5459,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z6258,Z2522,Z2522⟩,⟨Z3373,Z7148,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z7493,Z139⟩,⟨(R Z1145 u88 88),Z4703,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1946,Z5604,Z1946,Z1946⟩,⟨Z2780,Z6582,Z2780,Z2780⟩⟩,⟨⟨Z455,Z3875,Z7591,Z455⟩,⟨Z1344,Z5003,Z1344,Z1344⟩,⟨(R (R u106 Z2188 106) u108 108),Z5742,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u113 Z2934 113),Z6857,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,Z4316,Z7744,Z599⟩,⟨(R u124 Z1455 124),Z5263,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2383 45),Z6016,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3201,(R Z7009 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z980,Z4498,Z980,Z980⟩,⟨(R u93 Z1595 93),Z5495,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),(R Z6374 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3455,Z7217,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R Z7230 u88 88),(R u1 Z8 1)⟩,⟨(R Z986 u84 84),Z4511,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1627 u16 16),Z5502,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2577 49),Z6386,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3680,(R Z7501 u88 88),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1151,Z4714,Z1151,Z1151⟩,⟨Z1962,Z5621,Z1962,Z1962⟩,⟨Z2785,(R Z6630 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z471 14),Z3882,Z7597,(R u14 Z471 14)⟩,⟨Z1350,Z5010,Z1350,Z1350⟩,⟨Z2197,Z5749,Z2197,Z2197⟩,⟨(R (R Z2967 u42 42) u60 60),Z6876,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R Z615 u108 108),Z4333,Z7770,(R Z615 u108 108)⟩,⟨(R u29 Z1473 29),Z5280,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),Z6034,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,Z7022,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,Z7311,(R u65 Z34 65)⟩,⟨(R u20 Z1004 20),Z4547,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u106 (R u100 Z1749 100) 106),Z5526,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u113 Z2616 113),Z6428,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3729,Z7518,(R u72 Z276 72)⟩,⟨Z1193,Z4931,Z1193,Z1193⟩,⟨Z2001,Z5649,Z2001,Z2001⟩,⟨Z2822,Z6748,Z2822,Z2822⟩⟩,⟨⟨Z522,Z4078,(R Z7641 u88 88),Z522⟩,⟨Z1380,Z5046,Z1380,Z1380⟩,⟨(R Z2237 u108 108),(R Z5823 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z2992 106),(R Z6920 u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 Z756 80),Z4370,Z7846,(R u80 Z756 80)⟩,⟨(R u93 Z1494 93),Z5308,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2470 80),Z6086,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3279 64),Z7086,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R (R Z7336 u88 88) u108 108),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),Z4618,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1845 100),Z5557,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2713 113),(R Z6470 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z324 u8 8),Z3773,Z7541,(R Z324 u8 8)⟩,⟨(R Z1225 u8 8),Z4966,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u72 Z2071 72),(R Z5683 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u64 Z2849 64),(R Z6794 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z558,Z4115,(R Z7663 u88 88),Z558⟩,⟨Z1404,Z5222,Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z5864,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3035 124),Z6960,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4418,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5441,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R Z6188 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3333,(R Z7113 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,Z7371,(R u1 Z104 1)⟩,⟨Z1119,Z4686,Z1119,Z1119⟩,⟨(R u45 Z1873 45),Z5587,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2769,Z6514,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3850,(R Z7570 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1321,Z4987,Z1321,Z1321⟩,⟨(R u106 Z2171 106),Z5721,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2887 u128 128),(R Z6823 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z581,Z4231,Z7706,Z581⟩,⟨Z1425,Z5247,Z1425,Z1425⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5990,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6982,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4466,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1568 29),Z5475,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),Z6352,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3386,Z7179,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7241 u108 108),(R u65 Z20 65)⟩,⟨(R u20 Z992 20),(R Z4523 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5509,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6402 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3689,(R (R Z7505 u88 88) u108 108),(R u1 Z195 1)⟩,⟨Z1158,Z4719,Z1158,Z1158⟩,⟨Z1971,(R Z5627 u103 103),Z1971,Z1971⟩,⟨Z2796,Z6660,Z2796,Z2796⟩⟩,⟨⟨(R u106 Z495 106),Z3887,Z7608,(R u106 Z495 106)⟩,⟨Z1355,Z5024,Z1355,Z1355⟩,⟨Z2204,(R Z5794 u103 103),Z2204,Z2204⟩,⟨(R u124 Z2976 124),Z6892,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4340 u103 103),(R Z7801 u108 108),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1479 29),(R Z5286 u103 103),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2398 45),Z6050,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3258 u128 128),Z7042,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z7316,(R u1 Z38 1)⟩,⟨(R u20 Z1008 20),Z4552,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5531,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6436,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R u72 Z289 72),Z3735,(R Z7524 u108 108),(R u72 Z289 72)⟩,⟨(R Z1198 u88 88),Z4936,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2033,Z5657,Z2033,Z2033⟩,⟨(R Z2836 u103 103),Z6756,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z534,Z4097,(R Z7647 u88 88),Z534⟩,⟨Z1384,Z5052,Z1384,Z1384⟩,⟨Z2241,(R Z5828 u103 103),Z2241,Z2241⟩,⟨(R Z3020 u60 60),Z6946,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z776,Z4379,Z776,Z776⟩,⟨(R u93 Z1499 93),Z5422,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2491 49),(R Z6122 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z7091,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,(R Z7340 u88 88),(R u65 Z71 65)⟩,⟨Z1095,(R Z4628 u103 103),Z1095,Z1095⟩,⟨(R u100 Z1851 100),(R Z5564 u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2731,(R Z6478 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z331 72),Z3797,(R Z7546 u108 108),(R u72 Z331 72)⟩,⟨(R u29 Z1261 29),(R Z4971 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u100 (R u72 Z2075 72) 100),Z5694,(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨Z2853,Z6800,Z2853,Z2853⟩⟩,⟨⟨Z562,Z4194,(R (R Z7670 u88 88) u108 108),Z562⟩,⟨Z1409,Z5231,Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z5954,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,(R Z6964 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4436,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5449,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2514 113),Z6198,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3341,Z7122,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,Z7384,(R u65 Z118 65)⟩,⟨Z1128,Z4691,Z1128,Z1128⟩,⟨(R Z1920 u103 103),Z5594,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2773,Z6538,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),Z3856,(R Z7575 u88 88),(R u1 Z408 1)⟩,⟨Z1328,Z4993,Z1328,Z1328⟩,⟨(R u106 Z2181 106),(R Z5727 u103 103),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6831,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4238,(R Z7712 u108 108),(R Z590 u16 16)⟩,⟨Z1440,Z5253,Z1440,Z1440⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6000,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6987,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,Z4479,Z936,Z936⟩,⟨(R u93 Z1582 93),Z5480,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z6360,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3427,(R Z7203 u88 88),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7257,(R u65 Z24 65)⟩,⟨(R u20 Z996 20),Z4533,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5515,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z6408,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3699,(R Z7509 u88 88),Z244⟩,⟨Z1169,Z4732,Z1169,Z1169⟩,⟨Z1975,Z5638,Z1975,Z1975⟩,⟨Z2805,Z6674,Z2805,Z2805⟩⟩,⟨⟨(R u106 Z505 106),Z4055,(R Z7633 u88 88),(R u106 Z505 106)⟩,⟨Z1359,(R Z5030 u103 103),Z1359,Z1359⟩,⟨Z2211,Z5805,Z2211,Z2211⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6897,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4351,Z7806,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1486 93),(R Z5291 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),Z6058,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3263,Z7057,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,Z7322,(R u1 Z42 1)⟩,⟨Z1042,Z4602,Z1042,Z1042⟩,⟨(R Z1786 u36 36),Z5537,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u124 Z2665 124),(R Z6452 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z314,Z3756,(R Z7532 u108 108),Z314⟩,⟨Z1205,Z4955,Z1205,Z1205⟩,⟨(R (R Z2053 u8 8) u36 36),Z5662,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2840,(R Z6767 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z547,Z4102,(R (R Z7653 u88 88) u108 108),Z547⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z5834 u103 103),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u124 Z3026 124),Z6950,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4399,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5427,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2498 49),Z6146,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3318,Z7096,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R Z7346 u108 108),(R u1 Z90 1)⟩,⟨Z1105,(R Z4636 u103 103),Z1105,Z1105⟩,⟨(R u100 Z1860 100),Z5575,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2750,(R Z6488 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z343,Z3817,Z7552,Z343⟩,⟨(R u93 Z1292 93),Z4977,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2107 u42 42),Z5700,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u64 Z2857 64),Z6807,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z567,Z4202,(R Z7680 u88 88),Z567⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨(R u109 Z2322 109),Z5974,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3080 124),(R Z6972 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4450,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1554 29),Z5455,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),(R Z6246 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3355,Z7137,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,Z7490,(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),Z4696,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1940,(R Z5600 u103 103),Z1940,Z1940⟩,⟨Z2777,Z6578,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7582,(R u65 Z440 65)⟩,⟨Z1335,Z4998,Z1335,Z1335⟩,⟨(R (R u106 Z2185 106) u108 108),Z5738,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u49 Z2901 49),Z6837,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z594,Z4250,Z7733,Z594⟩,⟨(R u124 Z1446 124),Z5259,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6010,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3158,(R Z7002 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u20 Z944 20),Z4494,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u93 Z1592 93),(R Z5486 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),Z6368,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,Z7209,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,Z7307,(R u65 Z28 65)⟩,⟨(R u20 Z1000 20),Z4538,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1712,Z5520,Z1712,Z1712⟩,⟨(R u113 Z2612 113),Z6416,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3724,Z7514,(R u14 Z264 14)⟩,⟨Z1173,Z4925,Z1173,Z1173⟩,⟨Z1987,Z5643,Z1987,Z1987⟩,⟨Z2815,(R Z6719 u88 88),Z2815,Z2815⟩⟩,⟨⟨Z515,Z4067,(R Z7637 u88 88),Z515⟩,⟨Z1369,(R Z5035 u103 103),Z1369,Z1369⟩,⟨Z2232,Z5810,Z2232,Z2232⟩,⟨(R u124 (R u106 Z2988 106) 124),Z6906,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4356,(R Z7825 u108 108),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z5302,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R Z6074 u108 108),Z2435,Z2435⟩,⟨(R u64 Z3272 64),Z7082,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R Z7332 u88 88),(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),Z4607,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z1799 100),(R Z5551 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2681,(R Z6462 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z320,Z3763,Z7536,Z320⟩,⟨(R u20 Z1212 20),Z4961,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u100 Z2067 100),Z5678,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u64 Z2845 64),(R Z6772 u108 108),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z554,Z4107,(R Z7658 u88 88),Z554⟩,⟨Z1396,Z5217,Z1396,Z1396⟩,⟨(R u45 Z2300 45),Z5856,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3031 124),Z6955,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z822 80),Z4406,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u29 Z1507 29),(R Z5435 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6178,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3323,(R Z7107 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,Z7354,(R u1 Z100 1)⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨(R u100 Z1867 100),Z5580,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2762,Z6504,Z2762,Z2762⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3824,Z7562,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1307,Z4982,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z5707,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z6815,Z2867,Z2867⟩⟩,⟨⟨Z574,Z4219,Z7692,Z574⟩,⟨(R u20 Z1418 20),Z5242,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2328 109),(R Z5982 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z6976 u88 88),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z926,Z4455,Z926,Z926⟩,⟨(R u29 Z1564 29),Z5460,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6270,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3671,(R Z7494 u108 108),Z141⟩,⟨Z1146,Z4704,Z1146,Z1146⟩,⟨Z1948,Z5606,Z1948,Z1948⟩,⟨Z2781,Z6590,Z2781,Z2781⟩⟩,⟨⟨Z459,Z3878,Z7592,Z459⟩,⟨Z1345,(R Z5004 u103 103),Z1345,Z1345⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z6860,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z602 80),Z4318,Z7754,(R u80 Z602 80)⟩,⟨(R u124 Z1458 124),Z5264,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2384 45),Z6018,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3205 u128 128),Z7010,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z981,Z4499,Z981,Z981⟩,⟨Z1604,Z5497,Z1604,Z1604⟩,⟨(R u113 Z2557 113),Z6378,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3456,Z7219,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3464,(R (R Z7231 u88 88) u108 108),(R u1 Z12 1)⟩,⟨Z988,Z4518,Z988,Z988⟩,⟨(R u80 Z1638 80),Z5504,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2578 49),Z6388,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3682,(R Z7502 u88 88),(R u72 Z178 72)⟩,⟨Z1152,Z4715,Z1152,Z1152⟩,⟨Z1966,Z5623,Z1966,Z1966⟩,⟨Z2786,(R Z6634 u108 108),Z2786,Z2786⟩⟩,⟨⟨(R u14 Z476 14),Z3883,(R Z7605 u108 108),(R u14 Z476 14)⟩,⟨Z1352,Z5011,Z1352,Z1352⟩,⟨Z2198,Z5752,Z2198,Z2198⟩,⟨(R (R Z2970 u42 42) u60 60),Z6887,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4334,Z7774,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5281,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z6038,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3211,Z7023,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z7312,Z35⟩,⟨(R u20 Z1005 20),Z4548,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1750 100),Z5527,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2617 113),Z6430,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3730,Z7520,(R u72 Z277 72)⟩,⟨(R Z1195 u88 88),Z4932,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2003,Z5652,Z2003,Z2003⟩,⟨Z2828,Z6751,Z2828,Z2828⟩⟩,⟨⟨Z524,Z4079,(R Z7644 u88 88),Z524⟩,⟨Z1381,Z5047,Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R Z5824 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2999,Z6921,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z757 80),Z4374,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1496 93),Z5309,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2476 80),Z6114,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3280 64),Z7087,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R Z7337 u88 88),(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),Z4619,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1847 100),(R Z5560 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2714 113),(R Z6472 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3793,Z7542,(R Z325 u8 8)⟩,⟨Z1254,Z4967,Z1254,Z1254⟩,⟨(R u72 Z2072 72),(R Z5685 u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2850,Z6795,Z2850,Z2850⟩⟩,⟨⟨Z559,Z4116,(R Z7665 u88 88),Z559⟩,⟨Z1406,Z5223,Z1406,Z1406⟩,⟨(R u109 Z2315 109),Z5865,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,Z6961,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4422,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z5442,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6190,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3335,(R Z7114 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z7373,(R u65 Z115 65)⟩,⟨Z1120,Z4687,Z1120,Z1120⟩,⟨(R u109 Z1905 109),Z5589,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,Z6518,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3852,(R (R Z7571 u88 88) u108 108),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1322,Z4989,Z1322,Z1322⟩,⟨(R u106 Z2172 106),Z5723,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6824 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z585,Z4234,Z7707,Z585⟩,⟨(R u20 Z1427 20),Z5249,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2337 45),Z5994,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6983,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4467,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1569 29),Z5476,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),(R Z6354 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3390,Z7180,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,Z7244,(R u65 Z21 65)⟩,⟨(R u20 Z993 20),Z4530,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6403 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3690,(R Z7506 u88 88),(R u1 Z200 1)⟩,⟨Z1160,Z4720,Z1160,Z1160⟩,⟨Z1972,(R Z5628 u103 103),Z1972,Z1972⟩,⟨Z2797,Z6662,Z2797,Z2797⟩⟩,⟨⟨Z499,Z3888,Z7610,Z499⟩,⟨Z1356,Z5025,Z1356,Z1356⟩,⟨Z2205,(R Z5795 u103 103),Z2205,Z2205⟩,⟨(R u106 Z2978 106),Z6893,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4347,Z7803,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5287 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2409 109),Z6052,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3259 u128 128),Z7043,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z7318,(R u1 Z39 1)⟩,⟨(R u20 Z1009 20),(R Z4590 u103 103),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u106 Z1755 106),Z5533,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 Z2659 124),Z6444,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z292,Z3737,Z7525,Z292⟩,⟨(R Z1199 u88 88),Z4952,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2038,Z5658,Z2038,Z2038⟩,⟨(R Z2837 u103 103),(R Z6757 u108 108),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z536,Z4098,(R Z7648 u88 88),Z536⟩,⟨Z1385,Z5053,Z1385,Z1385⟩,⟨Z2249,(R Z5830 u103 103),Z2249,Z2249⟩,⟨(R Z3022 u60 60),(R Z6947 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4386,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1500,(R Z5423 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2492 49),Z6126,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R Z3287 u60 60) 64),Z7092,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3593,(R Z7341 u88 88),Z87⟩,⟨Z1096,(R Z4631 u103 103),Z1096,Z1096⟩,⟨(R u100 Z1854 100),(R Z5565 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,(R Z6480 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z332 72),Z3799,(R Z7547 u108 108),(R u72 Z332 72)⟩,⟨(R u93 Z1281 93),Z4973,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2076 72),Z5696,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u64 Z2854 64),Z6801,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z563,Z4195,(R (R Z7671 u88 88) u108 108),Z563⟩,⟨Z1410,Z5233,Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z5958,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,Z6965,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4440 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5450,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z6210,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3351,Z7129,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z7390,(R u65 Z125 65)⟩,⟨Z1139,Z4692,Z1139,Z1139⟩,⟨Z1924,Z5596,Z1924,Z1924⟩,⟨Z2774,Z6546,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z421 1),Z3857,(R Z7576 u88 88),(R u1 Z421 1)⟩,⟨Z1329,(R Z4994 u103 103),Z1329,Z1329⟩,⟨(R u106 Z2182 106),(R Z5728 u103 103),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z6832 u108 108),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4239,(R Z7713 u108 108),(R Z591 u16 16)⟩,⟨Z1442,Z5254,Z1442,Z1442⟩,⟨(R u109 Z2357 109),(R Z6002 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6993,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z941 20),(R Z4483 u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1583 93),(R Z5482 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),Z6362,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3430,Z7204,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R Z7265 u108 108),(R u65 Z25 65)⟩,⟨(R u20 Z997 20),Z4534,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5516,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z6410,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3716,(R Z7510 u88 88),Z247⟩,⟨Z1170,Z4922,Z1170,Z1170⟩,⟨Z1976,Z5639,Z1976,Z1976⟩,⟨Z2807,Z6682,Z2807,Z2807⟩⟩,⟨⟨(R Z506 u78 78),Z4062,(R Z7634 u88 88),(R Z506 u78 78)⟩,⟨Z1360,(R Z5031 u103 103),Z1360,Z1360⟩,⟨Z2212,Z5806,Z2212,Z2212⟩,⟨(R u124 Z2985 124),Z6903,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z724,Z4352,Z7808,Z724⟩,⟨(R u93 Z1487 93),Z5298,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z6062,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3266 64),Z7058,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z7324,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z4603,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1787 u36 36),Z5538,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2666 100),(R Z6454 u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z315,Z3758,Z7533,Z315⟩,⟨(R u20 Z1206 20),Z4957,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R Z2054 u8 8),Z5674,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2841,Z6768,Z2841,Z2841⟩⟩,⟨⟨Z548,Z4103,(R Z7654 u88 88),Z548⟩,⟨Z1392,Z5210,Z1392,Z1392⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z5837 u103 103),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨(R u124 Z3028 124),Z6951,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4402,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1504 29),Z5429,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2500 49),Z6150,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3319,Z7099,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7347,(R u1 Z91 1)⟩,⟨Z1107,(R Z4643 u103 103),Z1107,Z1107⟩,⟨(R u100 Z1863 100),Z5576,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2753,Z6494,Z2753,Z2753⟩⟩,⟨⟨(R Z352 u103 103),Z3818,Z7553,(R Z352 u103 103)⟩,⟨(R u93 Z1293 93),Z4978,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5701,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u64 Z2858 64),Z6810,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z568,Z4207,Z7688,Z568⟩,⟨Z1414,Z5238,Z1414,Z1414⟩,⟨(R u109 Z2323 109),Z5976,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3082 124),(R Z6973 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u20 Z895 20),Z4451,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u29 Z1555 29),(R Z5456 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z6250,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,(R Z7145 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,Z7491,(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),Z4701,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5602,Z1943,Z1943⟩,⟨Z2778,Z6579,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z3873,Z7589,(R u65 Z446 65)⟩,⟨Z1336,Z5000,Z1336,Z1336⟩,⟨(R (R u106 Z2186 106) u108 108),Z5739,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u113 Z2921 113),Z6848,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z596 80),Z4251,(R Z7741 u108 108),(R u80 Z596 80)⟩,⟨(R u124 Z1449 124),(R Z5260 u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2363 109),Z6012,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3169 64),Z7003,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z962,Z4495,Z962,Z962⟩,⟨(R u93 Z1593 93),(R Z5487 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),Z6370,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3452,(R Z7215 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3527,(R Z7308 u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z1001 20),Z4539,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5521,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2613 113),Z6418,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3725,(R Z7515 u108 108),(R u14 Z265 14)⟩,⟨Z1174,Z4926,Z1174,Z1174⟩,⟨Z1996,Z5645,Z1996,Z1996⟩,⟨Z2817,Z6734,Z2817,Z2817⟩⟩,⟨⟨Z516,Z4070,(R Z7638 u88 88),Z516⟩,⟨Z1370,Z5042,Z1370,Z1370⟩,⟨Z2233,Z5812,Z2233,Z2233⟩,⟨(R u106 Z2989 106),Z6908,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4362,Z7833,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1491 93),Z5303,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u64 Z2443 64),Z6078,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨(R u64 Z3273 64),(R Z7083 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R Z7333 u88 88),(R u65 Z64 65)⟩,⟨Z1065,Z4608,Z1065,Z1065⟩,⟨(R u100 Z1800 100),Z5553,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2682 49),(R Z6464 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3764,Z7537,(R Z321 u8 8)⟩,⟨(R u20 Z1214 20),Z4962,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u100 Z2068 100),Z5679,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2846,Z6773,Z2846,Z2846⟩⟩,⟨⟨Z555,Z4108,(R (R Z7660 u88 88) u108 108),Z555⟩,⟨Z1400,Z5218,Z1400,Z1400⟩,⟨(R u45 Z2304 45),Z5858,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3032 124),Z6956,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4407,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5437,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3325,(R Z7108 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3617,Z7362,(R u1 Z101 1)⟩,⟨Z1116,Z4678,Z1116,Z1116⟩,⟨(R (R u100 Z1868 100) u108 108),Z5582,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2763,(R Z6506 u108 108),Z2763,Z2763⟩⟩,⟨⟨(R u72 Z386 72),Z3830,(R Z7567 u88 88),(R u72 Z386 72)⟩,⟨Z1309,(R Z4983 u103 103),Z1309,Z1309⟩,⟨(R u109 Z2122 109),(R Z5717 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R Z6818 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z575,(R Z4223 u103 103),Z7693,Z575⟩,⟨Z1419,Z5243,Z1419,Z1419⟩,⟨Z2329,(R Z5984 u88 88),Z2329,Z2329⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6977 u88 88),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z927,Z4462,Z927,Z927⟩,⟨(R u29 Z1565 29),Z5462,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z6274,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3382,Z7174,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3672,Z7495,(R u20 Z149 20)⟩,⟨(R Z1147 u88 88),Z4706,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1949,Z5607,Z1949,Z1949⟩,⟨Z2782,Z6606,Z2782,Z2782⟩⟩,⟨⟨(R u14 Z460 14),Z3879,Z7593,(R u14 Z460 14)⟩,⟨Z1347,Z5006,Z1347,Z1347⟩,⟨Z2191,Z5745,Z2191,Z2191⟩,⟨Z2942,Z6861,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z603 80),Z4320,Z7755,(R u80 Z603 80)⟩,⟨(R Z1460 u84 84),Z5266,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2385 45),Z6022,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3206 u128 128),Z7011,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4506,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1606,Z5498,Z1606,Z1606⟩,⟨(R u113 Z2558 113),Z6380,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3458,Z7221,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41125 ok41125)
