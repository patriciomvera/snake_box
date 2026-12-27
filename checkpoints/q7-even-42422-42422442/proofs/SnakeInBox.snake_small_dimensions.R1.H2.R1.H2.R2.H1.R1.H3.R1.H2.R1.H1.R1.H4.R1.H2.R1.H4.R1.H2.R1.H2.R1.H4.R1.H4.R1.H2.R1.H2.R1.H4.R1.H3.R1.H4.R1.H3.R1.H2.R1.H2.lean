import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s29687 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 1135039060579942512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 8855256909476329340980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 972886381565771846) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004103) (lf 900805692213452828) (lf 13490004103) (lf 13490004103)) (node (lf 11879702697) (lf 9298077833243826683932) (lf 11879702697) (lf 11879702697)) (node (lf 62127843418185) (lf 8855401031261475225664) (lf 62127843418185) (lf 62127843418185)) (node (lf 7583965233) (lf 891789697402585100) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537312389) (lf 864785697394393132) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 918828893258481708) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 698136016963354636) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 6789194542823244169252) (lf 2056435) (lf 2056435))) (node (node (lf 12953313437) (lf 1135007172595253302) (lf 12953313437) (lf 12953313437)) (node (lf 8389107757) (lf 7084369473998944649260) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 882795697320525860) (lf 827427) (lf 827427)) (node (lf 3178789) (lf 9076861034940148318264) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 918826693429919772) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 9371864822732938641460) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639757) (lf 1062968269717995608) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472331) (lf 92369916772382) (lf 13758472331) (lf 13758472331)) (node (lf 7717969971) (lf 1144006674933071902) (lf 7717969971) (lf 7717969971)) (node (lf 14832672917) (lf 9298239987019668127816) (lf 14832672917) (lf 14832672917)) (node (lf 1675407238955302964) (lf 9076861011850404134926) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 118209782145159) (lf 1144008871808360492) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 864791195288076342) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678910) (lf 1098968476817162276) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10773132750418740527108) (lf 1080969471201927232) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592287) (lf 9298122878036193493036) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 1130512369261789222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457327) (lf 1062968266563715152) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3277175) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 6715398554930970476572) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663115) (lf 9371810780636921724982) (lf 1663115) (lf 1663115)) (node (lf 9298240007368015970476) (lf 8707538817509052563464) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671480971) (lf 1080971123556745246) (lf 10671480971) (lf 10671480971)) (node (lf 33538661720085) (lf 7379517371482252951582) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215052822) (lf 9372026971011221946454) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13798732086116386390102) (lf 7969876226739257507860) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1261056275651919880) (lf 1135002771931029550) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 516139) (lf 1008916278968844360) (lf 516139) (lf 516139)) (node (lf 1810637) (lf 738675560972320788) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 1062940778772955174) (lf 3195139) (lf 3195139))) (node (node (lf 10847144907794593103878) (lf 1135017070347386952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325167) (lf 7527091332868290822190) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 1062946279485440048) (lf 15369543845) (lf 15369543845)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 98966985793588) (lf 4764852231) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 9371765730346996776988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097464460) (lf 9371954895824997842998) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194287) (lf 8707754990291166740488) (lf 16175194287) (lf 16175194287))) (node (node (lf 1450127) (lf 112161461657676) (lf 1450127) (lf 1450127)) (node (lf 9002839869819446395028) (lf 7896125284738862252062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348809) (lf 828747552714588168) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310192311) (lf 8781442895090918227990) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12684861589) (lf 1135014320561684532) (lf 12684861589) (lf 12684861589)) (node (lf 1466539) (lf 1144046258022760560) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 828747553654112278) (lf 1827031) (lf 1827031)) (node (lf 3162383) (lf 1062946276331094064) (lf 3162383) (lf 3162383))) (node (node (lf 12416524455) (lf 1135024764781297750) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 7896125293534955274286) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1130537659237564472) (lf 16577781927) (lf 16577781927)) (lf 3162439)))) (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 26941055082509) (lf 1144052854756982908) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503909063) (lf 7527136372163099492404) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 1071965573368102982) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 963856087936163868) (lf 1138699) (lf 1138699)) (node (lf 106114751766697) (lf 9298122869240100470812) (lf 106114751766697) (lf 106114751766697)) (node (lf 1513271052884082760) (lf 9298167925027583557696) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16175177905) (lf 9076861010750892507148) (lf 16175177905) (lf 16175177905))) (node (node (lf 2080563219) (lf 918828892922937388) (lf 2080563219) (lf 2080563219)) (node (lf 100617327796375) (lf 918829992770109486) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 1130493675819008012) (lf 680011) (lf 680011)) (node (lf 114852565098911132447113276) (lf 9002803831672416895012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1581213) (lf 1144014369366499382) (lf 1581213) (lf 1581213)) (node (lf 12953559197) (lf 8265006130714777223212) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 137999715794980) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 972885277557784644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 1144006674798854172) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 9371909858729212428340) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057823949) (lf 1130537662727225452) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11611119757) (lf 864780749256523806) (lf 11611119757) (lf 11611119757)) (node (lf 16308953267) (lf 9371720695450234617886) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854691476) (lf 9298122895628379537484) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549875) (lf 7969669061156398088212) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870385950048390) (lf 864786796906020910) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974313) (lf 1080963977402253366) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956932425629850) (lf 1107970729880502284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849841) (lf 792724799251415078) (lf 8523849841) (lf 8523849841))) (node (node (lf 99517413531813) (lf 1135014321366990912) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 9371954890327439704108) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 1071947981182058534) (lf 7315693605) (lf 7315693605)) (node (lf 3309873) (lf 9076861052532334362712) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 9297942725255005323292) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 9371846809433940754486) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574767) (lf 7969786148149640167432) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171591) (lf 1144003926154002462) (lf 1171591) (lf 1171591)) (node (lf 93091568025198314593337364) (lf 9297978755151535980574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 9372081019704308629600) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 6493992586751244533782) (lf 16577880279) (lf 16577880279))) (node (node (lf 253979) (lf 864790095440904244) (lf 253979) (lf 253979)) (node (lf 417819) (lf 1008918477992099916) (lf 417819) (lf 417819)) (node (lf 14832738461) (lf 828747553519894548) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 8781478938181588418608) (lf 3350935) (lf 3350935))) (node (node (lf 96218610196615) (lf 1008918473160097859) (lf 96218610196615) (lf 96218610196615)) (node (lf 11806208975238779568176) (lf 9371765740242601426990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 1107982275759226928) (lf 7449927719) (lf 7449927719)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 92369446264860) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622125) (lf 8265006121918684200988) (lf 35737416622125) (lf 35737416622125)) (node (lf 13624729743) (lf 7527172407557188288576) (lf 13624729743) (lf 13624729743)) (node (lf 140203773452463) (lf 8707836055084459556872) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1450121) (lf 123158389915744) (lf 1450121) (lf 1450121)) (node (lf 31339772796967) (lf 8265105202209998159902) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054346977352) (lf 891797947497889800) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2023641) (lf 8707691947592964833302) (lf 2023641) (lf 2023641))) (node (node (lf 10551816850382935736334) (lf 864791188510081078) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056363) (lf 7379481350381815316524) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 891797948437413910) (lf 1826975) (lf 1826975)) (node (lf 3375389) (lf 9076861030542101807152) (lf 3375389) (lf 3375389))) (node (node (lf 11342749833) (lf 1144031966183538774) (lf 11342749833) (lf 11342749833)) (node (lf 97926681079912863791333380) (lf 9371864819434403758126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892553) (lf 107762542051396) (lf 1892553) (lf 1892553)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 1335429) (lf 1335429)) (node (lf 90671650296583557193433100) (lf 7379409283991684235292) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453701) (lf 9371810779537410097204) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930605) (lf 1107994370387132486) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 1080953531236483100) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 9371954881531346681884) (lf 16174686381) (lf 16174686381)) (node (lf 1990867) (lf 9372081002112122585152) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 8781325797102559870990) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 1008900880973979692) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 1144009974139043886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 828747552983023628) (lf 1810635) (lf 1810635)) (node (lf 1139548161054572732) (lf 882795692287361060) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1335331) (lf 918839882200670272) (lf 1335331) (lf 1335331)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1071946881670430756) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 9076770969544670511172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 7084324429206577840156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502109321) (lf 9298239976024551850036) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057627309) (lf 1130538762775740532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 900827138461597726) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638579237) (lf 9297942726354516951070) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 9371954907919625748556) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 6789149498030877360148) (lf 2007269) (lf 2007269))) (node (node (lf 5972877333) (lf 918841538044854318) (lf 5972877333) (lf 5972877333)) (node (lf 12416639145) (lf 918839888374759488) (lf 12416639145) (lf 12416639145)) (node (lf 6510321693) (lf 828747553117241358) (lf 6510321693) (lf 6510321693)) (node (lf 8523751489) (lf 9076590809066900946982) (lf 8523751489) (lf 8523751489))) (node (node (lf 125906229469349) (lf 918844288233209928) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 7084360467899201519662) (lf 12953575607) (lf 12953575607)) (node (lf 1941733) (lf 1130504673351368752) (lf 1941733) (lf 1941733)) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3506557) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221931) (lf 8264952078723155656732) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939107644646129676) (lf 9298077847537477845046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735787) (lf 7969822176946659196936) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745222795) (lf 95668787241006) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 7896071241543333707806) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 698136016694919176) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 6789149499130388987926) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269899) (lf 1008905283517022260) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 1008923975550238806) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 891797948303196180) (lf 8523620447) (lf 8523620447)) (node (lf 3178761) (lf 7969876242132420296752) (lf 3178761) (lf 3178761))) (node (node (lf 8486285992611741450374) (lf 1135019267223158860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953526449) (lf 8855301942174068244526) (lf 12953526449) (lf 12953526449)) (node (lf 1958119) (lf 1130512370469748792) (lf 1958119) (lf 1958119)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 810737553593761820) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474381430828) (lf 7896107269240841109532) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040648847) (lf 9298059838636526469184) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946257) (lf 738667310071709708) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 138551552704636) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 8855446048566051340318) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622509769) (lf 972862740790706184) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007225) (lf 972859988790345750) (lf 2007225) (lf 2007225))) (node (node (lf 86441664369572064459407374) (lf 963870386754863158) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575925) (lf 9371729710346070769708) (lf 4362575925) (lf 4362575925)) (node (lf 6510321753) (lf 1062934734277804054) (lf 6510321753) (lf 6510321753)) (node (lf 3490077) (lf 8707746009480191049784) (lf 3490077) (lf 3490077))) (node (node (lf 6789194545579406164104) (lf 1135030262339436640) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 112713432342661) (lf 8855446057362144362542) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876169) (lf 1062957274601717828) (lf 1876169) (lf 1876169)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 9297870667660967264284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535120453641) (lf 7896125296833490157620) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016824881924623227781164) (lf 138004547862608) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217805837) (lf 1134992876326379548) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174817457) (lf 918826693564137502) (lf 16174817457) (lf 16174817457)) (node (lf 14161584277) (lf 9371909869724328706120) (lf 14161584277) (lf 14161584277)) (node (lf 2007157) (lf 882783597659455502) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 1135001675037114412) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 1008905283852566580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 85221547048972) (lf 1827019) (lf 1827019)) (node (lf 8523800687) (lf 8707755005684329529380) (lf 8523800687) (lf 8523800687))) (node (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 9298023808193998979228) (lf 9371846803936382615596) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925315) (lf 1130504672680280102) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 1062958370958999622) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 8264916049926136627228) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 7896071254737473241142) (lf 1679563) (lf 1679563)) (node (lf 139104127393965) (lf 7969660047360073564168) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25840603750411) (lf 1008895937332641822) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987412501) (lf 8855247890182446678046) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 8855446079352376918102) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 8781442893991406600212) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825377289) (lf 1008913530592428078) (lf 3825377289) (lf 3825377289)) (node (lf 12953526441) (lf 1135012670488936512) (lf 12953526441) (lf 12953526441)) (node (lf 1843421) (lf 1071941932995690510) (lf 1843421) (lf 1843421)) (node (lf 8389402689) (lf 8707745999584586399782) (lf 8389402689) (lf 8389402689))) (node (node (lf 8412490009117514285188) (lf 1080973869248479299) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 9297969756748374245422) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1130512369932877872) (lf 16443613413) (lf 16443613413)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3408255) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221903) (lf 7084369465202851627036) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 9298122883533751631926) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 7969876220142187741192) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722761) (lf 105564391891008) (lf 9597722761) (lf 9597722761)) (node (lf 134702322458773) (lf 9371810767442782191646) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 747682759421771784) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 6789194535126662774806) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164998020038606868) (lf 1080962874132160564) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 1080987067146436704) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1071941933398343700) (lf 8523603999) (lf 8523603999)) (node (lf 3326217) (lf 7969885249331675054128) (lf 3326217) (lf 3326217))) (node (node (lf 101716168335525) (lf 1008923970718318659) (lf 101716168335525) (lf 101716168335525)) (node (lf 614467) (lf 8265042160611307880494) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 1062950677531951160) (lf 16577847527) (lf 16577847527)) (lf 3195205))) (node (node (node (lf 13355901063) (lf 878301993364799516) (lf 13355901063) (lf 13355901063)) (node (lf 97318524526761) (lf 9371846795140289593372) (lf 97318524526761) (lf 97318524526761)) (node (lf 130855441318030) (lf 8855355995265201438784) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856716849) (lf 9002803818478277361676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 878297596391964716) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 9372026940224896368670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843417) (lf 1071941932593037320) (lf 1843417) (lf 1843417)) (node (lf 1024123) (lf 8707836062781040951318) (lf 1024123) (lf 1024123))) (node (node (lf 12819095695) (lf 1008913531129298998) (lf 12819095695) (lf 12819095695)) (node (lf 4094074925) (lf 8264952087519248678956) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095064) (lf 747687708499165220) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440927) (lf 972878680488017976) (lf 3440927) (lf 3440927))) (node (node (lf 11611234443) (lf 1144037459110920259) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 9372026949020989390894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16174882985) (lf 1107993270875504708) (lf 16174882985) (lf 16174882985)) (lf 3244369))))) (node (node (node (node (node (lf 90117) (lf 3539287) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 1144046257687216240) (lf 1417261) (lf 1417261)) (node (lf 12027736550504384708614) (lf 9297978767246163886132) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 1130522267014070342) (lf 16040960235) (lf 16040960235))) (node (node (lf 11342520453) (lf 900827138327379996) (lf 11342520453) (lf 11342520453)) (node (lf 12953460911) (lf 9371864809538799108124) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192781) (lf 9298122889031309770816) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194349) (lf 7969885229540465754124) (lf 16175194349) (lf 16175194349))) (node (node (lf 12147990677) (lf 864785690951942188) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 1008900885806055468) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 698139315498287116) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 7305703376888051138596) (lf 2056427) (lf 2056427))) (node (node (lf 1581215) (lf 1135007169977540662) (lf 1581215) (lf 1581215)) (node (lf 8389107741) (lf 8264961094718503436332) (lf 8389107741) (lf 8389107741)) (node (lf 843843) (lf 891802896575283236) (lf 843843) (lf 843843)) (node (lf 3195173) (lf 891820483728162884) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1008898685977493532) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852041) (lf 8265105214304626065460) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127639725) (lf 1071975468972752984) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 783713201077731358) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 7527046288075924013086) (lf 12282405043) (lf 12282405043)) (node (lf 16443285653) (lf 9372026963314640552008) (lf 16443285653) (lf 16443285653)) (node (lf 16980549875) (lf 6124994653782087483412) (lf 16980549875) (lf 16980549875))) (node (node (lf 819742003734659206) (lf 810743601377476654) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 900819992307105846) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 1071941932861472780) (lf 1728667) (lf 1728667)) (node (lf 1148555360443547838) (lf 1107975676206120996) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10773348923200854310916) (lf 1080971125838446656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523358271) (lf 9371909854331165917228) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 91269867634726) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 1098997064119550032) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3309943) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 7379481341585722294300) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 9298226494919463764140) (lf 738665111048454152) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 1134996726899245086) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 7527091324072197799966) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 9372081014206750490710) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386390070) (lf 9003074038853966594068) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1261056277933637652) (lf 1144009973803499566) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 516123) (lf 1080973873006903368) (lf 516123) (lf 516123)) (node (lf 2072797) (lf 747682760227078164) (lf 2072797) (lf 2072797)) (node (lf 3219847) (lf 9076861025044543668262) (lf 3219847) (lf 3219847))) (node (node (lf 10847144912192639614982) (lf 1144024269602144328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114325151) (lf 8264961095818015064110) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 1130533260654116912) (lf 1892455) (lf 1892455)) (lf 3473723))) (node (node (node (lf 2617434119) (lf 734173611149213724) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 7379562406379015110684) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 9298239977124063477814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 972852292208951304) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155209) (lf 112163273637964) (lf 1155209) (lf 1155209)) (node (lf 9002857884217955877012) (lf 8265060166213724373022) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1130504670667014152) (lf 6510288983) (lf 6510288983)) (node (lf 9372058511608756486326) (lf 9002803823975835500566) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 121506572181645) (lf 1144013272338382900) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466523) (lf 1144052855092527228) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 828744803063103510) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 8707836077074692112432) (lf 3244303) (lf 3244303))) (node (node (lf 11342766217) (lf 1135024762163740739) (lf 11342766217) (lf 11342766217)) (node (lf 1728707) (lf 8265060175009817395246) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1107986673805738040) (lf 15503777959) (lf 15503777959)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 1144052852273938499) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430036103) (lf 8265006135112823734324) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 1130534361642156102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 1008895937198424092) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 9371909845535072895004) (lf 11879686313) (lf 11879686313)) (node (lf 1513271053890756680) (lf 9371954901322555981888) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507124990128) (lf 6789068429939049660430) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3691241495) (lf 918841537910636588) (lf 3691241495) (lf 3691241495)) (node (lf 135801968418967) (lf 1008901985317683246) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 747682759690207244) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664527069) (lf 828752496758816804) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1843357) (lf 1144021519950659638) (lf 1843357) (lf 1843357)) (node (lf 16980123837) (lf 8855301941074556616748) (lf 16980123837) (lf 16980123837)) (node (lf 1876163) (lf 972867689868099620) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 1062957271447371844) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 6420241642551826022428) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270279) (lf 8855446060660679245876) (lf 14564270279) (lf 14564270279)) (node (lf 132507057823917) (lf 1108015261108060268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758603405) (lf 864777994370547742) (lf 13758603405) (lf 13758603405)) (node (lf 16308920467) (lf 6715398556030482104350) (lf 16308920467) (lf 16308920467)) (node (lf 1098997070428668052) (lf 9371909871923351961676) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549861) (lf 6789140490831622602772) (lf 16980549861) (lf 16980549861))) (node (node (lf 963870386419851398) (lf 864786790463569966) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416639157) (lf 1135007172930797622) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 738675560569667598) (lf 1810525) (lf 1810525)) (node (lf 8523849825) (lf 7969786164642314584102) (lf 8523849825) (lf 8523849825))) (node (node (lf 95119098552453) (lf 1144019869408149568) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 9298239971626505338924) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 1130537658029604902) (lf 7852564549) (lf 7852564549)) (node (lf 3375413) (lf 9076870070726705397868) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 9371729701549977747484) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 7896125297933001785398) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291503) (lf 8707655911099364409352) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745353871) (lf 1144001175226966046) (lf 11745353871) (lf 11745353871)) (node (lf 101716973740181) (lf 9371765731446508404766) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 9372081028500401651824) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 6789140491931134230550) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286299) (lf 878307492533633076) (lf 1286299) (lf 1286299)) (node (lf 1007667) (lf 1080976072030158924) (lf 1007667) (lf 1007667)) (node (lf 16980353181) (lf 828743703551475732) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 9076626843361478115376) (lf 3449251) (lf 3449251))) (node (node (lf 100617059360903) (lf 1008918479804039244) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575601) (lf 7527136368864564609070) (lf 12953575601) (lf 12953575601)) (node (lf 7986798663) (lf 882806692436803640) (lf 7986798663) (lf 7986798663)) (lf 3375425))) (node (node (node (lf 10134560903) (lf 774708756574732316) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688749) (lf 8855301932278463594524) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681615) (lf 7896107289032050409536) (lf 16040681615) (lf 16040681615)) (node (lf 17114718383) (lf 9003074032256896827400) (lf 17114718383) (lf 17114718383))) (node (node (lf 96766553849992) (lf 131952670957680) (lf 96766553849992) (lf 96766553849992)) (node (lf 65424767508531) (lf 8855401012569777553438) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101272279) (lf 1130512367248523272) (lf 15101272279) (lf 15101272279)) (node (lf 2023609) (lf 8781478923887937257494) (lf 2023609) (lf 2023609))) (node (node (lf 10551960965571011592206) (lf 878307492667850806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056347) (lf 7527055302971760164908) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 85222218137622) (lf 17114587295) (lf 17114587295)) (node (lf 3391773) (lf 7305793459875714990136) (lf 3391773) (lf 3391773))) (node (node (lf 12416589993) (lf 1080987066810892384) (lf 12416589993) (lf 12416589993)) (node (lf 11953940559313576148996) (lf 8265105211006091182126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892521) (lf 138001863278660) (lf 1892521) (lf 1892521)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651620) (lf 7526983236581629083676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964805) (lf 8265042163909842763828) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722466349) (lf 1130538759688732742) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957888523) (lf 1080949679992627228) (lf 24740957888523) (lf 24740957888523)) (node (lf 12953460905) (lf 9298239962830412316700) (lf 12953460905) (lf 12953460905)) (node (lf 1728659) (lf 9371864833728054919240) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 738668409583337486) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832446984211) (lf 1008913530458210348) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 864790095776448564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 882790748511567884) (lf 2056413) (lf 2056413)) (node (lf 1139548160517701820) (lf 7969876235535350530084) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 303139) (lf 918841539252813888) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 8265042159511796252716) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 1098968479434702884) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 9003074065242245660740) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 7379472334386467536924) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490495625) (lf 9372026952319524274228) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590605) (lf 5534689829625983565832) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552966797) (lf 918821190502998046) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579221) (lf 9371729702649489375262) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254343) (lf 9298239989218691383372) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547829) (lf 6789194534027151147028) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825393673) (lf 963865983540813870) (lf 3825393673) (lf 3825393673)) (node (lf 106115288703145) (lf 963875884648546368) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369933) (lf 882790748645785614) (lf 8389369933) (lf 8389369933)) (node (lf 8523620417) (lf 7305793449980110340134) (lf 8523620417) (lf 8523620417))) (node (node (lf 99517413499013) (lf 963880284506996808) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 7527082325669036064814) (lf 12953575599) (lf 12953575599)) (node (lf 2007269) (lf 882802294390292528) (lf 2007269) (lf 2007269)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 97318524477583) (lf 8855247889082935050268) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114897932) (lf 9371864823832450269238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194347) (lf 8707691939896383438856) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480967) (lf 107214062026798) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025317) (lf 8265006123018195828766) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 698139315229851656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 747680006884605974) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 1008905279020490804) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 1080981569588297814) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 85222083919892) (lf 6510338079) (lf 6510338079)) (node (lf 3211529) (lf 8707746005082144538672) (lf 3211529) (lf 3211529))) (node (node (lf 8486322021408760414342) (lf 1135019269370642508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 869299194305118384) (lf 9298023799943902789678) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2023655) (lf 101165472284728) (lf 2023655) (lf 2023655)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 810733699330375708) (lf 11208351879) (lf 11208351879)) (node (lf 1369155862660497452) (lf 8265042150715703230492) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16040845455) (lf 9371846814931498893376) (lf 16040845455) (lf 16040845455)) (node (lf 62129856946225) (lf 9002749775282748817420) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 139649252352126) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 9298167906335885885470) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 1130522262853320712) (lf 15101272279) (lf 15101272279)) (node (lf 16443449529) (lf 1062931982679932950) (lf 16443449529) (lf 16443449529))) (node (node (lf 10671546511) (lf 963877534855512118) (lf 10671546511) (lf 10671546511)) (node (lf 4362575917) (lf 7084360466799689891884) (lf 4362575917) (lf 4362575917)) (node (lf 6510288977) (lf 1071941933532561430) (lf 6510288977) (lf 6510288977)) (node (lf 3522845) (lf 9002893914660080746552) (lf 3522845) (lf 3522845))) (node (node (lf 1400875) (lf 1135030259721961539) (lf 1400875) (lf 1400875)) (node (lf 13490495621) (lf 9298167915131978907694) (lf 13490495621) (lf 13490495621)) (node (lf 1876137) (lf 1130533261996294212) (lf 1876137) (lf 1876137)) (lf 3539277)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 9371657643955939688476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166964745) (lf 8265060178308352278580) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091627) (lf 130852286480464) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887797112474035109892) (lf 1135014318951071772) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8855301943827497320616) (lf 1008898686111711262) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16443449541) (lf 8855446071655795523656) (lf 16443449541) (lf 16443449541)) (node (lf 1675407238955417700) (lf 891790796914212878) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 100615985488007) (lf 1135001672419401772) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 1080962877890625588) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 137998105182220) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 972867685371740196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1400995) (lf 1008911876090257472) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 882796796832153638) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 8707836089169320017990) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3162487) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 8855211860285916020764) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368016167116) (lf 6493929528659879837704) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961448981879698046982) (lf 1008893184392585246) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638464533) (lf 9297969747952281223198) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 9298167937122211463254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443547829) (lf 7969822183543728963604) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972860937) (lf 1080959579020197934) (lf 5972860937) (lf 5972860937)) (node (lf 864792845495992488) (lf 1144019869743693888) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101305037) (lf 1130534357884059662) (lf 15101305037) (lf 15101305037)) (node (lf 7584096321) (lf 891803991053746214) (lf 7584096321) (lf 7584096321))) (node (node (lf 8412526037914533249156) (lf 1080973874818842696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 9371756733043346669614) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 96767425773616) (lf 15906676933) (lf 15906676933)) (lf 3178809))) (node (node (node (lf 4764803079) (lf 3441023) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 8264961085922410414108) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464516) (lf 9371909859828724056118) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192058031) (lf 8707745983091911983112) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171597) (lf 107215269986368) (lf 1171597) (lf 1171597)) (node (lf 6936804533563976614036) (lf 8265042151815214858270) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 1130494775062216712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 792716003158392854) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020038606860) (lf 1080971125033140276) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 1135030262674980960) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 738675561106538518) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 8707755012281399296048) (lf 3195149) (lf 3195149))) (node (node (lf 11342766245) (lf 1008923977362178134) (lf 11342766245) (lf 11342766245)) (node (lf 680003) (lf 8855337970971087274030) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1071957876786708536) (lf 16040911047) (lf 16040911047)) (lf 3227973))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 13356032135) (lf 13356032135)) (node (lf 106114751783085) (lf 7896125283639350624284) (lf 106114751783085) (lf 106114751783085)) (node (lf 130856783528078) (lf 9298077853035035983936) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584194641) (lf 8707691942095406694412) (lf 7584194641) (lf 7584194641))) (node (node (lf 1946329107) (lf 810742501865848876) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407855638) (lf 9372080983420424912926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777865) (lf 1098963530357309448) (lf 1777865) (lf 1777865)) (node (lf 1040507) (lf 9076770944255903072278) (lf 1040507) (lf 1040507))) (node (node (lf 14966841503) (lf 1080963977066709046) (lf 14966841503) (lf 14966841503)) (node (lf 4094074909) (lf 8855247897879028072492) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 792723704772952100) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 1062950674377605176) (lf 3473695) (lf 3473695))) (node (node (lf 15772000427) (lf 1144037463741677664) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 9372080992216517935150) (lf 1630279) (lf 1630279)) (node (lf 1646761) (lf 1130538759554515012) (lf 1646761) (lf 1646761)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 1144046255204073539) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430052551) (lf 9371765743541136310324) (lf 14430052551) (lf 14430052551)) (node (lf 15906726059) (lf 1062958374113345606) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490266249) (lf 918820090991370268) (lf 13490266249) (lf 13490266249)) (node (lf 132504104607919) (lf 8265105201110486532124) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 9371909865326282195008) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 972854491232206860) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 810733704834072708) (lf 900814494413422636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669479) (lf 819750800967778350) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 698140415009931276) (lf 1007709) (lf 1007709)) (node (lf 2072701) (lf 792723699739787300) (lf 2072701) (lf 2072701))) (node (node (lf 1843359) (lf 1135014320695902262) (lf 1843359) (lf 1843359)) (node (lf 12953559221) (lf 9371765739143089799212) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 7969885260326791331908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 130304812916909) (lf 1080956280015552540) (lf 130304812916909) (lf 130304812916909)) (node (lf 119310502125765) (lf 8855401024664405458996) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307900154029) (lf 1071986464089030764) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988677) (lf 810737553727979550) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 8264916051025648255006) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854691524) (lf 9372081006510169096264) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007283) (lf 6493929535256949604372) (lf 2007283) (lf 2007283))) (node (node (lf 963857191810515078) (lf 819750794189783086) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1405158271937331252) (lf 918834390816620598) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056395) (lf 1130534357749841932) (lf 2056395) (lf 2056395)) (node (lf 1148555359906676926) (lf 9076861023945032040484) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10773348927598900822020) (lf 1135012670153392192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 8855446056262632734764) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 972868789379727398) (lf 7852630117) (lf 7852630117)) (node (lf 3211569) (lf 1071986461069115472) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3342711) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 8264925057125391384604) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 8855337975369133785142) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007367613317292) (lf 8707601867903835865096) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171595) (lf 1134993975838007326) (lf 1171595) (lf 1171595)) (node (lf 93089501971846011145191444) (lf 8264961087021922041886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415303) (lf 9298240000213807661152) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798700558169410289718) (lf 9076861015148939018260) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1269787) (lf 1144009971319988270) (lf 1269787) (lf 1269787)) (node (lf 1007679) (lf 1135017068535447624) (lf 1007679) (lf 1007679)) (node (lf 1810589) (lf 1130494775867523092) (lf 1810589) (lf 1810589)) (node (lf 3293443) (lf 828759093828583472) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120685952352403462) (lf 963882476215304259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581121) (lf 8855256906177794457646) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 1071953478740197424) (lf 7986864231) (lf 7986864231)) (lf 3506491))) (node (node (node (lf 4764917767) (lf 711654507528044572) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 7527136358968959959068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097415308) (lf 9372026953419035902006) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773485231) (lf 1062924286098538504) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11879424137) (lf 117659019796566) (lf 11879424137) (lf 11879424137)) (node (lf 9002857885867424645268) (lf 9298077834343338311710) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 882790748243132424) (lf 5973401673) (lf 5973401673)) (node (lf 2023669) (lf 9076590800270807924758) (lf 2023669) (lf 2023669))) (node (node (lf 8117414155484147122316) (lf 1144013269854871604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 6641611587432091074604) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 1130504671606538262) (lf 14967038111) (lf 14967038111)) (node (lf 3260687) (lf 9002983982254581809200) (lf 3260687) (lf 3260687))) (node (node (lf 11879653541) (lf 1144031964036055126) (lf 11879653541) (lf 11879653541)) (node (lf 1613893) (lf 8855355985369596788782) (lf 1613893) (lf 1613893)) (node (lf 1974503) (lf 891820488761327684) (lf 1974503) (lf 1974503)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 1144052856904466556) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 8855301945472603127860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 1098987171132375110) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 1008892084880957468) (lf 9597722763) (lf 9597722763)) (node (lf 12953460909) (lf 8855446047466539712540) (lf 12953460909) (lf 12953460909)) (node (lf 1728595) (lf 9298239982621621616704) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 6124994650483552600078) (lf 1990771) (lf 1990771))) (node (node (lf 5838725143) (lf 963864884029186092) (lf 5838725143) (lf 5838725143)) (node (lf 135801968320663) (lf 1080959579355742254) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 792718755963994124) (lf 1827037) (lf 1827037)) (node (lf 1139548161054703836) (lf 8707691955289546227748) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843393) (lf 900827140743299136) (lf 1843393) (lf 1843393)) (node (lf 12685058221) (lf 9298023798844391161900) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 1062939682415673380) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 8707836088069808390212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 6641602571436743295004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512009) (lf 9298167918430513791028) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091597) (lf 1130538762238869612) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758734477) (lf 878307491057238046) (lf 13758734477) (lf 13758734477)) (node (lf 8929043885775664726162) (lf 7379481342685233922078) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269451923604) (lf 8855446073854818779212) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2072821) (lf 738671708118220820) (lf 2072821) (lf 2072821))) (node (node (lf 1543675913) (lf 900815593925050414) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719529) (lf 1144014372185554998) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 747682759824424974) (lf 6510321741) (lf 6510321741)) (node (lf 8523849793) (lf 8707655927592038826022) (lf 8523849793) (lf 8523849793))) (node (node (lf 125905692598437) (lf 1144019866924638272) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 9372026947921477763116) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 1107976778201088038) (lf 7852564517) (lf 7852564517)) (node (lf 3391797) (lf 9076897092324469669996) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 7084360458003596869660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 8265060179407863906358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584177088541573222) (lf 9002803816279254106120) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302671) (lf 94569275613228) (lf 1302671) (lf 1302671)) (node (lf 99517816152213) (lf 7379562407478526738462) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 698134917183275016) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 738672807629848598) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302683) (lf 963869287243235380) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 1135019267558703180) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 1130504671472320532) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 1080976071694614604) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559225) (lf 7896071250339426730030) (lf 12953559225) (lf 12953559225)) (node (lf 7986798631) (lf 1130511270958104632) (lf 7986798631) (lf 7986798631)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 783715955829489692) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446959) (lf 9298023790048298139676) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845511) (lf 8265042170506912530496) (lf 16040845511) (lf 16040845511)) (node (lf 9372026984762366017710) (lf 9076861008551869251592) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 131954482937968) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 9298122870339612098590) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 85221278613512) (lf 14564384969) (lf 14564384969)) (node (lf 16577667257) (lf 9002839852772854530070) (lf 16577667257) (lf 16577667257))) (node (node (lf 10551960982613777399830) (lf 900819991971561526) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 8264925065921484406828) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 972862741730230294) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 882806687403638840) (lf 3440925) (lf 3440925))) (node (node (lf 11879653513) (lf 1080987063388209219) (lf 11879653513) (lf 11879653513)) (node (lf 11953940561512599404548) (lf 9298122879135705120814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1974501) (lf 972885282054144068) (lf 1974501) (lf 1974501)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 90673421184014633310388236) (lf 8264852999531353325596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 9298059832039456702516) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 118757658394704) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42333143932939) (lf 1080971123422527516) (lf 42333143932939) (lf 42333143932939)) (node (lf 132504104607913) (lf 9372026939125384740892) (lf 132504104607913) (lf 132504104607913)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 6789194530728616263694) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 900818892795478068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 891797947766325260) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 891802891542118436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 963875884313002048) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 8855337969871575646252) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 792724804284579878) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 9076861041537218084932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 7527046286976412385308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270217) (lf 9372080995515052818484) (lf 14564270217) (lf 14564270217)) (node (lf 139104127590573) (lf 6493920521460625080328) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7527046286980775231620) (lf 963859941058854942) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864371) (lf 7527082316872943042590) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106488855) (lf 9372026965513663807564) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007221) (lf 7969786154746709934100) (lf 2007221) (lf 2007221))) (node (node (lf 5972877321) (lf 1008901984982138926) (lf 5972877321) (lf 5972877321)) (node (lf 12953526453) (lf 1008911880922333248) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 85221681266702) (lf 6241755165) (lf 6241755165)) (node (lf 8389533793) (lf 882796791798988838) (lf 8389533793) (lf 8389533793))) (node (node (lf 125906229502117) (lf 1008916280780783688) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 8264952088618760306734) (lf 12953575583) (lf 12953575583)) (node (lf 1876165) (lf 1130511270421233712) (lf 1876165) (lf 1876165)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221927) (lf 9297969746852769595420) (lf 131403519221927) (lf 131403519221927)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192090799) (lf 7305793433487435923464) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222791) (lf 98967322124340) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 8855301933377975222302) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 698140414741495816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 7969741119849947774998) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478020865789331144716) (lf 1008913530995081268) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548443) (lf 1135024765116842070) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 972862741596012564) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 9002893910262034235440) (lf 3227913) (lf 3227913))) (node (node (lf 8486322024707295297670) (lf 1144026466477916236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 9371810776238875213870) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 972878684984377400) (lf 1892551) (lf 1892551)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 819744752848519196) (lf 13355835527) (lf 13355835527)) (node (lf 1369155863667154990) (lf 8855337961075482624028) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130856783528134) (lf 7896125303430559924288) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584211025) (lf 6789194529629104635916) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013723795) (lf 139651064332414) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 9371954882630858309662) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 1062934733338279944) (lf 14564384969) (lf 14564384969)) (node (lf 1777849) (lf 1071939182068891670) (lf 1777849) (lf 1777849))) (node (node (lf 12819095703) (lf 1008906383028650038) (lf 12819095703) (lf 12819095703)) (node (lf 4362575901) (lf 7379508371979579588652) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 1107970730551590934) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 891813886658396216) (lf 3359007) (lf 3359007))) (node (node (lf 3154485291) (lf 1135030264486920288) (lf 3154485291) (lf 3154485291)) (node (lf 15369609413) (lf 9371954891426951331886) (lf 15369609413) (lf 15369609413)) (node (lf 1974473) (lf 1071964473856475204) (lf 1974473) (lf 1974473)) (lf 3178833)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 130304007577771) (lf 864783497901375516) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852101) (lf 8855355988668131672116) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057873101) (lf 134150821412944) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9887797121270128132100) (lf 1144003926019784732) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1080956280149770270) (lf 1466419) (lf 1466419)) (node (lf 14564237461) (lf 9298167929425630068808) (lf 14564237461) (lf 14564237461)) (node (lf 1675407238955417652) (lf 7969885230639977381902) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 118208171532423) (lf 1135014320024813612) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 1135006073419169844) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 972862741059141644) (lf 1826971) (lf 1826971)) (node (lf 140204310388927) (lf 1062939679261327396) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 9298077842039919706156) (lf 4362592311) (lf 4362592311)) (node (lf 1990851) (lf 1130511269750145062) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 9003074066341757288518) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3211639) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349391) (lf 9297933718055750565916) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 8855301946572114755638) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167084) (lf 6789077433839769534472) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1215997189164187654) (lf 1008913529518686238) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64325255864357) (lf 9371756724247253647390) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 9371954913417183887446) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 8707691946493453205524) (lf 2023543) (lf 2023543))) (node (node (lf 5973155861) (lf 1080971124630487086) (lf 5973155861) (lf 5973155861)) (node (lf 499763) (lf 918844286421270600) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 698140415546802196) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 7969885243834116915238) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1135017068199903304) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 7084369475098456277038) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 138000521101360) (lf 15906676901) (lf 15906676901)) (lf 3277113))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1543626759) (lf 1543626759)) (node (lf 7010555477762724118670) (lf 8855256896282189807644) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990904631520952460) (lf 8855446061760190873654) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114734831) (lf 891787498379329544) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171593) (lf 109962438402120) (lf 1171593) (lf 1171593)) (node (lf 9002857885867424759972) (lf 9298059819944828796958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 792718755695558664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310323415) (lf 7969786155846221561878) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 85837127663780156267462668) (lf 1135006073083625524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 1144037461929738336) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 747682760361295894) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 9002902917461288992816) (lf 3244301) (lf 3244301))) (node (node (lf 101716705222823) (lf 1080981565829988419) (lf 101716705222823) (lf 101716705222823)) (node (lf 1614019) (lf 9298059828740921819182) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1130534360702631992) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 1122313) (lf 864776894858919964) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 8265060165114212745244) (lf 11879702701) (lf 11879702701)) (node (lf 130856783495310) (lf 9371864829330008408128) (lf 130856783495310) (lf 130856783495310)) (node (lf 7584194609) (lf 7305793435686459179020) (lf 7584194609) (lf 7584194609))) (node (node (lf 3557007381) (lf 810742495423397932) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957927) (lf 783720904437121068) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 1107970729612066824) (lf 15101272265) (lf 15101272265)) (node (lf 2072827) (lf 9076861016248450646038) (lf 2072827) (lf 2072827))) (node (node (lf 8191210140077751713934) (lf 1080963973643788342) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 9297969755648862617644) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 1130500274499485732) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 8707836081472738623544) (lf 3490079) (lf 3490079))) (node (node (lf 11745452171) (lf 1135039058432458864) (lf 11745452171) (lf 11745452171)) (node (lf 47833655336967) (lf 7527091336166825705524) (lf 47833655336967) (lf 47833655336967)) (node (lf 1080990369708572840) (lf 108862053679174) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3408215))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 1144046259834699888) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512007) (lf 7379562419573154644020) (lf 13490512007) (lf 13490512007)) (node (lf 16040943819) (lf 1130533262130511942) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812293645844612) (lf 918841536836894748) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16174686383) (lf 8855401011470265925660) (lf 16174686383) (lf 16174686383)) (node (lf 1513262256791060552) (lf 8855446067257749012544) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175194289) (lf 1062926485121794060) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 900827139401121836) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 900815594260594734) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007711) (lf 738675560435449868) (lf 1007711) (lf 1007711)) (node (lf 8389566573) (lf 8707655926492527198244) (lf 8389566573) (lf 8389566573))) (node (node (lf 15101075615) (lf 1144014371850010678) (lf 15101075615) (lf 15101075615)) (node (lf 12953559213) (lf 7896071249239915102252) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 90170356006948) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 8707755023276515573828) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1134999475544096796) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 9298122882434240004148) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091621) (lf 1099008061853302892) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758472325) (lf 819741998096760862) (lf 13758472325) (lf 13758472325)) (node (lf 16308936883) (lf 9297933719155262193694) (lf 16308936883) (lf 16308936883)) (node (lf 990910679371776148) (lf 8855401037858544992332) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662517) (lf 6789077440436839301140) (lf 16443662517) (lf 16443662517))) (node (node (lf 963870386419851410) (lf 878301994572759086) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719541) (lf 1008906383364194358) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 1098963530625744908) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 6789194543922755797030) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044026257412) (lf 1135012667535679552) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 9298167914032467279916) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 1062940781927301158) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 1108015258624950352) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810447) (lf 8855220867485170778140) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 9298059833138968330294) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8707610875103090622472) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 1135014319085289502) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593337380) (lf 8855256897381701435422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 9372026976508780085344) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783987) (lf 6125057705276382412822) (lf 17114783987) (lf 17114783987))) (node (node (lf 237595) (lf 819754099167117364) (lf 237595) (lf 237595)) (node (lf 417835) (lf 1144024267790205000) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 792718756500865044) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 8707691961886615994416) (lf 3318163) (lf 3318163))) (node (node (lf 100617059377319) (lf 1008918477656555596) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362543153) (lf 9297978763947629002798) (lf 4362543153) (lf 4362543153)) (node (lf 7449927751) (lf 1098975076504469552) (lf 7449927751) (lf 7449927751)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 92369916755996) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 7896071240443822080028) (lf 1450033) (lf 1450033)) (node (lf 16040681671) (lf 9372080996614564446262) (lf 16040681671) (lf 16040681671)) (node (lf 17114718439) (lf 1098953083654373384) (lf 17114718439) (lf 17114718439))) (node (node (lf 1450125) (lf 123156577935456) (lf 1450125) (lf 1450125)) (node (lf 1499191) (lf 9371864810638310735902) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1130511267736879112) (lf 6510288969) (lf 6510288969)) (node (lf 16577896665) (lf 7969822184643240591382) (lf 16577896665) (lf 16577896665))) (node (node (lf 1302559) (lf 864791194952532022) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 6715398563727063498796) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 882790749182656534) (lf 2089183) (lf 2089183)) (node (lf 3424537) (lf 9003074054247129382960) (lf 3424537) (lf 3424537))) (node (node (lf 12416524453) (lf 1144031961552699459) (lf 12416524453) (lf 12416524453)) (node (lf 11953832472922519257092) (lf 9298077843139431333934) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175128777) (lf 1130512371275055172) (lf 16175128777) (lf 16175128777)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 756691609286066204) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646665) (lf 9298023803242437673012) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 1130537660177088582) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 1008913529384468508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132504104607917) (lf 9298167905236374257692) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761491) (lf 9372026958916594040896) (lf 1761491) (lf 1761491)) (node (lf 7986913395) (lf 6493929531958414721038) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838921751) (lf 1008900885470511148) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 1135002774884286510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 1130500272888872972) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703804) (lf 7305793448880598712356) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 123158188507292) (lf 918839888039215168) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058205) (lf 9371810775139363586092) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 1130533259848810532) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 9002983993249698086980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 6715389547731715719196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 9371954894725486215220) (lf 14564270277) (lf 14564270277)) (node (lf 139104396091565) (lf 1099009161364930670) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049477) (lf 900806791725080606) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 8264925058224903012382) (lf 1482805) (lf 1482805)) (node (lf 1098999269854576788) (lf 9298167931624653324364) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549813) (lf 8707601874500905631764) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825393685) (lf 900827139535339566) (lf 3825393685) (lf 3825393685)) (node (lf 12953526455) (lf 900825489865244736) (lf 12953526455) (lf 12953526455)) (node (lf 8389402717) (lf 792718756098211854) (lf 8389402717) (lf 8389402717)) (node (lf 8523751521) (lf 9002803832771928522790) (lf 8523751521) (lf 8523751521))) (node (node (lf 99517145063557) (lf 1144021520621748288) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 828759098861748272) (lf 6778560549) (lf 6778560549)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 7379508363183486566428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 8855355989767643299894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503521126143666995246) (lf 828737103596027912) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1433743) (lf 107213927809068) (lf 1433743) (lf 1433743)) (node (lf 103916265447573) (lf 7527136360068471586846) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 1130480481410842632) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783959) (lf 6494001593950499291158) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269907) (lf 963877534721294388) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 1144026466813460556) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 882790749048438804) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 882802289357127728) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707362447522) (lf 1080976073842098252) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953559217) (lf 8265006131814288850990) (lf 12953559217) (lf 12953559217)) (node (lf 6912794663) (lf 891813891691561016) (lf 6912794663) (lf 6912794663)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446957) (lf 9371810766343270563868) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966907023) (lf 8855337980866691924032) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 6789077436038792790028) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 138549740724348) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 9371909846634584522782) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777879) (lf 137997836746760) (lf 1777879) (lf 1777879)) (node (lf 2007257) (lf 8707745990788493377558) (lf 2007257) (lf 2007257))) (node (node (lf 10551960982613777399822) (lf 918834384642531382) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 9297942734051098345516) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 1130522263792844822) (lf 6510338129) (lf 6510338129)) (node (lf 3473693) (lf 7969876246530466807864) (lf 3473693) (lf 3473693))) (node (node (lf 12416524425) (lf 1080987068958376032) (lf 12416524425) (lf 12416524425)) (node (lf 13758963909) (lf 9371909855430677545006) (lf 13758963909) (lf 13758963909)) (node (lf 16175112361) (lf 1130522266879852612) (lf 16175112361) (lf 16175112361)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 8855148809891132719132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852103) (lf 9371846808334429126708) (lf 48933703852103) (lf 48933703852103)) (node (lf 110016382146554406048989228) (lf 129752774836304) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957888517) (lf 1134996726765027356) (lf 24740957888517) (lf 24740957888517)) (node (lf 16174686377) (lf 9372080982320913285148) (lf 16174686377) (lf 16174686377)) (node (lf 14430134419) (lf 9298122893429356281928) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 7305793436785970806798) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488019) (lf 1080971124496269356) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 918833291304992820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 7969885242734605287460) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 963875879145463872) (lf 1351843) (lf 1351843)) (node (lf 16980091037) (lf 9298059827641410191404) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 828753601303609382) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 972886377069412422) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 7895981168451274506268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 972888033719779464) (lf 7527136373262611120182) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307497500845) (lf 6789068426640514777096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 963857187447791646) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 8264952079822667284510) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 9372081008709192351820) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 8707655917696434176020) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155863) (lf 1008901980485607470) (lf 5973155863) (lf 5973155863)) (node (lf 12416622761) (lf 1080969474960392256) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 1062934733740933134) (lf 8389369885) (lf 8389369885)) (node (lf 8389533761) (lf 7969876236634862157862) (lf 8389533761) (lf 8389533761))) (node (node (lf 8412526040113757855906) (lf 1080973872671359048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 8855247898978539700270) (lf 17114341567) (lf 17114341567)) (node (lf 1876133) (lf 891809493645049904) (lf 1876133) (lf 1876133)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 131404458762415) (lf 9371756723147742019612) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 8855401025763917086774) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735783) (lf 882780299124572168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11745353871) (lf 100066833752118) (lf 11745353871) (lf 11745353871)) (node (lf 103915996881045) (lf 9298023791147809767454) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 738675560167014408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 8781397859094644441110) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164980977407000588) (lf 1080962877555081268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056381) (lf 1144031964371599446) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1062934734143586324) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 891809488611885104) (lf 3293449) (lf 3293449))) (node (node (lf 97318121824421) (lf 1144026463994478659) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 7527172397661583638574) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 1062950674377408539) (lf 1892519) (lf 1892519)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 819740898585133084) (lf 11208417415) (lf 11208417415)) (node (lf 1369155863667154988) (lf 9298059818845317169180) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 122059348295822) (lf 8265060184905422045248) (lf 122059348295822) (lf 122059348295822)) (node (lf 7584210993) (lf 7305703363693911605260) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 9298239963929923944478) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101272265) (lf 1130533257969762312) (lf 15101272265) (lf 15101272265)) (node (lf 135256306548920) (lf 1107967979624726550) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14966579351) (lf 1008906378532118582) (lf 14966579351) (lf 14966579351)) (node (lf 8389140541) (lf 7527082324569524437036) (lf 8389140541) (lf 8389140541)) (node (lf 15101305049) (lf 1130538756467507222) (lf 15101305049) (lf 15101305049)) (node (lf 3408159) (lf 8707755016679445807160) (lf 3408159) (lf 3408159))) (node (node (lf 11745468587) (lf 1144037461594194016) (lf 11745468587) (lf 11745468587)) (node (lf 13758931077) (lf 9298239972726016966702) (lf 13758931077) (lf 13758931077)) (node (lf 1974441) (lf 1130534361507938372) (lf 1974441) (lf 1974441)) (lf 3211601)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 130303739125925) (lf 900812294920405020) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 9298077846437966217268) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 138005084799056) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988683) (lf 1144000075715338268) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 1134999475678314526) (lf 3691421747) (lf 3691421747)) (node (lf 16443449493) (lf 9371954905720602493000) (lf 16443449493) (lf 16443449493)) (node (lf 1675403390463279156) (lf 972855590743834638) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782210711) (lf 1144008874291871788) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 1144013272673927220) (lf 3825655861) (lf 3825655861)) (node (lf 1728715) (lf 1062934733606715404) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678942) (lf 1071946878650286116) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1351717) (lf 1080969474624847936) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 8265105209906579554348) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 891803996086911014) (lf 1990819) (lf 1990819)) (node (lf 3408175) (lf 9076861042636729712710) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 9371720694350722990108) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925323) (lf 9298023804341949300790) (lf 1925323) (lf 1925323)) (node (lf 8855504637150434525356) (lf 7969669054559328321544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1215997190170861574) (lf 1080950779504255006) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 64325255864341) (lf 7084369466302363254814) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 9298239994716249522262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 9076626827968315326484) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5973155849) (lf 1135002774548742190) (lf 5973155849) (lf 5973155849)) (node (lf 499755) (lf 963880282695057480) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 1130485979774369812) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 972868784883367974) (lf 3187075) (lf 3187075))) (node (node (lf 10846928735012479320070) (lf 1135017065582231619) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819226783) (lf 7379517380278345973806) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 972874286937866288) (lf 16443547813) (lf 16443547813)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 3539327) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 9297978754052024352796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062962225558880396) (lf 9298167919530025418806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735727) (lf 7969885227341442498568) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11879440521) (lf 109964250382408) (lf 11879440521) (lf 11879440521)) (node (lf 9002857885867424759956) (lf 9371846796239801221150) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1130500272620437512) (lf 1777753) (lf 1777753)) (node (lf 140204310323383) (lf 8707655918795945803798) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10537312397) (lf 1135006070465912884) (lf 10537312397) (lf 10537312397)) (node (lf 2056383) (lf 1135039058768003184) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 792718756635082774) (lf 17114603743) (lf 17114603743)) (node (lf 3293453) (lf 972874282441506864) (lf 3293453) (lf 3293453))) (node (node (lf 11879653543) (lf 1080981571400237142) (lf 11879653543) (lf 11879653543)) (node (lf 1630403) (lf 9371846805035894243374) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1098979474550980664) (lf 16577781959) (lf 16577781959)) (lf 3342661))) (node (node (node (lf 1188989884648439812) (lf 878307490923020316) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 132503030849709) (lf 8855355975473992138780) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 8265105220901695832128) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722499121) (lf 882782498147827724) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537312403) (lf 819749701120606252) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 900814494748966956) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 1130538755527983112) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 747687703466000420) (lf 2089211) (lf 2089211))) (node (node (lf 1302685) (lf 1080971125167358006) (lf 1302685) (lf 1302685)) (node (lf 4094009373) (lf 9371756731943835041836) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 828752501791981604) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 9002983986652628320312) (lf 3522847) (lf 3522847))) (node (node (lf 15772016811) (lf 1135039055815114819) (lf 15772016811) (lf 15772016811)) (node (lf 12027736542807803314182) (lf 8264961099116549947444) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925227) (lf 138001997496390) (lf 1925227) (lf 1925227)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p29687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5485583df085613bc20650898d8e16822d2c5a51e421bbc3789088a173016c2cb50b78af6412a84fd0ab0af6427a85ac4270bf9426637a90991e3542ce37486eb2111423e3e48844a11b204c42150878332074a3a3c7470fb91a263f1905683ab04d478d41759b12075484385d5211e3c6c8568f0b0dd63c8c8468eff032a01642e684cd0eae204c3ca81c3038204d409d82e704723b347568fff02ea05dc0b987231d2608fc1248f051e3e1a24835508d8baa4232850c19500b241662e69058860b0c140e950879e2a428477f90931e3642543759086a15f426c85550a18bae4284785908b8dea408c8458f1aa14342ac78a909b0dd2428283fc5cf2095075678e81d5211e3c6c8578eff00b242b478584cd0ea6212c41a86eb0de23c8c790868f0e0e1a6a266c5d507be36246c3807f026a04ec014803120fe3b347568f11084e16d41fc840d091e128422a84cd0a5142c62688ecca15f423c78d85d5215a423478550ada11e42ae09f8f1aa1531dac3bb508fa11e1bd4785508f8baa0f7c215840d098e429a0eacf1d1e2a075484750a782663b32852c1950b9e070a851c5d72045075684d81d521433c8c3d4c5cb209507568498eff00b6426c03f875710261ea48508ecd03aa0c140998f0aa13f426c82541d58bae06640e981d503be078411c8f05213e3c2a850c5d70332408c1868f0b03a607540ef82391e0a427e33e909d878e09d2849c05b2136424c03f509b806200b4756849d1e2142662eb908ca12f08fc0e0508fa112423c77f86eb212b3c542e781951e36016c79185970fd21f8440988490f2a1d440e1807f05ce0bd409d80311d9a3ab478880f11ffe04a40bb849909a5424e3ac90918f921fac82b508f9e36175c844908da046422e09a8ecca1133c6c843c13f1e15165e1eb85cb09661002003c2552039001640987948007165c336400180ee3bfc03c8f150b9e01c4749800300020014003823f20f607040b387970f921fac20084b10966049c1838f22a10b09040e044db87aa16ac1f544d989b2145c26d5083891e135a840c75700fd41fe017802b1ce141f62e584b908010c5e0358086862b0c541ac8316a0f7065411f81c1017641e63c88763907e1d8a83bc4c7081941d6007800d02450b9636786d1024d0b86172835105c13f962b0840509a520f603d8fe4904316143608821109620f2839c5670cba1c7a7f9c3c11fe541c61bb837106e62df2837d06f0e721ccc5b1506f96b61cb45ae412b8a2614341de8722824f04ac00b8126a0431b448104645887211da320c0f10209162632285890c811e6e418879aa0db1264294506b8c0619b2834c3b9061d419e0788124a0cb161c2c4866ca0c716ec7ee506190921f841ff41a3832600d410781a2a0bf040c16f485f8bc207523e3c85f069a1f543e3485b85f6216c3dbc8470f6d41762488696a0b7066c0fc8026a097016c825505985de070a82bc5cf07ff0f5c1ff50558f0e20b441b5053833217742d050518fa61d423c1c07f0f06212c3a947a7907e1e9a827c8490f45413682387f4a0970f5c1ff904980fe1f84424875087d30f541f4504790921f82822c5150a4e1172821c193034541063c688490f7540fe35c87108e4b15ac1e18724a07b15041f7845c8dc31bfc2b186e10e4540ee0a483a7021605b281cc3b70e271bfc36387228d531aa42d045038dfe0edc2af87230bb20e2c29e87130c0616e2229c55f206d113e227850308a540de37f83b70e4940d625f90338e961de2818caf50e522bc2817d02f1916321c3948c88a05f40bc663872d198940be3988737199140b62a38712a05710fc38185670cc61c941ad860a8b731bf438887130d2216e42d0474380161d0c3a050298dfe1b1c39185170d2d1d9e4238766a04f0f0439350258b6e076c2fe502383320c0c0f081d2a0430ef439044c5898a103280fc5d703a540760cc85d703be074280dc2a906d940662a08460a02f0a8c18847278dfe1c9a3dec82d0f7940561ee819700a2009a809c48f0a5134ee2a085289053212441447478e8e20e269ccd3b1a7214a2808c5c100a20fe2807c8130fb91e2e42587828e931d243c5408f82a2023a806c53b1ff310e422e47759ff21dd2805c5bd0c7d402637f8724a00f1bfc0ea85dd0bc21c9a802c5e103a5400e0cc81d4a00303d40914fff81e2048a7fec73517a53fee06b82629ff3215c40a4ff7820203fc0134ff5835608b27f9c6ff0ace19ac3924ff18332178c0ea4fef8a7611727f6c7db0ebb20fc3ae4825907e20927f5c3911fd31bf43894fe790961f627f2c5e303a53f8e40a87fb90ae1fea7f0c76b102d1e6642787989003206c400474b8e961ffa7efc7dd10261e22390c6ff0e413f76301863c9fb707dc12f4fd983ee18dc0d6822e9faf1d344284fd5867a0bea7e9c19b033a0db27e8c1f704653efe1ce8fbe9f9f1f343b5c84f0ed53f360d4838d04591eb642787ac9f970f841f185289f93184410b4fc785463f160fb838d06d93f0e0a3853702b13f0607c81429f7f0a7c17d481f8f021f4e424878c8e9f1d3c3e9473f8e7e207c2c247a190621e823cec8570f393ef607880269f77123c254484d909e21327dcc7cb1f6f215c3ba477d90361df242ac85710a91d363a687709f6b051c298837502b13ece0a48553074205b27d8c60b06ce14a27d7c43f08e9) (ReplayFast.packedGroup 6 0x58472183d101da3c6a1e8c00702c2390c0368eff00d63b341768f150b9e014c1eb86e90dde3c8c79084b903ab1a3c36284031081058678a80010836105478d8f110dea12741e840ed800e01ac007c1371d99001e78a8001081e001c37a87e8800f3c5400080071e36106c72180e900023c6c2098f11081e106c7218f0b001e3bfc03385cf01da3c8c25982ef20b21e5c3e488450d8a1a3c79084a30ead03b678580011e36104c78885b5081e0f7420d8e43008a0fe40078eff026e3b342a086e501da12640b085f7010d05860788f05078e36246c3816105ce04a426781c5887214a20b0c41b1c86019c2098f11008a3624852878d10921eec19284e7055e19040c4817f02c2062c1728711205d003e02281e3010d001e7858f150002103c37486ef1e463c842e5868f03aa390c0078f0503da169475682bf0fce3c4405f8833109220ec00385d70ba23bfc78f82ef2179001e3778f21057e3c543748f230b960f5c0038eff00ce0bbc0ca86e91e461bbc790868f0b5602fc41b8833105a21244118793107616140e290bd0d8617fc11c8f1f0e2e1a1c3364007a166001c0e9c4790a3211f2007c6ef1e421ba479181d31dfe175c00741d3878e1a3c2e5806705de41643cb878d0f92212442287bb0d8a0c9425884b9055e0afc7668ead0082419c0bf8640801f1ba479186ef1e421a3c000840f0332078c0e881d30b4a0b9c75682bf001e02fc3f38f10817f16ac34f400f8dde3c84000840f03c608e43748f230d1e172c41b8833105a21243b2883b217a1b1478f84b109720ff412d8ecd010e3a4c00780bf02ce04923f4cf1b0836104c7218f1103de1f9e0228086880720b43f384028ec321243b047d9907e20aa3dfc20d0b4e112c85d47478e0e1862360d04f04e509d60ca82748b4b010404341d59e16000420a8f11093a07522cbc64f0f2e1f2441743d183aa3c2a167c17302490b2e2b38fca83ab04e475640659c86078c032403390ae1efc1a640018066000403c806f1d9a390c16586f503a90b2e0378e4300f21692000c03300a63c543a3800100d601b47668eff0b9e1bd437586f11e363c8c79084b50b2e1a3c17a908c84af1c1c5ce400180661d1c78a8d891b0e390c3ec8eff0b9e1bd437586f11e363c8c79090b909661a3c3f4881310861b1436082e705ea1c5c38c8ecd1e3e00042e88f0503d61a1c09d8ead07a20cec16582cf1ce2095c80fc25106d939c6336829b0c12180c0738234800301c4749805310721e34424875100fe426c0008f1a9073065484b48078aba15e23ecce4300ee3b343ec81d48fbb1f9426647d98dea1d1e78a80531e161d1c035806d1d9a431477f8ecd0dd2426479147479e163c5472190ab0b4a01dc8498efe8d3716c430186830c7d12be2bd83fe82eb0e4416d40ed9e161d5c78d403382ea390c01983df0baa10b420684b10e8e07bc37a86eb0de23c6c7918f210d1e39c485180871dfe011407685cd1e221f743ec85ab1026212c41c8843100e1a6c25786c09ce33c6c7668805810e01040988eac8e8f10b47858747100a41dc8638f1a906b066441e48058e8e3c2c21680651d991d1e78585d507be10b420681e303da3bfc78290b10e8e134479185cd0fc7065407180dd1ce23a4c045823f00be07143f0d07901791d1e0f18eff1e1612c47668063026e3c6c37486ef1e463c842e684e9a0b21a3c362908f0f2d01960438041025e3ab2019c1751c863c5401981ef0dea1bac3788f1b1e463c842e584b30d1e019476690a31dfe019c2cb87e30fd21f84425881310921f6441a8843100a1b04076808708663c442d5869b095f1cac27440ed8052011426d8f1080cb172c1eb806520fa1fa440988430d8a0b9c17a8eff0332407a019cf15218203b42fd85e9086a3c6c3a38eff01c600cc73844ab8956143c257403381d2037478280331d251d1e0cc81d303a20c3411c8f2301c639c406e8e9300c2022c83d40ed9e2a430478587471e36432477f90c703da03b478250c99e36078c863c08700821d5e09e8eac8e8f0f5c37486ef1e463c843478747010e078c77f80670eae41623a3c029008a01047888ead0b560afc1f587470d3d43067858ecd218210d4862c1371e35430e1c3822ca1833c5476680651e1604dc0978f1b1d5a1ba40208f23010e078c84c8efe89b31b5c26c507b8fca165a076c0e301da39c23f2c0bd0ec61f923a0c51f0a32134a076c03301ba3a4a019c5cf00ce06541eb823f0116070483d878f0f2e059c42587c90e821fac20084b120ce049475680ed0066002a344c7d91096019c3444275838209d4827d04f0f1916062c0857b05da070a848c3dd00964242846c7e9211a1b1285fc43908f542f637486ef1e463c8438c868f0d8541660ca9058a1630bbc17690b11e4542ee3008616a0ef17541ef842b20ed42ce129901ca15f164c2ca8026a13f0bfc1b6509987ae0bd483e90a5000b00143f4509587be16c40258427212311641fc4f1d8ac214a23abd0910f2d13161ef85d3085613122d2d0a71e1513362e383fe82eb05d42c0857f0af6169478e90b31e46426477f8059213e3c2c37a86f11e36425479083df0baa13342d587590eae3c443e48813084e21143ca840d038212c411c86c10e2e1c6478f868320d5427e02c82ef03861e344248751215e01fa84cd09f21323c2a84fc5d7213e)) (q (ReplayFast.packedGroup 6 0x3a407180608fcb07a4021806d20cd0186030838d1ed23a24119808b06c207ec3f28fab0ba217f433784af1f2a0f742d086b50ffd42167918f252103010c0f4907d8b6e06e241fcf9f010a02042078f231e4a010c0748f691c5a38ac8338f43107e41ee06e8ea09e473c8c2198f0b0a8210e407184609e3b123c78e50798a82133a791cf95007a16bc7d480e91ed203740718ea11f4e3a2420e8209088e022c7915077807a16bc1f582bb0e931f7c3a481a4a0db0824836507381163a22836c5af20863f7c1f550678bae16dc84381d1037616140dc505d8b8206ea82bc35b046541362e081b8a07f08840dc502d893a3e52344c68907d5119601e83ea88bf117c2888464a04f173c033824109a10f9e01d83e6a04b178c06781d0a0473fe421c850d08e9404612d85dd2005401e12d882ca00b0eec1894ff18d0212227f6c3b107a512be01b8447095d1fd63cd87c0895f12243fb87f51fce411c25747e580c2133412187e49fb33f9c1f34fcf83fe16827e4c51d0a4e11da7e3c56902f93efe2b9848a9f63169c0458037041a3c8e04e8fed07d13c862b6818e9d5b3ab4244453b8a7615e216ac2d509493c7e40487689e3714e42534f158d0241342444f1387a60d441874ac1821e04345604005838600142004f118ad23c3e1dd817c9e1701142da83f89e0b022c11f88308fc31f840df484785da211a77fc199004d3b362bd83e89d5b1fe43ed4e938efe142a738c5bb099d390e037881a9b1315ac0be4d878abe15e26c2c43d011d2e766c18d850a51217e22383e8895f12bc1f448578dde12b2427c4471679212e7f383ea9093176c20648478fc600144064845878e09d2421c23f0116173c418484186422ffa41fc0610fd5134626887e2907b17cc37486ef10771a5c2d048378a2e147c23b483387720c42418c0bd20f207023f5c7e30b9e08fc268c7eb09a20702417c255105b17740e8482b90563c5c2088f129057107420b8f0e9027143440948238bc6103240dc5d50819204e28884768fcf10bc3f348118332401a407c7031f61202e1c08fc883ab17440ea47bf8ce61efa3eac0591071160603185808a071bf481f44538a06114a0acc14702b105a60a4816882df05240b747098df21c220d3c193034d06860c981a0834b064c0d2415b828e056a0aec14702b905560a3815482af051c0ab43e787aa0f9a1f6c3d507d91f2618e8fbe82e305240b8416d829205b20b5c14902d506fe0ca81be88030f5c20041c1832a070238dc6fb0e3509e613c8fd88f731f543dc477f8faa1dfa3b9c7d50ee51f1640d87c48eb31f243ac474590261d123afc8130ebd1fc641887f08f5f211c3d747c3909e1f0a39ec84f0e791fbe42787ee9013215c40447b390ae1eca3fcc83f0ff11d6e425875a80172124005450b9022142a404c8090a151f16407850a8f87202c285434d8f8a0d323e0c7c306991cf63e0834c80171cf400547458e8a002a266c0610999203603390a4900b106c85c47ff8e0241720d1c5a903451fa637f90728fc7019c82b47bb8dfa40b23cbc5d720491a5e38086968403066c100471f8dfe1c7a391c6ff0e4507460cc81d0839f06640e74165829605920ddc197037506de0cb81b68373065c0dc460b8e06182a388c6fd0e211c3e37e870e8e1b1bf4386440d87be1032156c19d055905f60a6817c8e2b1bf438a43f987ba0fe225bc077096d001e2b3800680d7177c035478d80ee428a3b8c07321651b861de86e08e4b1bfc392476580f63fc23abc3dd202103060608026846f15f4327423184620d4c11b46c58a2211ea361c73318651a7e04580bc8bc3180c31d45cb8b7642422c2c3b91f8d13a63b8834d10361f12268c7c90f2d133e21c8460886301142188316896f06641869004896b03840e9406583320192259cfcf07911266250906c87d70f541f541c3832a070a23ec07703320c3442f40ed833203b223cc0d1004d11be29c85788807065484243058a161ffc423880c81db0c0c41e40658bc20c12007c8132101001e335902680030004207800f000e0194766807901da390c0f785a50dea1bc40438045095503b600786f51e36361c6c48001081e001c1ef85d500ca3b3403c84211e221034265856101d9019600786f11e421bac791868f00ca173437a8f1b032a018c25b82f50d8a2104416879303850ff632e868a81db16d407643d180f241da076c0ed02763ab20b0c46f0a5101ae1ef807909a21032032ceff001e001c2ea8001081e078403d90231d9a019472186f5100a3c6a032c00f000e175403d908a801f019477f800f1e46173403581611d5a010478580651dfe001c2ea8001081e0f7c035806f081a42c404381ed0fc63c120b0c1611e3604f478541d583da0f42007c06b0002103c00385d502c23c6c78583df00de1034268800e82c33c2c0328eff000e1754000840f07be01ac037840d216212c426290771e463b342e680630dde13a4790406b9e16001c721806b1c863c2c856800681db013c1fc84a1038901ae03c90a680cb3c2c0038001081e019478d806b03c61d5c03d85a480cb001c000840f00f63c2c83b8ecd00ca03b4003406b80d6390a076c07b215901ae003807b215a3c2a003cf1507ae001c02981611c8601ac0368ecd1dfe173c0768f0b0dea1bac3788f1b1e463c8425a82f503a90f4634385fc81db) (ReplayFast.packedGroup 6 0xe47368ec500c642f2425c02d08420faa3eac2bb0341018e7918ec480c300e473680631f021e3477e806100c63e043c68fab1e4a1f544258f949f570134845484b9dfa00e4736849d1f551f560318f810de23eb42d6909d007239b4750805520f6127e03f884b0ea5018e01c8e6d0faa3c940178ea100aa018c3a9878b109e3eb409f81391f52127c76244658b5e11923eac0391cda38b471581db0faa41cc02690a48fab00e43ea8e6ca0cf159c391502d809a16fc16c81baa03b1ff425d46098c1208027d5c1351f511f560998efc8f270ef439147498056015403f4689805601fa234c04702be1904157874907d50b460af80f1017b0b440824089817a3e7c3c98fab017a3e7c3448f690112409c7a140898faa3e547d580bd1f3e171c01c8e6d011238b4715807308d21f96792802f209511a602884688fab3eac05e8f9f0b8e00e47368031209502f601c8e6d017a015c02c8efd211a3d0a05ec0bd213513361048272817b02247d38075007239b47168e2b080602f4017803100563c947ca8e89084e1d5c40d84a108aa3c72201c0391cda108c20f902d1f5102f63448f691f563e9c33c80391cda01fc3a987551fce1fe420180bd1d11100e201804d009e3c948568f948807100c244446983b6419a201c443088e3e542da884282c311a40b043018b92100a05ec0db01131a247b48fab007239b4750805504861f947c0909d21561f4c82387610faa3d0c2eb81e1017a02240458e89099a3e7c03d883503a20c0413181f7203a057c02380b508863e9c33c90a300fe12243fc8754a03b3a843f28f81007239b47d586891ed242ac3e987d51e861e3480e50ab8fca3e0484e80391cda01543a8907b00fd427601c8e6d005200bc0168f251d8a422e0f385b7162b0b440dd47e5807239b43f28031005a3e54762849d211513363c984cc8fab17243ea484f857a2c523f2c6891ed23eac12180391cda015403187550f4e19dc84e4063807239b4031807e8d131a240f58f81109e00e473680638fca3e7c7d3841f08463e547d4849d07a2018a3f2c0391cda106c20a87e4a12f110c842c5af07d13efe2e4802b212d213e7d5868903be3d0c01c8e6d01ce3a24015909901c23a82344c0e71d123eac01c8e6d1f4e1a247d48423216600e473680e71d1200ac8558fa70d123ea4211807f0eaa1fe4858884f0b6a17542fe866f1f7d1a2607390b1109e00e4736849d1d8a1a2484290bd82723e0258ac5ad03491a2607390b1109e127476286891e4a1bd43778f8105c20aec58a484f9f4e3a2401c8e6d1f2a117c20f884ea1731f7c3ac807ea1631a247928fa7081e00e473680e71d1200ac8558fab00fe1d4c7f390ad21723e52856c5af10bd1a267d390ad1f2a1a240738e891f56111c22f82910cea2d2a856d07b0d1216dc0738e891f5600e473690ad216242e621390b39f3e429e2e390a6a1630a442fe50ada0f6039c74480391cda170c2ea8f9f214f00ac825507b807239b4842907b1f023ea484790a71f291ef621d860a8d1316dc0738e891f5606e400680511f2a1a247a1908f0f791f7615183128d1316dc0dc804d1d8a01447ca81b7007239b40738e89005642b47c0908505a61f747d68f9f0b561a22856cec5007204e4736508f8072423c73650ab807239b402c80551e861dc475050a7893a429609c8ec4a14700e4736840f0832108c7cf8fa900f6428a3f2c1391f2a1f947d450a389de206a84dc7dd1d8942662e48059212f0924849c07f20a20702848c5c72095423e20f8fa6a03b018477e4f2380723c8c73647dd807239b4096813b1dfa0f447d447bd807239b43b8901d1d4208e402a808b0fba3e7c01c8e6d211a3bf409981350f7a3e02846c0391cda1e341e88f81211704fc7d450858f7a41ee01c8e6d08463e9a839c07720cd3c8e09d87bc9e0b00e47368133025a3e041688ec49087109c1fc47e78bc607423dec6f51f511e4e01c8e6d086310647d34061825a3b1201cc0e300723e9c74480610f2610c421a808688633a240748f69008a010c7ca8f2504620824218479381d23da4029806f00da01a47cf8f4310863a823c3c7f9091110c6223845f160100e601c81ef1f01018e77e812f1d8900ee02f8f04807301840748f690f0e3d0c01c85cf0b923e7c7d583d108e23bf4750806305da08fc0df87910ec602f40719072807300ec01c42bf806a0824821403b80c2168c01d8f250b5a16bc3f3403b81d23da43c38f4300c2010c0f4831703763bf415782ed20f63c8c3c9403981d23da43c38f4308623bf4176907b0f1e1e4c3c587bd00723c9402181e90b6e06ec15783248073018401d8f95093612747d68ec5057e00e201dc03b00c110c60748f690f0e3d0c03083d11f3e019c06e8ea110721e3c3c584311f2a0c5c792803b807600f476281a5057a127c7d6403b80760aec0d24317886a010c0f483168863018424d849d08623eb476281e9057e3c9401cc039034941ee03182ed03851f9e7ca849b1f591f9624e8ec48f0f01b403080e91ed238b4715843503c61f942eb85a50fce3c9437790871d8a3e542d7803d1f5a0b9c16181a50f0e3c8e3de8325878e0c9241fc043010d018641f806100de3c8c7928043085a021a41fcf2303d23c92030cf9f1f52018420b8fa680c341ec7d38f231e4a07a402185b70376421441f8f9f032e))) (q (q (ReplayFast.packedGroup 6 0x112c2d380371b6e34044d883e9010a1f7c66e875921c1340620a81e919b91fae1aa83670466149c0a7835d0a2a054486c90dd20c209748738197202a43b4013846307be43d46858d011a26345402f87eb082a07a466650f5841a43dc47c50e786ba0d541b3823321b2418412e90dd0a4e053c28a815121ea083487388f9004e0f7423190f7a1d6112c6cd823f1a6543d66858d011a0e08fc10588f8a1cf4374106835506ce08cc86e90610b1a149c28e851508c211dc87590e721c943ce28e83df08ed43b60a7815121d9418686e835506ce08cc86c85270a2a1184238814f02a243cc10690eb21ca11241ee90151b4637f401380010b9e019c2c681a307f21e042079060a1e7053c0a88d190cfe43cc683820b21d643941ee80270b1a233448a85f907f143ce2388d151a32053c0a88197202a009c68990e5082243c647189cf0bf226c2877d05100fd43b60dc81970b16009a875c14f02a224244858026a1cb439422484451a25439668c844b1bd143761aa8367046643640a781511b4e4374013858d21ca37c48738e050b9e347c0cb8d8d0412233401a858d21d20fe4207904b010a33d2874c5270a2a1182873c5270a2a109c23083f8a1cb0d541b38233032e363468f82090a4e14541f2846321c6242286ec35506ce08cc86c8d1f0a4e14541ee84631be243748728d8ca1bb369c1ef8e050b9e0f746f880370b1606e40f48cf5082a412a86cc527029e14540a88199004e0f742c5846321ba347c87390d91b19439e1ee8df121cb082448590e3888e385a86fc3dd1be216bc104803707be381446781e319ea105486f50e180b601fa86ec5150a4e0f7423190db0a2a149c1ee84630416242c86e8d13088a346286ec3dd21b9437e02d82d8a1b7162c1ee90db041a242c86ec44b089237a286dcd0721b3076c0dc48f9829e054447c88f7004d435e1058d06a1ab04340b550d38a8643461c88502a19f0b4c0db46298132056a30ec61d0c521682866c3970a9642c47f486a32179432e3db87ce8c0f1c0c3038528a193066c0cc825ca18f14c43e350c58232047401350c18aa21bec0a385310f8542f6313861b0b4142d62a785511909086e0b284a308bd085610d833f042942ce2a286ad21630e5c3884f818a963e0284dc37304d2426a855c66b04c1099636785630e450986132835b04c142960678661050e098a851c6cf0fd142763678006a13707d410b508f8c5a116a846c1c70629422e32f907b87824022839c38b1fd1404641a81d2a00f110404745918b7a06e2001c59100053f5e10282c49f7b0c0c03b8ffe9f5b159c81b4fa98b7a06da7d3c6d10e453e7e39e87b505ed3e4e7c98fd702b93e560fa826b042d3e4e30a85330e113e061cb8fe8858f0d1c10282c69ed3197c8104f438cc2033c23d462b88820314047461f8c56187c2d04ea1872a3a82782c0a51e093c8e0fb827d019e19ac7914f2583ee09f4791c3c104c53c1604f80269dfb0a8c16f4ec58f6e1de2750c53d15593a262de81ba9cdb06a416e4e43891e1352716c0f905bd2ab63178fe8908f18c405682328f831f043d0824c88cb1bec35f829f08c91f961d683af15591f1e07e81588b030d8411744a1891e1292236c35b045d11ae16e8757094911963e3871a88ab0a7c0194431856e0862201c5d7039d0fae0e3825c82c716dc0db40f38b5e0afa04dc42d1c8502362da90b4811316cc2da8f9280c300f44278fdf09b500e60388fbc800b018404480391cda38b4715847308d60014018802d1f2a12647624005800a022403084711f3e00e47368fa70832026c03f4005811201842388f9f007239b47d3841908d611cc04d80051c5a38ac3a987511fce1e2c82387e307fe3d0c2bd819900e6077c0ed81e11ed23c947c082bf005e213c82181a51d123eb410182bb011a3b1402384a31f2a0fa422180b502c63f2c29480f3004d0b663c182be85a315ec0e0409b8112018401c8e6d00b6026a0b9c07320210016030808908e23e7c044806100c63d0c2e7907b007239b400287e481e3157c391400580c2022401c8e6d000a11c42188f9e800b02240308005013711c47cf4005807239b40028ec5005a0224030806320fe3d0a002c089013601840318f43009a422c16880f10b9e00e4736805900c205cc1678fff09620b9c00242d1811201840318f431dfa211c7c0409b80c201c477e800d0b6e3c140dd406380e6401a030c061080600e47368ea100aa0b447ca803100fe1d4c7f380391cda00c437884db1f5901867c08061080600e47368ea100aa0b447ca803100fe1d4c3ad806302a6057c744808b0136111c7d34061880600e47368ea100aa0b447ca803100fe1d4c7f3806300c2013479285af07d5018620180391cda3a8402a82d11f2a00c403f87531fce018c03084651e4a0fac16c85ab1f59018620180391cda3a8402a82d11f2a00c403f87510fa61d4c7f3806300c23d0c3208efd0b020faa201c2d1211e3e52168c06305a212747d442d180c63e9c201845509423a24031804f007239b4750805500fe04d409f802f1dfa3e041688f2488ab1d4482384a11d12018c02780611e8602247168e2b0b6a3e9c20187e31f3e210c22a846d0931128601c8e6d0056018c0308f43093a3ea42508f9f0b9e106c82544a18b6a018c02788430872018c2da804f0942210c048846080c7) (ReplayFast.packedGroup 6 0x14540228463008a0834872808295470114020868d029628d407e86b516ed24f6666804500821a34377892f8a2a148c25347479d5a0fa212bc2570e8e345403e85ef01711d1e12b80850e8e106468c47478052016c03f87531fce1e2c4978d070b521d1a497c029029e054480a804d1a26340c2d3884b09b634743778d268e8f435c8218d068bdf11c407543f387e62e4212bc20d01720214014835506ce08cc293814b0a2a0d8c12b819f032616a415f87810bde11843a383d700b60b6420a84191bd2387402782e31aa60b0c5168b77012a03ec00547478bde16a415f8785104a083403e80eb08e237f4706867f08921d1a2f7c5a9057e1e143ae820d005217bc04e800905b201f407584710dde209e4138dfd08463802413c419083638522f7d0e5009e112424d8d53060704ec70a4257841a02141aa83670466149c0a7851502a20c0c2f78257202a01340d781e708c61a34413844b1b9604e46a748fd829603f451a4827829628d45bb80fd1a9e17ec3778b9108423552346c5150a4612b212bc20d00fa0d541b382330a2a148c0f886f10e2a364c12b844b1b021bd402784a884af149c28a825708c6013c6a086f50276362a2f7c20d06aa0d9c11985270a2a17bc230800108922c022f7c20d06aa0d9c1198527029e14540a8901508c64394580430380fa02e4181806301d50c0e34680b9010a076c18185ef0eaa11c43fc80011b0619fc224841909110c0e34680851a56022c10680290bde1d4c3ad809d08960c0a346c68d03b607846bf468d81721744042835506ce08cc0a7815100c607448438827202a058c34686550f2e0cac2078d311b96112c7d848279afe1e346ad86f5026a362a346c01306aa0d8c02685b702c6414c34686a705bd1a361b1852300ca433c34b40b986ce0d7405c80cf04c519ce3c587a48c97192c028804519ad192e67280431b01165e6a881391b9d0fb6689841f1a310c0e6c0804f059f35040a7814d027204b46bf8d5b0606048a05cc08506aa0d9c119859721ae02e433982cf07da335c325893d1af1192e2cb82cf07da335c1aa83670466021405c867321ae24c40f08d7f0bde1d5430bc7a7078e09da2f7c0290a4e147428a85230bde01fc02d8057027e2e746ad83d11b1517be09c813f026635046c58d5b009e0f446c084151b050fb62d483ed059e0d541b38233010a165c05c86730c02435c0d18785104a185c2248ced07da0d541b38233010a165c05c860121ae19cc2d481a30f0a209430b84490f4e09cc1208da321ca0214293851d009e11d42f181d11aa6078409c8dd287db0b3c1aa8367046602142cb80b921ae145428e85270a46203c0148d07199a16a482187810fa60fb42f78d0b00b20c022f7c6010ce6341c2d4802920861e040c9801100260d541b185d703c2400c688864b1a260f54413873f0d1a16842d985ef1a4e0b7415e8b7a904f17142e38d291a2a13143f5c13f1a39192e6888d0703260044009835506c6013c2da8d0305b6168415d868d11fa2d9439f85c50c9634a436d8b7e8f7f340c0968d0487db0d541b38233125e209a167c35506ce08cc04285970172435c1678d070b520114339860100520fb482142cf8a2a149c042804508c60d541b382330b2e02e4339860121ae0b3c2d481a307db1e1441290e50c2d0b3e0228d810896020e0418b008173435c6c885a91a4600a4293851503461e143c4875d201e0fb4022804f19f235642308e1b0892149c0a7851d0a2a148c0a68b6b1546027405c8d39027604b47118d7308ea131c16743ed9a4600a46fa844b07d9165e042835506ce08cc293814f029614540a89015009a118c2cb8df51a463564225820d146a2c040d780fd16ed165e28a852702a2053c80a8463010a010c014835506ce08cc30086730fd61efc6668597104f24c468547bf841a340422585a70f7e2dac4138241201e0fa44988cd9083e368a680c20d125e366c498c5d703a124be1208afc8fd719cc026804302a2053c80a80290fd608344978ce51a9e24c46cd893d8482172402c8273209e0702498c151029e40540ec81391b9524be22585a70f7e209c437d00f07d91fae3398601008633342cb81db1a15165e12085c900b2165c0e0408586aa0d9c1198527029e0d7428a81510fd634040cb819f202a43b4042802708c60f7c77f886f041a436c6918d131a2a342c12f8673048224f40f485f9199a1054497486f8a2a149c231836702960d7468f8e2503b6097c6d38241126202644374eff86aa0d9c1198d0102a2053c28a8527202a118c87590df06aa0d9c11985150a4e05440a78d01202a118c8758197004e02140cf87eb06ba436c12f8eff21b134063f5835506ce08cc0a7835d02a2340487490d721d6437412f8199004e0f7487283dd21bf347c8718df0a1bb435c875814f02a223e486c8eff1c4a36341208da70332437c0134eff91f243ac293814f0a3a05442248e1b08ea09041ef8eff1b45436647c814f02a2347c69182411a16066401383dd21c9435e86c90d71a3d4366104820d1b1941868308243047e36a2830c5270a3a14542918d2d048234e2680c35506ce08cc29385151b82340468647eb86aa0d9c11985270a2a1fac6e08d0d010a34062308d7b041e43ac2248dba810b34346e0835506ce08cc293814f0a2a05440cb901521da009c2318db307be)) (q (ReplayFast.packedGroup 6 0x1e443c587a70126133420f80f3000113366f48d810cf21332049c05906021e443ec87a70b9209042d8814f06aa052c28e851502a205340cb8027146a19bc13a864f04e60f142ff8203031e190c0498578946b103c2d885fd035618fc2c485ff10c2193c33c8e15084237a24eacda3083e366a49ece1b083e37d21f3c0830b620d9c0a7835502a2180c341863f0bfa08b40d58197004d09de04285d5010616c41ef852706ce0d5428a827708ba0f9c30186830c7e18ec11681970b42122e351871087cf00ac1ef814f02a2122c0cb8027009a24f402c807f0ea61d447f387d30602386c6fa8d59088e0f9a49ec48b02a2053c1ef8197004e013447ecd43025a04ec6ae83d11b49122e015848b1b46366c6bc864d81e63f7c856448b8056016403f87530ea21e2c3e983011b2203cc6fa4277810a0d9c0a783550a3a0d740a89015084e08b42f7827700b2015c6d48d791aba082403587271b5a1c645cc427782a2053c80a802b00fe1d443aa88290f4e1fe447e8da31b5235e433c820905b2122c13b857d0af61ccc32648fd805601fc3a887d302a2053c80a83011b22082416c8aff0b5a07c43788e2e91bb00ac8364871805600c4689486f8de21c42430c3550a2a024a41ec02f0056341a402c05b209220123cbc40f032e0d541ae83630a4621bc20a84211c0217442fe879703ce1ba441e8d9f1b9e0c441e988611c2121be207819706aa0d741b185231bca106c2e885fd0f2e37b40f386e9107a366c6e5831107a637e4430c2ef078e25aa3a3cd59025a35ca0d1c12d0346359a2c7c5270a3a11d2263c3f1004d0b8e027864085ab180c82941a7829e052c28a852305aa04120d1c14f029a131c0924191836608b2042cd0d0106149c0a7851502a2069c042802707ba0f7c6d98db71b7611742238411136206446df843519ba016c0d186830b1e37120d1cdbf0b3216c41aa8515012618ea0c8c4df1b76147428a85790ae6272a07dc3dd0a2a148c37884a481271bbc3884085810a36fc1aa8367032e08b42cd80830b623434293851d06ba14546dd80931b661174223863f0d06371480489d50e32372426284748127065c6bd803506aa052c1b1849d1a8e126c6e382e30b5a0b0c43888fb012621840a58871033236540cb8d7b0322068c0d28cdd0f12037469780fb00be1d12042c083010a065c1aa8367045a166c2d885150bee19d631e86198d5a1c42042c4df034e186404185b10a4e14740428cdd0cea36dc21685fd0d06037423d46758cea105c6dd467589be021466e8d0d032e0d541b3822d0a4e052c28a88cd10ce237404c843308ba2382042cd0d032e35ec01a81991b2a0d541b3822d029601644668867010a026420788e100fe1d448229047084e1f8c6db4619829e0544857458f8cea12ba278c719192507662c78642834f07646df81a71b6634342788cdd1b7616fc2108029029a01346bd90ad0fbe1d6403f813f026a01646d78d5f1f7a36522dfc13b1a8d13c60d381d9008224ba0ecc1a71b6600a40418d0d06ce0d540ec8041009a33741168d7b09e237146dd841f214e42b46db87df07a21d646af805700fd13c62d885270a2a1a0c301845d0c7d07660d385150a46215a0d3c045009e33746a381a70dea1a320dbc011002616c41b18523035f1a0c301883d0bf9068e0d78db70b9e106482540859b7e147428a85791b7615cc2118b408107021404181a31b66069c0288d0d009e0d541b382331af637041078d4706aa14541b186ef0e2a371c17182c30e0e2df20d7c3d1025a357a0d3c04f1a8e01140d78cdc8347020c6868dc1010a0d541b382330a4e14541f285a70896118c0d1820f1af6010c0268cdd1a8e069c0d7c13b1b7d069e026804319ba0f9401485150a46069c2d483e90fae1f4c0d781b70b7e12b20d7c04d1a8e010c66e814f029a04b409c8d5f1b5e41d409281d905ce131c6ca880d1b6d069e0218cdd009a0d541b181a70dea186416f41a7835e2cf40268d47008633740a7814b029a04b409c8d5f1b5e41d4092832709e2063a0d1c5150a4e0f9423180831a1a3704225808506aa0d9c11981a30086013466e8d47034e1a3609c8dae8c3310843778dbe834f069c6a382d311fa2dda0d3c3e50d19068e28a852707ca118c0418d0d1b82112c2d3808500520d541b38233034e33746bd844b0b4e068c3c4900f07d216a620f8dba834f35ec0a58a35005201046a380fd034e21bc3c44257816e3f2205cc51d08ed020e041835506ce08cc04280b91be2095c67a80430082355c86b85150a4e118c68f8e17088e2a8a12bc083010a02e46f88d1f005216a46c6804d1be2095c6ab86190ea63f9c6ab8df121c60f9a30cc13b025a01fc7108d7100b60f4470245a981e61e248078257215a385a12bc41f1c2d02e60148051008a013c86b8d8d19ea355c05c813b1c4200a40968d7107a2381402d807f0832385a05cc7530f16410c3ea85ad1bb21bc47134083810a020c05c85230a2a011402084a68173020c0428257017224f2224c08b013902e6678820d06aa0d9c11985270a3a14542308ced089215e42b98b9a81070d541b38233010a02e412b893d041a00a4293851501061184676867f089203ac3a3864b19ca16a40d18785104a186424d870719f51d1e10684490cfe169c5b2840f0e8d2d965c88471082233a2041c93d0a4e) (ReplayFast.packedGroup 6 0x1a0c33a40938cc2097a042c52707f602e2021c0090a4e053c28e8151032e010c01383df08ee018e06e800880af0fec2c74009801233b40498dfd00b602740428d190a4e147423a847700ae41fc6d1806304ee000202bc093001237f4676808306ce053c1aa8151104e10540d98de9202a08b2004c083010a024c2d8852706ce053c1aa851d02a200242218057013a11d423b86030d061a6c11690150f2e018c1ff84471bca41fc6cd43ff9a2a41fc685409d829e054441e901510e1015e00484430126020c2938367029e0d5428e8151199a111c6729015045a1332004c083010a024c293814f0a2a054402b8ccd19d20ffc66b901508ba33942c7869b04061a04004406383b6018a004c411006e122425787f700121d6c04e43ff80ae024c293851d08ea0d541b3819f045a33340428209010616c40a781510c061a0c2e8869b0c7a41142f783dd07e60fc4263802687e70d5428a85fd10de07c20d9c5b107e5015e04180930b620d9c0a7835502a2015c20c841f104e379480a822d036638241f9c6030d06218431e41b38a4e1474323847480af024c02b8d1500b6053c0a881b31a0e40544388d1300fe1d4c7f390b707d106ce02d80830b6202141b38355033e00bc116807f0ea61d443aa8fe7208e1fe48428d1307da348c30186830c7a17bc3f18d0a80af021404980830a4e0d9c1aa8515005606cc0cf80ed045a015c22e8de50d36429c6fa405780ae06cc1aa8367033e08b41ff85e307e643aa2f1c3dd06aa0d9c0cf822d010a053c0a883f7004e24142fc84c78d0224521ffc14f02a2233458088cf15fe131c82241b38126020c293836706aa147428a8523036608b45ce805b005616c4853807f1b221d4430186830d36411c30b41b380ae00ac04280930a4e053c28a8151202a11741ff81b303b6367c02c807f0bc61d520d9c151029e065c0a58b011442238c013804d0366354407e8b1687ff021478a83fe8bc71fe47f843ff80b605440a79015005601fc3a98fe707fe076c2f143ff812603ac293851d0fc60ffc2bd847507d2018c6cd45e38fc60ffc7668d9a87db19e4244405780ae1d448238753010a0824101802b0106024c2d883ed214e178c6c886030d061a6c30bc63d208a17bc3f18d788bdf0f741aa85150916414a2f1c2030a4e053c28e851502a2405422e84cd8d3611d21f6c209029e05446c190151fb2379202bc0850412080c049868900b6016402b8d9f1b0635a40ed90ed0f1a01342cb4277a16e0b62076c41f0c99024e0a8814f07be024c0cc802701060d9c1aa83630a4616c407686030d06414c13b81db045a18fc31e904507e2208c36482cf8d461a5a13bc5b107be180c82986830bc6149c28a83630a4620d404686cb08ba1a5c351863a84e7066407940ed81260d9c1ae80ed03c208de3f3902504c503b604980ed04ee147429382cf0a2a1174042835506ba40241e9827319da33e46728ce1083a111c1e38cf118fa131411b42738a3a149c23d85e304e60f9e1f38ded083e38521f3c421084637a2167c3ed199909de13b842b06aa0d741e985150a3a15e40a5814d031d09de293851501da1174042835506ba09dc6668ced19ca338422383d3078e31a213bc51d0a4e11ec049827703b6409213bc0850126208c076827707a20b3c1f388dd1b9604fc6f643e79afe04fc6c542cf8fd6344213bc51d0a4e11ec1ae8363019e1d940d0c6d7062503b60a8814f07be024c0cc8027010a149c1b383550a3a0d8c80a8427009e08b4411847b034209dc1f380ed05b613342f78209059d17be0a58a3316ea03f46aa813f1a91133668181391a2103b628e852303c203b437584d687cf1bd4181c5e304e709cc067900284ef021404981a10a3a149c23d8151029e0f7c0cc8027009e09dc6a9830307a204b46b5427782a2053c1ef8199004e013c21180cf0eca1f9c0f082731aaa09d609c8dd484e70d741b184c507a20c4a0d0c51d0a4e11ec0a8814f07be0664013804f07ca00a46668ced19f2192c33c82090342409211bc71919f9068666981e119c21f5430b8784812702141b3814f06ba05440498ccd19da33640d085ef04be33e412085c90cf209d480a8cd7006a082413987a50f461e2c4148237208509d666c8ced199a149c1ae851506c61174672841d088e33c426283d119fa0c6466a82f5178106862f7809319b233b4666808506ce053c1aa835d02a2097c67c82410cf2068480a8427045a335c1048b68834333b466685270a2a1174672844716122f5c2fc8be481e716c41b185230c06168437886eb0d2d024e04285d5010616c41ef852706ce0d5428a80931a16016407981a108ba21c4689807f0ea61d447f387d30602348c30186830c7e18ec116819709b616843518d26834303cc0498d0b00b202140a78151202a17bc41e8d2300fe414418040f38126346420f84231a26347424e83d10f7d024e2ea83df04ee024c0798da30846369424e83d11a8604b46ae40f384ee103c1ef85d5012617bc20680f31c36108c711849d07a21d1a079c05906aa0d9c0a8814f202a08b4015808502960d740a6864704821724180825f0f1e1e443c587a701e6108c33c827504e60f14104818f09d6362a079c151029e40540a580010412068451588f901fa013c6a94093881e021404185270a2a11741f3893d13aa016412083010f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x12e434785ad022503ce2eb819901e61bd407d4113904227a42ff85a082231bc428a852307be01ec37a80ef0012012c25240ed8b7a08ac0dc40e58262375206fc14f02a216642cd8026812b01a47e4408381c60022022c2230b21010637a82de8017002c3a8403f9c2e00fc02080e31a3d00fe0208d1f007e012c1ee80451a6e020c6c68cf5005e015406f80ef1b4e02546ec80ed00fe1d4c3a8878b0fa6213c82c8e270dca38aa04accf5012a108c37a8e20812b00fc1ee80411a3e012c06f80ef1b4e33d404a80451a6e020c6c6802f213238942ed868703d6023204accf5012a0392077c14f02a2066403d802681cb020c6c6802f1b82011469b805500fe1d543fc81510082347c01f804b02960d9c1aa822f016a110c7f840df808a3f2201fc0831b1a37c42d7803d0a2a149c22d80451a6e010468f814b02a200fc67a841f00aa01fc044875304063f9c05a80471aae04e442584db1bb238843798e26807f0d9c1aa814b02a200fc072822f016902262d7803d0f06410a041c0411a3e053c0a881970092020c6d380df011240540138df107be381407780d919ea00c483f40ef8082347c0a880490a4e053c044819721e6009a044c0411a3e022412b80db1a6d022602980df0106369c0208d1f0092149c0a5851502a201bc03a807919ea34dc6b880891be2116c01880b50442370411f807f0ea21f4c0e081bf0b9a0bb430b408980f235c403a8d3700de33d406f80831b4e010468f836706ba03bc04482211b82097411f8b07084a04d471040ef81be020c6b88d371b4e0d9c1ae8363084e07940f38dc104ba3764187823f05da2efa06fc0df01db33d404ac41f084617bc6f88e211ae2127404a40df81be103c0208d1f009201bc70284111be207a483e80ad1e15037e0208d1f0092065c0a78151202a009c1ef8df108223812041c5270a3a020c03981c2812b04b46ab40898092149c0a5851502a202d4826845a8107010468f8049032e149c0a7851d02a2009c1ef8477008b010406d8d1e808302440208d370112011404a8da700e6020c0eb80de808b02240228cf50a4e14540488461081e107c3ab8df0812b02240228cf5008234dc04880ed0056016403f8751208e1f4c3a981950a4e145404884610296053403a80711c0a35c40d783d70b9e203420081e7022a044c54c8a0f012a1d0a06fc25300e620bc27e4089808234dc04880891b4e1dc40398008811336340448df101be16d41ee804519ea149c28a809108c214741b18523081e106421180ef07f23814710880f001a00442ea84c5093620ea06fc04519ea01642da802b008234dc29385150122118403f8751208e037c1fc800d01db038404140df884e1f8c7024089808a33d401580411a6e107c07690ad1b821f7c3b887591b4e016403f4045808234dc04880de80830104293808919ea147405b842d08ed01062938515012211840448cf50a3a02dc23b804500de020c1ef847b029e148c0a88111004e01040ea85b3095904462c681d4808b01bc022825f085216341fc4089816e149c048851d0112044400481c380f611da088c0b70a4e147423d81111bb202240ef882f00ee04cc6b84111811202dc293851d08f6077405b85270a3a095426384768113369c02a808b012202ec71280ef0e92414404440ef8a4e1454230840f0832107c2118e051be238842da8843001a13bc4244089811601546d380bb1c4a04446b881950056149c28a809108c20d741b187490ea61d447f3878b208e002c3f1823f1c0a37042ed864b0386160c2e68743000a1a1c07786eb1aae376418780891b1a07940468b25088e37c2044c5270a2a024423090ad109e37c4044804f1085192e17682f50c2f376437580048223369c01580550bde1d243a987511fce411c3f18e050c2e1f4c0e182e70221185e2bd85cd1c5601ac213885f1be117be20c84231c0a0f4471041118ea2411c0a7814d0fc6381403c8122817709242e48830801706543b087d3038206fc05d85830222002a2f1c55902dd037e03480df010513f6293851d098e11d2266cdbb1c360c046d144c780f61f9a257c4fd0af112263e683c887ff149c28e847a84ef0cd41e941af9ae204cc6ec410999b2337467c82411089021600480850192334205ec2410d820c0204bc5b10032006c1b185230ba206ba042ccdd00120214674807b00f20d7405b836704ba336411f809707fe3354666800d06aa042405e8afd04ee08b21ffccd519b20d741b18ce1061e0bb458242778dea3eac678813119a5042604b8cdd00120214674807b19b208fc1ae80b706ce09746668355046633d41068afc812f025c0428ce919ba002403d8cd9047e01e466a835d016e0d9c12e8ccd0116014c1aa810919c2079c3758331045a33f417a8b66821308fc66a82ed0fc1025e0428ce919ba002403d8cd9047e065403c8cd506ba02dc1b3825d199a022c029814b06c605341048cd703ce338418782ed124a2aac52081bf012e1e540848744810b02dc04240bd840608242c88cd6805b053c0a5802d107a02f468140b986720f4a04ec3c71319018e1ef84748013018c00440439af208fc695400986ce0d54021822d0106149c28e8515001216342cd809d08f500261b38355008608b400480830a4e145412f845d0a4e147405c425f829e05441ee8045004d02e634d847a813b) (ReplayFast.packedGroup 6 0x10e0338256805f036c042402d81c607c2014c03d0b5e410a007c14f02a223444698026801700fc005800f005201f4017807301d6103c016402f881e0024016c5cb036d00a601f800b001e209c20785b100fa00a434185d1034606cc2fe8065001100a62c7800f805200fc29383670a3a0d741ef80ef001e002403a825d005700bc23d400f81b6002c207803f0b960f7c01480ef0baa0d9c28e835d04ba0ffc3018683005e19b41f384c50e45002e00782530015003e00580db07be00a4077800f00b20154696400f86ba0f7c01480ef06ce09740078151029e012c013819701be002c01f909500561a0c0168d331b3637a411f8681127500b60cb803f212a0f7c01480ef001e00c403f87530ea23f9c3e9802d0112110c84283e900860b42044c02907be03bc01f819706ba0d9c12e85d5001e16c403e814b02a202d431d820307e6022402185fb11a100b60a581511af200b407980888097002c01f909507be00a4077800f06ce052c1ae815100a601e403a825d005e418401580ed0456079c05a8443009600c403f87530ea23f9c3e9882907d213342bd81c11b5215f4340864e8097359c0998dca805f00642ea83df0b620442015c02f005637a4266803121dd00be0a581511b2237d4017808900fe080c3a980b51fce425a015c14b02a219e40158203016a110c01683010f0e1e42016cd791b3600bc85c9084805702f46bc80891b35002e07d8029001e015c004800b005a014c00c801b007e16c468a802b00fe1d443e98fc900e6367c1808e090c061a0c2e8804b0c75002e029801b1bfa03bc03c80751ad6002c0998dd2805b110c004807d005a06fa088c6030d0619b408885a0837f00240298057001e00fc68a81a3005601fc3aa87f907da38220d7c1db01d9015e02b83fb04a5012e0258603035d015e00483fb007e015c0d1c019003616c430186830ba2168402581118a3a0d74389404b8a4e14740d1866c801f00fc0078db7009604440df82211b8a09d400481d7038509d600782538a4e147406d8476844300fc0df800f1b6e012c84841d78ba6006400d8dbb0b620d5428e835d0a2a180c34180970b4236fc2dc85790dd61b1c2b983d3205d06fe01581bf1a19044608886e9001e36dc0258111085e36cc01881c38f523722088cdbb007e003c6db804b00b616c403e83550a2a36fc21b83dd0222002468680190056429c03f88051b8a1d546e486030d0617443fc85b90ae618ec22184868347035423b4111807e00a40078db70096016c0a58151037e116405a8203045635ec03f87530f1642dc821404b883236ea007c00f009636fc2118dba8097003c207804b00ea34bc1ef802901de365402c803f012e371408882490f221d8c0d1869f1a19068e84a85a91b65019637a822b03e1003e02580751a5e0f7c01480ef1b2a016401f80651b7e10ac04b8dc51f7e04446868795037e003a032c04b00f2068a025c3df005203bc01f814f02a2002401381bf212a36cc2d4804b1b7e01940d1c1351abd03ce22181c280cb36cc0cb8d7b0b5e00240328daf20ee11a46a340659b7e069c2df404b9b2a0d741b184c507a210ac6e483191abe0bd44b64029801a002402581a31b6616a40068009008e068c6a380491af600fc01480650d1900a60d180f31b6e00340048029007e36540c98dc52132036c69741938baa0034004836706ba064c238825c81e7003400480470346351c0248d7b007e016c09c8daf00ca365402b85d1032608e412b406583c2019407941a3801a0024023802906ce0d740d182210bae094c0eb827504c607440f08597060604e40068009008e00a48488d58860742446ed4275801a09ce06d800884a700fc11085d70a3a149c00680090326096c0d18476844308840d1800d001200fc1b3835d04a617440c9825f819e0972129c00d0012012c6cd8d9f082a00a48488da8844301640d1800d001200a401f81d704a617440c982390442095c70885cd2125095e2e784d0844300fc0d181d704a61a0c2e880110b62004c301800d001208841aa85150b71094e014805900fe1d443e9904706021f8c70441d7801a002402581b7836e105420f8dfc836f379420c8de883470034004803f0a4e14742ea81d7034610ac0db80db08f5068e02c85d50092011c0258029001a00fc1f381a304a6350403f80890ea61d441018fe70fa6421418084430d363562129c04b07ce01640248029007e01fc3a987511fce1f4c180825310960fa46c58e2308860224101869a84a7012401f857b0b5e07046c882390327004400985b106aa145430186830cda064c110c63b016218f20ebc03f03ae08841298237027609d211bc00d0baa004c01f836706ba08da129c00d0012075c01f804704421754009836706ba355409f8d49046f078413982368443175400685270a3a10ac0db86f5060611ea0eec0fd02a9075e0068009008e23f20d1cd4f0276068c6f641d580b600c424f41bf829605440df41c3840602d20dfc029006200bc6d98d7b08b208ac05a41af86aa14540c9c5b9022714741ae87228223172418081c1049234ba07dc07d001200b603a80ea801734d46b58d191b4600b4015808b047e002a016c07f0e9200b2076c04901d903ce1ae851d01e640246e2878d1abe064c2eb81990b620d8c2918dc902221bc42e287191b6e13746e3869707ae)) (q (ReplayFast.packedGroup 6 0x21463d787788ee321443a683ec8d631ac42d040498a6e0e0c3b88074808f012402382da94831bcc350d0a905d11a763798cc68aff1a842bf869c890f19942434a3585be013416e4a218ab20ebc0b645e3875e178a507c6b51c5927a608381a08db71b6c59a49d58cc242fa4b6c14d0dfe407c392493d8c2a32b2497c56b01ae24b621c866b08f524161ce83c891fb139463f48dd81ae237247cc10f02162ba246ec66104c1234e8088260919f266439689f690e3267439689fa90c307f4803485f9e8e3c041078e7490973b1417b4847917a27ec3798978908b1afc38d483b8236045c013407781ae06dc41d807704b9210e1c28792907b15043f3483b84c609742ee90869073150480948319fa6152c0a58f810f2a180c392482f8a8e1eec3108794905310e432e847a904f125c29448238ef220463b381428e330eec38c45c98d6a172224fc699093d20361de8fa6900b0eec18847f980f204a2219c2a308651fde8188af28fd70b742de81b8842f18a410b47e789de3eea3f1c56502f91f8636883128fbf1bec37c8cc88fb3184c74347d58a82116a3e3c569217d1efe1d283ad18c11ea65d4872917491dc63b987708f4f0edc1e947a587560eb457a47a3876e177a3cec6570e411e5e2908513094d08563b7879b042903ee2ab80fa8f2b1bf404b87250ad617642e2479387660f4a236c46d07a51e361d9827b07a51e1e2ee866c8f0b0e0c7e14591892a1b2435385908a4f187c29385a08f070a8c18747819f6e1bca3b8c8530e111d8e72687071c951d86202875b8ac211d23acc36104591d5635e86f68ea31d445f840578ace01bc02b90088ea71ca44fd47518e522fd2166c2cd06d91d263d98768836b0a8c0da47478d7a1c6a0dac6d1062101fe0da807e8e8b01b484347438da2025a38cc6d7023e0c4a389c10b05f5126e2a2849a8de7156481d46df8a92133a214c2a30c9e161438084288db70c8459341738ad60f0c0b946cb820e05b2360c37506e628e234fc62f012910a6151858507721c0c214433f867e0f2234dc6d102561c42346c6af04ad1a2631882308cf3101421b45c59f9616e224fc19f05b905ce2e28173093d19d62b390be8cd318b43dd465b880a074a32acff313f507360e68fda8ca71c0c0fd836c8c9f0e340da86b305b9092e0a48fb70f3a092c019464d8ac242fa26dc6d120cd11e630881f50425034e05984da8183034c06040d581aa11e2152c14f054a3f12325d09b0c531e6c3b746178a8a3f2a2f7c3bd0bbf159c32e90088b9701dc0e845c9871e417a2e2c47d102201cc025417382e6204403b817c8b7f1cdc2c145a986c20d4c16e459798aa04345624591854e1a5a0dcc2dd05be01340dc458f921e244c2d0458393d627bc2d045818c222e6a2bec2a70d4e40a2293c43f0c1510ae39b8b5885e710ac252424b84960bcc0b445238ed213f67db816e89b715240b244718dbe11c2268cfd31f9e0db2266c39f073a2f0a265c54502c913261b68fd303f61682031c3e100c513167dc83c8803b0074094449f8ad60f0c393449b82060592243c6690b4111c636d85a088d330b439b8c2a88c31f2c1e4443387760db2217c049207d10b608a855702d910ae28f845a8853168421381cd0621109e36586d50b41109607c829d05bd101e32986590b411006151900487ff158423d421b8caa196c2d040bb8a92086a02fc05f01750b1e1bc82c6834710e40d143f38aae43521f6c37b0f8d0fae148884687cf0e34736430380be20e2174c37f046d0b462ae90be84eb157429d40958722025203ac38300e901be2b3806e811b175404641b78ad206da12bc54b2161094e2198f0a80f701ec41142378a6a18a2115c535096618a2110c10102c9075e0e3906883871b2c36a861c8383157c3c941bf8dfe191421c866700f214a4265840c836f0efc06b817c83673d7c09a8eda835f177c264840c834f1ad425441a39ce211720c9c10b1f65044632f87248213047c78840fba06a05b2079c35b069e0a2c11740ef8aae04340b640df9faa0f2205ec3b907d5025e2b583c30e450256357870e81131974392408586c20d440d4822e80ff0e342c082dc80eb14dc0ad406f8cce1b3438f40658d9e1c7a02ec6390f75015e33185a080ab0f0432f872080a71b34844404b87863622017c347073a0f24174824a8057150421c8f1c801700fc2938367029e14741ae81510016014c025808519ba33c40178cd119da015c67483df212a339420e805519b2097411f805d00ca24b4015802680cb002c025802f00aa015c67483df007e053c0a8805d00de065c032406f8016014c025805719d2021401f9095005e015466e8cd119b208fc02e892f080e0d741b3825d001e069c0f84065880e009a02ec5270a3a064c23d405580a6002c0258cf119da021401f805719d24254672841d07be03bc0d7804719ae334c83b823719c100be005804b005d014e029804b809601bc041405380a610ac025405380163374042804b07be00fc0a7815100aa335c0cb8049035e03b411581e7004e33640d98ce100a633e467686790b92042202ac00b010a036c005803f0096337404285270a3a334402a81b308f501561e88cd500ba00fc2e58ce5007a16bc1ef8203014a410c077878119b21f4c41c83010b9a33e467e80970989012e025800b04a60212025c0950105) (ReplayFast.packedGroup 6 0x1e7e287869685ef0eac0a482f68d631a943584755887202b480c469387861a4a3a8c5430fe9085604c8613042a0ba2274c06f0ace13a4310902a8c530e8c1d08af489d31aa4649834f0e45097e04c86130c5107760ee825f16310ade2168c2284bf077412f856703060edc15b872304ca1af457484e88d3b0f3c1e68ed889d32a6c5938b1716a111e61d580ee856f136c12f42b1829a353c0be425f83ba2d7469681dd04be1ca45ad425f83ba2d6211bc29f06f603f43798851058907760ee8ff30ace0edc81b87230cc60a4c0c1818904be08dc4aa89510be6014a11bc3b706360f4c1c3838b142a08dc4068265056e0ac418f8bc285630eac18f8c5f1706315413582b10eee03ba15bcd47158908de5468af117e20c7c1d5823718b9097e0c1829303ba159c1db87231fe6097c6158ab7176a20345ff810b06720b9434a8ed9070e09ac5bc425f83060a4c0ee8567076e1c8c35e8ff304be136c14986bd076e0ce413282e50d2a165c1c38ed9155e09ac5c18d531549097e5468af117e20eac11b8c5d053e1c4c3da876b0f5a33441c5825e846f1b845c88cb9071603bc8548cd083bb0ce414981dd1a5a08da12fc37b01fa0fb4164852b0d321c42126cfb7207508de0c1818904be08dc0c48183056e0d3c1b78353070e0934067825d037a11e46648a9115ea318407e829f02160c7c7e18b6b0ed111e63948c5f15e60ea414f810b063e212c379424d8fbe28543df824d19922a445fa8c61175203f414f81f509d23f0a15bc7df142a0f4c1cd83b3056e33245488af517ea31841be80fd053e042c18f8fc30ed20bde7db87b3006605a412282f6856f0e6c3fb87290ab22a3c62f8bf320760dec07e829f02160c7c324877919d233943db82c919760bec34c84ef0ea909363fb872918be2fcc1268ba684bf2a345788c2b18ba1a743bb876b1a5a3342126c6490ab2052414f83a90df609ac68a81f510b21ddc12641dd85262e441d8835106de0d4c1aa835707160e241c3818303ba071c12f41dd8f3e077411bcc2f0e5230b20eec79f03ba08dc3d4826b0ea108de5f9826b174d07763cf8a150fbe1fdc0ee8cc915222ea45fa86110a6e1e940fa83ed0ed21dbc3b980330f36214c23c82b70e1107763948559151e2fcc5d380fd0c9207d45b2823703ba0fb465780910a5610e4015845d099e32ec1fb8cd7021a3ae43208ee08f3f331c5468af1185633141d7855919a21da47db80ef02da27a45b4424d8f3e1c6c694824c96cb0eb437d87690ed62d940194beb853e34522e2c14b0b892abe5da8aaf17862c5c5f54d53853e2a8c5cf4b7787122dda2cbc8f90b2d17162a585c49a330e9c68c4d518b623f72196c3b720cd0ab619683330559353e07a836c9a8f0c7c55b4d418a8a129a418c3c302961bfc1cb883086170f0c3a18265025103d618580f495fb0e7457e4d398ac6402218cc19d0046006409283189a6f18d4355870e905f0d3c3884693829a1bfc7e9882e81eb03d434982ac962f0a7c551c3a7154528560a38149142911962a184a4844307d42324211828e2c5c108815c81a70e4c06940af8a8a0e4c0578220908b0ea44224d358aca420a699c257151934c636b81249a5f0e2c66cc3b119b134b61c586189a570dc416441f3877e07ca694c2f502d9349e08f81b69a471b2424a84d29a3f1b24369861e9a3b08ec17b4b6590b21e7c38d86bd16c934663bc87b70e2534560fa83790e791c4e14f831f0e25344e1be87089a2310fc31f4d0d863e0b22685c7990e7a0adc1094cd79fba180c66b42b183ea0e0437c87990e7a0ac423c493d8dae160627786f6835706ac6578ba70c2633120d5c1ab0c1e16020d5c93d174902c60d580b089170e542454d07863a1312215c42b16693416198831095fb0c7457e4d038b7a18ea678c3bd0ace33c433187268f2b0f0c37f814d1fa61e547f44d018d9e335267ec31f05f51e56311879499f70e1c14486948f630dec0a387ab0f6200cc3a68cf98a0a0fb267ac29f09d12aae07e8aab07d933c62b385a108e2199c39340b1816208b234ac3b70171125e34a8497055933b6154831099d31eac3d88fb70e9a1bcc7e18af28d8b14343624ce58752211435f810f10b533861df80d721910aae38082ab06d933461bd8cd1198907761bd81dc908b15544224cdd8c1a1a64384405d872a0172467c8cf13e1336619783d28c33150c30c4b65868e0a745b24cd78b0e19b266ac4ef2105334607e8fc2999b0e741d18c6099272efc0294be58e622a425ebc73119612efe2a38bbe9783155c65e4bbf8c662e76355870c8d53151c3dd87110c4218cc3544b9187622dde19683d28bab17542d04b7586a20c4a3fac6ad0e190ace3988c2e84230aec15987f504212c5e1bc8b168c533e5431482368f7f1efc5e183a917e9075e0eb80bc96d70e9c3d98fb705ee05a40de80b704b92da665c87291979075e1b081d689b70ef426d481190221db25b3c31d18c111961d286490aaa119258bc7690ede00cc3cd8b1696cb0c440de824c962f0d1c158821083e71ecc01981f3036e035c083825d037a0bda584c20506992c1e0e5825c86130c2412e4b018d4a1ffa57ecafd0f912bfe29b83ec95fb432c1e4442d874e10b2574cb19063e2c9a03bc3bf00ed0146028905c95571db43d782c4954704542ab82fb1d8a05b254cc2850f25))) (q (q (ReplayFast.packedGroup 6 0x1d5c3c48ceb1bce107c6ff475d813a1494289875c80830274292851300821d7622e80ed08b50106020809d1f5640b42e0849d0ba61bda020c2390f12027428985210082014442b875c80830d5c28983650a421ad402084a8847308e4034851b0f12149423b4239881e20fc04ec1db03ce17ac0cb85b70baa079440f823903d21c0c380835f0dfa1bfc1b285c10b4202746d087f30eba1ba41888e1305de1e423f9c84f1b71027604e84150dfa1bfc2fb85fb1376270439489c2813b1fcc6fd8db506ae0d7c37485fb07a61d7404e47f38fe636723c8c9850f22262a40fc23903d2065c0f285b70bd617042ea87030e02168440f8cff165e1ba43ae4b2f99be213e1ab835f0bf60f4c04e481f99b61fce1af83650d7a0bbc18886ff13161bf44c287918bee1ca44bf45d58e061c041ef85d4847308e46e685eb0b8108e60f48ce30f12374420a8d9903ca36c411c85d10f2108e66d88d9904721e468138ddc847317dc021c7030dfe19b411c80428f131c0c380819707be16dc2ea475f88960fa23aec75d19e6380c20a8dee8ebb1d74673841b1bcd1d76209842119d517063818701032e0f742e085a08053173c181881f00511d163f9877305d1168e19a8a9885ef0e841b8829f07920bdc3e5430986c20c22281c3910a7a140a2bfc3b70e451286085903b063e208a224c4391a7500d601a8209089212843af857b0f120afa250c30308921d743c8446391ae236418e88d4860b0c14261415f9eea104c7b6406b8afe03a42d18b2f0942057c2f985b50b6216dc37586e500d61d142318f87082e3e2a231c4131eee3c647ce8f5b078e118c39484e516761b3c599474580d6168c59784a10b6a16c42db86eb0dca19ec33e8d6b1e9e104c7818d691eb901ae2bf84a102be17cc2da85b10be21bac2e9809b0dae1b3c3a2884f00d62d0c6b88f711dde0bb479c4d718cf619f47a7484f965e168c20e85d30be615fc04d86d70e8a1b3c2f8806b0942057c2d885b70dd61b94427867d1ad62d0c79482ed1dc63b246b4c70708c52d0e59087311659213e59785a3083a17c403585a30b621bac7bd81371de5168e25085b10dd2168c6b4867b0d023d8a2d1c0e90aff12842da85b10dd215fc2d18f8d0cf63e222d1c6e90dd617c42d884a1165e15fc5a185a30cf6398c20a8f9700d604cc77845a39cd210547cd806b02663be22bfcb2f0942057c2f985b50b6216dc2f886eb0dca1ba46b88d730afe107473380011c9e118e01e82bd08c6213a2bfc6e50dd6168c2f885b70b6a17cc0af84a1165e1ba42d88d710afe35cc33d8e569ae7108c210813f1ed915fe2bf8421027e3dc22bfce531cd6391472d82bd007a15fc0d2d055034935c66b98d711ca6396c394873708262cec73086d100d62c8441a8e4105da391a6b8c421027e35c26b9c60f0e6a1cdc5988275166935ae7a3867b1e892d0e7be867b1ef12cbe0af85f30be22cbc5a184a10be616c42f886e5168a1c3429e873b16812d0e250815f0be617c439b8b2e89c31cb465144a18bda16c42f9815f0ea235ac2508b37064235cc59444a18dd21b9437585b10be217b42da85f30ea235ac2708b430942139c5ac4d7b821e1f226b9c6d10e5a2d826b8cf730e0e3dc2270c4e11ef901ee1a7835100d601ec1874d6b8be617b45af4d699ebe19f47d04d5f8e5e2eba5b1c38516d20f4a0e8c541094901b603681d089c31c1c7bf446d870e11b2179c0e708bd057e37486e50be217b42d885b50be6057c270854105e513860c68d5f16862d645b184e116a61b3c3958b6096c7357c5b18b4316b211fc3958b611ad21c1c7d14d698da22ca40c182e5153a042c77c4d5f96c6183c6af8735168212047d04d5f8e521cd45a08b5d0d9e13945a84b6396961cd45a444a189ca14e4252848f16a5057e37285b10be616d42f685b70be21bac374815f031a35645af8b4516b612842708b550d9e161e3978b62894335645a68b4516be12040008fa11f463e247bc8613057a00a4231d0550afd057e2f985f10dca16c46ac8b450bda2d7c2da86e91abe2d6c24284a10a8212ac25280f90a3e123c2318b550122153c0af8a270b0e055c6b3cfe10ae9357e3748274894313845aa8541094135661c5870e9aaf14e42758fba9aab1e14854816c9aa70fb485480ee9a9f18b43a84c938ea2025c3108c928f7b0e2c334471587821c8235bc6210f7918ce31986b70e29351e1bd815882e30ebc0b843ff87fe074a0dac32b036934de1ca8d3690c30dec86340d181a221821aac367001618341aa8232837f159c0df422b86fe08aa2d9c3a917790aae0a782aa80ff16cc03f4d2987460e7c1ce8bc899d30dfc0ad4cd7869e0c4a668c5510aa6153c5774b6b874203ba293c07b03a513562b084d487ff0ffc20644b7896e134a0fdc5a103f6149a5b4c359069e0b72562c19715892d9628d852508e9126e1c7849a95d30ebc5884433829a10ca562c19b045d2abe306800a954b16cc2db82dc942b041c26a485387562f223efc50d0fbd11f623e84d28fef065c3fb4851885a2652053c0a7004d161e2978531144d07662c381d8909714bc298852d150113261c684c88e4f0d3c39347f7833207c23c1c77502d901ce03880730f051fd6297852d18f51f7e28884748f53139c5ee42f9873a0be225dcedd1c9204b475a401d8a9e12ea00ac0150039) (ReplayFast.packedGroup 6 0x18e03185f504e10c961f083dd211d0c0e29e880680c7157401485990b260f7c1f083dd08ee018c067866d064a063406e8437060626ea192c53d1b0d0c0e4e08737131909c60148271031a2632138c55d04e214fc2bc427180520f7c1f0855d08ee220c1ba80b70aba00a41ef83dd07c6061406d88b1201a0e844d8853504e21da47db8b6b02d228544d9427182b203e419241e983d2273c30a891683d3183c308890a82bf3d6c781820f1ced01a639589a880770d6c116402982be00a4034803b0826107420781e9085e16bc1ef81ed1eae078c79d80dd01c63a6c1818e808077103c1e383dd07be09c403481ed1e9a078c79980dd01c63a5c01d8e7c878f0f741ef827100d207b47a681e31e6607a4217815f0af60f7c1ee80dd01c63a5c73e8303847e082422582be84e300a403483dd082e103c0f18f350b9e00a41ee841700d2103c0f68f4f03c63cd40f4842f07ba057c03480dd01c63a6473f823f060608248278270864b0f741f18f1a82bf00a403483df02be104c20e840f03da07bc7ab83c71ee9057e0148069081e0f7c1ee81ed03de057c1e38f4d082e3d3a0afc3df07ba057c20b8f6a8053103c2fb8028862f14f401ac55b0af100a601a83dd00d2103c0f180291e6e019c7c481ef08ca07a421781ed086a0c5c34089a308221b947c8905920820c92208c3dd1f1e2d8c15e895a864b268c012801307ba0bbc192897f055e0aec1d88ec116ee041218bc3dd00d2103c01a81ef08ca07b41e3843480530f7401a840f00d207a421781ed086a10442238fa109e2078c79f85990b1600a410183170c7900a601484ae89e317dc2074447806a01a420783dd03c6104479f81e9085e07b421a8447095f037474f44659ede10447bc4447841600a2222c739140100d603483df081e00d40f18f3c806b0f7c1ee8f85088a3c5c20780691f2e07b47ac80e3006a111c741444b8ce609c2222c40f03d201a2207c069081e006c0098086886b3d7c2088f50885f0f7c1ee882b0001107e16989a30e66281a169c73b05a5106e2b18528862f1ab418b441986660e143d343e98b32164c2c5859d06ca160c3a989f486cb0d94397872b14010d96503873514190c5e1ee83e308c90b4e39789ae80d301a41ef83dd05a6396472f84111cc50b4e1ef83dd05a6106420f8f8485a70f7c1ee8f89082a3e5a031c55d00c501a603483df07ba0b4a01ac0e301ba3a0c01a8e9c85a70b4c72a84171cad0b4e20e84131cb901a6210806884ab0e142d14223851606a411841d58756060c45e41a587be0f842b480cd08ed058e32e8474817f1bfc2af8fca813b1a643068091009101a61ef83dd0846106c7c1404d8c06181413140458b5a00f40d280be80871b4c269404196c21cac5af4037806e17043c4804c806f1e2401b80431bce00c418b875d0082065c2db80451c0e169c22283e90fb6209404e820302c6382c33d806882c719c485d409d8086379c18b80451c0e111401b80310082169c1f487d70fa616dc1ea809d0e061c040cb816320fa004c2d085d30bae0d947098da11c1e42841698dd0806f0c5c3ae80430082065c2db87891bce00dc0228e07088a2d94034c7030e02174487885a0808b010c3c48de70b6e0c5c3ae8041013a1c0c38086ff032e03b40ea82551a2e382c22382230b42174c2f384f11c2500de0218789006e36e418b875d0cde19fc0ea8e06806f010c3c48ceb2102080c6f385b7062e1d74020809d0e06149428d86ff032e01142178e071a2e169c22280370fb6209421a866f0ce201a470544358e061c0485d8e0b0ba21a1c4e785a086cb170c2e885d30bae382c7098da10c021a3c0ca873e80b30164849431780861e246ff4259819e11da12ac7030dfa1a0c31d42238bea26c20eac7030dfa340a034c5d10cda096423b40458e061bf42de82230c85010e022875d0082027438186fd032e010c0348df28087010404e81970b6e010c1fd87030e02237c2d0804d8ba22d92021c5b7008a37ac020809d0e061c040cb804d03aa19c433f8df71b6a174412a80431b3907562fa88ed0ead01a62de863b009b1c0c38085e50bea237c2d040458eba010404e85130a421e5c81684a5008a01342238068809b011404e8797205a148428984a50eba0132034c4fb1679013604e902d07f63eac0268069109e075407685ab1c5101a67d58041013a146c1af86ff06ca148421a8317168e169437484dd00d20c4c59f817d16462b0435f8d7683ab010404e884f01da075467b404d813a1bf42228b4d0e0e20fa022c09d0f2e40b4026875d0082387c2d585b71f56011470c84af0896346c2178dbd0ebe075467744af8dfa1c1c5a640458b6e010404e87030dfa065c02284af0c751d7e1338791013a01341b4835720fa038c1194037806e1d7a3c8c09d009a010438186fd032e16f4022863b0fe612be381870106ae146c1af85130dfa1bfc1e98787095e1e42427c5b700821c0c37e8ccf1a4200c431d86832122349241fcde1013a238c381870106be0d940cb85b70b42175c2e983111b5638c41778b248f2f144c29084ad0dde1e5a3c3d06f0f0d207e7f185748f0f2cec59a872b1671095638186ff04aa1e1a3f9c04d16291e4646f85e50b411d5e2f485a0847317d46394041881e08e402087570f221fcc20c84151bd51fce677841119cd1e4611c840f0082)) (q (ReplayFast.packedGroup 6 0x15d42d2881512c23edc17e903b130909ce273827288b7009469683e782c601a603490b307cd111e22381890b55111612c8733059600942228189132611fc4c685f911b5111612c872b0596111422d8d2d13a5116e012847f04e7058c1f385f504e511162b681a5031d0966012816304b1107e859818e882f13145b542fd870a1192169c2fd11e10b2e1698025059623c4012816305a60bf639588f485a717dc012427393821cac4e142598bee23d2034c069141a1ce44d740698e6601a20f4c32f09e1035e0708272817f07a4500891d0c26274a012c0bf02a60f8c01240bf804a0b4c2af83e107be11dc00d80db0aee02fc0708008804b00942c985990cda035c2c583df07c20f74067881308ee117422d855d015602b431e8d2d031d00962c985990cda0f7c1f080250aba0962012c02507d10ab6242847f139d00962cc8593082e15740a984730a3a1434012866c84f703e40488156804b107c37e85990b26162c012801b0b3a0ecc1c590730c7e07dc13d836d07a6097417e82ad210d105e2c985990cda0f841ef825884bf0dfc12f40d787be0f842b480d708ed0b4e03181530b32164c1ef82d30e2e1cbc399866d07d2268c067838b07660a0c20b42d385a610de031815300520f8c4e142d380c6054c1f183dd07be10dc03181530b32164c33683e9140e0b4c06780e907660e2c20bc3d3102621ba09cc1391d510f8e1f183c304ca0f8c3a183e3078615ac012801b025203340be43e382c6009400d85010b9e136c09183e30ace175c2a985e7134625fc4ad89df09c6128407e8895082e11122f3c5670bae154c0b186010eee1dac2f3873b1295179e430873b0bce105c43f45d782c6175c46046558a62169226ec33121190f8e1ef83e30ac61b3c26e44458e7611122f3c5e71345173e28081630caa173c2f3c7350bcd195628086178ada1a340c74601a07618041d0896a8b4f0e1413b450182c6140446087351a5a231a280cff309b614041d385a68a03154c2b3857f0d7a0edc13281630dfe0f7c1f086010ef21edc3a584770caa19c4271810d097e140430b895b0e6a34b44b046179aa61c4c43c814b0c2d19c64b98713129d19561c2833501c20f4a300d03b01de25ca2f3c73b1351175e39d88ac8b9f280439c89a28b871ba404b45c1878a063a1f3c02500260f741f185430d5a0f9a2d1c4e30b462daa2dbc3c304c916ae297852d13520b2c4c945a78756249a2d2c5751fc221822d1c7750ae914961de832f0da213c65ba8cd8895f0eac6a9414381fa050a0b1c3df07c2159c0b144478a6214b444344198cda074a207c62d1f010f9e869810509590c961ca8aac8597151c192415382a623a2123c6ff0595075635a83e683432dac086882282a717dc0a9888f2166054c44789ef13ea1cdc278416f8156126a0a9c1a113de05bc4ce873113f61cdc4fa815303aa10643578391048e1a6c4bc424782de26744f7873713ea0c841ce873113f60dd420790d10a5605643b587cd079209b47f9893883ab27bc0b7899d0e6227ec39b89f502a605bc4ce840f004a006c0ea818f07861d0c185826512f23a9c08789da83ab0c84191897912aa0a8c22341a18b3a162c2c985990b0605bc0a988e903421bb40ea84af13f507560b787311339068601485fb136905be2d18525053205bc4fa838b03aa25541bd840f0342149431790730a56091c0ac452583aa07720d0c1d5122607742d2893903ea05bc4fa838b03aa25541bd81470f7a1e9c1e989cb13f60e6c1d882e90df633d44bc416f8b4a24e40ea8153081e169c0b785ab0f0a1da47db8525069e060c45e83ab034215642ef89fa8b57162c00989130e0a103c2cc8593004a16742c1863d04d618440828eb682df169c29b81d512aa0dec207838702de02440ae82478ed23edc292416f870e169c37c85a5127207544aa837b028e103c3d38cd907a627ec3df897906b60ed414f8785045a22f43b4876d033e15647db885500661ebc0b78d55048e0b14178871a8b4f0a3438285990b160f7448985a7012202644e582990c7a117a2d3c5a5127207d4133853703aa25541bd840f0b32164c2c5859d02ba1dbc3cd880b0b060a5447445a58caa0ecc1418183117a15641d781a10b470ce447441a183aa255420783d306a20e2c4fa85371aaa354c083810b13b606844bc4419804a004c08241d5870a23a419982930f2610644fd88e905260e14207893903aa2e444bc8183117a15640858d5521a627d220cc8e9052610622bdc3b704c914fe0858ea68a4b1e9c66c8183108d10be07483d2881f10bc44780fd12aa103c47444af812e063a207c40f133a03e4217888f01fa14944aa442f8a8a03e40c4899d0b32164c2c5859d07ba0f8c25784ad085e27d437388710e6e1fa42c1442f81f20f8c1ee86ad0959103e1e280f90b32162c00983dd07c600840a9842f13ea0cdc35a84ad05c221c42868541035220344e580b50c86244c4bc840f01320c8473d4525870a0a4c199852187a60d6428dc6b505bd13ee2a480ab02c913c60c4899c895f0f741f18d4088cb0c9c7f64413870a104a225c54721a1111e357839105bd10d615183bd0fc110be1ee83e30d72150c25644178dfa052c2a58fca88270a8c19382de88230ec4187440f93ea185448943c7866e06a417042719362120c4dd416b816e05aa0dac3bd0369) (ReplayFast.packedGroup 6 0x352c1df83c302f2250c7458245047e1cf4244452b8a560ed41e189aa8a57006401181231d4e042c46483b7115105ee07e8023002216ac08282bb033603940ce8d4d06da0e6c0cc8eb1032e3aac6a5837b028e0a7c2ca859f0e2e05ec30c852b0f0a1cac3b4876d1f6e00cc3d786f305921a6429d88b909f2355c37186f68a77066475883b5077e05e449482451d1514ae00c8023134a0ed4091853f118505ee1cd837b01fa0a7c0cd81970e5a1ccc0bd87690f561f2c1f681551a560f2429580910d32099c1048711045a24620bdc72d078a0e6c1bd80fd028e0a7c7db80330de605ec3b6876b0f5e1f3469583c90d3208ec29d87110a7a063c1df89348a77230c1df893e82f70fb429a8619118627c44e884f902f614ea2ccc5631a0110be3678ebe8577008c2d580e500320aec09182c3076a3f4c37e86ff05860c7c4b1895d05db061c395895085870c7c19089488577008c00885ab020a03940cc819b033a0aec161836d07360c7c190894907660ed41db8923114a258c08585590de63a8c3be82ef0796217475282410e350b0e6a282ed1a7d0aee09785ab0332065c2178ec705760c8409e88d512920b0c76a442f863e0bbc01180110b5604140728321027a23544a482c31a5a25742ca819b0b3e06746b78efb06da0edc37189630e5217dc3728d570e5630aa161cd2d12ba13e44a882930e561a544b140e58332004400c8023029a052c2d581050b32048c21780e5114a042c6b08d5d1a7a0bbc09e8d750dd235b2072c023003205342cc81230332065c2d78d971afe35846a482f50586378c6ef86e701c916be0cc81970b5e0aec6ad82ed1af116be6a182ed1a7910be0118019029a16640918011029616ac082835d10ea251c07e8d491a7a0c8c0998967085e334a2ccc35d029a066400c8023033a16622d5c19d032e1ad416e45a582961bf41cb8fd28b4323ec07e886a8b3b1ccc39689f08b330c3c2c9cd310621162e4ae83231349161614f8cfc8aef1b3436381db0ea1140618e8b1689fb186c27e90090a1a14647f483530c1513f61a7835b1fd2144430544f78dba114a278c1c7202d13a60a78151004e035c864427184c609c412e44d190221e12253c53907de3fbc27b851f094d13262a9853109ce1692262cc3d0e723174254c4f9086d07fe0ff86b6888f0e8c1cf844718c9121e0c58c5d031230f439c90b318c502fe05f872288e71b7436c80a688e3101426a44658d9e1a8c114845285c712a417184a488b7123c7f244538ac61c7a223cff317891116411816c886f157c23742298cce198c053421f843e08a41b6442b91b223ac39888f285e30bc41768f3088533b941778ece884f159c81c44158e22143428a87231fa6014a203c8371fc90ffe1ff8407166e1cd459c44078e761ce45af43ff88562d6a1f4c395091634dc7f48623014d02fe2ec8fe90c0602fa0e0c6d103810f9e30185db014d0f8e2a987830ae900e62b3843f0cc611ea000c00100710f860008c9287bf000426441fb800207ea1eec00109d10d9600086b0864f000441d43018002347a16cc00119e10b5600086a885a7000424342cb8002101a02bc00100ad035600080d48183000406042bf80021342156c001085109ce000847080a7000402941c38002070a138c00105a90966000861e8437000410d42478002109a0f6c0012189078e00090cc83b7000485e41bb800218720d2c0011fed058e0008f0482a7000482d40d98002114a05fc0010b71029e00085a0804f000401340658ac60192031c03700c635f4687820f1b8501ce68a87cc80d33ffc194864080c700dc03480631b1d01a610582091a41018e1068d08808f00041dc81f705461614152815106aa011c0138073160d016e1c180991f25016600080a1014d00a640a80b709f9000600081a500c6054c0c7814b0a8a091c0344025877e3fea00dc6d709b90006000806302a634b402c40138762016a000c5f70002018c0a981630b16004c00d81bb0d3e0b4a00dc001070e0a3c01483d306b600941ef801b045900a62fa88df0dea00a205cc0a90459019e07c815880b70c9c3ee405987c60d9201ec3af01dd00c61c580b88043033c1304001800200941ef83dd204600941ef801b81b6074a000c0250b32164c2c583df00360f8416584750fbe0ffc0d28567016e0004321838b03121c443778029120e26c44e188b111061a842f1400180c6054c16580010042009412c4021855a09c2000c2cb004a164c2c58273000209642fe400186720f7405f82731f1600c4000803d0b5e0f7c7cc805903c6077c7328f61082a016c16c80211d0d016605f827307ba3e2c01880010b5e00947d283df1f323d04033805903da3d84180878f0f160afc06c8e8680b300c414981f08063009405f82731f4a0f7c7cc85c707ba3e2c0f281db21023d847a08e6504821054018805884e70b2c2cc858b0c7e190c1398029071600941ef86ef0fbe1c42139c5f711bd02fe306802507ce1a2c306802507be09cc05f43e78c1a0b2c0318153053202fc6ac86ef086e00a439789ba81b303640e942cb8b32162c2fa863f00c600941ef827302a60f8c1f442738fbe41ca010c0db0026008407581890169096614c868a804b00940a9806389f2018a012c02507ce060c01282cb04b21544222873307ce0a64223872b08b6231c0c4889b04e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dc32240618fee17dc2fd801f01c6003c0cc819700c21ba403180bb01ca0b8404a849d09de117c092809b041a02d476f815f000a12e44b840e58586082205dc6e90fee03742fb859b0b2a06640ce8d0509120c541de83d10831018e0cc819d032e240409183231a0a2da447d40618fee17dc2fd801f01ba038c00786f700c2240448a81230da21cc448f40618fee018483c825280c31bdc2fd85f70b3616540cd819d032e117c030820d012a0c0c387825700c6063c3a180bd0e3201ec20c406380c60392030cf671e0e3d4c7b08f63083a018200fc0e30dde1b9405d86b5003d048e480832111fd007e0078035031e1ab400f40638586048a00fc59b19c2003c13b858d0c7a0e6400f80190012066c0ce819710be018c161836d077608264a381238646259a05dc0dd01c6003c2cd858d0332066c00c8023033a065c0c5817f01760d3c1cb838f04ba0c4431e8277024602d44a388ff12ce0c8c42f40bb85b61ab400f800f0b3616340cb863d0176083410485af0b160c8c17a899885b7003c2cd858d033a065c16d86af094618f405d801f05e226644d282f58e6a267a178c20d05e227f439c89ea85e309bc7a98f611ec61cec39b841d193909de13b88f7125209bc49d427784ee2404136891484ef09a4135899e816b02d413b84291db109de17a82f11e4d02d67a582f11dc9003e00780b5069e0cd42d5420b8e52160a05ac00f07660ec41db83b5073634b41058919141225744618981016a24fa105c20b001e0ecc1d883b707361be413b81490aa60e244b1891f130e250c1be81f5053e1cf43bb903a87131cac10542778416003c1db83b50e562322105c035001e0ecc1d883b7076a0e6c48789f7117225d449a8951016b0a7c0a486fb1a2a1ddc37940878f021da2007c00f016a0ce404380350dfa1bfc477814591e61cac47340b5801e0d5c1e94087801e0d5c13b4083841a246448a860f1211007e48c890f0e6a2452007c011033600640ce801f001e0e2c2d2836d0016002430687bb0169003e043800f033600640ce83cd0105021e007820b028a021c48a8919070a00d439a890e810f17dc2fa8086828b003c0a2820a841b08344fe861313a1083630a86111399021e0088019010d082e0cd8019033a020e041836c828b0e241c2800f0a7606640ce819701c600d420885f70bf608340a286e50dde3414274820b07120e142cd85950b1a0044011859f0c22255c2c18891136e041407e831f09ce3aea274c9810c2225ea106c3850bf617dc01a83890e0e082e4ae85a1112d05160a2820f041a3c220a2ce73041639e2007c00f079a1fdc208400f8022066c00c819d06da0f4c00484e9012205140a5814d0022006419c832f066a228443388ef119a003c46b88d506fe1be403a81f5075633d229dc00b0a763f4a104cf0d1e8e082473d453b88220e241c2836f079a14fc34c80350bee16bc2c988970a76222a2c9c5fb0bee168429b87710e1114fe29f859b0b1a00d42fb863d0b2616be4ae89510e6a255a2d0c9f113fa26f40c184850992230a2c9c0110046065c08280fd1d7a3b0c15e8eae8a7f225c0c6888b0bee14ee39a8890882323bc1c488670a6e0e1446a83cd0306063445088e707da154c3b48fb72076104446b452b833606741c38ac5155e0db2094c3b507163f4a092c1990032008c0ce8125100a04a2237c17b08de2822253c9a5133e1ca44d5448983320674419441183320064011819d0762164c208446f8e6227f2217c4f90a72201a208c199033a1042160c6bf0b090aee27c82748383043c2c2417b8e5a1cdc5014035806a062c0c6824502f603f44a4895d0a7213e46c382ba82f709140bd403583160634122803502f721ec44b853909f21cb46c3889c806b062c0c68185004600440828245058210bc4d288a90f0a1da47db84f9006a05ec4ca81c101de0ebc4d5442f830a10bc461853909f21cb46c388c8885f0e841bd81850032008c21784f9006a27840928b6b021a354c3bb8ea90a6a1dac27289d102aa26f404884a6806b14e401a442f87421cb429b8d5305da12a44f242ed8ab613cc23742c1848a2524452895d0a7213e43c287691f6e2dac01a894c85771cb44b1424589f20c0a11dc59b0b1a18643a883950c7d05ee428896681cb0c6c4a380e507160b0a0bcc6ad0fcd039607285ab02f205ec4a4823b1fa61bfc37e824512c508ee11d81790b5605ec4a483c312c61864122c72d12b908ee2d5817902f60aec0118011020a066c00c8197024622940858ea71d96063c27c8ee7027638f407480e31db208b473782090b4105ee2d58179057603940cd819d02f60db41db896311aa18644ae85f70e52255a0bdc17b0dfa257437f82ed12c505ee00c8023024622940858d6482f30aec01180110b560414072817902f621ec11d8fd30dfe1bf444e88970e560634445423b853e066400c8023032e0e6c1da83b3076e048c431886d113a052408586f30df63a9c7688ecb0eee0b041e5873d04763b620bdc1790576008c072819b003206740bd836d048a22741e183c10246218c436810b1ac60bdc433826d0bee2242122c72d0c32225a0bdc6ff0dfa2274396889682f3066c072819d004600442d58105057603f46a6836d03323ac41bd8147053e00640bd852b02f2048c753810b021e0bd4464842f116905e61cd81991d62) (ReplayFast.packedGroup 6 0xc6c0ba423b885a08ea15dc8a1045e00fc0cd81970b4a02e4466818b11ce082c39d83c1077a23ac46888d70d1a09a446a80610477428c472422f845e236447780b5816a1ce4473422f91de00fc0cd8197001e0e1c117860d00160e240c68144846b233446c803f04d233844684209807e066c0cb90c3001d05d60ba8462824b082405a40198032008c185818e81071b843688743063101861b882f0807f166c2c6803f00c2020c31d863d051a0aec113408380c21bf40418125046a0824031423587960f3c7e940638b3616542c6859f00c60bd44cc41258106049403080e10b36165428e90bf0cda0a04141842a8107159c07081250c8a1bf4041859500320fbc20681bf80560d741324125847601860308125035f177c0b0c34f0c3104962178299052e08d2030c03f0d0a0a6414880830b361634321845708b2049403080e105a1049621c80190dfe159c2ef87e900f611d41ae8161207a06ba01fc03f01ce41e201fc42f0106163400883f9024a150c2fa803e824b10bc0df8125007f00fc1134125a0e604920dfc011010616342fa83f88107020c14b8299037e0afc05a88d8857f06fc04182990b2a0064030865d214617d420684b4837f020c14c8297037e0d3c2ef88d90412082a0dfc1bf01c2020c14c82971fd214f4362865d046b2364105c8f30e66239a041c1bf01060bcc09283cb079e0afc839412581ce082c13382090249082e0cd8197046904967c08095024a267c4c7890106d2129c3ec41258b3616542c6859f041604947f9806305eb27dc39885828417271c39d89cc824b082c49d89eb073e018c26d81248417166c2ca858d0b3e1cec49a888b04be163a092c9151122255c13b897a810706fc0cd819701ce0bcc01f831505ea089c7f9818b016a00d425c8125096d00fe1e7828d031a020c105803f0711082e1b3859b0b2a16342cf89f7041627c2113c59b0b2a16342cf84ec837f166c2c684e9051a0a4411381bf0c7608242748291051a0a2c46c88e70e7623aa0dfc59b0b2a16342cf900d037e13b617a89990b7e27c2274c0e701c218342cd858d09d218fc3218299052e0a1c46888cd11c2236427590b310cd13ae04c864b05d113a62cd858d1ff2151c36286850c79136605586de8973263c05a89c6896f267c43d890104be24a2253c99f1332120c4c74369920221ec04c898e86170c2c02542f586d21ce417a4369934a1cec4fe406180c2233a1b3c36714121cbc4fe43678e6a1cac50142bf8a2614547e9407b8cba19d2030c06100f626aa131c365096d098614385f70cc210242b080cf091e13bc1308263106a129c721426389de1b5c1dc908304c60c241a9836706d20afa204c48f09de15842048042857f2c042f682be896f15140d287e6894f20d425b44a387160b52248c5430d5a1d44313861b0e220d442f287ff014d117e248844880a3014422f449d864e06da244c40509b104b675d812d1ca1094e28c8252843f00dc10f405b8a6a016a184c35906110e3e148838e837f0e540df44718d0635420bcc54302f111be1c3878c886b0cac21a44678a8e18ca0b8c55902e1116e2438a5c88530de4685421186fe0842125c3a504950cf637e85c4805f0cf4017422186f208820fdc2cb03f508de18f8236883b0dc457e4419878625b2156c32b055901fe2d8807e88230e543ca415180563f240a8814f0816016401383f72089101e2b184730e450f462b1838b076e02fa139c48f09da11c205fc0bf206d07fe2b089d4800f001c33581ff04e50f3635e832c8633066418c42c3872a0b0a1c7c0ad0d110e260cd819d0dfe0edc1b6432987820db205cc39301710c5623784a6861f0cdc01a43038a56003a178c3a11a0e10b216dc6bd0a010b0e3178ac4837f066c0cb81be846b0e5411a4277863a08aa129c51f08ce134a031c06313561cbc4cf4175833a065c0ba420d880a101a104c503006904a60a686fd025106fe31c823482f70dd429a815882ef03f426840b5895202d20afc32909e102d60af817711de1cc405a41778e5a057e50488f30bee05ea092c38d0469022e367845a80130024378808a8247154c81d40bb84d20f2202fc14d00bd026e134822a8127156c2758578811700240078337066200d404989011292259c4cc8379053e026c454817f10f6051c430874d19c224a40fa83a5069a1bec04589aa8137259c14f899902ce05241d38553031e40ec3bb87790f6e1c4c35e8257134a1be439a872b1a2a267c4d580551251024e0078009066e00d4049818f0b3616542c6859f04ae02ec4f88737013502ee39c873b016b17dc4fe409380120cdc01a859b0b2a16342cf808b012627dc398809b8bee160a049c73b0e6617dc501408b8dd6025a03dc72b1349018e39d87331405018639c87331411017e37f83c31fa5007e1e081990336024a004c5fb0bee1fdc00781990336065c06e801f001209dc12e83bf16d20f0401a818f04ae129c2ce817b141100263fb85f70bf6007c00c80e300120374007859b0b2a16340cc819b00c23c9c73a8f451d2a022c02f8f4900f618f431f85470e220d3c12e90d10cda00d4031407b832e3d1c42f867b1229018e2cd858d0c7a18fc12b8547037e012c0c740618fee17dc2fd801f01ba003c2cd858d03320674030863d0c7e095c2a3871121a20d3c01a80e5061e063c68286d700f6)) (q (ReplayFast.packedGroup 6 0xc8c0dd87cb07921cb413483e113f106ee0a486f9085e001c446814b07b60f647db880916d606ec01589d8879f136c4bb42bb885e155c2ac87370576276214ac0910df210bc003888d07aa0f6c1ec80ab015227240dd8294820710bc003888d02060da216dc56500be05f2081c007085e0ab44f9810313b21cdc39682bb93da428c4fc4103885e001c446810312a60ab44f9872d13f21cdc26d89ed12ee02243f482db11750ab621780072166223210dc115085a40cc26140078436001c26f84e709c62204444848f05760ab444f42bb84361ccc39582bb10f90c5639983ee8437086c00383152166282c26f84e709c626fc04589e2862b086c00390b3062a23140c083ce862b0c5427189e2862b0ebc2a886fb09be139c4df8571057e041c08584891305091e1ed83d9119626240a48e932075086e395800709be086c27384e3048e232c457808b116d091e0c0872b062a001c26f84e709c6022439a89b90116277210dc7390aa61be42978149048e1ddc0c489ad09c640ec4cb86e112d1001e00383d10e56086c0c4800707a20fa41e743ef8e5e26821f4d0b304350f46003821b085e06244cd90b306310cf64a9869f12210a5640489110fda0a5218cc72d13e5001e10d8007085e42cc18c83d107ce0cf44ec857b13350cf619e89970f461cd44ee433d8af61cd419e43e793c615ec4d343d1885e0f444f989e321461cec4ff43cb879627621eec73713d90f2e39b83ca87a310bc1e8873913b10f4639b842f0e720f2e85189ec863310bc4fc821b2166282c0c483158e7226b210dc007111210bc44683db07b20f2c44c821b110a14b41e8887d0af6227c18c83150df61544397850b11261dfc14c8d2f0de621da1e8c42f111a1ccc39d889f2146224a1e5c42f111a1ce4395873510fa227c3d18892843710bc4468547079621f410d87bd113e1cbc44943cb885e22343998197113d0d26067815086871cb44fc41bb885e14bc29989c8800f001c08681bb021e041c1e841bb82fe06ea060c0c108910b0e39c8733141506ee1f38007037604344558739216623120ddc10d0685001e1f3800703760b0c1a1c1811a5a231439587350796232a161c2c307cd00be01782fa8587001c0dd90b305861ce41ee42c382fe231214ac61508a1030624980c08377001c14a887d03761ccc44f41bb852a21f439c889910ca1cec04b81bb11250a5643282c307d2227c2b583b507ae0f6c2a784bd10061ee469687430afe226443b86bd0df20c0c1a183490b0a0bec439831b070a0f4c43482950e6a224a1f4cd2d0e562262161c52f057734b444c40bf8ad602fa003c3d707b6153c25e88030efe0524179816d085a28841a282c30a5a14bc003889f10fa221444c8567017d001e0b683ab1442001c15d8d2d1415001e0c489a712d224ac4c8839708ce001a1f3c42f111a10bc1f3817f11750f9e21782f306d10f867f9893687bb05fc45543d190ca21dc2b480cd1e1d0f3e39989a687971e8c45f43898ff61af400e43698312266a1b3c10716e9096612c88030efe03bc1d58ff312550c0e1ed83d706050d962db88aa867b428c4d043278f0a14dc78f4319828e052418ac87d03062192161c3db07ae0b0a06bc02b02a2032406b430f8d161a8c041430b873e0e844514303848e4072180c9e305e6231217ac55910110bce2ab825920662daa178c6bd15450b661ba832309660fb216ac8010fa10b4e087841c85a314f42bc42cb85461c62161c2470ffa12f2105c7f108a1037620288130a1e3f9428887610cc61c7406e820b0b6a19e215fc14907b60f64285877f02d90aee510816d074226b2156c6cf1fc9098e1ed83d7022a12f4401877f085909661ed83d7021a12f2125c3ed0e921612123c3d907b61f0a11dc3770df20e84190824b08c102fe1db838b0a8e02fa11ac235193e1cd465242358e5e1ca464e422f830a2b7a004c00904c508a600484a2844f002424840bf801202fa10dc00907a1082e0048406800f00240034209801212720a8c00902a107ee00483e683db002411441e3801211ca0edc00907d1070e0048464837700242bb40478012011a02cc00900b100060048000834b00241f0419d801217520cdc00903f50666004833c832f00241ee418780120d920bac009064d058e0048300828b002416c412980120b52092c00905a5039600482ca80af002402b40d580120352060c0090181036600482ac80a7002402940b58012070a053c00904b1020e004821a80c70024123405f801207b201fc00903c500d600481da805b00240dd402780120692011c00902c5007e00480d88033002405340118012009a007c131027638ea004c011007e003c004819b032e008c00c822d072a17dc11340198046007c008800f01b617dc00c80628047003c01f8199032e082419c802c803f00fc00780090336065c05c4011807e003c004819d006a0c3c0ea400f801e236400f803f0022008c04188ef030a05fc105886700be0e541c88743046a235419d80e5020a03f47594083801e236438280b4801f007c01f800f02520e1c477805f030e051200fc03f045e1bf400f88d9001e0c0c16183b7031a23ac479872f11cd007e09282bb10ce239c105873b11d6007c1de8082803f08bc01f82c3119a007c468826906ea22841d083c511ae08ec3bb8fb70ed61f2c7da83c901f2) (ReplayFast.packedGroup 6 0x18dc312801887af0f5c00843dd89321172166c64f07bd00de01b82cc87b70e8c1d685b280bf047402f8153011d0f662f485f1003107461fa81d087af054c6c243d5892a1a5a1e8cad90e562b5a1e7c34b079b2be439a8afa86971cac3978af6849f0d2c5a9402f873e042c017824f02d10f2e29a82d8849f1dec7db86bd0f421f2c127871e871334dc02941db9a6e076c24581250d9a1c521b4cff3179903de07b87f886cb18d43118018864b0c9439d873319810cf61d1833c81831bfc2b5845f01810d5e543872f15150d3639a8a8686971cbc5ab424f8c8e093a017c3a10642042c0b4877b0ef23edc3d087b70f9600ba1a2c7012035001e003882083f307e40ba4103870e040a1a1c28f0f4d0cfe35386b301c90cf61cf8bee849f0cfc127432d8e6a1ce46404325990a1cbc64043198e562a2a18ac28f0b4d0c2e2988a8886071cac39c8c848603320c3998cc285eb330c39a8cc0859f1cbc3958cbe85871ddc3bc873d0f6e347215fc3350a410ab669b80578ace015a154c60d05ba067c10c42779a3240ea02bc7230d8e015a12cc3351085091e2fa881a843701bc0ed420b8fd21b1c03785ed033504461a98cd882070a3c66c401d819a0422003c111003a082c10d8a0b04b21be400381030a62232c2a98277048e03e407e896504c71ad420942598306044210dc20b02060444395872f13fe086c3b98007028e0f641ed81030a621bec2a887c510c2257c1c283350d6a09544a083ad04b2246c1bf81f502b210941a6425984361dcc081800710c2257c1ed83d921821ddc14782fd1306060c37988c48437001c0818531028e0f6c1ec86fb0aa2142a105cd2d022300740888007020614c40a383db07b226b437d85510e560c5440489a70ed2001c2a18d4f064a26441748902803b0444081800704161cd400e84b10af6099403286cf07ce0d641e0892b00de065c4c8825f120634dc0ed80bf83861e7c0f6401d8206082c39a81110436007469683e6803b044410581030e6a138c15480bf020600742418259118a098c26d898284b3136c0cb88b304c625ba00ec21b017e0f3400e421b855202fc4cb88ab04b2086c4cb42a9800e040c29883d507b2060c4d382a90a861d440d284110c1a2644481874508990aa60818483032e264210dc4e30205007600381030a620f6c1eb881f003902fe08180070a9e154c1f3821b116e265c1e180bf084e3fcc02b89c5126634dc12f890c843715ec1b2420b8552082c088808921461e8c3f4899711561af410d42a98416044408189a10af627742a782a90d7a043c1568d2d13fd086e081854f07b60f5c10d42a982220cb44d0420b89b604444b487a312f904ae368880d0a2e082c09590210cae194401a8b9d0031082e15482ce8223040c39c87330e76082c1d0839d02220b0c4628743130504461ce839f07420d1415f811112fa1d0c45f4111873a0e7c1d082f5114e044449242f58e861b4402a830a857f001c0818531028e0f541ed83d9140a232c4a289891a4e279c2a785430ea2353c40483250c1a275c3f682bf1241082e081873b0e661ce410540dd81ba1c42179c6fd21a202541c886af0a1e1434313861b082a014c1ac86970e3e195c01a420b82060bd410582f30606278c19084e313061d0c180420b800e040c29883d507b2282c50285430ea2434c6a783250c1a25944eb892110c20264105876e8607001c0818531028e0f6c1eb82f313c6138c2a78301012e1d0c35e8983003a0c0c087880306961ee417d42f38206001c1ed83d7035e434c4ee895909c60bcc43088bf0ed20e2404b42f585ea09941a78619214627fa17aca0b140a06ee3a882270c4e186c0c0c6d30d920062081c42f0206266c0c089f9063210bc0dd89c90206266c0c089f90e62353c4f641bb885e040c4cd818113f206ec39889ec82f303e40bc41bb885e040c4cd818113f20c640038535085e0f541ec82f50ede1fc41938911013206ec2284327872a186217ac0070a6a10bc1f682e906790afe04c8450837718343a84103885e06044fc86fb000e060c45d8559075e040c4ec810d03760afa081c007085e040c29b853513e6272437e80d68207001c2178183117606044fc83af0ab21bec08182bf0ed2041c08583ed12ee254c009c6d7002509de003814707b60f6419341bb8a6e34b44f94103885e06044fc810303750606217818113e606bc4f68d2d133618641ca891104de150c868895305ea276413b88bb00c20f3a13bc42f030227cc0d789ed1a5a266c30c8395122209bc2a190d112a6001c0d28743139225dc1ce8276860b20bc2ef42f5885e1b3c2b18723069e060430c89f28577194427e40c187ea0fdc0f680c1217d060615d842f0302266c04483dc857710bc45d818113360aec2ab83ca857710bc0c0899b0742001c29b86f9057e1cdc26d89ed12ee428c08a89d88303001c29b86f9028e10bc1ed83d90af627640c188bb0aae1f0c3bb842f0af6276426d8180855b001c29b86f9028e0f6c1eb83d9060906ee0c188ba830310b44bb410382920f6c1ec86fb05e9001e003842f055a27cc08188bb111a06044cd873713da06ec3928342837710bc32e83428207001c217888d06d2040c2178007111a15140dd8911052b0e4c054816483770e84003842f055a27cc1bb8149020622342a282bb052a126c0b2895306ae))) (q (q (ReplayFast.packedGroup 6 0xbf40c4835116fe28fc20ac31301fa041c6aa402980521cbc3958043082a11566968cb2882b010c696802903d31cac2fb8b4c81b70ec436b81e8805300a4397872b0086036c696818303120a4c1d68a9315ee10542fd8ca0882b11fc0e484c9021630c417e8c62839311fc20a40db808634b40148717008100a60218189008634b402181830086115439585f509de158414c8457005228645538add013211fc2738e8501b60722014c45f08fe139c014445f94ee2e5c5208c4680530eb42a880290391115e27783b10dae0cbc66c807906a217dc498831088ab040c202c56109de1012229c3ad0df62faa228cd2d1095113e19a851a86cf0cbc66c86d706cd111e0c18ae68857062454a44058bda066c2c886c90d4a115c1ea43e18312292a1bdc4e715bd0bde1748a1885af17742e542c18d460062045ca6105d22e12022caa905d2286a021c0430116011439d87330e7232cc8518cb683f71cec1f0404583760112021c4430085000e00181fa85430dec215403785ae00da060c14d0181094e380845e817f0ea405f420d882640ba0e1c37108a1057e1dc815e82c30c7417b40bf821e0b02023c38d008d026e2ab85a2808b010c04587330e76058465a4043808a120c23f808b0e661ce4021809b214606ec652409b97b6328c650839f017e1b840e18b95188a095c1348321045629d2021c5f501160a84022809b04a613d420287330ade120c2098af9008608348598c33016e2a54291886087b309a416c42a189ea17d42db80cd041b196c09285d90419094e1cf83a307422aca06ec39d088d022e022808b01ba094c634848518f2428c2124253808a0374045847f090631c463790a30e5631ca06ec5f50116104c04dc561080a13d469186cf0e821d8433183d8811b03f46aa408b8376022c022808d0ada107a021c09521a2010c83587de811b0aac2b2847f090631bc0668405024a196c23b85d909ea094a045c5b701360114132834f011a31e423f808b18dd0236132834f090a120c634808b838613d406e4045808a022c39987390e760a845fd90a317ed022e022808b17a61cac39a8bd521462f42045c16108f90116022808d0e661ce4227808b082632dc57d84a30e721ccc2b0852d073e0f8c083810b18ce1b5c66a408b889e0e7c39d873908a6428c3708cb318c614b408583e309be139c0458ca088a7428c57b444f8e761ccc0b081bb196a1ab4193875104ae2eb430684eb1529023602282a10fea023420983d1089e139c1f3c5f507cd113e1d583e3020e042c2b084ef21061b5c0c3cc410e5630fa046c2a10fea0114227826507360d6403286cf0dc2158c229810b07c6137c32e806f0cc6123c2cc80791602061c2698fff03da12ac2f9808c88a730fc39a865d0989113e56b873521462b52150d0b305410b2e1748b8e83871aac0e1416182c20992150c0451e41026e2b6865d0576158c229809b1a71066681d8c36813713dc1a78199031d011604d80cd021216dc0228d290e661ce465b8bfb0a5a0a845d782690596129a150c09b0b6e01143998739019a04245fd84130522128c0e44045813616dc24d809b0b6e1094066810908ca12dc395804502fe29ba022cc41074a2e3c30a838103ea1be40a382e901321da43b7804908aa00cc3cd87f1055e0a8410c8045089d12de232809b0b6e05fc6488551171a10943fa841314da0ba43b588170aea139c25ac5f518e1119604d87f50b6e104c0668109052217d42328427096a1cac63984e70393123c27781c91ebe3a7c11f8f3e896b3244638855109ce15d440b876b10c205fc53644658b2217b40cd409b88ca16dc04d87330e7606ec5fc409b8b6e119439d8733019a05fc084832703760e7c54a8c65175a32d4190809a88cb11942db847d97aa1cbc0dd8bd088cb0c9c066817f021216dc0dd82ab08fa12d42328147074a07d4174825f06fe1da464786fb00660a7c8698c0c88ab051c6208b8f18220e940fa837f08a911062208c10896b30f43978c4089670ba41f68b72859708ac16c83210595129e0bf8a968947139c24ec5f519490b2e61a82cb18cd126e5e9872b17a90b6e1e180a5013e036c16d447d94d61cbc537446597161cbc5c744418e5e3032155cc790e5e31f213ccb690b221acc00c41fba0ca07ea0e4c5610eca13543b2847c824b10147e484050ac2196c24d883708c902c681d8bc8814707dc05881f704f2072409282ab014501c6038900088371bfc20d405f9f8e046416d844100bd126e20288128933307c39a8c1c846b15b411a8ca10e56328a021c50f0a1a010a24bc72b1965010602087350b0d12460d485a91f99122e550872b153d1226559872b156111ce5ef872b17b9119e39a8c6688cb181c3364463820e004a230caa10e5e2a7222cc2330b7a08b222bc49709a6135c205900088a30df41bd8a6c88570a7c07e8d0c884f30443958c0e884b31ec3958c7c882b139c1f14029805215d205fc26506b2019436780be8827104c39d87330e72332a209c4130e561cbc6464413991e1cd464840bf9a6e02fc10d43e787ce31ca208c68b080f179405341d18d76074203cc48f09a601e4841419b8812066a1f7c6bd012d0fa6317875087cf1cac63843d7829e209a051c3d701460042194c6ff03ee0ca2059c0d30296152405983dd88720f721f0c73919650b2e19582ca87bf) (ReplayFast.packedGroup 6 0x1dac426847d08fe0a3c1c3852d08020c5419a835906b60e6c25c440187da128a023c3e30caa0e9c6088047188102c62ba83e301620e9c53041cd82060e1c40a88171f6e1dac1e88a1b039a0c5419a835908090f4681d885301dd0c162968c8515de040c62d83a7021607242fa8c98806b0e5c2a583051fd21fa434885d300690dae1368a3a85c30f1479041c18d7a07020e3c0cf0502071c855427b85262e42025c0e1009507e65248735148d073650d83ed157905965dd88611495054e0fc84008103151405483930522020208ec4330656181480585a8823306a4248827b05c102c640b876b07da02c455e40ff98ca10b457c40eb98b21cd462b4081815e059407f8081004e054c31540818192020407540d98ea2089c313861b00c5016e14c8d2e808f03641b580468003016c000811d213a046439987390e7632dc01f8cb48233046402d8001213a109408e803f0555047e19181cc823b016c000909d023a1ccc39c873b196e06ec65a411d8002427402d81190556047c08e41cd86422ff208ecf210233046402d857b023a066e696819a823b016c08c872b0e5e1152088c2850766429408884148233000420a8001050a34bc08181cc80ef284c1f68ab480bf16dc106405b887e10ac02d8001077e15b406587e302fe3fcc10683d1077e032c3f1811d023204240fb827d0046017c1ca8ff500ed10fe0c1805a886310c45c78739175d10c6399872b171910ae02d8001023f032c08484148037047c00d43d18dfa15940a6848f09de150c356852905c612947f585bb1a210ee61dc8b8f0e762eb21dcc7330e5e2e2a184c2cb0e722a5a0b5c72f08cd020e0e3908d0622041c0b5830880b7000484e83d100b615b41dc83d10002020c20ac6610bee029a1dcd0b304190d1603e80ea8107020c01f81cd850e15843308f430d1610fc2f68642820307dc05c40a7850e033c4694083850e0ee40a5839303ee02a47e88459068a029c04181cc81ab040407f80d4807f179401f43d180b63c821b3c3670e661cec57c436795aa1cbc56c434b87a21ccc39c8afa859729b43958a6e808f0cac0234261859629ba02dc1890002016c2bd826106ce34b41a58afa86cf15ec1b38d2d07c32a5c3978a9286cf0a0c69683b30b4e15ec1b38ccb186a120c2648235846a17ec02043678aa6169c3978c3110c21da47db903b14420d9c63143cd87da0ba45be408b902a205c7db876b2076022a02dc00105060ecc382857b04c21cac39a83cd0b4e30cc54a855301fa21843b48fb720763194197846f175a016c34c893c84c30984000437b87da0ba45bf42bf82160e9c04640b1902a205c7db876b20760fb4602404383ee4292000c0430af6000402180b117d21cac6968be68163010c6968001016209ce1398bfb0e6a2fe2139c72b0e5e2fda058c001008609cc1f082990a5a17d45ef847f09ce02c40c1848884e7010c000872b04e6062452442738aa21cac02180010a5a09cc2fa8b6f0f5211cc174847f1acd09ce395852d0306040c2448bc7075e042c0e485f508e502c62a985750caa20545dd8fb705fa02c2000c00100860624228416780ea0ba45d74001808634b4000402981ca1a2a000c029008600040b3857b033732d439a8cb682cf000401480430f460a6465b81891506111c1d5855302ce314c81d810b0eee35543b580fd024a0e14610416787621b5c1978cd905fa0d4420a8c20824b21843c28c2101f20afa000c029008615ec0cd800103060f32000c0430af6066c0148001024a099c0b38735175a07d430a83810856080e1748099042d0496092816799962ebc12f8189152d04961d5855302921cd45d681f503122a5417480710ed230cc7db82fd20763192038c3810c2a1be417480990ed21dbc02480330f3610c2000c3ab0aa6059c2bd8387051a33641018c672076042c3bb81c90ed608d41398409024a062483a8071018a2a5c0008861089e30d2101c28d070e33642a9873518ca40ec08587770ed6213410183350b4e0d641ad818909722a52101cc3307da10aa0cdc19b00860a642bd8029040617d425e81f506f60cd40c4818315f6286c0228615070202643b780490f361a6410c819f16c50dee2bd837b03062bea1bdc57b0532062426183a509aa060c56f837b157a286c23f86550a9a115a261c57b097a06240fa84c309aa135c2bd81831435135e1c086f9028e0ba43b48033053e060c55e44d583062b2a261c57b053212f41c086150df20ec40c186d7065e33640c4837b157a0d4450d80450626051c04c80fd0ed2041c0248033056a134225ec1831551101650787848407040c0c184048337010c01483ab0aa615ec0cd82032076042c3bb81c90ed60ba42fa818914f1080e1d5819b097a080c2a9857b0bea312423f84e70aea205c3b58189011512f62a982990af60ec436b832f19b206241a88313020e05b40e487770ed612de174847d8bea29e20cdc3ab0af6066c5d7810318ce042c232c1c90939066e1d58553053215ec23284b708fa0cd42d383590c9e066a25cc3831aaa01d407c809105be3374119419b8b22066a25bcb8502160724253c5f5173111f61d5857b031211f408581c9094e12ae53c85fb1451129e2a9903b0eee1dac1d5810b03922184251c5f5182d11f66028a610bea312423bc47f0991119614c857b0762040c36b832f19b2)) (q (ReplayFast.packedGroup 6 0x8e07f808b004600040e48239049e1cbc241852d02a6025c35e81f91462299c3a186130a9e138c52c8575021e205440b88190ff61fbc3b384bf0a12123486985430d5a113452683e5063e3f0425641f9890614b40fc854f09c615d440b876b21a612ca0a9c52d02a642d46b38260849f08e407f80230a5a00045358c811716153c27182e90ed6205c2ba847f18de17ec59b4239864e072210cca6b0e6a29b20e4c08b01fe008c2b6820d00d7025c1e1806b00ad03fe0c1808b81fe42cc07f808b004614b40008189036a0734271810d0392120c39a83e307563fcc5e941c98046022c07f8189039a00040da810d0ada14b426d8c3d074e072463785fb07fd07e65c3825f06d1073656a873515ad03fe04580ff1e4106d61968c8282cf40840da82d7086903fe1db856700ae01ac2bf40eb89b603aa07dcaeb0e6a2bb2075c553207603aa045c023011642cc00080230116054c668816701fe073424180fb1a5a323a07dc0fb090614b401e87770ed634b486984b314d5073629681cd0aea205c3b58d2d04c1073629680fb021a0ebc1f1417d84f6093a0b3c023064e022a0b2c0fd1021054e27180ff9a5a0c9207dcd2d06cd02c662b872f18b5022e2b6820d03120f3c0008063021a138c66880b101f6022c241815702ce03fc3508bac811714b42ba83e3075e022a07dc3cf021a138c2b6820d02a60bf4133828302ca120c0ab8167175a2fe407d8cca82cf1cac01e86a117550596296857507c6205c1d583af0ed607e41748b7082a7043427181650a5a15d41f18817075e1dac1bd815281630f3c0008063021a138c668852d0162059623f8234816315b41068387079e0a340584157952a1cac5494153952a1cd454b40b187c60e6c66c85a707c60ebc0584063859e0bd2011c0230112018a07dc3830c2a07d41014071870e0d0a031c001004603ec03884e30a9e062429685ef00c6177c3f4814107361af41fd84c110061d2c3bf881901de15d423f85f5159901c60c485ef18720624568810b0a5a0e9c0e4807082831fa432e85671f5e17b402940fb804615b43d1818e80c7043c0868abe8087154c15f4023804605fc01190b30002008c0c480430696018c2fb8b3a80c70434296872b075e072425a4043a16603ea011c0230002010c0c1806321a6050400080230086060c03181530bee28720a9c52d01b217dc259876916761ecc0a386fb02a6055c1d681f50c320dbc0198b21053e2c4a0abc157017e10545d84157882a2ef20a9cb81017e2dca0a0c0010046010c0c18a67170e0ba43b58817216a050423f8070828314b42ba84e700e317d46354063a16a14b421882cb01f602641bf84e302b61dac40b857508fe0f9a021c02300863c82024c5f70fd5010e696800100863344296829900c601c412a83350b4e0bf41ac839b02822aa457d8a1b1566185404c81f500921a640ab41418a5a04341e881c90eee1dac25b84a680e3138c0388a1b157a195423f8adf0bf62a82038c4e30a5a043403880b108fe05043bb876b06f612aa0a0c41507a101c627182990a5a33641d8836f06a601c423f814108fa04341bd87690ede3edc3cd80ef06820eac0b28153214a2fea0a9c0990c2a01240a9821882cb04445dd415381fa0af42684141947e2dfc257811116e101c608684e30a5a15d41f1881707561dac852816480c70a646618aef17462a2c0a4809902ce1da47db811102462fbc62d83ab03ea0bf40388c2880871cac668852d0532010c27180630aea11fc0a082fd02a610020abc37f070a2d8c16f819f01f2055c3b7879b0431054e2fa845e8283138c296872b00c615d423f8401007a1ddc3b583cd0bea29da031c815102e3edc3b5803d05ee2a9a021c29917422bb454482e90ed23edc0918c5905fa309c2fa8477192d00de14c82fc80470fa4021817f00460004021818301f642d41658037182214b435a84e304720b2c648856d0aea205c3b5878501f20f1c3c3403789c608e432a40238002010c0c180fb216a05fc165872b09c614b4011857508fe12d2011c72b0046303c271881510aa1fec35a8037187e1afc08788450982191c1fd80cd03a500de1c6814d07760cac1518efd146a0b74329864f006e018c0a940238e56138c43080fd0ed21db43d98767017e15a40668291187e0eec0be81070236045c0a08023068903ee1818c828103043c0bb404387d20004296804301f607340c4834b192204341d781c9010231c20e6c189190503ee02180010ada07340c7852d020603ec57d8c67021a0e9c23240fb8002334414781030222049c271852d01f62ac45648a19075a1afc087824b15760cd4182847f080317d456e43058aea3bdc77888170dce1dac08c848a81f7040c147838709c614b408683af007a07243bc877d0f6e1d2c42e83050d7e211405f80fb0982191c24683fb08221f7c2fa8c150d4a0a9c34b86e90dd611aa182c3af0a5a04340e485f5188d09fe3be885d108907362968c8319862bb408183af008f316408581c90bea325a021c0010e56011c0e68189069609fc1cd83ab00862f5213fc72b021a14b40e4808118e507360c48c84808f1cac668852d060a138c0e6827f02220b2c1a5810d008e08e623f8238839b1cac182856d031e138c3958cd10a5a07342ba847f080210162fa8ade82ef0c7c0bb440188fe040c08683d10eee) (ReplayFast.packedGroup 6 0x14d40d08a390b821d0c2db809717062e7c35e839d021e092c8698b7883431cc45d440ff834203fc8598731199a2a441318c60842b1f2c283824c81ff08541dd814d2166068422186fd050a0e441518433065603fa142c26f0c260dcc3988a91185e14d4101834105b1085685981a104de0a141c882a30d5e0cac16e819f042a2f92142c62904de1cc454883cb185d068626d90b304c216dc04b86bd21a609bc309837304fe14d4101834103420b64420427f94a22a141698a5a84c70c840d04261878a107a127c26d04d22e9211cc361054e09c210fc29d068e0e44154870e8437191c012421197e22e94615807318b905e60bc8d4683f714d404c8ce90eda1ebc3a6831d053e0b14584822a83f30e8c37d8731174a2a345f881f504d213ac0bd860d012a30aa0edc3c103b6143483d87230cca0e220f4cb67185d05b61ba831d07921f2c7db816d0b3107061368b0a834309bc115416d820e05b42838160833734dc1ca806f055a086c1ac819b20560b04387419b8a1e188c1b2870b07121a5a0ccd02b00a5064e13f842c80e70e7c18e829f00e602ea0bdc53501320844115417784fa3f4205ec2810179011601a8043004606240fc4035808600bc01a802f0112008c092817b000201142a7819b03321de43a5817709c6064c0174043805e008c00080430342072427181e90a62136c0fc81fb0e76313c08781c121a630720fdc53109c630dc08781c121a630220fcc1fb18f61cd463c41e994ca1cec53f41c998ea1cec65341a18342022401741c187da1db43b38165028630da0d0c0431e4106665b5819883372b9439c8ace808b32a439c8c74808734b40214031852600c2021c183005e0edc01180430b4e0a641498b4b0e6a2d32021c001004600bc02184e31096066c08781a115021cd402241a182ca1e8c24c4165863e05920cdc02302f6314439a8c4f0bee2c920bdc4db005d05960b283ec80870edc6548a7b15c21cd42a98ca70532169c0218c192042149407e865f020e35541d58be082ef043c0868ac2808732a46258a7b15c2010c60c41258f4600ba022c7a314fd00be011802f008a32d4092873b18f904960118045005e066a022c02f0046011439982aa823b1abc08e809481ff025435c860505ba087c80540459a5a008c017804480ef03e413140458e5e125a017c02f2166008c0228cb70e7231f40c4802e808b00bc8598733005e008c0c48424805f00bc01187330bee2d3a017c02f0046060c2fb8b30805f008c0228023005e2b3c5738d2d0e562b92017c07721a601dc017800119a2008c212838504aa00dc0f48cb707a21ddc3b58a830532049203bc02f004603fc5678ae700ee2ad4395876915ca1ecc02d80bf158503fe017802301fe05dc6968a6482ef008c01780ff09c60004668817718fa308402d80fd0942314a0bbc3af1aa634b460440ff884a03fc541872b150103fe08684e301fe32dc610886101fa12bc0bb876909a22fa46298fb706360a141f98a99169e02dc1a980bc81ff0ebc3958d53183d0116298845114c900be0008023195631d43958d2d1951008e07f817f01fe42cc011802f0002011407f87390e7605ec2718af716d63edc3e58ff309b62fdc2438321034202ec07c8bab072602a4265417ba16632fa07fc001004600bc022806b05c2008a022c3c50ada0c9410690b3078a15b4106873b0e662a5402283c50a5a1ccc39d856d041a03fc1b384e310c21db43b380cd0286041c0878fc70776319207fc3a11aa601168698c32805f00bc022803501fd054e1918371079103fe022817b00450156044818e808b01140bf8045005e008c399852d0002054c27180550282434c07f81c1019a07220e0ca3f1496295c1cf80bb0f961ecc06c8227038229820e4c37b0eda1dac3b387cd0392050c083810f1f8e0e6c1dd82d9170a09a45e441c996fe02ec5dd41538e662a2c0a08bef067a0fa45d184eb04d21834115809501fd050614380cb0cc223742fa8526808b00bc859804481ff0c8c04dc5f7163d0116000802f00461ccc022847f00aa026c07f8b6b080903fe3bb876b21a614b41bd847c813717dc5ab40458002334401780230e6614b402a80ff09c6026c2ba8fe1008903fe6688a8b15de2e8c17487691f6e40ec06c8c5a80ab0c9c017c153011200ba023c321017500be0a980ff00461ce4000802f0ade15cc105805503922a9c02387e91fe6136c0a086bd15622b241fd80bb021e0b5426041c98002008c39c815301fe00bc10580550ae615bc5b5810d0ef21d2c0c9c7e90d7a13041fd814080ab2bb45d08ff309b62fb462c832103263ee405d402f8a5a082c017854f09c6026c2ba8aa7102a20743d9874f008e02ec558865f00aa408435e8ac9073a043c2c282fb15760a7454f83370b9102ee1b9839f0175011e19085ef159100be2968aed17420e84017865f2042011a017caed17da09a432e87e90ace136c0a082e518b21d94190810b005e3b4c1248ef482a7008c00080ff0e661ce4661815302fe2bea0a9c7390e6614b40a9809a81ff008c00080ff02f7022417040ff8e721ccc1e2852d19860c242a784e301fe10c4174876b102e054c2ba41438646050a07fc733078a0c2439c873301fe054e23f849c81ff138c2a7856d0e721ccc29685750caa205c61a876b0d6a05ec07c83c720dd008e011817f0115)))) (q (q (q (ReplayFast.packedGroup 6 0x2b6c0a48128820b041400d811b09b60cea094cc9d1726304c6218bd918da1be4039411b85160a5c2c44105820a0a4400d828b07fd0416133801b0b12076414b8685050e3ea481080650db6073c09385971da23bac7378ecb16b62c0c59a8a9b16162c9c10382490475032e37c8160801f12ec0078ea5026a38d205ec8fd18d9026659a81c116b100360068104812b0c841918bfe80370c9c00d405b877a05d405e401ba1a6006a010c2870cc2008201fc5470c5a1c343518669069e2efc15d80530f3a0062012c37f0405006e696803f003642cc0128b8916f22e0c51c839d037606bc6a78b9f17522e6c35f810f00b50096859803f003600946058bff14a20c841ce81bb035e353c30c8751184630bc60d83530c1a0ba411584eb0ed2099c5da8fb710aa0254422821b156d0096859802514d200fc61d801b037606bc6a78c7f191631dc35f810f0752016e29a824a804b107c859803f00360c8c0dd81af1a9e18643a886ad199a0d441a783530c4e016c14f8025028e03f40a1826704d20264065825d04e206f43ff86bd05f21ed43b58cf9023502660a38ccd17ea1bec04c4025950a2a4435f8ce504fe191c1338269004a291202dcccd14b631546308c4d0aaa1bec174822b00b61da413380cb004a215413886470e8e1ffa08dc3790f5a3f5c39e409980b602640398be280b72f0c62681f504d205ea01fc01b00b600fa084c2870a8e18b45df830f0e1900fe00d811b007e032c0848140807f063c01f801a823704a408d8b348253046c58190b3023605e40c0801b025607cc6a7812903ad07ce6178a51074608ac6a78c1a83af054c05d81d682531f343b58128830309a4585417986462c6208dc5f7003502f60668fc68037434c05e801b03ba321a08acb19053e2c9a07fc3af022a1afc42d8844817b006c0c080bd03062e2205ed0d30302060c0c0801b0dfa03fc05e8c770a8e07a400d818101fe02f463b854701a102f66058379017a30ec18f829f1fe6322c37d83a902fe29a40a382e90ed207cc1408b34817b032c59a80bd06a6186207fc01b18160de40c08bcf04d607d40fc8c770a8e05fc5348147023630ec18f829f074a03fc3d8885905421a640fd8c8b0df61924110803318fe1da40bc84ff0e3613bc24786bd05c634d20fdc547012e2efc386862100a5046e00d8181179e07e463b81178a8e1d0c0fd40c1878603347e380c10236045c02c41f984be05fc53441a1850609620c0cd2d083d055614182fc82532d241748a22808f011c27d411f8ace0f72089c31f1875006e00d811f195a2e94089812902aa2bc42a381a118ba0c840bf8a8d077e032c2a386fd0286099c5df86190ea20d441a9862104e22c040c080f682ab047c0948c5d02aa006c6568547174a331c2ac814907461bec1b98321207643443bb8fb718561eb43e5829f02a61cf410282c7046e1a646994129823e044c00d8cad0a8e03442e08397023e006c6568b590bd604a20a1c39d06e60f2407f87cc8227047c00d8cad0a8e07e40aa8cc70df6044c578817f151a051c0a1821083f3047c00d8cad0a8e044c57881fb023e044c3a18af08227047c5f8824f003632b40aa8cc717e20e7c2a386fd087207e43e58fb70bc600f405b8113197107e60a981a1a1a230aa0aac11f0036065c656411f823e05540d041b7816e02f20aac11f003608245cd411f803609840db811f02aa2f5c2a386fd03d30efc1a480f682ab098408f81b704de42cc00d892f02a903fe0a380fe82ab1b0453e8c4d028e0e740f4411f836e098485986c1003607e45eb8547023e050e7f58003819a15a4001411f899a09bc0a187cd0ed6047c2a38be502aa083e04880cd041d05560aa80fd0565083e2b484cf000742fc0018644823f29f40a3811e83f307e4104c547036e098437e8209019a00e2104c3c301ed07e60db84cd04de42cc360801b14fa051c0f4d0d3023d06de130801b03d2151c0fc80d1819604242b481b7087211ec08d81170c8a016442480d11ff20fc410441f984c2006c0f4854703f207ee1dd80cd0ad23f1c21c847b0236045c32280590006133a0fcc74304c107a63a18bd681ff03f414f80fe823f29f460d811f189a03f40a9829f01fe1f320f1c3f708b9075e1d18bf4809b10e402640f78ad203da0a1cccd04de0f2439881e881ef053421c80cd1f8e14a407b8836818303047fc411d8ab22f02089c561009b0f5c2b0864d0c8a000c205804c81ff1eb43b5815902aa0b141648505041e081c21440398ac6151c37e8439217e19141eb8039081601640d181ed03c61254089841a81bb159c067892c812b0adc5ff404d80b2133a023c5610156052c1ee401b888603fc5d290b3151a0ba43b587cd03f2011c66386fb0746006c62e8321045602ec1338bf101960efc04c8c2b012a01342d8863e8133051c1b980fd03f5006e07f8ba521662a3422181f9008e331c1d186fd003630ac1c8811c80370ba43b587cd0eda1d9c29a832305b202ec1338b5917e20cc42fd801b0196326c65c81d709ca041c0a1404785d21dac3e6876f0f361da43d9809906e61d0c023809718ba037465c86bd0642043c17d858518562d643578337043d07e65d28a8d05d21dac3e687691f6e2bc41d080ef1972011c66381f90de6288462e81070dae13745ac40478dc2427462e804717e103fe07f90b31472) (ReplayFast.packedGroup 6 0x712024c07300923c840b78044809b046c39d81cc809301cc30b403f809a050c01f828f0b4e03d401a403f8286022c0268385002601cc024829902ae00fc0cd8553075600dc0ce81bd037e1cac62d83350b4e042c0e0c35900cd06fe1c28ba118b20dfc09183350b4e1ddc1ac876b141e05620dec3191511067614c81688337012414c8aed0e562bbc0b4c3b70b4d055e0c4804c82870134045809502860e1465f872b19820cd41db83d305262d4a0a1c3850e6a1cbc6618335076e0f4c1498b548253034c23d412587c21cd40ab400b8a82158483c81a30c1a002c06b8143033a2d92045c001091e1644277840903a2006438180d6805b1a2c2f2802c809b04940118073009a0494094808b02d21ce4654416985e61ccc655408b811631d2094c001024b0134092844b02521ce4399807b198504a62258c83060601ee21c807b0cba159c064824708e9049602684390ac2164424784ef0a8210240e8802d0032039440740f586b60d3c1f5404d802603d40268c810e72025465f411b839a1ce457b40f58e76013419281b50d1a112c53381c904be066c5c3404d800205a437f81be807f14bc18540398ac21bf42a380390099004e009803f01ea2ee439a872b038103d607a8013007e1ef45db872f032e2eea07ac03f078a004c039808b176501263de8124807f004c5d8873b0e661ce45db8bbb177200fc01a401382360cd41c28073025206f42a980130e561e8c0248bef021a0a640c485a714960d641cd8067941e3552024c129037a1e8c39581250aa60a6401b81890b4e2f24525839b0216355407c80f48027046c0398129037a049404a8335070a1e8c5fd801317da0a6401b85a7178e0d641ad819307d6191c34586b50091004e5fd8385002628843bb876b053206242d38a4906b614c41f58b6f06fe019c07a4013820e042c0098bc6837b04a404a87a3091104a604a8273076e169c094873505262c32094c09504e60edc2d38293161d046e039811b0ada063c0b78034823704a404a811a825306f409441cf945609bc52341c1976e1e8c5dd41bd97a2112c7fe412980462f2a039c183037a037c0398129181a07040cb8735181d04a609481bc8383008c604412982fe04a402141bd8306037c03984410306037c039802f1a9e109a0d2ca550e6a294a0cccc330e5630c20bdc7bd005d05e658f872b163905d652b872b14a905b65be872b16fd037e06f817f0086030637f814d005603020b4c4130a8e05b206fc0df0306104c01780cd829a15a40a180cc823f0ed418a40cd819a1f1a04dc73b0d8501ce039809b0e72047c0118c1e8137026c0d2809b00e61cec39c8c31025315ac066882881ef103c61a409b80e61cec399809b186501ce07b807302d205d4094811b8e76046a0bac08902d105b6868841282d3112c0a8c7330e722fea0a1c6590872094c072802d07ea1f52039c14300e60e44349811e80e703dc0398089015a0f0c1e2856d0e4a025c2be85d907be088c1ff4073811201cc07bc17f008501ce2b586ff073e0f140a6856d0e761ce402f8047012e318c65f80f70d7a153c2718073091a11220a2c26906d503de134826d175503061e186ff0a82030407b414381be0f14209856d025505061e2812b8bee1e1a094c3910d25047e0218831005d046e39c8bf682271ccc39c8c34820b1ce461840f58d6a20f206fc44b005d025635790d104ae151c02140738642043c25f88030e9e1ee406f40518292042c1618169047e08f47cf404b815a18c4028838e808f1d0c1064015820a011c00a828b1669005603980950036083402f874301c2025c02580f50ad60f0c37f872502fe00541cc82b10832182206ec75504a60f7a069c4390a8240648318ff8812b01cc00d80dd012a02b410686ff01a6063a06ec073008e006c5c4820d15a6302c04a80e1022603745e741138036322437f81490df20eac26d8c3b053e34543bb842d02a231fa069c14b01a6152408f404780e6006c234801b00e60834133812902260a0400d8073041a0254133812b15e62fcc08d83a10dfe006c0308cbb04ca05b41a78a8f0a92011a095c01b00e6083426d8113051601cc39b828115e2052437c82108253012c04b8743020e1af4094841d18bd04a639b841d18b9046e26d8c5e822701cc08940e98742105a065c2970f0d01ce14b8b3500e60a5c00d906e80e70a5c58c808909b60a5c59a801b16b62a6c0a4828716161be41488b0300e62c9a04ac0cb012a006c0ee820c81970a5c14c809500361e1a04ac01b019603a40a0812b02860a4c14582810236006c0d58743012a394c7bd80951bae170c2fd8f7d084604a20a1c0cb03060504089412b819604ac146828b0e860cea095c1430196012c0c181450502025c00d83c3029a1bfc07a83070b6e0054815812a828b032c0a0804b0786053437f801b0e4a0a6c128817f06760e6484f41438196050402583c3029a1bfc00d811b0b12089410e828d06da0bfc19d41418112032a095c20106da05fc1cc40cb8196041614c81dc8197039c0a0810502ea0a2c14081eb0be6077c2fd80cb077a1b4467681448197006c0d58267012a050c065812b09023dea0bac01b02820ffa065ccaf18362b8c63b8be3019631320a1cc8717e22bc46158cc518ba032e08580ca8227006c1ff4095812a044c6054141820a17b40cc87e88257)) (q (ReplayFast.packedGroup 6 0x4c2b6820d00424274016803f00621cec07b402d803a15b4009802100be01342a9820d04ca0d3c37080350d9e158c022903b0eee1dac2cc84ef00f221847ff84fb01c900860da873b0e7232fa00ec01d004204240234021803a0084009802d0002033c0ff401d8042007439980330bee2c42019c021002600fc02480010066353c066403380660074009803f0092000402580211a9e0e7c218805d023100ce00e8021009200042b6840f028100760408049006615b400e818e810317dc01080490002103c2b687868067012401080330376126a019c013007e0124010803303760332019c0810042050c009803f009200040258d4f030e10c408c81c3053e07d40a388610ed200cc37d86f9192102060108143002600fc02480010096103c0668187086205fc1a581490246053c3bb405d8a620f62024c013008e00846a7802c808f0084017402d86060c02010c1af2146004c01180210e7200b2010c023004100b603d8ca8804301ec63a4013808e004c010804905060ecc2d3808100ba01240238021005a153c696812509c61954242823480bb004c02483b30506169c023802100ba0206696807280bb00b401080130092060c14180471a5a04941e78861016a1da40628fb719b201041f98353036d012601680470042104c37e80130ada150c0178049031d011e7f98012806304146064013808e34b4018801300420174039c1990e6a1cbc61a405d804200b401881250a6209cc02384af03060f3a018c4db00260084016803100ba300439a8043032e300a02ec02d027200c40398013008e008401681a50a62010c02e81230eee1dac0408cfb05261a541b7815b0122034a040cb1d0e6a2c6a02ecabb0e6a2ae2018c047076e0084016808100ba2f1439a8bc700622c1202ecd2d00ba1cd405a8a48810300b409c84b10102049c0238021005a153c04d8cfb05261a5409480dd158e045c22d412982521cd405a8a19147a0434135831f0d3904a605a829f074a0dbc5498a17063e043c37c80510d39026e094809b0e6a289c05ac5310169026e5128531013504a609480dd8e6a297c06e8ac88253153c5638a25022f318c050c3ab021a023204dc4af153902060c1804680bb2fdc52384e30101011e010802d0a9e011c009809b0e761cbc08b8531025200bc5ea8c110a8e01742718655095e0ee433d868115b207d410780a0825300b409c8046822f04e4537409b8026011c010802d022e1ccc0948531027200bc5fc809b00ba0e7c1ec83b88273065c02140b589c602d2094c013148e2a54529839f06e2010c191805d018e054c07487cb142e1ecc3a1809708b61af46bd41178026011c010802d181a29ac5e884e3008614c425780b515aa045c61e411386a2335a023c021005a15b407285310026138c08981290e762fdc61880b5095e011c63141298226138c298856d17a603dc05a84af008e30fa089c4e30a6215b439a873917a2303405a84af187a011e023804c806b15b410681130e7600d2089c4c518c5039610c873b0e722a4a06ec531095d008601080dd04aa004a06ec02d004203743de804281bb008408885f701ca0374016848b019614c40bc8d53095e2ba2072c1830041034609c8b2c819728a43958a26804300846a780ca8043037404a8021019b044c21340218bea03740168119008614c425880cd00420d2c0688d528043198401080cf0a4d037603d80cb805a010a05ac10f02c9022e58f872f163500b6859856d005a01140558189041a016409440358e6a30fa016c14501ba004c01a8189009610c4016808b20e20544191826901d205fc1a5402d828a037400980350312109c025843109c61524055854f0ada05fc1a5814901a20434077877709b2068c306814f016a055c6488bd30df6345414e8b0101ca032c0164157909a03440a486f90e5614bc5ea8d131a2a0ae415a8444829f053c6488bd308a630fa0a7c6f90e562f545f58c40828b01ec01a40dd9fe6037207bcc0f0e6a303206ec189096242cc2098021019e198420a81cb048e074a045c7390e6603dc04d404b8bee012a02cc567015a15043aa808b0346189402c8053217e199c0f680dd06c62c020a1c3db17aa0e94620408b8a82022a068c3a101a104762a9811c820309f40804013855e004a01fc2af007d008e22180228147096c05141298ace037e21c85410116016409440d1875e0eac5ea407ba14601ea063c145039d022e0a784930115023e2ee875a80231bfc1e082a5071a09f4056801106aa0ca2008c38d03ee09f4056808f01a208cc22c80c70021025604a80df0069029e33080a681bf05bc06f4095812a0abc00981431fe6104a0a1c18901bf0abc00980df03423c82061c6d102bd02861bf821719d1023e0fe80c3087a028404740c7818e08e208cc3090e660b2a07acaa50371034613e81f7071a0642024c0d103d1004e0248095008a0cd401f801300e6046407a82990b4e0d642fb81430d4e0cfc0164143870a2d8c51a907c82731cac5954119827202542a783cf0756043407787770ed6062409286b502320102062c14318c501662a084390192031402c81e3002104662988335070a0a4c08c85a706b20b7c07c8d5502b20dfc6af8baa82871cac63241398f460edc2d38095008a039c14680d381a63eb208dc1391c7d03d61c2831506b60faa045c6ff0ace) (ReplayFast.packedGroup 6 0x2ec04c81d501b9041600e86cf0d6a1602080c03f066e028a070cff30129022e06e808b02ea13aa050c84d0f320e04384849f042500f600d803d0e86060c106403d807a006c050817704190286084803d027e00fc37081290aae03840628189012a0284041403d8036054c01e8385018a09ec0b3403d827e01740c181890212020c01e80778eee1dac03b8784807b00f451084630251038e0c1810881c3006c0a940c5831a0296088815502ed027e39480b08093038406e8729009101ae3968a7880b70c8419181508007066c0c18197011e000c06f801b0cde08340bf80c504be03040804003820a066c02d87250006006c337803280b701ac0c18003020214cc0cb808f033a024404f80a9014a0b6c06281390706016c0a380e3074a03c414f810f01fa0c7c0ae87690f660fbc17d40e3830606740cb80c702e600b40d480e3066e07c20cec183034201ac0c180f106fa031c118819f000604042998743028e0c7c14f817f15560312001c19d00050686111802c833b0f0c3aa863700ad000e0cb866f00061d520cdc73700d506667f9820c832f3fcc082c183003619bc106406b80360414035804c820b060c00d8731020906462bc8517034d031e21780c682d731ac5318557021a35520b0c38d054e1a9c16e40c7851a0a2c1488180808f031c023415389b60832045c08b02a6063463c415f89e60c5a0a9c15309f2022a0a9c15f196a022c2ae82d102a5057e21b808a82a71cb4659413f8036057a065c0cb01be09b40b5413d803603640e380cc81b304141368164819709ac137808e818f061400d80730e6e060c07d409380360382018c031027a28c2018c093147600c43988a3e8063024c51d80cb0abe20340188a2f146e427451580c7001628b428187371479002e085800b042a0582049c153027a28c40658539012628dc0868b6b0ef2361c3db8a3f027e140c11380d9145a1af43e48a2e82a713e406540319476032c2af880d145e0e9c2ab8b6b1f6e1f2c39b8a3d0a0628b413b81530d7a00c4063413f8e5a28f209ec18d019504ee141829301a5046e09d811b027e04f4719413b9c7a3b9c09d8ea6830f0434011418180360ffa075c1290e6e049205ec3510eb1007600d820c8023004400e403f81d600fc0c28ab8807f03ac27c80eb007e0bb4612403f81d614e401f8a53017a30341d080ef0eee1dac0c38c3303022dec17482751839061e6c380ea83030c9c3968c30817b06340754001800202f208ac00102290266000809882fb00040c040158002005200dc001003505ee00088f882f300042cb4177800207720bac001035505be00086da82db00043d2416b80022db20b2c00117e5057e0008cc482b70004657415980022a3a0abc00114b505460008bfe829f00046214147800230ea0a2c00118bd050e0008c608283000464a4139800231fa094c001197104960008cba8247000465e411980022b6a08bc00115a504260008af0820b00046444101800231da07dc00118d903de0008c8681e3000460540eb800230aa072c001185903860008ba681bf00045c440dd80022e9206bc00116a103560008b1881a7000458540d180022c0a067c001164d03360008b5a8197000451c40c5800229a205ac001152102ce0008a72816300045ae40af8002288a055c0011691028e0008b58813700045a0409580022fc2047c001179d022e0008cac8107000454640818002317203dc00115e501ce0008c9c80c7000457a405d8002331a02cc001196101360008cc8809700045fa404980022ea2023c001193501160008c9e80870004609404180022f6201fc001031630aa01ccca109c231ba01ac001085e3222019c5b10bc100c61e080f0805f0d3c82b402d80022cd2013cf651eaa1084726402380022a6a010c6ff0ace02ca00ec3c10a9202ac1c98295015e040413e81f702ee0354744825d01463c92004c6cf0ac6052c37f848f107213bc269843b087a01e400480270bb61c9c27d40138ace016403d80de80170c741b88904800300740108013001600b40008095004600bc0394023803a00b40098001004600be2f5822880470074016818903060ce4149800b002600841e781250aa621843b48fb70246008c36b83b104f6020c1a8827306260eac365402d801600840168095011500b600e802d071600c466c81830312002c010802f08c214c407e8d470ed23edc0918b290e5e2cb2018c01d005a004c000800b0506038401c402f944a1cbc514402d80160084020402382d60312005c5f7003a004c0008023003a004c00081890f7a008404a802d02ea012c0b6837f0a620a640c1802f0eee1dac0ad8091001500be017872b1806048c55d402f980a048c55e402d803a004c0008023003a004c000818900421ef406588610ed23edc0c1848b02460342011c3b10dae0cbc14c8cd906a20c4418981110872172c263808e8027008400e80130046018c1c58095005a00bc0c4854706ae1c4443086990eda1ebc150817d016100b6612872f1851008e010801d02f617dc009802116ae1cac5aa40218046065c0a2801d0af6004c04a802d002600742bd81450312008443087691f6e060c07580fa805b309439a8c26804700740c4804280430d34544401d803a008437e802301ae00ba011c01d0042065c000401d8026007419280210046065c0e44021803a))) (q (q (ReplayFast.packedGroup 6 0x42740b240098026006c0a387370289001e337801b002600441068003001e01f419b80150662006c0f086f10dea17cc2fd8f2d1e5e3cac003801f07f21c1c27281250012063a007c66f0036004c0088337002a083400180050cf61bac03e8337002a0cc437886f50be617ec00383f90a8206cc093856300121f9c03c8068800f013c83a800e800b0654198871700421bc437585f30ba2079c25882651ece001478383590b5a1a3c2e683d5000e17fc00c4021824e05e476f40118cde006c009820d1fe6004c33780390042006c106801100ca159c037871f004a16248158040804b10e423a90bf019217ec20640118026004439b802101be023c0fa80cb0cde000c08b8025028e0e9c01c861100be052437c801b041a198c01580418be6014a015c64700363544002802b1e8e0bbc17587c0805700542f9802a8073004c337818080633fcc14d40218cde031c009800300221cdc08b801b041a00c4054803901e200b426d81470042042c18f8041008a08c401781ad00ad01162f985e0808301940938ed90cee3baa01cc01b041a0604054814b018e1bfc0d48fcd0922088c0b080bd06b6181435982cd00a6174439040318026000c0c7402b80ae07b435381e516d10096337801b0026054a008c0110cde000c00d807b0026083401a8181004a03ac086803105023c8c0618093028a049c137802a806319bc00d8013006a000c03d802501d62dac7db87cb02ca00c404980bb02a60c840a24031802619bc00d80d9000601ec01a802501d604340638153028a049c015c3211db10096009866f00360604106801104ca0d640ea80110cde006c0098591041a099403281811aa240ac03781ed036209e2008c66f0006006c03d8013041a00d40728011213a1b840b280d900160512008c0130cde000c0c7801b01ca083401a832306e201ec075810d01d219dc33e813d01b209bc09380931dd63ba40088032802719bc0bb801b002600ac1db85a705260332009c02b0cde004c0b48176802700ac149813b018e099c00d80d10c2207d40c480e7015e009400980aa8057006c0158293013e0332015c66f02ee00ac00d83350b4e0d6c0c48031009a02c405a81a91f9a010c04e846c80630cd4015801b0e52033435a8042805719bc00d80310092019c1c283350b4e0bf41ac835d06be0e6c1d9818900721ca40a2816502b2097c324815b032600ac09240398036013402580b50c2209ac0fa825f0a6e028402c877701de00ac09140318006006c03d872900c5007e020803901f6007c2548c72803f010401c801f006231c200fc0410072011456683af01f6007c1768c6a803f12c4041801f0a6e00e402080fb02d6354c07c806b180d011601c8041030a03ea021c28903522d8a020c18d0106007c0428043003601cc57f87691f6e011402080810af605040c1807e8083011404280430106007c00d807315fe1da47db80a503061b84020811908f20502022c0850086020c00f801b00e62bfc3b48fb70a6e011c14c804500ee02041d8832f0306029466c81190fca0d446a98a2113d2050203bc01b00e6011404280430106007c57f87691f6e1bcc03b4085808e19bc041801f070a00dc14c81830102017408c810b074e02140228559066a07042d340858f46011a03bc1830231011e00d8073003a011c3948044808f011c08c807701020e9c041801f003601cc29b83b704ca05046a980430b4e0a4c04d40778106007c00d80730a6e011c08c801d014a01041d58729008a1b840a08d5301de01dc0214083831600e40c480fa807300e4042808b05da020a045c4a9010900e6398803100721cb42fb8b4480731c5c1e280310071021600d80730e6e00742fb809a8107020c00f818b0089020e04180311949020e0228083031a31ca041cc99008a08bc29b80450742155c0868d531aaa305c07c806b8a7213e40c84031848a006a00fc083142201ac53b80b3010a29e42af801f14c6022c04a8a751d4200c48458269148502560358a770166007c531826f04da28cc0ed8a42810b021453180950e6229d204ac5f7143d022e059808b031a298a045c083142201ac53b80b30a06293c1b8832301d2057c538406b80d6298c042c18d016501ae03584a90165020e0c280b2810310bc0a7407f885a0462033c66f02ed017e1bb838101bd017601f801c80a3006c066403f803617dc066403d803604aa00ec01d007e0abc0bb401d803a038407b803d0212017400e403d807e0dc401e8081073a0c7c14f800b00a21be409f405d807a020407b839d007e006c09f805f012e04a40bf86bd021e020c29b824a807f00fc03f80a3007a02040c18109074e06240418085070a04fc149833307a60d641db805d0ab2019a042c03d0102042c071407f807e040400d813f01ee0414094820d007a0204087832101160a741ac809900fe015c3598085024e3bb43838d511dd1021606e803d010204a40878321073a025c35e82fb1fe61edc04a87cf017501fe01e808101ee0c84082812900360834045829d06b2026403f8084813300f404087250e420bc40844085818e0d8400d80a3010a17840568fcc80ff031c03f408b8116006c0cc408b803603dc0828129041a1bfc04a80990f963edc5b58109029a0f0c39280970afa1764166817f010603040454099812a00f4040813f01ee0ddc190839d0792) (ReplayFast.packedGroup 5 0x2c41d7811d1aaa0332005c5f701a900161d8800f19b20cbc00e86d5031200dc416806d061a002c3748004803b0d4408982d70621004600985f7001e00441d88cd9065e1b5c1a881130622048441640118d06004200cc18900120082008c019001e17b4008401983120084337805d0bee00260018023019e02c400480d4802717dc05380c51ed200f2003c007002617dc000400383060064001801c8033007c00940098ab20afa003c20b000e003c3f485df07fa0d641a785f70dd61b943f540078bde00940c480190112001c09381790416003c2fb833b1db200b40538008804b1e8c02a400f885e003a00ec5f70039008600085f7015d007e04480008033016c0a3831f01e1005e15386a701e9005600a8017048608fc76b40179d1a090474840159d9e3b841248e8e801b047c0c685f700460cd414785a703120e1c1ad800d020617dc00b818d007e0e6c1ac8071023e007c0a181570ab2005400c80f9045a3554816817902c61bda00fc335051e169c0c4838706b600342fb8017031a00fc1ac839b00e2042c2fb801501f20064116902d0dee058c08e8d55015d00660768161080d005e0c6803f00e2040c147802f0122033c05780b1010e01d2008c591005100361c3828f0b4e063401f818906b20cd4038811f0206095435a84ef001a0b7c0bc80f9015e1e143b48fb700222884011401585be1a9c20340118246018c23c804a801f099c0008299052e003c063805f002200540038001011200b40b780d701d2008a00ac00105320a5c009c01b0f0d004600a80010532006c14b828702ce1e1a007c001052e0142006c3330085002e00b800c800f428c003400982fa0342003c42f0003000400e4005800e001408d4007823604b409881351c6d00160978137026638e2000c66f0036004c1068011000e000400a833700610006008866f0036004c002820d00021bac38a4001800e19bc00d8013041a001481080650022000c065812702f2002439b86f500723b742fd80008013004c337801b01b200240c040078cde031c00d8013041a001400880030dd61c841ad803903ce02e40c740058cde004c0c08005002219bc00d8013066e005410686f10be6079c00380570cde006c009820d078203cc06540078ba2180c7ee8033003202b405e9029069e00ea002c0110cde0cdc00a8009000a1bc40f780070ec50016008866f000a001e3018337002a006c37585f30ba2079c2388033003202b405e8b00800b01f4004866f0036004c0088337002a0834001800703c21bc437a85fb003e009c38380051e590026008866f0036004c1988009066e0834001803500f60394030800b024a)) (q (ReplayFast.packedGroup 3 0x3d2004c5f70162000c01183af0ab2002400d8019019900262fb80030046006c00880cc800b17dc001801b00120014005816d019a008c0678187023a004601b818901aa0234010400b802617dc0694005802617dc069800f000a004c2fb82e70806000c093817b001217b400a80b7004602c40b887790f6e02fc06a800d066a0e142d386b506b206e2004c5f701ad00162fb864700220014004831b066a000c01180cf0162045407f80d6801317dc0078009001a0e142f68683002e00a2004c189004217dc002866f00120172002c011002617dc00783b1065e00dc0c48021000a3c4c08385f70006006c00580fd0046) (ReplayFast.packedGroup 1 0x10bc00080070f4600142fb8003001e008c00481070216036c06740098bee003c004800d066a0e142d383590d6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29687 : (runProg 6 (evenMask 217) (s29687,get4 s29687 0) p29687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h64 h72 h76 h80 h103 h104 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29687 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,Z4716,Z1091,Z1091⟩,⟨Z1789,Z5594,Z1789,Z1789⟩,⟨(R u49 Z2682 49),Z6574,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z174 72),Z4151,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u72 Z1233 72),Z5163,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨(R u64 Z2860 64),(R Z7001 u104 104),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u106 Z503 106),Z4326,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1391,(R Z5318 u20 20),Z1391,Z1391⟩,⟨(R u45 Z2298 45),Z6030,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7501,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z806 80),Z4506,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1509 29),Z5443,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),Z6362,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3488,Z7725,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1133,(R Z5079 u20 20),Z1133,Z1133⟩,⟨Z1833,Z5624,Z1833,Z1833⟩,⟨Z2768,Z6634,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z277 72),(R Z4190 u20 20),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1267 29),(R Z5207 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2180 106),Z5784,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z2972 u42 42) u60 60),Z7165,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨Z558,Z4367,Z558,Z558⟩,⟨(R u12 Z1419 12),(R Z5352 u20 20),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3259 u128 128),(R Z7543 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z904 u20 20),Z4539,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1556 29),Z5497,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),Z6416,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3540,(R Z7798 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,Z5103,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5662,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2784,Z6774,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z328 72),Z4240,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1324,Z5248,Z1324,Z1324⟩,⟨Z2214,Z5859,Z2214,Z2214⟩,⟨(R Z3020 u60 60),Z7250,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4415,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5377 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6178,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3319,(R Z7607 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z959 u20 20),Z4584,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1594 93),Z5523,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z6474,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3923,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1197,Z5137,Z1197,Z1197⟩,⟨(R Z1974 u104 104),Z5701,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2823 103),Z6851,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4278 u20 20),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1357,Z5279,Z1357,Z1357⟩,⟨Z2247,Z5986,Z2247,Z2247⟩,⟨Z3044,Z7339,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z709 80),Z4464,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),(R Z5414 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6250,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3382,(R Z7662 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u116 Z1024 116),Z4686,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5553,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),Z6524,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1107,Z4730,Z1107,Z1107⟩,⟨(R u103 Z1808 103),Z5599,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),Z6586,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,Z4167,Z194,Z194⟩,⟨Z1238,Z5181,Z1238,Z1238⟩,⟨(R (R Z2053 u8 8) u39 39),Z5745,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u116 Z2879 116),Z7029,(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨(R u12 Z513 12),Z4334,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1400,(R Z5331 u20 20),Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z6048,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3183,Z7509,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4511,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1529 93),Z5459,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R Z6372 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,(R Z7741 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨Z1139,(R Z5087 u20 20),Z1139,Z1139⟩,⟨Z1848,Z5642,Z1848,Z1848⟩,⟨Z2772,Z6680,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z287 72),Z4210,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1293 93),Z5221,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2185 106),Z5805,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2978 106),Z7181,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4378,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1441,(R Z5359 u20 20),Z1441,Z1441⟩,⟨(R u109 Z2328 109),Z6094,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3266 64),(R Z7570 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z920,Z4548,Z920,Z920⟩,⟨(R u29 Z1566 29),Z5502,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),Z6434,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3550,Z7825,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,Z5113,Z1167,Z1167⟩,⟨Z1940,Z5671,Z1940,Z1940⟩,⟨Z2796,Z6822,Z2796,Z2796⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4250,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1330,Z5256,Z1330,Z1330⟩,⟨Z2229,Z5868,Z2229,Z2229⟩,⟨(R u124 Z3028 124),Z7308,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4426,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1478 29),(R Z5385 u20 20),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2364 109),Z6190,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,Z7639,Z3328,Z3328⟩⟩,⟨⟨Z968,Z4603,Z968,Z968⟩,⟨(R Z1627 u16 16),Z5531,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2588 49),Z6486,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4127 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1203,Z5143,Z1203,Z1203⟩,⟨(R u103 Z2016 103),Z5708,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2831,Z6864,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z4296 u20 20),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1362,Z5298,Z1362,Z1362⟩,⟨(R (R Z2263 u42 42) u60 60),Z5994,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 (R u116 Z3086 116) 124),Z7348,(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4471,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),Z5421,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6258,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3451,Z7680,Z3451,Z3451⟩⟩,⟨⟨(R u116 Z1031 116),Z4692,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1735,Z5558,Z1735,Z1735⟩,⟨(R u124 (R u116 Z2662 116) 124),(R Z6538 u104 104),(R u124 (R u116 Z2662 116) 124),(R u124 (R u116 Z2662 116) 124)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,Z5063,Z1116,Z1116⟩,⟨Z1819,Z5607,Z1819,Z1819⟩,⟨Z2749,Z6594,Z2749,Z2749⟩⟩,⟨⟨Z247,Z4174,Z247,Z247⟩,⟨(R u72 Z1243 72),Z5186,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5752,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2921 113),Z7064,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,Z4351,Z524,Z524⟩,⟨Z1408,(R Z5339 u20 20),Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z6058,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3207 u128 128),(R Z7523 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z830,Z4519,Z830,Z830⟩,⟨(R u93 Z1533 93),Z5464,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,Z7752,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,Z5091,Z1144,Z1144⟩,⟨Z1859,Z5648,Z1859,Z1859⟩,⟨Z2776,Z6704,Z2776,Z2776⟩⟩,⟨⟨Z292,Z4216,Z292,Z292⟩,⟨Z1309,Z5233,Z1309,Z1309⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨(R u124 (R u106 Z2986 106) 124),Z7216,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4388,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u124 Z1448 124),(R Z5364 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2333 45),Z6126,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3273 64),Z7576,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z924,Z4556,Z924,Z924⟩,⟨(R u93 Z1580 93),Z5510,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6452,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1178,Z5122,Z1178,Z1178⟩,⟨Z1949,Z5678,Z1949,Z1949⟩,⟨Z2815,Z6832,Z2815,Z2815⟩⟩,⟨⟨(R u103 Z342 103),(R Z4258 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1347,Z5262,Z1347,Z1347⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨(R u124 Z3032 124),Z7321,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4450,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5403 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6198,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3351,Z7645,Z3351,Z3351⟩⟩,⟨⟨Z985,Z4614,Z985,Z985⟩,⟨(R u80 Z1649 80),Z5538,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6500,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5151,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2022 103),Z5715,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2843,(R Z6951 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R Z4308 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5303,Z1370,Z1370⟩,⟨Z2273,Z6002,Z2273,Z2273⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7370 u104 104),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨Z750,Z4490,Z750,Z750⟩,⟨(R u29 Z1501 29),Z5430,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u64 Z2447 64),Z6274,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3456,Z7692,Z3456,Z3456⟩⟩,⟨⟨Z1036,Z4702,Z1036,Z1036⟩,⟨Z1751,Z5577,Z1751,Z1751⟩,⟨(R u124 (R u116 Z2668 116) 124),Z6550,(R u124 (R u116 Z2668 116) 124),(R u124 (R u116 Z2668 116) 124)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1120,Z5071,Z1120,Z1120⟩,⟨Z1825,Z5619,Z1825,Z1825⟩,⟨Z2760,(R Z6612 u104 104),Z2760,Z2760⟩⟩,⟨⟨Z267,Z4183,Z267,Z267⟩,⟨(R u72 Z1247 72),(R Z5199 u20 20),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u106 Z2171 106),Z5778,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2946,(R Z7129 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z551,Z4362,Z551,Z551⟩,⟨Z1412,(R Z5347 u20 20),Z1412,Z1412⟩,⟨(R u109 Z2319 109),(R Z6070 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3216 64),Z7534,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1552,Z5472,Z1552,Z1552⟩,⟨(R u113 Z2516 113),Z6408,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,(R Z7771 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z5097,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5657,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2780,Z6757,Z2780,Z2780⟩⟩,⟨⟨Z314,Z4234,Z314,Z314⟩,⟨Z1317,Z5243,Z1317,Z1317⟩,⟨Z2209,Z5853,Z2209,Z2209⟩,⟨(R u106 Z2991 106),Z7234,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z579 12),Z4404,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u124 Z1457 124),(R Z5371 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6154,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u64 Z3280 64),Z7592,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z932,Z4575,Z932,Z932⟩,⟨(R u93 Z1590 93),Z5519,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z6460,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1184,Z5127,Z1184,Z1184⟩,⟨Z1969,Z5696,Z1969,Z1969⟩,⟨(R u103 Z2819 103),Z6841,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4270 u20 20),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1353,Z5267,Z1353,Z1353⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨Z3037,Z7332,Z3037,Z3037⟩⟩,⟨⟨(R Z694 u16 16),Z4455,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5408 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6218,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3359,Z7653,Z3359,Z3359⟩⟩,⟨⟨Z1017,Z4675,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),Z6514,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1228,Z5156,Z1228,Z1228⟩,⟨(R (R u103 Z2026 103) u104 104),Z5721,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2850,Z6979,Z2850,Z2850⟩⟩,⟨⟨Z459,Z4316,Z459,Z459⟩,⟨Z1382,Z5309,Z1382,Z1382⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6014,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7378,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z758 80),Z4496,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),Z5438,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6350,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3463,(R Z7705 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1076 93),Z4707,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z5583,Z1761,Z1761⟩,⟨(R u116 Z2673 116),Z6562,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,Z4718,Z1095,Z1095⟩,⟨(R Z1791 u39 39),Z5596,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2708 113),Z6576,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4152,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u72 Z1235 72),Z5164,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2044,Z5741,Z2044,Z2044⟩,⟨(R u116 Z2867 116),Z7002,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R u106 Z504 106),Z4327,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1394,(R Z5322 u20 20),Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7503,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4507,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1510 29),Z5449,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2497 49),Z6366,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3489,(R Z7733 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5083 u20 20),Z1134,Z1134⟩,⟨Z1836,Z5638,Z1836,Z1836⟩,⟨Z2769,Z6638,Z2769,Z2769⟩⟩,⟨⟨Z283,Z4199,Z283,Z283⟩,⟨(R u93 Z1281 93),Z5213,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2182 106),Z5785,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z2973 124),Z7175,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4370,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5353 u20 20),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2324 109),Z6086,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3260 u128 128),(R Z7544 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4540,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1557 29),Z5498,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,(R Z6418 u104 104),Z2522,Z2522⟩,⟨Z3545,(R Z7800 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3856,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,Z5105,Z1158,Z1158⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨Z2785,(R Z6798 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z329 72),Z4246,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1327,Z5249,Z1327,Z1327⟩,⟨Z2215,Z5862,Z2215,Z2215⟩,⟨(R Z3021 u60 60),Z7284,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4418,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1475 29),(R Z5378 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6182,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3320,Z7625,Z3320,Z3320⟩⟩,⟨⟨(R Z960 u20 20),Z4588,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1595 93),Z5527,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2575,Z6476,Z2575,Z2575⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1198,Z5138,Z1198,Z1198⟩,⟨Z1975,Z5703,Z1975,Z1975⟩,⟨(R u103 Z2827 103),(R Z6856 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4280 u20 20),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1358,Z5280,Z1358,Z1358⟩,⟨(R u12 Z2249 12),Z5988,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3051,Z7340,Z3051,Z3051⟩⟩,⟨⟨Z715,Z4466,Z715,Z715⟩,⟨(R u93 Z1494 93),(R Z5417 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z6251,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3385,Z7668,Z3385,Z3385⟩⟩,⟨⟨(R u116 Z1025 116),Z4687,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),Z6526,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z4731,Z1108,Z1108⟩,⟨(R u103 Z1809 103),Z5603,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2731,Z6588,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),Z4170,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z1239 72),Z5182,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5746,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2890 u104 104) u128 128),Z7042,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z518 12),Z4336,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1402,(R Z5335 u20 20),Z1402,Z1402⟩,⟨(R u45 Z2312 45),Z6050,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3201,(R Z7514 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4512,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1530 93),Z5460,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2509 113),Z6374,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R Z7743 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5088,Z1140,Z1140⟩,⟨(R u116 Z1852 116),Z5643,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2773,Z6682,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z288 72),Z4211,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1299 93),Z5223,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2186 106),Z5806,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u124 Z2983 124),Z7204,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4379,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u124 Z1443 124),(R Z5361 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,Z6114,Z2329,Z2329⟩,⟨(R u64 Z3267 64),Z7571,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z921,Z4550,Z921,Z921⟩,⟨(R u29 Z1567 29),Z5504,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z6440,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3563,Z7844,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1169,Z5114,Z1169,Z1169⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨Z2805,Z6824,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z334 72),Z4251,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1336,Z5257,Z1336,Z1336⟩,⟨Z2230,Z5871,Z2230,Z2230⟩,⟨(R u124 Z3029 124),Z7309,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4428,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1479 29),(R Z5386 u20 20),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2365 109),Z6191,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3333,Z7641,Z3333,Z3333⟩⟩,⟨⟨Z979,Z4604,Z979,Z979⟩,⟨(R u80 Z1640 80),Z5533,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2589 49),Z6494,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1205,Z5144,Z1205,Z1205⟩,⟨(R u103 Z2019 103),Z5711,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2833 103),Z6875,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4298 u20 20),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1364,Z5299,Z1364,Z1364⟩,⟨(R u106 Z2269 106),Z5996,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 (R u116 Z3087 116) 124),Z7349,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4472,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1498 93),Z5422,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),(R Z6262 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3452,Z7688,Z3452,Z3452⟩⟩,⟨⟨(R u116 Z1033 116),Z4694,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1736 u42 42),Z5572,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 (R u116 Z2663 116) 124),(R Z6540 u104 104),(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1117,Z5064,Z1117,Z1117⟩,⟨Z1820,Z5612,Z1820,Z1820⟩,⟨Z2750,Z6596,Z2750,Z2750⟩⟩,⟨⟨Z255,Z4175,Z255,Z255⟩,⟨(R u72 Z1244 72),Z5188,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5760,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2934 113),(R Z7087 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z528,Z4352,Z528,Z528⟩,⟨Z1409,(R Z5341 u20 20),Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z6062,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3208 u128 128),Z7524,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4520,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),Z5468,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z6390,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,Z7760,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,Z5092,Z1145,Z1145⟩,⟨(R u116 Z1860 116),Z5649,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2777,Z6748,Z2777,Z2777⟩⟩,⟨⟨Z293,Z4219,Z293,Z293⟩,⟨Z1310,Z5234,Z1310,Z1310⟩,⟨Z2197,Z5812,Z2197,Z2197⟩,⟨(R u124 Z2987 124),Z7227,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4399,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1450,(R Z5367 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2337 45),Z6130,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3274 64),Z7588,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z926,Z4568,Z926,Z926⟩,⟨(R u93 Z1581 93),Z5512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6454,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1180,Z5123,Z1180,Z1180⟩,⟨Z1950,Z5679,Z1950,Z1950⟩,⟨(R u103 Z2816 103),Z6834,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4260 u20 20),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1348,Z5263,Z1348,Z1348⟩,⟨Z2236,Z5962,Z2236,Z2236⟩,⟨(R u124 Z3033 124),(R Z7324 u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z671,Z4451,Z671,Z671⟩,⟨(R u93 Z1486 93),(R Z5404 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z6202 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3352,Z7647,Z3352,Z3352⟩⟩,⟨⟨Z986,Z4616,Z986,Z986⟩,⟨(R Z1654 u128 128),Z5540,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6502 u104 104),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5152,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2023 103),Z5716,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2844,Z6956,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z441 65),(R Z4310 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1374,Z5305,Z1374,Z1374⟩,⟨(R u124 Z2274 124),Z6004,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3094 124),(R Z7372 u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4492,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1502 29),Z5432,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u64 Z2452 64),Z6278,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3458,Z7694,Z3458,Z3458⟩⟩,⟨⟨Z1042,Z4703,Z1042,Z1042⟩,⟨(R u106 Z1753 106),Z5579,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u124 (R u116 Z2669 116) 124),Z6552,(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1121,Z5072,Z1121,Z1121⟩,⟨Z1827,Z5620,Z1827,Z1827⟩,⟨Z2762,(R Z6614 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R Z269 u8 8),Z4184,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1249,(R Z5203 u20 20),Z1249,Z1249⟩,⟨(R u106 Z2176 106),Z5779,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z2967 u42 42) u60 60),(R Z7137 u104 104),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨Z555,Z4363,Z555,Z555⟩,⟨Z1413,(R Z5348 u20 20),Z1413,Z1413⟩,⟨(R u109 Z2320 109),(R Z6072 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R Z7539 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4535,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R u113 Z2517 113),Z6410,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,Z7777,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3850,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1149,Z5098,Z1149,Z1149⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2781,Z6767,Z2781,Z2781⟩⟩,⟨⟨(R Z321 u8 8),Z4235,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1321,Z5245,Z1321,Z1321⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R u106 Z2992 106),Z7241,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z580 12),Z4406,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1460 u76 76),(R Z5372 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2357 109),Z6156,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3284 64),(R Z7597 u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z933,Z4576,Z933,Z933⟩,⟨(R u93 Z1591 93),Z5520,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R Z6462 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,Z5133,Z1193,Z1193⟩,⟨(R Z1971 u104 104),Z5697,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2820,Z6843,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4272 u20 20),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1354,Z5272,Z1354,Z1354⟩,⟨Z2240,Z5980,Z2240,Z2240⟩,⟨Z3038,(R Z7335 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z695 u16 16),Z4456,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5410 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6238,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3373,Z7655,Z3373,Z3373⟩⟩,⟨⟨(R u116 Z1019 116),Z4676,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5547,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),Z6518,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1229,Z5159,Z1229,Z1229⟩,⟨(R (R u103 Z2027 103) u104 104),Z5723,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u64 Z2854 64),Z6987,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z460 12),Z4318,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1383,Z5312,Z1383,Z1383⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6018,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7381,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z760 80),Z4498,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1506 29),Z5439,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z6354,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,(R Z7707 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1077 93),Z4708,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R u124 (R u116 Z2674 116) 124),Z6564,(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1096,Z4719,Z1096,Z1096⟩,⟨(R u103 Z1796 103),Z5597,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2714 113),Z6582,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z186 72),Z4155,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1236,Z5178,Z1236,Z1236⟩,⟨Z2047,Z5742,Z2047,Z2047⟩,⟨Z2870,(R Z7009 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R Z506 u76 76),Z4330,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1395,(R Z5328 u20 20),Z1395,Z1395⟩,⟨(R u45 Z2300 45),Z6038,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3158,(R Z7504 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4508,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1527 93),Z5453,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z7734,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1136,(R Z5084 u20 20),Z1136,Z1136⟩,⟨Z1846,Z5639,Z1846,Z1846⟩,⟨Z2770,Z6674,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z285 72),Z4202,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1286 93),Z5217,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2183 106),Z5788,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z7176,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4375,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5354 u20 20),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2325 109),Z6088,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3261 u128 128),Z7559,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4546,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1564 29),Z5499,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z6422,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3546,(R Z7808 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3857,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,Z5110,Z1160,Z1160⟩,⟨Z1936,Z5668,Z1936,Z1936⟩,⟨Z2786,Z6801,Z2786,Z2786⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4247,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨Z2223,Z5864,Z2223,Z2223⟩,⟨(R Z3023 u60 60),Z7285,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z618,Z4419,Z618,Z618⟩,⟨(R u29 Z1476 29),(R Z5380 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6184,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3325,(R Z7635 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z962,Z4599,Z962,Z962⟩,⟨Z1606,Z5528,Z1606,Z1606⟩,⟨(R u49 Z2586 49),Z6478,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,Z5139,Z1199,Z1199⟩,⟨(R Z1976 u104 104),Z5704,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2828,(R Z6858 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z391 72),(R Z4290 u20 20),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1359,Z5283,Z1359,Z1359⟩,⟨(R u12 Z2251 12),Z5990,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 (R u116 Z3080 116) 124),Z7341,(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨Z722,Z4467,Z722,Z722⟩,⟨(R u93 Z1495 93),Z5418,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6252,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3386,Z7670,Z3386,Z3386⟩⟩,⟨⟨(R u116 Z1028 116),Z4690,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1712,Z5555,Z1712,Z1712⟩,⟨(R u124 (R u116 Z2659 116) 124),Z6534,(R u124 (R u116 Z2659 116) 124),(R u124 (R u116 Z2659 116) 124)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,Z4732,Z1111,Z1111⟩,⟨Z1815,Z5604,Z1815,Z1815⟩,⟨Z2734,Z6590,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z4171,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u72 Z1241 72),Z5183,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2083,Z5748,Z2083,Z2083⟩,⟨Z2893,Z7055,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z519 12),Z4347,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1406,(R Z5336 u20 20),Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z6054,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3205 u128 128),Z7517,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4516,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1531 93),Z5462,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),Z6382,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z7749,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z5089,Z1142,Z1142⟩,⟨(R u116 Z1854 116),Z5645,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2774,Z6684,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z289 72),Z4212,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1304,Z5225,Z1304,Z1304⟩,⟨(R u106 Z2187 106),Z5807,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u124 (R u106 Z2984 106) 124),(R Z7207 u104 104),(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4382,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1444,(R Z5362 u20 20),Z1444,Z1444⟩,⟨(R u45 Z2331 45),Z6118,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3268 64),Z7573,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z922,Z4551,Z922,Z922⟩,⟨(R u29 Z1568 29),Z5505,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z6442,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3564,Z7846,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1170,Z5116,Z1170,Z1170⟩,⟨Z1945,Z5675,Z1945,Z1945⟩,⟨(R Z2808 u39 39),Z6826,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z4254 u20 20),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1341,Z5258,Z1341,Z1341⟩,⟨Z2233,Z5954,Z2233,Z2233⟩,⟨(R u124 Z3030 124),(R Z7312 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4446,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5388 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z6192,Z2382,Z2382⟩,⟨Z3337,Z7643,Z3337,Z3337⟩⟩,⟨⟨Z980,Z4606,Z980,Z980⟩,⟨(R u80 Z1644 80),Z5536,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2590 49),Z6496,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4134,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1210,Z5146,Z1210,Z1210⟩,⟨(R u103 Z2020 103),Z5712,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2835,Z6876,Z2835,Z2835⟩⟩,⟨⟨Z406,(R Z4300 u20 20),Z406,Z406⟩,⟨Z1368,Z5301,Z1368,Z1368⟩,⟨(R u106 Z2270 106),(R Z5998 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 Z3088 124),Z7350,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4474,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),Z5426,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6266,Z2435,Z2435⟩,⟨Z3454,(R Z7689 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u116 Z1034 116),Z4695,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1737 u42 42),Z5575,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u124 (R u116 Z2665 116) 124),Z6542,(R u124 (R u116 Z2665 116) 124),(R u124 (R u116 Z2665 116) 124)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1118,Z5068,Z1118,Z1118⟩,⟨Z1822,Z5615,Z1822,Z1822⟩,⟨Z2754,(R Z6602 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z256,Z4176,Z256,Z256⟩,⟨Z1245,Z5189,Z1245,Z1245⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z7107,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4354,Z531,Z531⟩,⟨Z1410,(R Z5342 u20 20),Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z6066,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,(R Z7531 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4530,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),Z5469,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),Z6402,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,Z7761,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,Z5093,Z1146,Z1146⟩,⟨(R u116 Z1864 116),Z5652,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2778,Z6752,Z2778,Z2778⟩⟩,⟨⟨Z298,Z4230,Z298,Z298⟩,⟨Z1311,Z5238,Z1311,Z1311⟩,⟨Z2198,Z5813,Z2198,Z2198⟩,⟨(R u124 (R u106 Z2988 106) 124),Z7231,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4402,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u124 Z1452 124),(R Z5368 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2338 45),(R Z6138 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3278 64),(R Z7589 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z927,Z4572,Z927,Z927⟩,⟨(R u93 Z1582 93),Z5516,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6456,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1181,Z5125,Z1181,Z1181⟩,⟨Z1957,Z5693,Z1957,Z1957⟩,⟨Z2817,Z6839,Z2817,Z2817⟩⟩,⟨⟨(R u103 Z345 103),(R Z4262 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1349,Z5264,Z1349,Z1349⟩,⟨Z2237,Z5966,Z2237,Z2237⟩,⟨(R u124 Z3034 124),Z7325,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4452,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5406 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6206,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3353,Z7649,Z3353,Z3353⟩⟩,⟨⟨Z988,Z4618,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6506,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5153,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5719,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u64 Z2848 64),Z6971,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4312 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z5306,Z1380,Z1380⟩,⟨(R u124 Z2276 124),Z6010,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7373 u104 104),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4494,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1503 29),Z5433,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2457 u16 16),Z6286,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3460,(R Z7697 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u29 Z1044 29),Z4704,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 Z1755 106),Z5580,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 (R u116 Z2671 116) 124),Z6554,(R u124 (R u116 Z2671 116) 124),(R u124 (R u116 Z2671 116) 124)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1125,(R Z5077 u20 20),Z1125,Z1125⟩,⟨Z1829,Z5621,Z1829,Z1829⟩,⟨Z2763,(R Z6618 u104 104),Z2763,Z2763⟩⟩,⟨⟨(R Z270 u8 8),Z4186,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1254,(R Z5204 u20 20),Z1254,Z1254⟩,⟨(R u106 Z2177 106),Z5781,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z2969 u42 42) u60 60),Z7138,(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨Z556,Z4364,Z556,Z556⟩,⟨Z1414,(R Z5350 u20 20),Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z6074,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3255,(R Z7541 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4536,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5479,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2518 113),Z6412,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3536,Z7788,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3852,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1151,Z5100,Z1151,Z1151⟩,⟨(R u109 Z1906 109),Z5659,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2782,Z6768,Z2782,Z2782⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4236,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1322,Z5246,Z1322,Z1322⟩,⟨Z2211,Z5856,Z2211,Z2211⟩,⟨Z2999,Z7243,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z581 12),Z4408,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1469 29),(R Z5373 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z6170,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,Z7598,Z3317,Z3317⟩⟩,⟨⟨Z936,Z4582,Z936,Z936⟩,⟨(R u93 Z1592 93),Z5521,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),(R Z6464 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1195,Z5134,Z1195,Z1195⟩,⟨(R Z1972 u104 104),Z5698,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2821 103),(R Z6848 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4274 u20 20),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1355,Z5275,Z1355,Z1355⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨Z3042,Z7336,Z3042,Z3042⟩⟩,⟨⟨Z696,Z4462,Z696,Z696⟩,⟨(R u93 Z1491 93),(R Z5411 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6242,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3375,Z7657,Z3375,Z3375⟩⟩,⟨⟨Z1020,Z4679,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5549,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),Z6520,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,⟨(R u72 Z1230 72),Z5160,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5724,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u64 Z2855 64),Z6992,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z471 12),Z4319,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1388,(R Z5313 u20 20),Z1388,Z1388⟩,⟨(R u124 Z2285 124),Z6022,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7390,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z776,Z4499,Z776,Z776⟩,⟨(R u29 Z1507 29),Z5441,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),Z6356,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3465,Z7713,Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1082 93),Z4714,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1774,Z5589,Z1774,Z1774⟩,⟨(R u116 Z2677 116),(R Z6570 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1101,Z4720,Z1101,Z1101⟩,⟨(R u103 Z1798 103),Z5598,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2719 113),Z6584,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4156,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u72 Z1237 72),Z5179,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5743,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u116 Z2873 116),(R Z7011 u104 104),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z512,Z4332,Z512,Z512⟩,⟨Z1396,(R Z5330 u20 20),Z1396,Z1396⟩,⟨(R u45 Z2304 45),Z6046,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3169 64),Z7507,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4510,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1528 93),Z5458,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R Z6370 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3493,Z7736,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R Z5086 u20 20),Z1137,Z1137⟩,⟨(R u116 Z1847 116),Z5641,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2771,Z6678,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z286 72),Z4207,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1287 93),Z5220,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2184 106),Z5803,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u124 Z2976 124),Z7177,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4376,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1440,(R Z5358 u20 20),Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z6090,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,Z7567,Z3263,Z3263⟩⟩,⟨⟨Z908,Z4547,Z908,Z908⟩,⟨(R u29 Z1565 29),Z5501,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z6430,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,(R Z7810 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1164,Z5111,Z1164,Z1164⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨Z2787,Z6813,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z332 72),Z4248,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1329,Z5254,Z1329,Z1329⟩,⟨Z2224,Z5865,Z2224,Z2224⟩,⟨(R u124 Z3026 124),Z7307,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4422,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5381 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),Z6186,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3326,Z7638,Z3326,Z3326⟩⟩,⟨⟨Z967,Z4602,Z967,Z967⟩,⟨(R u64 Z1624 64),Z5530,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2587 49),Z6482,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4126 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,Z5142,Z1201,Z1201⟩,⟨(R u103 Z2015 103),Z5707,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2830 103),(R Z6860 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z4294 u20 20),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1360,Z5284,Z1360,Z1360⟩,⟨(R u12 Z2260 12),Z5992,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3081 124),Z7346,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z724,Z4470,Z724,Z724⟩,⟨(R u93 Z1496 93),Z5419,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6254,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3434,Z7679,Z3434,Z3434⟩⟩,⟨⟨(R u116 Z1030 116),Z4691,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1734 u42 42),Z5557,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2660 116),Z6536,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5057 u20 20),Z1114,Z1114⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨Z2748,Z6592,Z2748,Z2748⟩⟩,⟨⟨Z244,Z4172,Z244,Z244⟩,⟨Z1242,Z5185,Z1242,Z1242⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5749,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u49 Z2895 49),Z7056,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z522 12),Z4350,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1407,(R Z5338 u20 20),Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z6056,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3206 u128 128),Z7522,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4518,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1532 93),Z5463,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),Z6384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,Z7751,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,Z5090,Z1143,Z1143⟩,⟨(R u116 Z1858 116),Z5646,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2775,Z6690,Z2775,Z2775⟩⟩,⟨⟨Z290,Z4215,Z290,Z290⟩,⟨Z1307,Z5230,Z1307,Z1307⟩,⟨(R u106 Z2188 106),Z5809,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u124 Z2985 124),Z7210,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4384,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u124 Z1446 124),(R Z5363 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2332 45),Z6122,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3272 64),Z7575,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z923,Z4552,Z923,Z923⟩,⟨(R u29 Z1569 29),Z5508,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),Z6450,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1172,Z5117,Z1172,Z1172⟩,⟨Z1947,Z5676,Z1947,Z1947⟩,⟨(R Z2810 u39 39),(R Z6831 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4256 u20 20),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1345,Z5259,Z1345,Z1345⟩,⟨Z2234,Z5956,Z2234,Z2234⟩,⟨(R u124 Z3031 124),Z7320,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4448,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5389 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6194,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z7644 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z984,Z4608,Z984,Z984⟩,⟨(R u80 Z1646 80),Z5537,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2591 49),Z6498,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1216,Z5147,Z1216,Z1216⟩,⟨(R u103 Z2021 103),Z5713,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,Z6921,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),(R Z4306 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z5302,Z1369,Z1369⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6000 u104 104),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 (R u116 Z3092 116) 124),Z7357,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4479,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1500,Z5429,Z1500,Z1500⟩,⟨(R u64 Z2443 64),Z6268,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3455,Z7690,Z3455,Z3455⟩⟩,⟨⟨(R u116 Z1035 116),Z4696,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u106 Z1749 106),Z5576,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u116 Z2667 116),Z6544,(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,Z5069,Z1119,Z1119⟩,⟨Z1823,Z5616,Z1823,Z1823⟩,⟨Z2757,(R Z6610 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z264,Z4182,Z264,Z264⟩,⟨(R u72 Z1246 72),Z5192,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 Z2122 109),Z5777,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,Z7128,Z2942,Z2942⟩⟩,⟨⟨Z550,Z4356,Z550,Z550⟩,⟨Z1411,(R Z5343 u20 20),Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z7532,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4531,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),Z5471,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),Z6406,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R Z7769 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,Z5096,Z1147,Z1147⟩,⟨(R Z1866 u104 104),Z5654,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2779,Z6753,Z2779,Z2779⟩⟩,⟨⟨Z300,Z4231,Z300,Z300⟩,⟨Z1316,Z5242,Z1316,Z1316⟩,⟨Z2199,Z5816,Z2199,Z2199⟩,⟨(R u106 Z2989 106),Z7233,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u12 Z575 12),Z4403,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u124 Z1454 124),(R Z5369 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2339 45),Z6150,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3279 64),Z7590,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z931,Z4574,Z931,Z931⟩,⟨(R u93 Z1583 93),Z5517,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6458,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1183,Z5126,Z1183,Z1183⟩,⟨Z1967,Z5694,Z1967,Z1967⟩,⟨Z2818,(R Z6840 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u103 Z346 103),(R Z4266 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1350,Z5266,Z1350,Z1350⟩,⟨Z2238,Z5974,Z2238,Z2238⟩,⟨(R u124 Z3035 124),Z7328,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4454,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5407 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6214,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3357,(R Z7652 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z1016,Z4619,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6513,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5155,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5720,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u64 Z2849 64),Z6973,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5308,Z1381,Z1381⟩,⟨(R u106 Z2279 106),Z6012,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7375 u104 104),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4495,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1504 29),Z5434,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2474 80),Z6288,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3462,Z7700,Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1070 93),Z4706,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u106 Z1756 106),Z5582,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u124 (R u116 Z2672 116) 124),Z6556,(R u124 (R u116 Z2672 116) 124),(R u124 (R u116 Z2672 116) 124)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R Z5078 u20 20),Z1128,Z1128⟩,⟨Z1831,Z5623,Z1831,Z1831⟩,⟨Z2764,(R Z6620 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z276 72),Z4187,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1255 29),(R Z5206 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2178 106),Z5782,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z2970 u42 42) u60 60),(R Z7145 u104 104),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z557,Z4366,Z557,Z557⟩,⟨(R u12 Z1416 12),(R Z5351 u20 20),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3258 u128 128),(R Z7542 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z883,Z4538,Z883,Z883⟩,⟨(R u29 Z1555 29),Z5494,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z6414,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3538,Z7789,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,Z5101,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5661,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2783,Z6772,Z2783,Z2783⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4239,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1323,Z5247,Z1323,Z1323⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨Z3018,Z7246,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z585 12),Z4414,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1470 29),(R Z5376 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z6172,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,(R Z7605 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z957 u20 20),Z4583,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1593 93),Z5522,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),Z6466,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1196,Z5136,Z1196,Z1196⟩,⟨(R Z1973 u104 104),Z5700,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2822,Z6849,Z2822,Z2822⟩⟩,⟨⟨(R u72 Z385 72),(R Z4276 u20 20),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1356,Z5276,Z1356,Z1356⟩,⟨Z2242,Z5984,Z2242,Z2242⟩,⟨Z3043,Z7338,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z708 80),Z4463,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),(R Z5413 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6246,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3378,(R Z7660 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u116 Z1022 116),Z4680,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),Z6522,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4148,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1231,Z5161,Z1231,Z1231⟩,⟨Z2041,Z5738,Z2041,Z2041⟩,⟨Z2856,(R Z6993 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u106 Z492 106),Z4322,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1389,(R Z5317 u20 20),Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z6024,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7493 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4500,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1508 29),Z5442,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),Z6358,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3467,Z7715,Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1083 93),Z4715,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1788 u39 39),Z5593,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2681,(R Z6572 u104 104),Z2681,Z2681⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29687 ok29687)
