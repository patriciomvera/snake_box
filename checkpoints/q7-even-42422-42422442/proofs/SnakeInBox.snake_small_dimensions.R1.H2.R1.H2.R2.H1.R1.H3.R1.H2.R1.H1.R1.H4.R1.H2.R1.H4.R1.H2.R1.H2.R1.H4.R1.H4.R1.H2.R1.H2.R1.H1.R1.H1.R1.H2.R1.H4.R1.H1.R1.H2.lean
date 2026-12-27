import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s22650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (node (lf 3825524745) (lf 1071941932861472780) (lf 3825524745) (lf 3825524745)) (node (lf 128107668906181) (lf 8707836055084459556872) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484325) (lf 9076770970644182138950) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 139652204838996) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 1130512369127571492) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 8560027918612425900046) (lf 134704470204565) (lf 134704470204565)) (lf 2072827)) (node (node (lf 7822230220957885309074) (lf 117658348077086) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543129) (lf 1130533261996294212) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 747687701318516772) (lf 680011) (lf 680011)) (lf 3408153)) (node (node (lf 7969822186296669536392) (lf 123158724870216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292319) (lf 5534689829625983565832) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 9076897053841562697766) (lf 942183) (lf 942183)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 95669054717996) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 1062934733740933134) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 7305550241306580729868) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1144045712696983726) (lf 9076897092324469669996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552966797) (lf 98966247473176) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447589) (lf 972868789379727398) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 9002902898769591320590) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 115457138711704186634747998)) (node (node (lf 87421443301511) (lf 9371864818334892130348) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 1130538759688732742) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1107975676205858852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522861)) (node (node (lf 990895282651873420) (lf 139654889193596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441906360) (lf 7305649318299359805448) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564549) (lf 1107994367903711280) (lf 7852564549) (lf 7852564549)) (lf 3309933))) (node (node (node (lf 1543577607) (lf 123156980039726) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 1130522263658627092) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1504262754990080014) (lf 747674507178983436) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 16577880243)) (node (node (lf 1543675923) (lf 6346391615862070296604) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 138001997414448) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 7305739396888977145876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304359002337)) (node (node (lf 7896026205551422750854) (lf 109963242962996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 1108015261108060268) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 9445705833427346587684) (lf 16980353237) (lf 16980353237)) (lf 3178821)) (node (node (lf 4362313753) (lf 1130504670667014152) (lf 4362313753) (lf 4362313753)) (node (lf 1630279) (lf 882780298319101960) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 9445615772429915291704) (lf 7047274535) (lf 7047274535)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 112163071557696) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 1130512368188047382) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 8707754992490189996044) (lf 48933972254741) (lf 48933972254741)) (lf 9298262528114529304756)) (node (node (lf 86321931657363) (lf 139648446742556) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 1130522266074546232) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 7305649325995941199894) (lf 123709622509781) (lf 123709622509781)) (lf 3318163)) (node (node (lf 5972893705) (lf 9372080996614564446262) (lf 5972893705) (lf 5972893705)) (node (lf 9298023808193998979228) (lf 7305541231908302716936) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321431) (lf 8560118003799113007142) (lf 15101321431) (lf 15101321431)) (lf 3408207)) (node (node (lf 10847144912193109417990) (lf 1130538755527983112) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745221) (lf 7305793433487435923464) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 8707836088069808390212) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 112160387203096)))) (node (node (node (node (lf 1161938600137375748) (lf 94568603549726) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3288637449) (lf 747675611723776014) (lf 3288637449) (lf 3288637449)) (node (lf 14564270217) (lf 9445705818034183798792) (lf 14564270217) (lf 14564270217)) (node (lf 15906480301) (lf 9445777909713082318918) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 2080894) (lf 1155085) (lf 1155085)) (node (lf 1089971177462849682) (lf 1130531060825522212) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9002984002601856041108) (lf 8560036925811680657422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2072701)) (node (node (lf 1237015) (lf 9372080983420424912926) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 1130538759554515012) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 8560036937906308562980) (lf 1810635) (lf 1810635)) (lf 3440925)) (node (node (lf 253979) (lf 9298113888429124780108) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 8707529810309797806088) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1044936275599491120) (lf 1990885) (lf 1990885)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 109962706092076) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 1152999578523361294) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 7969660049559096819724) (lf 130305886871693) (lf 130305886871693)) (lf 17248936169)) (node (node (lf 918828892453707914) (lf 7896071238244798824472) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025301) (lf 1062940781927301158) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 9445804900524521013262) (lf 122610110881943) (lf 122610110881943)) (lf 115457101795695841518534718)) (node (node (lf 118207768879239) (lf 7084369475098456277038) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564843) (lf 1062968269717995608) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 7969822192339821985828) (lf 8389402717) (lf 8389402717)) (lf 3359031)) (node (node (lf 86441664369572064459407374) (lf 1130481580922486792) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940561512800755716) (lf 9002749773083725561864) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241477) (lf 1071975465952673840) (lf 15638241477) (lf 15638241477)) (lf 3309941))) (node (node (node (lf 2617434119) (lf 105565196386356) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763625100) (lf 1071941933398343700) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1843401) (lf 8707610877302113878028) (lf 1843401) (lf 1843401)) (lf 13724936101522781798484)) (node (node (lf 12013723795) (lf 7527046286976412385308) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 138004279394352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 9002839851673342902292) (lf 48934106603593) (lf 48934106603593)) (lf 141304358772929)) (node (node (lf 48929945346069) (lf 117659824472116) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 1108019656671526939) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 9445777891021384646692) (lf 16980353181) (lf 16980353181)) (lf 3293509)) (node (node (lf 1351717) (lf 1130512367248523272) (lf 1351717) (lf 1351717)) (node (lf 126458200129735) (lf 1062924286098276360) (lf 126458200129735) (lf 126458200129735)) (node (lf 6912794663) (lf 8560262128882793775160) (lf 6912794663) (lf 6912794663)) (lf 3408255))) (node (node (node (lf 9740205143286557491204) (lf 1572928) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071952929991475342) (lf 1062934734277804054) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762089264516544363790356) (lf 8707836057283482812428) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13798700558169410289718)) (node (node (lf 117108525670547) (lf 9371720695450234617886) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 1130533261190987832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 882787994900496406) (lf 123709622509721) (lf 123709622509721)) (lf 3547567)) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358271) (lf 8781280757807751200776) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 8707745999584586399782) (lf 14967038111) (lf 14967038111)) (lf 3391829)) (node (node (lf 100067236438150) (lf 747682759690207244) (lf 100067236438150) (lf 100067236438150)) (node (lf 13490512069) (lf 8781532959386884407304) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 9445705851019532632132) (lf 16040960235) (lf 16040960235)) (lf 1245208)))) (node (node (node (node (lf 1138823) (lf 105563719991326) (lf 1138823) (lf 1138823)) (node (lf 7046733833) (lf 828747553117241358) (lf 7046733833) (lf 7046733833)) (node (lf 630859) (lf 9445777875628221857800) (lf 630859) (lf 630859)) (node (lf 8523735087) (lf 8707908156658962727000) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121270128132100) (lf 7526974227183351070744) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864341) (lf 91269867372582) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 1044913185855242254) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672121417788)) (node (node (lf 47832447049751) (lf 9371765739143089799212) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717040857240) (lf 1044943975603830854) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827019) (lf 828752495148138532) (lf 1827019) (lf 1827019)) (lf 3440927)) (node (node (lf 1269899) (lf 123159530176596) (lf 1269899) (lf 1269899)) (node (lf 8657575993) (lf 6789077433839769534472) (lf 8657575993) (lf 8657575993)) (node (lf 133056612319460) (lf 972885277557686320) (lf 133056612319460) (lf 133056612319460)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 138550008840236) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 85222083657748) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 6125057699778824273932) (lf 15906480269) (lf 15906480269)) (lf 2105581)) (node (node (lf 9961448981879698046982) (lf 7822320290746845429784) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759956) (lf 1130537658029604902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 738671705970737172) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099197104318)) (node (node (lf 100615985488007) (lf 105564793733166) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 1130533264412213352) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 8560172045895129923620) (lf 8389369933) (lf 8389369933)) (lf 3391803)) (node (node (lf 999903581552459918) (lf 1130485978969063432) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111478853765) (lf 6789149491433807593480) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1153049056546455600) (lf 15906676901) (lf 15906676901)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 1474612) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 747682760361295894) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 1044912086343614476) (lf 14430150867) (lf 14430150867)) (lf 134706483601589)) (node (node (lf 29139004497941) (lf 100066027552796) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 138004682096688) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 8560181044298291658772) (lf 48934106505241) (lf 48934106505241)) (lf 17248821441)) (node (node (lf 48929945346057) (lf 105565330604086) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559197) (lf 1153059509825962102) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 891803990382477350) (lf 794719) (lf 794719)) (lf 3227975)) (node (node (lf 125906229502117) (lf 1130531058946473992) (lf 125906229502117) (lf 125906229502117)) (node (lf 126458200121478) (lf 7231952413996934955016) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257831) (lf 7969885260326791331908) (lf 15638257831) (lf 15638257831)) (lf 3539327))) (node (node (node (lf 900803497552822404) (lf 1638472) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3288719405) (lf 1130538756467507222) (lf 3288719405) (lf 3288719405)) (node (lf 134704470319301) (lf 9445777877827245113356) (lf 134704470319301) (lf 134704470319301)) (lf 135805189939383)) (node (node (lf 99516071190661) (lf 9297978755151535980574) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558581) (lf 1153059505665212472) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307448473) (lf 8707745990788493377558) (lf 119311307448473) (lf 119311307448473)) (lf 3260685)) (node (node (lf 119309428007063) (lf 123158187999296) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228243487) (lf 6051171642093026263048) (lf 4228243487) (lf 4228243487)) (node (lf 6510321753) (lf 8707836071577133973542) (lf 6510321753) (lf 6510321753)) (lf 3424599)) (node (node (lf 1035927981531652230) (lf 882782501033508876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15638012103) (lf 7969885227341442498568) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 8781713136357328388164) (lf 16040943787) (lf 16040943787)) (lf 94568469331996)))) (node (node (node (node (lf 1089541) (lf 123155906297886) (lf 1089541) (lf 1089541)) (node (lf 7046897673) (lf 1130512367651176462) (lf 7046897673) (lf 7046897673)) (node (lf 59928551710789) (lf 5534662810227242549260) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 9076870059731589120088) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 7084261376612771282968) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 882796796832153638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 8560172033800502018062) (lf 65426780905495) (lf 65426780905495)) (lf 9445872513900345000124)) (node (node (lf 84023517546404981246148614) (lf 9298023798844391161900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516123) (lf 1071965573368102982) (lf 516123) (lf 516123)) (node (lf 2056403) (lf 1044925280483147812) (lf 2056403) (lf 2056403)) (lf 3162407)) (node (node (lf 103914386137229) (lf 138552827412566) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 9076473698983914684424) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1153029265336860720) (lf 7047258181) (lf 7047258181)) (lf 3342691))) (node (node (node (lf 13221666949) (lf 105564793733166) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 1130511268542185492) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449665551) (lf 7969732107153134878732) (lf 7449665551) (lf 7449665551)) (lf 16577896691)) (node (node (lf 95667109314694) (lf 117657945423896) (lf 95667109314694) (lf 95667109314694)) (node (lf 1499191) (lf 138001057775664) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 8560027921910960783380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 70927023841345)) (node (node (lf 7895918115861830975622) (lf 9371954891426951331886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150015983770) (lf 1130538761970434152) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 9076689887159191650340) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 6509813789) (lf 1130494775062216712) (lf 6509813789) (lf 6509813789)) (node (lf 954875284611965060) (lf 8707610875103090622472) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1892455) (lf 7305793459875714990136) (lf 1892455) (lf 1892455)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 828747553654112278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 7969876222341210996748) (lf 14430134419) (lf 14430134419)) (lf 1135041812513980628)) (node (node (lf 83418980732527781374738436) (lf 116558702215196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 138005219033136) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565912) (lf 8707908119275567382548) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3219847)) (node (node (lf 5972893717) (lf 9371909859828724056118) (lf 5972893717) (lf 5972893717)) (node (lf 16980091061) (lf 6051162634893771505672) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 1153012772662280230) (lf 6376054815) (lf 6376054815)) (lf 3391821)) (node (node (lf 125355869642884) (lf 1130534357481406472) (lf 125355869642884) (lf 125355869642884)) (node (lf 40136939708425) (lf 8707691939896383438856) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 9002902928456405270596) (lf 16577781959) (lf 16577781959)) (lf 95667712540696))) (node (node (node (lf 109961364447364) (lf 138552156323916) (lf 109961364447364) (lf 109961364447364)) (node (lf 1466419) (lf 90170355744804) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 9002686725987477143566) (lf 119311307415701) (lf 119311307415701)) (lf 1112522164304265398)) (node (node (lf 117108525670533) (lf 9371810767442782191646) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655833) (lf 1130522266879852612) (lf 3825655833) (lf 3825655833)) (node (lf 977398781112287384) (lf 9445705825730765193238) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162391)) (node (node (lf 119309428007049) (lf 7822338331533634011208) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575599) (lf 7305550239107557474312) (lf 12953575599) (lf 12953575599)) (node (lf 15101305049) (lf 9003056034351061729318) (lf 15101305049) (lf 15101305049)) (lf 3211609)) (node (node (lf 7046750245) (lf 1130522263121756172) (lf 7046750245) (lf 7046750245)) (node (lf 128106595147913) (lf 9002902895471056437256) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 8560262136579375169606) (lf 68726792233005) (lf 68726792233005)) (lf 105563585773596))))) (node (node (node (node (node (lf 155653) (lf 1277980) (lf 155653) (lf 155653)) (node (lf 7046897703) (lf 698140415144149006) (lf 7046897703) (lf 7046897703)) (node (lf 119310502109321) (lf 8781623031379431981064) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 9445705852119044259910) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 1753174) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 972867689868099620) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 9445471634152094990350) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2089211)) (node (node (lf 7822230218758660702340) (lf 123155906297886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719541) (lf 1071964473856475204) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 7231871364596804927524) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424537)) (node (node (lf 972878684850667656) (lf 138551887888456) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325175) (lf 666607514862911496) (lf 17114325175) (lf 17114325175)) (node (lf 1594336947366314084) (lf 882806686598234160) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 98967589650476) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 1071941932995690510) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 7969633027961332547596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040960233)) (node (node (lf 774704907278172292) (lf 7084369463003828371480) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103916265447573) (lf 1130522264866586662) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748167) (lf 8560262105793049591822) (lf 119311441748167) (lf 119311441748167)) (lf 115457138711704186634747966)) (node (node (lf 100615985504407) (lf 7896161321232462676012) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 1153059506604736582) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1153011673150652452) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 8117414155484147122316) (lf 698134917183275016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 7969732104954111623176) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1153030364848504880) (lf 6778560549) (lf 6778560549)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1425454) (lf 2617319431) (lf 2617319431)) (node (lf 1062944631225090188) (lf 1044920335634071572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101173961) (lf 7231871351402665394188) (lf 15101173961) (lf 15101173961)) (lf 9224480056519836713138)) (node (node (lf 10134659219) (lf 7084261378811794538524) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 118757658394672) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 7969822183543728963604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304359002305)) (node (node (lf 1253401) (lf 9298059832039456702516) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 1108015258960576620) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 8707908128071660404772) (lf 14832803997) (lf 14832803997)) (lf 3195205)) (node (node (lf 6509797401) (lf 882790748243132424) (lf 6509797401) (lf 6509797401)) (node (lf 5839069255) (lf 891787497708060680) (lf 5839069255) (lf 5839069255)) (node (lf 7449927751) (lf 7969885253729721565240) (lf 7449927751) (lf 7449927751)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 116561118134336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 1130522263792844822) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610133) (lf 9002902897670079692812) (lf 64327403610133) (lf 64327403610133)) (lf 1135041811574325428)) (node (node (lf 99516071190675) (lf 7084324430306089467934) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 1044936279022436408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 7969732112650693017622) (lf 119311441764553) (lf 119311441764553)) (lf 3449251)) (node (node (lf 5973155865) (lf 9371864829330008408128) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 7969624018563054534664) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 9445561719338782097446) (lf 17114603743) (lf 17114603743)) (lf 3440975)) (node (node (lf 100617059360903) (lf 1153059502443986952) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166948361) (lf 7969876220142187741192) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 8781623064364780814404) (lf 15638257865) (lf 15638257865)) (lf 116558433779736)))) (node (node (node (node (lf 1106053) (lf 95668115193886) (lf 1106053) (lf 1106053)) (node (lf 7046832165) (lf 1130494775464869902) (lf 7046832165) (lf 7046832165)) (node (lf 15638012041) (lf 8707908112678497615880) (lf 15638012041) (lf 15638012041)) (node (lf 139104127590605) (lf 9076861042636729712710) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217805837) (lf 139654889193596) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1062939682415673380) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 9445480641351349747726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70926889558125)) (node (node (lf 30238650343447) (lf 6641611587432091074604) (lf 30238650343447) (lf 30238650343447)) (node (lf 864792845495992472) (lf 1153059506470518852) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056413) (lf 8707610890496253411364) (lf 2056413) (lf 2056413)) (lf 3490077)) (node (node (lf 1286299) (lf 123158993305676) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 9076464691784659927048) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1062950674377408560) (lf 1925351) (lf 1925351)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 112161729380396) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 738675560972320788) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738501) (lf 6051207673089068548108) (lf 14832738501) (lf 14832738501)) (lf 1958121)) (node (node (lf 918828892453707908) (lf 8265006119719660945432) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322458773) (lf 1130533259983028262) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 9076897040647423164430) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099734106334)) (node (node (lf 118209782161559) (lf 7896026214343152943150) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564827) (lf 1130537661385048152) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 8560118002699601379364) (lf 6510321693) (lf 6510321693)) (lf 3424567)) (node (node (lf 855771350710796430) (lf 698139315229851656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565910847266820) (lf 9076536749378697986056) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638241445) (lf 1108004263508508720) (lf 15638241445) (lf 15638241445)) (lf 3252619))) (node (node (node (lf 4764917767) (lf 112162266251316) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 1130537656821645332) (lf 1433647) (lf 1433647)) (node (lf 15034056904) (lf 882782497342357516) (lf 15034056904) (lf 15034056904)) (lf 13724904574675183108148)) (node (node (lf 14161207443) (lf 7895981168451274506268) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 129752774836272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 9445561709443177447444) (lf 48934106603545) (lf 48934106603545)) (lf 17249050849)) (node (node (lf 1677910025) (lf 7379562420672666271798) (lf 1677910025) (lf 1677910025)) (node (lf 8389107741) (lf 1130538762775740532) (lf 8389107741) (lf 8389107741)) (node (lf 9298167940976408625308) (lf 9076861023945032040484) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3342661)) (node (node (lf 3557138469) (lf 972862740790706184) (lf 3557138469) (lf 3557138469)) (node (lf 117661167575174) (lf 1071931485487235080) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040927463) (lf 9076861034940148318264) (lf 16040927463) (lf 16040927463)) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 138551351017536) (lf 110511187370119) (lf 110511187370119)) (node (lf 1071961176664260750) (lf 1071941933532561430) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 9002983962463372509196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 140204310421719)) (node (node (lf 86321931657349) (lf 98966650126366) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 1130534360702631992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441666201) (lf 891795194289455126) (lf 119311441666201) (lf 119311441666201)) (lf 3178761)) (node (node (lf 119307280507029) (lf 9371900858127027437632) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309039) (lf 9002641686692668473352) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 7969885243834116915238) (lf 17114587295) (lf 17114587295)) (lf 3424597)) (node (node (lf 126456052433063) (lf 85221546786828) (lf 126456052433063) (lf 126456052433063)) (node (lf 128106595147973) (lf 9002893888271801679880) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 8707908145663846449220) (lf 15906726091) (lf 15906726091)) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 112160789856286) (lf 1204359) (lf 1204359)) (node (lf 3825606665) (lf 1130504671069667342) (lf 3825606665) (lf 3825606665)) (node (lf 13758980235) (lf 8781713103371979554824) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 9076843038133824847960) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887797121271134789636) (lf 85772107743256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987297813) (lf 137999849750566) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 1152999578522746894) (lf 65426915254343) (lf 65426915254343)) (lf 114852565098911132447113276)) (node (node (lf 84022336846697872777953286) (lf 7527136367765052981292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565532897432) (lf 1130531063107223622) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056415) (lf 882795691481890852) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (node (lf 8657575985) (lf 7305586267904576503816) (lf 8657575985) (lf 8657575985)) (node (lf 1876069) (lf 1044942872669356080) (lf 1876069) (lf 1876069)) (lf 3162467))) (node (node (node (lf 11074117765) (lf 139649520484396) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 137998641790996) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 738667307924226060) (lf 130305886822541) (lf 130305886822541)) (lf 2105577)) (node (node (lf 96217938911371) (lf 7822338305145354944536) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 1130538757541249062) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 7231862348601457147924) (lf 118211661586583) (lf 118211661586583)) (lf 9408965512754617893054)) (node (node (lf 118208171532423) (lf 9371810776238875213870) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 1071984265065775208) (lf 2056371) (lf 2056371)) (node (lf 6241755165) (lf 7969885242734605287460) (lf 6241755165) (lf 6241755165)) (lf 3440955)) (node (node (lf 8191210140077751713934) (lf 738675560167014408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 7305658325498614562824) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1108015258624950320) (lf 16443547845) (lf 16443547845)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 138550545711156) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 1130494776001740822) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309199059) (lf 8560117989505461846028) (lf 16309199059) (lf 16309199059)) (lf 139104664461525)) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 134150821412912) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332377) (lf 8707754996888236507156) (lf 53332287332377) (lf 53332287332377)) (lf 1157564759124213952)) (node (node (lf 48932092846103) (lf 9371810780636921724982) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980123837) (lf 5239505895649074839560) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 972868784883105830) (lf 8523620447) (lf 8523620447)) (lf 3260743)) (node (node (lf 125906229436549) (lf 1062934733338279944) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 7305739390291907379208) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8560181070686570725444) (lf 16577847527) (lf 16577847527)) (lf 85772107743256))) (node (node (node (lf 109960357789828) (lf 138551887888456) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416622125) (lf 1153059503383511062) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 9076861010750892507148) (lf 117112149942421) (lf 117112149942421)) (lf 1144050111280365782)) (node (node (lf 117108257235077) (lf 7896071241543333707806) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655861) (lf 891820488761327684) (lf 3825655861) (lf 3825655861)) (node (lf 123709622395033) (lf 8560181045397803286550) (lf 123709622395033) (lf 123709622395033)) (lf 3244303)) (node (node (lf 101715094446217) (lf 9371954901322555981888) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341871) (lf 6124958618387998687240) (lf 8523341871) (lf 8523341871)) (node (lf 8657838169) (lf 8781623047872106397734) (lf 8657838169) (lf 8657838169)) (lf 3473751)) (node (node (lf 3288653861) (lf 1130511268005314572) (lf 3288653861) (lf 3288653861)) (node (lf 13490512009) (lf 8560181037701221892104) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 9003074065242245660740) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 95667980976156)))) (node (node (node (node (lf 872488965) (lf 1294366) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 972862741193359374) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 6051171644292049518604) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 9076897081329353392216) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293049477) (lf 86871619387416) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740197) (lf 1130511269750145062) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 8707745986390446866446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445872513899808129212)) (node (node (lf 84023517546408279848181766) (lf 7527172396562072010796) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 94905178124558540946620442) (lf 1130534361642156102) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 1062939679261065252) (lf 1728667) (lf 1728667)) (lf 3326247)) (node (node (lf 846763051944411276) (lf 138553498501216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151800) (lf 6125057697579801018376) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 972886377069330480) (lf 7047258149) (lf 7047258149)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 109962840309806) (lf 13221798021) (lf 13221798021)) (node (lf 130303739125901) (lf 891797948303196180) (lf 130303739125901) (lf 130303739125901)) (node (lf 1504262754990112838) (lf 8560027917512914272268) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 16443662547)) (node (node (lf 95668115988618) (lf 138548666662936) (lf 95668115988618) (lf 95668115988618)) (node (lf 31339772796951) (lf 107762541953072) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191327264458147414166) (lf 8560036929110215540756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 70927023611969)) (node (node (lf 7896026205551489900690) (lf 138550143057966) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575925) (lf 1153059508886437992) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 8560262117887677497380) (lf 16980386013) (lf 16980386013)) (lf 3408193)) (node (node (lf 4362330137) (lf 85221278351368) (lf 4362330137) (lf 4362330137)) (node (lf 1026932878649892996) (lf 9002758780282980319240) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449944167) (lf 7969876246530466807864) (lf 7449944167) (lf 7449944167)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 1490998) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 1130504671606538262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089988771796639890) (lf 8560172032700990390284) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1135041812513980596)) (node (node (lf 83418980840616371656237074) (lf 117658213859356) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 135802102669479) (lf 140754333728816) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691760790363645214744) (lf 9076843000750429503508) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227907)) (node (node (lf 48929945329673) (lf 123157516910646) (lf 48929945329673) (lf 48929945329673)) (node (lf 12684992669) (lf 6124949611188743929864) (lf 12684992669) (lf 12684992669)) (node (lf 1040479) (lf 7231952430489609371686) (lf 1040479) (lf 1040479)) (lf 3457357)) (node (node (lf 125356406513796) (lf 1098963530357309448) (lf 125356406513796) (lf 125356406513796)) (node (lf 57730333745223) (lf 9002839845076273135624) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 9076689904751377694788) (lf 16577781927) (lf 16577781927)) (lf 98966247473176))) (node (node (node (lf 1006739467) (lf 139651667968076) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 137999715532836) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 9445408583757311688718) (lf 134704738771093) (lf 134704738771093)) (lf 1144050110474928310)) (node (node (lf 117110136348821) (lf 109961766567966) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 1044942876092203076) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905540248) (lf 9076843001849941131286) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211543)) (node (node (lf 828746454143238280) (lf 7896161336625625464904) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 7969633025762309292040) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 9445777892120896274470) (lf 17248821469) (lf 17248821469)) (lf 3277145)) (node (node (lf 3825606695) (lf 1044920335097200652) (lf 3825606695) (lf 3825606695)) (node (lf 14564270277) (lf 9076689871766028861448) (lf 14564270277) (lf 14564270277)) (node (lf 13429720636300764741676) (lf 8707836089169320017990) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 109961632350236))))) (node (node (node (node (node (lf 90119) (lf 138548935098396) (lf 90119) (lf 90119)) (node (lf 7046750217) (lf 1130485979371716622) (lf 7046750217) (lf 7046750217)) (node (lf 128106595131529) (lf 9002983960264349253640) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484301) (lf 8707908146763358076998) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 1835104) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 1130522264732368932) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 747675606690611214) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056435)) (node (node (lf 7822230220957683957892) (lf 138549069316126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107974297) (lf 1130534361507938372) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827037) (lf 7305658340891777351716) (lf 1827037) (lf 1827037)) (lf 3375389)) (node (node (lf 972878684850651272) (lf 139651399532616) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819226783) (lf 6789068426640514777096) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 891813885987192880) (lf 1892581) (lf 1892581)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 100067101294636) (lf 4630683653) (lf 4630683653)) (node (lf 1053937981860438154) (lf 1130534357884059662) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 13758980293) (lf 8559928838321111941132) (lf 13758980293) (lf 13758980293)) (lf 17248936173)) (node (node (lf 918820095354028164) (lf 100065759117336) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973625493) (lf 1044926383417786406) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 8781623034677966864398) (lf 119311441748119) (lf 119311441748119)) (lf 115457138711704186634616894)) (node (node (lf 118208171548823) (lf 116559775957036) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 1044953871208480856) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 7231952429390097743908) (lf 6510321749) (lf 6510321749)) (lf 3375413)) (node (node (lf 1302559) (lf 1130480481410842632) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 8560027915313891016712) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 1044953867785797680) (lf 15906709733) (lf 15906709733)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 138550143057966) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 1130531059751780372) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679561) (lf 7305658327697637818380) (lf 1679561) (lf 1679561)) (lf 2007157)) (node (node (lf 12013707411) (lf 86871887822876) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 138003205521456) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 8560117993903508357140) (lf 1777753) (lf 1777753)) (lf 17249067233)) (node (node (lf 1677910037) (lf 7822338320538517733428) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 1130538762238869612) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 9003056033251550101540) (lf 16980353229) (lf 16980353229)) (lf 3227973)) (node (node (lf 6510092317) (lf 1130511267736879112) (lf 6510092317) (lf 6510092317)) (node (lf 12027736550504451858438) (lf 972852292208689160) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986798663) (lf 8560181064089500958776) (lf 7986798663) (lf 7986798663)) (lf 3359103))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 1044920335768289302) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135043605) (lf 9445624755439914237964) (lf 64327135043605) (lf 64327135043605)) (lf 2023543)) (node (node (lf 117108257235091) (lf 7527046288075924013086) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 1130531062167699512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 9076536757075279380502) (lf 119311441764505) (lf 119311441764505)) (lf 3482023)) (node (node (lf 84628054252196339615170568) (lf 7896161332227578953792) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592311) (lf 8559919828922833928200) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 7305793449980110340134) (lf 15101321375) (lf 15101321375)) (lf 3457359)) (node (node (lf 127005875364007) (lf 1130484879725854732) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 8560172030501967134728) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 9002983993249698086980) (lf 128108541542600) (lf 128108541542600)) (lf 117657945423896)))) (node (node (node (node (lf 1138821) (lf 98966650126366) (lf 1138821) (lf 1138821)) (node (lf 3825508361) (lf 85221681004558) (lf 3825508361) (lf 3825508361)) (node (lf 128107668906121) (lf 9003056017858387312648) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127590573) (lf 9445795924111591833670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652997285959254020) (lf 5829873772398985314328) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 29140480991253) (lf 1071946881670430756) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834291348) (lf 882783596853985294) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 114852675792889672658419804)) (node (node (lf 47830836387863) (lf 7527055302971760164908) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532897460) (lf 972886381565771846) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 9002758795676143108132) (lf 1810587) (lf 1810587)) (lf 3522845)) (node (node (lf 1302683) (lf 9372081008709192351820) (lf 1302683) (lf 1302683)) (node (lf 4362543153) (lf 6124994647185017716744) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 1107986671322202160) (lf 1990887) (lf 1990887)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 116559775957036) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 747682760227078164) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480325) (lf 675616913140924428) (lf 15906480325) (lf 15906480325)) (lf 2105583)) (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 1071947981182058534) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 6789077440436839301140) (lf 119311441649815) (lf 119311441649815)) (lf 9445881521099734106302)) (node (node (lf 100615985488019) (lf 100067235512366) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056383) (lf 1153059507812696152) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 9445561718239270469668) (lf 6241820749) (lf 6241820749)) (lf 3473719)) (node (node (lf 999886538786652302) (lf 1130484879457419272) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747322053) (lf 9445471630853560107016) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1153040260453302320) (lf 16443613413) (lf 16443613413)) (lf 3277175))) (node (node (node (lf 4765048839) (lf 116560312827956) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060971) (lf 1153002877058244628) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728595) (lf 891789696731316236) (lf 1728595) (lf 1728595)) (lf 139104664576213)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 138004547862576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348809) (lf 8560172037099036901396) (lf 53332287348809) (lf 53332287348809)) (lf 17249050817)) (node (node (lf 3825410071) (lf 7527136373262611120182) (lf 3825410071) (lf 3825410071)) (node (lf 12953559221) (lf 1153055653616320539) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 828753594659766310) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 10773348927599370608644) (lf 1130522262853320712) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 126457260597382) (lf 1107960283043069960) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577798375) (lf 9445795916415010439224) (lf 16577798375) (lf 16577798375)) (lf 3473791))) (node (node (node (lf 110511187370117) (lf 139650862661696) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176664227982) (lf 1130534358420930582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530437) (lf 8707908114877520871436) (lf 119311307530437) (lf 119311307530437)) (lf 140204310323415)) (node (node (lf 99516339658901) (lf 7896026205547059920926) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 1130537659237564472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493385) (lf 972859988790083606) (lf 123709622493385) (lf 123709622493385)) (lf 3326217)) (node (node (lf 101715094462601) (lf 8265105220901695832128) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228309023) (lf 9076428662987640897544) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 8560181054193896308774) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 126455515504774) (lf 137998104920076) (lf 126455515504774) (lf 126455515504774)) (node (lf 110514274869385) (lf 9076680864566774104072) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 9076843027138708570180) (lf 15906726059) (lf 15906726059)) (lf 139648178307096)))) (node (node (node (node (lf 1204363) (lf 116558836432926) (lf 1204363) (lf 1204363)) (node (lf 7046897713) (lf 882790748645785614) (lf 7046897713) (lf 7046897713)) (node (lf 128656552321162) (lf 9076861008551869251592) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040943791) (lf 9445777919608686968920) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049483) (lf 9297861658262689251352) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 828753601303609382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106488855) (lf 7305793436785970806798) (lf 48934106488855) (lf 48934106488855)) (lf 9445872513900345131228)) (node (node (lf 84023517438318590189256710) (lf 7822284272944942678060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565532881048) (lf 1062958374113345606) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826971) (lf 891802890870849572) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 1946329101) (lf 139652204838996) (lf 1946329101) (lf 1946329101)) (node (lf 96718788228421268288241712) (lf 8559964864919107715080) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315726437) (lf 1062957271447273520) (lf 7315726437) (lf 7315726437)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 98967723868206) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 1130504671472320532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 7231862344203410636812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140753462198504)) (node (node (lf 96217938911367) (lf 7896161310237346398232) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 1153059504457252902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 7305649324896429572116) (lf 135804653068487) (lf 135804653068487)) (lf 2105473)) (node (node (lf 118209782210711) (lf 112161863598126) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 1130534363923857512) (lf 1400987) (lf 1400987)) (node (lf 8389369885) (lf 8560181053094384680996) (lf 8389369885) (lf 8389369885)) (lf 3473723)) (node (node (lf 2080612377) (lf 1130493675550572552) (lf 2080612377) (lf 2080612377)) (node (lf 117111747289221) (lf 7969741112153366380552) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1153051255569743920) (lf 16443547813) (lf 16443547813)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 105565330604086) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 85222217875478) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 9445561705045130936332) (lf 14295916691) (lf 14295916691)) (lf 139104664461493)) (node (node (lf 46732801155093) (lf 109961632350236) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091735) (lf 138005084799024) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 9076689878363098628116) (lf 48933972287513) (lf 48933972287513)) (lf 3187075)) (node (node (lf 1677893641) (lf 109963377180726) (lf 1677893641) (lf 1677893641)) (node (lf 12685058221) (lf 5460866824533992112136) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 1044926379994775590) (lf 778327) (lf 778327)) (lf 3293511)) (node (node (lf 98967590576260) (lf 1130533257969762312) (lf 98967590576260) (lf 98967590576260)) (node (lf 48933166964805) (lf 7969822176946659196936) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 8707755023276515573828) (lf 16040911047) (lf 16040911047)) (lf 86871619387416))) (node (node (node (lf 900803497552822404) (lf 116561923440716) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477615) (lf 747687708499165220) (lf 4362477615) (lf 4362477615)) (node (lf 121510599237781) (lf 9445840928222028414988) (lf 121510599237781) (lf 121510599237781)) (lf 1144050111280365750)) (node (node (lf 117110136316053) (lf 105563719991326) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772813337) (lf 1130512371275055172) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905638600) (lf 8560262110191096102934) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3195157)) (node (node (lf 119307280490633) (lf 138551351017536) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523341855) (lf 639585917098639368) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450695256) (lf 9445705834526858215462) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3490135)) (node (node (lf 3825524773) (lf 1130512367516958732) (lf 3825524773) (lf 3825524773)) (node (lf 128107668906183) (lf 8707754990291166740488) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 9076861041537218084932) (lf 1941613) (lf 1941613)) (lf 98966515908636)))) (node (node (node (node (lf 1409359877) (lf 138549069316126) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 1044920335231418382) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153092) (lf 639588116121894924) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 140203773485231) (lf 9076861061328427384936) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479093893) (lf 7895981166252251250712) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740181) (lf 891803996086911014) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 7969885230639977381902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9335178535360133824700)) (node (node (lf 87421443301523) (lf 8265060173910305767468) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 1130537660177088582) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1071946878650023972) (lf 2056395) (lf 2056395)) (lf 3440941)) (node (node (lf 990878240020267148) (lf 139653010145376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922748) (lf 738665108900970504) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 1044943972181000240) (lf 7315693637) (lf 7315693637)) (lf 3211625))) (node (node (node (lf 7231862348606289805445) (lf 112161863598126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 1130512368053829652) (lf 130303739076749) (lf 130303739076749)) (node (lf 1504253957554880526) (lf 8707601870102859120652) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 16443662515)) (node (node (lf 95668115988614) (lf 139648178307096) (lf 95668115988614) (lf 95668115988614)) (node (lf 31339772698647) (lf 138001863180336) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 828743699055116308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 70926889394241)) (node (node (lf 7896026202252887867526) (lf 139649654702126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 1099008061853302892) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 8707836070477622345764) (lf 15101304989) (lf 15101304989)) (lf 3522881)) (node (node (lf 6509813785) (lf 137997836484616) (lf 6509813785) (lf 6509813785)) (node (lf 1026937276696404100) (lf 9445480638052814864392) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986815079) (lf 8560172056890246201400) (lf 7986815079) (lf 7986815079)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 138550679928886) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 1130511268676403222) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1744981) (lf 7969885229540465754124) (lf 1744981) (lf 1744981)) (lf 1135041812513849524)) (node (node (lf 83418980840614172431630340) (lf 9298122869240100470812) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 1130511270958104632) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438467608) (lf 9076861015148939018260) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260675)) (node (node (lf 48932092846101) (lf 138550679928886) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091053) (lf 630578717843881992) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 7305739406784581795878) (lf 778271) (lf 778271)) (lf 3490125)) (node (node (lf 1026919682631049348) (lf 1130537656016338952) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964745) (lf 9076626821371245559816) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 9445624786226239815748) (lf 15503777959) (lf 15503777959)) (lf 100065759117336))) (node (node (node (lf 9597722763) (lf 1736788) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 882795697320525860) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 6125057700878335901710) (lf 134705007206597) (lf 134705007206597)) (lf 1024123)) (node (node (lf 6641530511650192507012) (lf 112160789856286) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 1130531062973005892) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627771322520) (lf 9076861016248450646038) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3277079)) (node (node (lf 972861642219094152) (lf 116561655005256) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17114341567) (lf 8559928836122088685576) (lf 17114341567) (lf 17114341567)) (node (lf 17248821465) (lf 9076861025044543668262) (lf 17248821465) (lf 17248821465)) (lf 3293529)) (node (node (lf 3288653833) (lf 1130531059214909452) (lf 3288653833) (lf 3288653833)) (node (lf 15638012101) (lf 9445624753240890982408) (lf 15638012101) (lf 15638012101)) (node (lf 16980484331) (lf 8781623065464292442182) (lf 16980484331) (lf 16980484331)) (lf 112160655638556))))) (node (node (node (node (node (lf 155655) (lf 139648446742556) (lf 155655) (lf 155655)) (node (lf 3825606693) (lf 747682759824424974) (lf 3825606693) (lf 3825606693)) (node (lf 15638143177) (lf 9076770936559321677832) (lf 15638143177) (lf 15638143177)) (node (lf 16980484269) (lf 9076843028238220197958) (lf 16980484269) (lf 16980484269))) (node (node (lf 7453250302387237781643) (lf 2064508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 1044925283906158628) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 7969741115451901263886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056427)) (node (node (lf 7822230220957885309060) (lf 139648580960286) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 1130537660042870852) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810643) (lf 7969741127546529169444) (lf 1810643) (lf 1810643)) (lf 3391773)) (node (node (lf 237595) (lf 116561923440716) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 7969660047360073564168) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 972878680487821360) (lf 1925349) (lf 1925349)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 105564659515436) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1107970730014720014) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 5534689831825006821388) (lf 13758980237) (lf 13758980237)) (lf 1958125)) (node (node (lf 918828891447050372) (lf 7822284261949826400280) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 1130531060959739942) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 9076861011850404134926) (lf 122610110881991) (lf 122610110881991)) (lf 115457138711704186097745982)) (node (node (lf 100615582834823) (lf 123156845821996) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564851) (lf 1130531064315183192) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 7305739405685070168100) (lf 6510321741) (lf 6510321741)) (lf 3424565)) (node (node (lf 2080563215) (lf 698136016694919176) (lf 2080563215) (lf 2080563215)) (node (lf 11953940565911115726917) (lf 8707601867903835865096) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443580645) (lf 1062968266563715120) (lf 16443580645) (lf 16443580645)) (lf 3195253))) (node (node (node (lf 1543626759) (lf 139649654702126) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 1062934734143586324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843405) (lf 8560036924712169029644) (lf 1843405) (lf 1843405)) (lf 68727329169461)) (node (node (lf 14161191059) (lf 9297870667660967264284) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 127553751547952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 8707691946493453205524) (lf 53332287348821) (lf 53332287348821)) (lf 17249067201)) (node (node (lf 13745439023113) (lf 116560312827956) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 1108016360619688046) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 9076843009546522525732) (lf 14832738461) (lf 14832738461)) (lf 3260741)) (node (node (lf 6510092313) (lf 891797947497889800) (lf 6510092313) (lf 6510092313)) (node (lf 127008023060679) (lf 1044909887320358920) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 9002902921859335503928) (lf 7986798631) (lf 7986798631)) (lf 3383707))) (node (node (node (lf 4899151881) (lf 123158187999296) (lf 4899151881) (lf 4899151881)) (node (lf 1071961176664260774) (lf 1130531059885998102) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632900) (lf 8560262104693537964044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 69826975031351)) (node (node (lf 99516339626131) (lf 94568603549726) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 1062950677531951160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 7305658333195195957270) (lf 123709622509769) (lf 123709622509769)) (lf 3514795)) (node (node (lf 84122774184073) (lf 8265096213702441074752) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 8707493781512778776584) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 8560172046994641551398) (lf 17114587351) (lf 17114587351)) (lf 3375445)) (node (node (lf 127005338427527) (lf 738675560435449868) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745161) (lf 8707745983091911983112) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 9076770969544670511172) (lf 7449976939) (lf 7449976939)) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 100066161770526) (lf 1204357) (lf 1204357)) (node (lf 7046897701) (lf 137998239137806) (lf 7046897701) (lf 7046897701)) (node (lf 8560262138234951729288) (lf 9076842994153359736840) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 9076897071433748742214) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474035109892) (lf 7084252369413516525592) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638464533) (lf 1153059504323035172) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 972855590743572494) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700)) (node (node (lf 47832447000599) (lf 7896017206044386557996) (lf 47832447000599) (lf 47832447000599)) (node (lf 864792845495992472) (lf 1130522267014070342) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 9445480653445977653284) (lf 1827027) (lf 1827027)) (lf 3408159)) (node (node (lf 1269907) (lf 117661971955796) (lf 1269907) (lf 1269907)) (node (lf 70922862534705) (lf 675614714117668872) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990891) (lf 891820483057057840) (lf 1990891) (lf 1990891)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 1409068) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350157) (lf 1130494775867523092) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758931085) (lf 8559964867118130970636) (lf 13758931085) (lf 13758931085)) (lf 1941737)) (node (node (lf 3154370575) (lf 9371810764144247308312) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424759972) (lf 1130534359494672422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 8707538824106122330132) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099733975230)) (node (node (lf 118208171532435) (lf 9371765740242601426990) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 1062977065811017832) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 7305793448880598712356) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 999903581552459926) (lf 698140414741495816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713432342661) (lf 747672308155727880) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1062977062656868400) (lf 15906676933) (lf 15906676933)) (lf 3309943))) (node (node (node (lf 9597689991) (lf 123157382692916) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 1153059503249293332) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 972854491231944716) (lf 5839167571) (lf 5839167571)) (lf 139104664576181)) (node (node (lf 1220629) (lf 7822239228152575868956) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 130852286480432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348761) (lf 9076680871163843870740) (lf 53332287348761) (lf 53332287348761)) (lf 141304224555201)) (node (node (lf 5972893719) (lf 7822284278442500816950) (lf 5972893719) (lf 5972893719)) (node (lf 12953559213) (lf 1153059509691744372) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 882796790993518630) (lf 6510338135) (lf 6510338135)) (lf 3211591)) (node (node (lf 99517413499013) (lf 1044920334828765192) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789254) (lf 1152996279987863560) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257863) (lf 9076897063737167347768) (lf 15638257863) (lf 15638257863)) (lf 3506559))) (node (node (node (lf 83572078723204) (lf 112163608428616) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781505959233624260750) (lf 1130537656955863062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 9003056020057410568204) (lf 119311307530389) (lf 119311307530389)) (lf 140204310192311)) (node (node (lf 117108525703317) (lf 100066161770526) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 1130538758749208632) (lf 1515577) (lf 1515577)) (node (lf 123709622493337) (lf 1107967979624464406) (lf 123709622493337) (lf 123709622493337)) (lf 3244301)) (node (node (lf 119307280507017) (lf 117660629778496) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341879) (lf 9445363544462503018504) (lf 8523341879) (lf 8523341879)) (node (lf 8657838175) (lf 8560262118987189125158) (lf 8657838175) (lf 8657838175)) (lf 3408215)) (node (node (lf 126456052375686) (lf 882790748511567884) (lf 126456052375686) (lf 126456052375686)) (node (lf 14564270279) (lf 9445615746041636225032) (lf 14564270279) (lf 14564270279)) (node (lf 16040943819) (lf 9445777908613570691140) (lf 16040943819) (lf 16040943819)) (lf 86871887822876)))) (node (node (node (node (lf 80273610948740) (lf 117658348077086) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046832137) (lf 891797947900542990) (lf 7046832137) (lf 7046832137)) (node (lf 1679437) (lf 9445795890026731372552) (lf 1679437) (lf 1679437)) (node (lf 17114718439) (lf 9076861052532334362712) (lf 17114718439) (lf 17114718439))) (node (node (lf 112710479093899) (lf 9371648634557661675544) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 1130504672680280102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 7969876223440722624526) (lf 65426915254295) (lf 65426915254295)) (lf 9445872513900345131196)) (node (node (lf 84023517546408279848181778) (lf 105564659515436) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 516147) (lf 1130533262130511942) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 972867685371478052) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 85837127663780156267462668) (lf 9372081013107238862932) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115624304824) (lf 8707538817509052563464) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852597349) (lf 1107993268392067120) (lf 7852597349) (lf 7852597349)) (lf 3309923))) (node (node (node (lf 11074183301) (lf 100067235512366) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 882790749048438804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449698375) (lf 7305649320498383061004) (lf 7449698375) (lf 7449698375)) (lf 7986913395)) (node (node (lf 86871016292486) (lf 116558433779736) (lf 86871016292486) (lf 86871016292486)) (node (lf 9002857885867424645268) (lf 101165472088112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 7969732111551181389844) (lf 135804116066455) (lf 135804116066455)) (lf 70927023841377)) (node (node (lf 6715326495144419672198) (lf 116559910174766) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 1130537662458789992) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 8707755005684329529380) (lf 15101305045) (lf 15101305045)) (lf 3522875)) (node (node (lf 4362330141) (lf 747682759421771784) (lf 4362330141) (lf 4362330141)) (node (lf 1026937276964864197) (lf 8560036922513145774088) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15369543845) (lf 1153052355081388080) (lf 15369543845) (lf 15369543845)) (lf 3375485))) (node (node (node (lf 10134610055) (lf 112162400469046) (lf 10134610055) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 137998776008726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309215443) (lf 7305793435686459179020) (lf 16309215443) (lf 16309215443)) (lf 139104664330421)) (node (node (lf 46732801187861) (lf 7822338307344378200092) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 135250333057072) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287234073) (lf 9076770943156391444500) (lf 53332287234073) (lf 53332287234073)) (lf 3195139)) (node (node (lf 3825410069) (lf 116560447045686) (lf 3825410069) (lf 3825410069)) (node (lf 12685058205) (lf 5534653800828964536328) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 1062940778772693030) (lf 8523604055) (lf 8523604055)) (lf 3342663)) (node (node (lf 125356406571173) (lf 1071941932593037320) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729259987013) (lf 8560117987306438590472) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 8781541999571487998020) (lf 16040911015) (lf 16040911015)) (lf 94568200896536))) (node (node (node (lf 109961364447366) (lf 1671244) (lf 109961364447366) (lf 109961364447366)) (node (lf 4362477613) (lf 1130494776941264932) (lf 4362477613) (lf 4362477613)) (node (lf 134704738771141) (lf 7969669057857863204878) (lf 134704738771141) (lf 134704738771141)) (lf 1144050111280234678)) (node (node (lf 99516339626117) (lf 9298023791147809767454) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543159) (lf 972885282054144068) (lf 4362543159) (lf 4362543159)) (node (lf 1008925627905638552) (lf 9076770944255903072278) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3277077)) (node (node (lf 119309428007061) (lf 139650862661696) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575607) (lf 7231763262812585050120) (lf 12953575607) (lf 12953575607)) (node (lf 15101321433) (lf 8707908129171172032550) (lf 15101321433) (lf 15101321433)) (lf 3178841)) (node (node (lf 2617548809) (lf 972862741059141644) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125705) (lf 8781541966586139164680) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478797) (lf 9445795923012080205892) (lf 68726792478797) (lf 68726792478797)) (lf 100066027552796)))) (node (node (node (node (lf 4630585349) (lf 139648580960286) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 1130531059349127182) (lf 11611234443) (lf 11611234443)) (node (lf 12249052438445024641036) (lf 7231763265011608305676) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203773452463) (lf 9076870070726705397868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835717) (lf 9371720692151699734552) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573461) (lf 1130512369261789222) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511405016791359471638) (lf 8560181040999756775438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 70927023792239)) (node (node (lf 118207768879251) (lf 112161729380396) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 1107994370387132486) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1098968476816900132) (lf 1663131) (lf 1663131)) (lf 3457325)) (node (node (lf 990895282651873428) (lf 9372081019704308629600) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 140750441922744) (lf 6789140484234552836104) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315693605) (lf 1062958370958917680) (lf 7315693605) (lf 7315693605)) (lf 3309929))) (node (node (node (lf 1105927) (lf 116559910174766) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 972862741596012564) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1504262754990112782) (lf 9445471633052583362572) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 16577880275)) (node (node (lf 783713206178758790) (lf 9372080980121890029592) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508519) (lf 108862053597232) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 7231952420594004721684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249067261)) (node (node (lf 7896026205551489900678) (lf 105565196386356) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575901) (lf 1108015258624950299) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 9076770951952484466724) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 6510092319) (lf 828747552714588168) (lf 6510092319) (lf 6510092319)) (node (lf 1026937276964839556) (lf 828737101985349640) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047274567) (lf 9002893914660080746552) (lf 7047274567) (lf 7047274567)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 109964048269376) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 891797948437413910) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 8560181039900245147660) (lf 64327403610181) (lf 64327403610181)) (lf 1103514964915290292)) (node (node (lf 83418980840616371656237060) (lf 138548935098396) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135801968418967) (lf 1130512370469748792) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691792317210304249880) (lf 738672805482364950) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293443)) (node (node (lf 3825410057) (lf 139650191573046) (lf 3825410057) (lf 3825410057)) (node (lf 16980091037) (lf 7231754255613330292744) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 7969822193439333613606) (lf 8523603999) (lf 8523603999)) (lf 3359055)) (node (node (lf 3691372583) (lf 1107970729612066824) (lf 3691372583) (lf 3691372583)) (node (lf 57729259986953) (lf 9445561702846107680776) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 8560262135479863541828) (lf 1908841) (lf 1908841)) (lf 105563317338136))) (node (node (node (lf 11476770955) (lf 138552693194836) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 891802896575283236) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 738668407435853838) (lf 121510330671253) (lf 121510330671253)) (lf 1040507)) (node (node (lf 7822122132367603810436) (lf 116558836432926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639449) (lf 1062957274601717828) (lf 3825639449) (lf 3825639449)) (node (lf 778323) (lf 9076897045045469675542) (lf 778323) (lf 778323)) (lf 3375385)) (node (node (lf 972878684850667668) (lf 117661166649416) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819292335) (lf 9002650693891923230728) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 9445804913718660546598) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359067)) (node (node (lf 7046832167) (lf 1062934733606715404) (lf 7046832167) (lf 7046832167)) (node (lf 13490495625) (lf 8560262102494514708488) (lf 13490495625) (lf 13490495625)) (node (lf 15906726061) (lf 9002983994349209714758) (lf 15906726061) (lf 15906726061)) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p22650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c3a74eef8a8e3bba09fc5d9027d3d363c587698f761da27a5c5991e11032e31d85210196116a773c0c70a4111fe23f8ee69e9312541e24f4785b639b27a2c2d91cd93d0e02d83d09e4b176c7924f418182052408c4f3f82e61eaa258c4b509613bee02f8efa88df11bc2904f3d80be12dc1e74f3b80aa0f3279cc5a108ca192a2fdc2310b3a106c2fd4f1d8b5211e478e472f8f8e1cbc18d4f3786fa1b1c1ce4f358c7219ca799c2b902251ece0ba87ab805601c23a6c74d0f661ddc26d47518b9e0fe41e6448d805601ba244c4890a0e1232379c7510f561bcc0584f318a860672797c32f04c918562c882230c2a09aa3dac37705c60c7c1cb46f98f661be2219c03508650a8e16e8312853b0a8c14e83388e871d0c23087b50ef2137a2fdc5e70bf53cb632083389df7173c1fa8efa886710cc1dd44b189621482795c0451e351e5631e83388e931ed43ca85828dc31b843a44f298b9e0fac2d485e49e4f1a2c4d04f2585b607ba791c01f07553c8600f84c09e3b00e478e4f1f8ba23a8a78ec40107793c6e2e2849307893c660bc80769e2f0e242b581ae85af0e0416b4f15801616cc23b83bc9e2711ec154810289531d5478985e0894b12a425285209e271e1c3cf4f119d7e1e6a260c5a108be0eaa25fc4bf0a1e1302787c0611d113c362728f0b88a212f2784c4610755100e2d9847708053c1e2e2849907893af60b78ebc85d7176402a83ce85d30ba419382ea9e0b00a473f4f03808e069c08a4f018b4e179277fc37d1ca13bf63d586f29df712b41e74ef9801e002c09b4ef7801604e237ec7a30df93bd62068076856f016c1e642b3856e0c7c1594e6d80c239b2779c1250ad212f2778c0ef0a86121a09fc4ab079104ee09f80130275198e17d8662914300cc0ea466391420c0449f465d8cc6162432e4eef802a025c71e4eed864a0c7436086b09dd71efc38fc7a50e3d1c8639f87209dd316dc0ee4ee788e61482772c07d01450c3e31c865a83630c8c18e856503610b5e15a830e85a70b5c16983389c770dfc17147618eb21eec3b0425b84b619fc71d4edf8186040a73fc07d014d19ee34186810da519de33b858d0cf503a60748ede8fa30de473f47378fa20c6c39f87369dc70b2c770c7cb0e571ec43954edf8a86388a76ec2dd097506860c581a09db701f40524ed98322062c0524ed788a6190a3d3c7b50f4d3b5603e80b6843f087c00b4ed38faa1f4c0dc87e69da3093c41c4ecf86f20e5a766c04d07893b2e01c80fe9d93175c2c84ec786461482762c74d0f661baa761c21d04c91dae3d8876a8807100c760c02f07790e561b383949d7f1ecc3a64ebd80a201c2656c1550296057c6564ebb8faa06dc3ef468d8cfa1a3231dc6850c76148275cc6570d3102ae2b583890d6102a6054800d01551cf61c0873c9d6f1a0c2b3866f0d5d3ad6329864d0b213ace1a485f90d2106be0c681ae8d371a0c1be85630d921abc2e983530a761a6c2f481069d63158c34186c91d5f0df435843a18a8a1a6a083c6810d321a6c31c85ad0b210406080800f020d0e7e01685b5054e076a03cc3a1063a0e7a03bc079001601da36cc03907711b5e00486d90dad3ab62f784149d57020421380a69d4f017c7534ea98f8a1e22381c7b10e053a9e25b85d907a13a962d483b69d470b640f7447d88f613da238c47108fa1482750c28506713a7e1f885cf079d3a7601c81028d671a0c3594a258076005a3d4c4510a4103761f58e928003001c00080dc8deb1ed437a46e18dc21ea2511ca251446148274dc5b700760eea730c7870e91037606e8e6109b53a6631c86789d2f12b41f783ca9d2b0fc4749c5cf079922c623088b0810f06440434e9189b6398c1d5477b8f461dea747c5d51d1b17741334e398dca1c4a3b2ce390ec93a2e34181f10bae176c3594e898bba0f32743c5db03dd1c2e29e870a9d0b0d6c0cf4e8381f203a400b4e8181ca03cc00b4e7f843a09aa0cfc543033d39f62ee83d09cd7062c7354e7b8bba07c273cc351073939de3a286ef8f561bba73ac353073939a60c58e688ebf1f1c3af46f78f461bda739c6390cb1398673086f49ce31a0434d4e6f8f6a1d0a736c5dd03dd1db63e3876c8e4b1c943b647078e0e1e2a372c6e50ec91dd63dc878a8ee31e443ba46e38dc61dc272dc18b1cb539ae2a38e6986a20682733c34f1c99399626d8e638e8639863da87789c57151c7154e5b8a92396a356c6830d59397e3a187b50f3939760c68191016d396e1af81a09cb31c9c3d887bc8e4b1f1c3924e57843a099a72ac5850ce9394e1a783969ca30c247164e4f813a0682726c21d0489392e19082668f2719f43c94e49809e01cc00680b68e0f1eec3834e47816a06c2722c44f0939390e13e8e41843a0d5419c473b8f721cea71fc35701da388a71ec1a1033a0d5c08147938a6a1a3a39ec18d024606ba38cc5b3077902f63d98718817702ec00880bc8dd31f441ca86e90e791b5636a87930b0538ee71b86a69c731e943e64e378f9a1c8e3d287229c6b030c00b4e33831a06c2718c451090d1ee63dd87b89c5f1f3c38ac7910e291f163e387c49c5b0d341cb4e2b83160284385c35b03411b9e373870a9c5320bc04588769c4f163c2c3835f0a92388c0cf869d01da197a0cfc18b01de067a712c58f0b1606340d78125024619e2711c18b033d) (q (ReplayFast.packedGroup 6 0x762004c0210011009e0ca87f0804301446d98b45168200846a5802d1f3a372c10a81fb0dad008610581f3040e38746be8f1f1b9500260048c73005200847058055004e38741fc8072804f36cc04680211c160fcc0108f591c15008667e8021194e002463980291c2e009c0238f131af9011e24a8047005236cc2e481ff1c3a02c43a986fd03f6372c03b814302e63e2c66e40b1892a0f141ea8df50b523d8a013cdb308163874013808d83fe35f2013c3d319fa12546538047081638742df83c50e9e39bc02983ff1bea1cfc66e86fb00dd00860048c73005233f470b8db3009e01cc03783d3004235f402483f31c1612542e483c50e9e1d54737879f03f6372c0b98cdd03e602346a58e1d073e10147108d3f1be90086027800918e600a40398021009e1ec470f800918e600a403983d300fa33f470b8b451682012c24a85c3078a1d3c3aa8e6f0f3e023470e84050d4617446fa8d4b03da168c01383a904be105c0538edb06b60902004ce170012329c0588112822b090c115882e8227013c0448db300e600bc0168df51a96090c115882907c20f547cc8e1c8163008470b8cfd07a6012c24a840b1c3a16fc0468f11078902366d982150416372c6a5839f1f023882010c3f31c15002667e8e1700f602341e9822f034a0024058802b004201ba058c0471b6601540298e0b1afa12542e4824f0de60f12010c0ad1b6601ac0b98f6b0356372c1c68d7d070a0dec7684009834a36cc03d8cfd19ba03040a48021008e002436d86fd1dfa044c08a80b105721254125824f1c1639ec6be422f811a33f470b822f00da01ac37d8cdd0182008415d46fb9b662d145a081731b96081c10a81fb1a961b5e70e86a31af90aee035814300f6011c04482bb19ba069c0ca87ef00121eec79886fd103220542638f028d4717442d581ef03da076c72181d88577050c0238db302e6372c0d3821503f61b5c70e8d7d0df6174479981ee845f023467e8e1707e6382c25f8495029e1f9206cc5b703b5023603b8db3015a022467e8e17011a337401581731b960e340d38865102201e435a80d9069e0e5c114c329048903666d98cfd034e0e3440887ad1a9602b459f8b4301b208bc11482bb1ca2075215dc36306f20ddc1be880b101e207c12982bb0e6e1a8a432c1ab035a1c641bd856910be219c26688648f5b02b404481c90456090c06cc8271ece2022046c1431b6601ec67e8047018200847af819501b2352c115808d0dde1b6a06cccfd0182385c1cf8e2108c61eb406c4fa3805e0ffc0394fa18b6e07627cfcd39092a1d327a7c0c100f600847a74f9d80a205b40374f4f9e9e34e27cdc02d03a91d4602a87509f333a547054f4981da0d5c2a38e2299cb220c4428ce3898e21f20f8c2630bae07c23d8c2630f6111d6671849519c911be23a846e9a73012c7a445ed860e0e5a11dc23b0bda34e27cbc37707313e5611185909f271e742f04f918be234e603f822499c334e46704e5f9cbe17827c7c37b07393e3622e84f69cef167403d80230462024473b83a89f1703047814f8988c2052426d4f8787060ce27c2c77b0ea53e0e29d86949f03165c2f04f7f85a204f27bec2a909051d0e3a1873e9ef717541e84f798a6e12127bbc3891eeb15ac71943ab8b420eaa7b9cd17092e34827b8c02f1edf16a41dd4f6d8b9a17927b5c1ab07020e140f44f6986a2388a7b3c37b035534fe01284c099cb126469f4ce399c6124c6724f4b84fe0332789c05300e53ae62e68f349d67151c0ce4d39892a125c69c47198aca06b2240c4810e31393e02a83ca9c8f15ac0d94e3d8826021a713c6d100f11f1e2b28e328f7714f40ce47b18bae07b23d6c6f700110f3e2ee83ce8f4b013c1e647a3831638f23ccc6871c4d1e5e0bb8f128cc70e2c33147918cfa3aca3c7c6811d711a6e34d8eb08f0f151c72746938cfa1a4a0cbc187032d06a60c481a88f0b0e1472346a38cfe1a8a354c67f0d511a9633f86a48d4319fc350468f8cfa1a3a348c67d0d211a9e33f86a68e7f0f847a5470d8e7e1c323aec7910f1d1ce63c8875c8ddb1ce437646df8f0e1b7a3bec7870ef91d563c387548eb71e943ad47278f621c9a399c7bb0e651b763dd86dc8eb31eec3ac47358f8e1cd2394c7c70e511e0e3d187ac8b071e642c147818f2e160a281c7850a051dfe3c185028e6b1dfc28147338f02140a18dc73306351cc639a831a8dbb1cc418d40098dba002236dc6db00111b7e36f80089e63062c7984f658baa0f2277ac1791de93cae1ee8f2a9daf1a1476b4eed8ac63bb21d0c6810741394e1bc8e529d5f1a0c7574e9780be3a5a385c18b0e1503360c780cc8c871a1432146ab8d061aaa357c6830d5d1ac634186b08337062c0cd419d831606720d1c18b034517ce34385f28d331a0434c46978d021a5a34ac6810d2906b60c681ac836706340d941ab831a06aa34ec6810d391e4e1a5879285c301741704f3d8bb23cf278fc05d1e3d3ade1c18eb681571a0c0554e7b80c239ea7b1c42f07753d8622884b88493047400b424384860c841244f5f819e05fa7a5c0251e953d7602a8f5b8baa0f327acc0551d110bae1fb84ab05d50b5e193831d05ad10ce2d784329c870dfc7214f5780a63c9238dc7390e353d5628384b8811f06540474f53827a005405c4f51810a02e2743c00d01710b861708e869e9f) (ReplayFast.packedGroup 6 0xbc21a8323066a09145008a49205a00bc5468a7d08362434128892114e92a36017820b03e620ac20d8afb207e2a62524ca8d041607cc8204a01a05e0c8c19a82450a3e063c0c5850d0322289401b843520762c0c5008a49083608c4821c195119141065568b33207f17440f6503b8a1a147c0c8818f144a10d4817802d06460cd4122903b134607f44f481ed0ba2085c4fd503b83220634118903f0836243449080bf207524864868515065607b42ed86b30c22248281fc9c303fa2a640f685d1207b085c57d502da07a40b44ff503d845608c4545503ba076094c1278aaca077147c28a850d0a36281c81cc251144540de0c8818d017d40d681a81f3041226da81aca7503fa26ca819d033041607fc53a5033950e07cc55250318c562bea817c18f0322005a816c22d13cd40ae40d81b510051e3e2a083590f1d1d36249874d1e3540a615381d6a04f16bc2d68482a04b17bc29050238a86021403e8521064a0682810ce5b00620cf280fc1c5038e1f4a80ec12f0266005a80dc5530cfe061c2958732a033114427184848843149c21046558c0217f42c8464f8c9e19542c84135870215a409a81aea02f16342c2865ea02b0e0409181aaa02715a409281aca02315a409281aea01f0e0409881aaa01b02740d14fff89ca3ffa805c7f9037220427fcc5eb08293fde1af86989fc315247f0433d8a923fda11ac33d04e608d26a1cba71a860814685426d8a923fe2134c26d065209a2804c0ef1e611f0e1ab87c28f23149c7da8790846b086c11a5007889e1cd2802c6c52007186c7fe500188be25f26e0c41b1b813ffe07784849ffb0e1c3584ffb8a7a38fa7fcc0ed1fef0d7c7114ff586be396c21883a09fc714ec7f14ff386f2099a7f8c5db03d508e613882389fdf0d442f64fed86a639c214ac55f06ea199c14a4feb80b207a23b5c76b0f793fa61ba855f0d4d3f9e2b1857e9fcb0df4361839a9f8f0df47e347c381da066a386c3791ca11a4e1a38f6b0c8e1c343e186929fc71b3c7384e2f83c60c42398c63f08b51c761a68fa6852b04443548e2f035108e61a1827b05e6072c14a871d04710c6e2d881d684af077c1b6818906361cc4395872304ad0a3614681969e6714dc799429784f6072c14b46938bf214c43494fe186be39c27efc5310f2139661af819e8e3b1c9c38e4e3b8c8e3962210c41108411dae3b5846a8c07078c71d45ff8c0617fc2c84fdd86d21a922f6c3770bd93f6e1a286470d1d3f663b8849c858f0d741634fd78dca10fa20ec41108393f4e29e8fd29fab158c360857e9fa71c2c7118031012a038400b4e59868a396434742c78a760b1a7e8c5b307753f3e2eb81ea88ab11540664fb783ee3552163c6cb1f6d095e16381a704ad3f362ae80af03513f2e2d881da9f930df41a78fc78d860e727e2c34f1f4d3f0e22884ba85933b841644fc183be0b227dfc56109d215fa7dec411087d3eee07a82b09f73016400b472d8e461cb27dbc6071ce13ed63e0875d0ae938e671c843e9f67159439e47378cfe199c13d87369f6317641e447658ab610443b24faf8c76197a7d6c6110d4d3eae7d5843a9cb3396414c47658d4e1d9421f4fab8eca1aa27d4c0fb1c451cde39b86a89f4f0de41ce4fa586f209aa264c55b0786199c264844f09353e6629e8f689f17199c3524f8184f61cba799c5611e653dae1a1852d0116035c0cb4f638a6e15fa7afc6c91eb30df473c4f3389c215fa3b8c7710f9d3c462ec8f3a8e731ce43e04f03882a1482716c377060638b277ec03703a93b462d581d69d8b14f47344ce78a7a06825c9c05f07952e361bb8307073501266738049009a012c5c6404999ce2ecc0248b9299cf0104021804519cd3a460ae8461004a3a42751c0c5051107c602c81f09d3f00c40534e7b8ac61aba721c05b1eb50eae23283aa8f6301643d84e3586a20e5a710c01d07c63c226bec5b71af9387e01b8b449c3b15a47194e178016076a31ec63d0511382e02e8ea2855700dc2da82ab03b537d601a83b89b6710bc1fd8e9a982b16dc01d83be82330fbc1e640099b660464004862b1c3900260048217182917c62f882249b97030c15281029afb00ec1de44a7894e128c2904d4b87d2329a69fc0571c6933f623c86d899bb16a41fe8ca6890300e42404ca7806a3d8a639c4210eff1d6c3bf47ad8b521eb25a2c5ab16870a940ed40dd80c2037259fc05f1d251bce2e78b3e8db709f417346d78b5210042f241198dae1bcc70e86db02311bae2d585e482331bcc70e80190016002460a8db303fa084c1048d7d1b96352c2e88f1f006e16ac0f78cfd19ba0ae40208147018201a437586f90232123c74f8e0b092a385c20385e4967f0fc415b48658b9e0fd42f246db8db6352c2d583d3001230546d981fd1afa1f962e885e48db7002436d8c148f5b0fac1dd46f380121bcc60a46fb8bba07b2379c2171b651b5e0048c150dae352c36dc2091b651b5e0048c150dae35f40fe8db28daf387c0048c15168a2d046d982171c3a1a8c03080591c1610e4653422f9d8a01a2004c009081208bc00445c39d0e01c21fcc40900ed08be1178f191b9508be6d9822f03f635f215dc5b503b5092e2e88f00845f08bc6a582071b6508be01680530012102403941138a0a12f2058c585079902361aa8e4c80eb047c066404780a205b403a40218b56))) (q (ReplayFast.packedGroup 6 0xf6c57b404383ae2c42013c5af005e0ffc0214019817e40bc015802d004e006410589e714560c8c19a80bf005a08fc0ca8019000a0c8c0c5832b0fe218c413b839d0ff1009e0028627004d075e1ea8b24804f009c05f801903ae397419a832b04d6009c59990370df6287421c8b1083af063c0c89033005a005a08cc18f032200bc00b40bf8032046401389cf017e0cd41d4832b03ae0fdc13581fd0df62a920ebc0190a2a146c1f781fd0426166c5528ae30bba3d140eb40bf8232009c1d4833506562c4450080be8c2b063c0c58037054a05dc07e40bf8232009c1d48b330322063421c80bf14390f1e1fd83c68b3707f41098aa51e4a2b8a08cc0050c4e04620f6c9c707ae270a08cc019042e04641258018823304641e98019066a063c1958191144a07b44e183d7138e0fdc13581ff0df626da260c08b10410fde19a832b0322063405f8e8d056d0f1e23b83b68233006410b83c70232272c1f78870878f0ea44eb89c7087239744d343a98c4e001208cc019031e064408c81ed13862894125c20b136507b610b80188233046400c41d3808a0f1208cc217023104de0c7818b006e03fa08cc2150b32268c4df8023041607fc4d989b702321cfc26089ab0556276a08ccf2513be16f472f4019804e2b1c00c8ab7023208644dd4119804e2b1c00c8ab7031e064400b802d041e29e200cd02f003204642628027158e145428d81ed15223c9456b813714aa12f40e983d307b60f3c55f41d3892e074c4dd806d10e1074e0e9818f0322084453c8a25006e2aec5188e211cc63e2209bc4c5031e145428d818d05b205047a284b88033009c563818f031a006409b82d9152207b4817422f831e062c286851b01fe3df407e4019a05e04640138ac700322a440f6c1f9040a29e401689ba8033006455f85dd098a145428d8f2503af12f41e84147842229e200cc01914aa2b1c2df83db1a72012c3a787571cde1bb40a389bb02a201a20a3c02f00562aec39f8a308233009c5638ac3205e046455f8147137600bc55d83d70399051e00c821104320f7c102804514f22adc54880371e4a28c456b8147028605c452a822f1e0d051e0228019031a27a452a8f07028e08ba08ccac3004e2b1c0eb81191375075e8178ac3004e2b1c01683f714f207e47448a908233081454885dd0231074e2cc859b157600ec53c41cd881221c2048c5af07f6010e21683ba804f18bc002c335064609148178027159627ac0028abb007600bc53c89bb008608440fb8ac71522023e2d484010fc9010e01789bb007228c4561815b007629e4119818b0a2a146c108820d03ee010c5638ab715223c9478f85d115ae12f452a81ef092e232c44e892301ae0c144874043805e26ec01d8a790072143428d83b1090e08440fb8ac704962a42002c02713d62b2c817801906460cd4122851f0a1a146c1d1859d083610d40e6823314f200b401b89bb14620014561848507c6056c710846111661d2c4bc86ed00d201140218041157e2a4452a8e7d078e04ac0f74005806e28c401689bb074600640c5850d0a36023c04883a90e8a1d2c37786ed03ae16d4569848b08ca251446b80d1000902461e983e507b20244563408f805a26ec0e9808f07ca0f645638865157d023e01b8a31005a26ec00c83a90e8a1d2c37786ed03da00160348005011d07b601b8a31005a05544dd41cd8a1a147c1d18435004e27ac565841b06460cd4122891e81233a4c55f4027a05e0c8c19a8245012227fc0e689d3005a40b40158a470316009a0e6c09106460cd412281cd042e2cba0e6c209151616ac28f8335065607f41098aa915ce17440f68b030b2217cc3d88614812340bc1918335048a147c2868921142a39844648091005e10d40e68a49151a102c1058afa839b1434017802b0a3e10d47308231039a106c73b8a3f12263d6c51d41cd805e2a341059030812340bc4908a151cc2024420d859f1519024650a8921205e0c8c19a82451cc223244728f5b138e272c1188019032206344898a8d138600e44d581cd0e2e1bbc04880b7134d024603d80909227147c28683a307aa10d448d48e5a05e248450a8e610a3e143448983a3083610d44724913951a270c1fe820b139d23968178921142a0c8c19a82451cc208c441548c9942a0c8c19a8245205e248473082310a3e143451b83a3083610d40c688e503162324191832b037206dc48e89130afa0e7251bc323066a09148178921142a28dc73082310316270c01c80271355167e105862b139d07362cf81c90462073481a820b0526175c4e78f0113b528de7308231031600bc015903b004e28da81dc50d0a3e00bc21a8a498462292273bc18b208539864d1802d13ce082c7304a15942a248410b8e618c5627ea50ac921205e0c8c19a82451cee285473082171cba2872730c2171cc22bec01d8ef984122a1a730c3d91cc1285650a82171621285628f850d0baa0f341e983e9086a3be472e82311492285277cce61207939de31589209cc3106c73b4b038662146c7928b028f431e8473083a8960740a43214a8d951a00ec01789b2951b270c0168a7c9493106c4154921866a0cac4908a019cba09aa4f4c2d91df12486500892113d226cc81a821703da174454349e99242280481a8209041607b42e889ce9243280449089e7041607cc4fd903f13d12486286851f205e) (q (ReplayFast.packedGroup 6 0x3212472cc9103fa322245acb7316ea07fc5be48b196e607cc5b8488f98fe32140fb8b74911b0434432c10f11dd1d2e0c7819108611c5e0da81bd10011bb61ef83e515e51b8600583cc8c4707140df888c8b4b06e4447451f82b622c2069c51f0fb6034c3fa451f81ae03543e944318066005a125c00b1cb9051e1f48063885a3a6a00fc0050c5e007c30a806308620064030862f003e018c21880190c2a01640a38217143a2c4421c86271665051e317801f0c2a018c218801900b22afc50684390c4e2b3a031c063028e2b1a031c2171df1007e317801f00c626ec4e7824b086300cc2184331a06a2a4453c81f713750cae198832b139d146e3708f3886630cc455281f7150d0cc6102821114e90cae4db81f9136508be58883d915f504de095817e80d3059c037401f803e0cd4195818d00d208bc027805304ca04dc52c8ab714222a540d3824f101504de117801f06620cac034805305c6013c1918397026e146c0c681a710220bdc407451b940e07ec50644318b6208f40ec422f803200a4817406980a200640148068826f29440fd8a5480d310c476c401f845e007c09b806d031606440348018826f04dc039422f803e05b40bc806b009e014c02a822f0e2e21c2117c5150a3612ec19a832b066216943118f6d04de0bb4117851f140e2a7421c8aac8a3f147c50b8b1f16322c3412a82c5092e24aa28fc32b0a2a1acc28f850d0a3606343768b4714460b1424c81a711d91bb621c8a1b144e1254162892b0c222562117ca030dda297a00fc01f045e013c029805500a2294452a8a0314be07fc53286230ddb10e4535422f80320526014806e803f007c005813780520062051cebb0fa5023e0c6818b1da501a676c86090145007e01381090a2a143428d807700de0f4c204840b07e600fc0278053097608bc2428069011e16c40ec823d026e2bec5218b11003e2c9209bc5c103fe28344f58ac3157e3d3c518408f8a3614342428515021212ec04781370292007c54181f91649052658881f914fd04de53e81f915f5023e52181f9145501a628d850d090a145408484bb15422a7454c8a2d003f125423081491169001604780051516007c4e9840b165e082c565401f800a2a2c1048aca800b007c00580330009007e00f82ab011e0f4c4328b2f080e2ca41f88b150816274c022801f148e056c4728aff08c2146c28684850b560c8c3a68b410c7219643198e70803f023c4328b2f0816274c1f88b15008a239457f801f080e2ca41e98b3d1e421d2c3768137148e056c0344137811e101c59483f1162a102c4e983d311ca2bfc59e8f210e823afc7958b410e8e1dec22f851b0a1a120c70f813715ce050c10084db15521254485486591ca023c0c7850d0a36064443289d30812243c241891b026e248603580169237023c43289d308122ca44728aff07e62c542df859907a6063c0c88a47004a3c243a08ebf1a7229a40288016921f023c43289d307e62c542048b2911ca2bfc2cc83d3073e2b9c1558a471d22080c249849515522d04485c2e114d1239604783ff13a60ff45978865842e2b2a047c90f0016219457f8871011e2aa44728a2100b6013c58a89d307be2cbc48d892091cb023c554887110ca2bfc487800b066a0c8c1958331015a2394534805100be274c58a83df07ba2cbc5948cdd1e3a3c545238b3d12362a2c12382b505262b2c132824f205a242a48dccdd066a0c8c1228fa091cb23944e98109011e2aa44328aff03160cac198818d123601dc4ff81a70fde0654523817315ce0b8c48fc2bd101d23960478aa903fa2b2a047c87110ca2bfc487806100a62c544e983df07ba2cbc0478b2890cb21c448f89d307ca0f641f18b2f162a2ca4432890f00162394554892183ee2a2a432c5ab10c9247e487805300aa2aa458a83d707aa2cbc5948ef5159607ec573490f921e00121e3c5b3078d243e4878b2f12362bfc817802913a624761f28870923700d42178ed8921f243c4e98e95162a006466e8aff12270f64438490f800a2436014807291cb063c0c88061002d23261528486913b13cc27483c8902f40b41198a788fcb20640da88008fb322143abc8890e8b1aec4344717804e015403b817900851bbe7148802817f06340c580bf0dde1fbc0df88008ddf07140db8818817f06340c580be8c2b18545488217154918560fe8205158d166e20d890c80c7006400583350646018c4d380590c2a1bbc122859b13751bbe31786158032018c4d380590b3f26dc4dd81ff139d166e010903480c7006403189c700be26bc4dd8061136e093c19580ad066a09942cd43f7885a0912031c59f0032018c02e89af07ee272c4d189bb066a0c8c0c5832b031a069c3f7827104ea06544048811135608fc30a83968b3f0064031805d135e0fdc4e580ad134626ec19a832303160cac0c686ef04d6069c3f7859f032a26cc4d58615072e26fc1c688108df707b44e746ef8032018c02e89af0b3706340d3880a80c70fdc4e583c1015a26ec00c8335065626dc1328063049e268c0c5818d0fe6202c0ca81b5135605ac3ec43f7815a268c4dd801900160cd40c5832b07ee01744db8265049e1fcc81a81ff03f606544e789bf168a26aa1fbc4c50782145428d818d135e0ea625d81a7092a205a0ebc631073902fe8058866808702fc02183d707c22c3205fcaf315f6) (ReplayFast.packedGroup 6 0x40a441c4d7384a6093c6b94da984aa36a281dc58d0b0a196281bc80b04ea204281acc4f0466345a7e0c36b1f81262629485270a4a2622819d033037a071c40850338faa06fc3ef4a6b856218e4280c50114d540c626784d3131d40b613a8277104128ae0088a2aa05309c441350238026002c082500d8ab204440d44fff98a60654662425984e2086c12c4ff784f63e3a77ec8a11dfa066a32dc5b50cb51bb62a186ec9fcb150c0d04ae786a22b9a083c35f020d0b7e04d80eb0335032616f80c89cc700347314fe382da06ba7d4c00d001602da770cee915e51cee016806e8c83159c358463f8c7e1482064c0c905131904144411786de199c08b8ee11f811ba62a380eb1f510e56374897886830d041788a110e760e527edc1111dc53f56094804f030529962b48a649347150c1ad809b13453f4e2b48f0a9f73004c0814fb784aa356214cc33b05313eb601b823e9f5302740ce4fa1806a39fa52fc51114bd3e3e10d83430db91ece20487b29f17003400a81029eff0d7c7c7466f86a23e3a165c015002602e215dc2f5059504c63378f0c8237181c15d8696822f155c09840078236001c08b4f7d821e3b8a7bac37b1ee30d3c1ce4f4f8b9e1642173c31f05cd3ce631c90170ce917c61bd891a84c309842f847b582461ed2771c36f0cce3b8c4bc4f258d8e2a82790c23f0b623be278ac2411e1300cc783c5ab03b53be601681da9de3174451d4eef8b0a196a06cc03b01b13bae1bc83989dd3003c009806e85770914120803305753b961f984ba9db31afc5504a2586f2246a30ec61d14492b8e7638ae3014d3b4e135826700b23b52763c0110016029a75dc3590cae150434e4e9f870a2ccc05a8051035507660ec802d05593a461a68ece9d1b277434589d49c7b088404b8e3c9d17163c2c5867883b30ab428081d88d533bac11b41318cce1aa2096c131025a005a2ebc5d700ba0992744c03100660aca2ebc26b04ca175c0f747a98a7e1ea273ec34d1e6d39de1c48a829cc7002c05c45f1810617c22f4ce631335041e2a48fe1020e17a40554a8b8a8e0d5c5454e63933a1ae44b84a4983460d5c0c585471e921e1c4878a49143939862ab866712f2132c227810f1fb1140615685b50561119e3ac8769083e14042334e5d8a8a181434e4e4786f638ca722c5d90ce939061bd8e50844b089419c4b9b97622e6c1078bb69c43146428584849623172c58846038c0634647db8bc68c07388410282111a01049e0938602820f242c05585d3020d38a65e78d5903ee348a710cb9d03f22eba648c3bf182a00d411f4c8586f60e6a043c511012a021a5dec213042e07f46b04b479c1628ec0d54b4584fa0b8a5a0c1af00ae38ca59ec35501ee026c0cd4b3380de0524015819a965f1edc594c7c512f12c7e58c89c1042a274258cc9bd157208645644b1595722a4c10089bc962317343594b0d805201c2050c54301412c0e6b18bbd041a343a57fc1df05f22ec2579c05102790b3639582cc95cf0df41cd46ad9f9e3fc43564ae3801e04f253ec56b14f92b5e02981ee95a71a142c84acf870a186c30f8a469597132c7224a598ad60e2452c4ac787a61782561c12502fd2afe07a82b28c3f0e1c30f82671577176c51343a18c0a0e8255bc60f0cca289a2adc55b1f592ab601a848481bf013c02b817c81b705c40d7400381be000c06d4aa98a0e145c21a4aa581ea09fc54c4aa18c3602aa124c12104912a7602780729533047422a4a9580a201ca548c4e508a23bc2546c18f04fe390252ac0b514a92a2e07b900c839307241564a87839e3b6a541ce3300fa28b253fc56b0e79152e2a5852094fb0ce47198a75810628b2535c659056129a607380f7002d299680e81ae94bf104c5164a599d1601647ba4a558166005a321c2810c85146e28d83aa855f0abc1588a51806e0762501c54706ae280c3c38e230f0a243c524c0e7002d291e1338a3b04d5290e7118e9f034100860198020947f00cc7724a3b80b207ba51bc1a11c4600c473f4a318b12161433c4247848e0ad2516c1af1c66015c05c4a2b802a04f231fc63f0b210896041822485370a6c19c4a278ad60e243594a258c3e16424d3c543134d288e38f823483470d5c50140a186aa03ec05081a2848f0cbc1234a2181da0d5c0d14a1d86ae388a4dfc9b3137d26de2a289b68a3f0f8c28f4a1b8316408a3a1c3e10e85243e0068eee91cb153c48745bb8b762392376c4511ffd07b637681ec804b00947844a1781923dfa4bcc36f12f102fe2b680be942b16d48144a118a5e3f6a506c3531fc9281e1f18f20875700941d54a038a863ea2500c53b1fa927fe0258f0693d30dec3e3478783161e1a3c2c18d0f090a7e1a8819e847b16c411e40c5853e03124f3c03b1f41276e1a98fe293af15247fb49d3880a3dc21e7c061079d271e01d8ee8937f15ac055890b0e7a174c33c49b78d0210b42128ec71ce126ce1bd9010935f1594277857e88673a6c219823e9357068481080a6934f388c0d0807d1d05268e07c81a292f3155c7c549598ac60e0c357494586b63f4a491c6c71d5d246e3668e74921f131c722490b8ad60e243574503882214b428148ed82460e04171463d84ce09ac03e8fb8862f182412242cf8712391a11ec033047a0772166c2cf062e0b32062c0c50c7923962ca85e0916b22d44728217040a)))) (q (q (ReplayFast.packedGroup 6 0xe5c33d4f5d871e1a7c4bb4dcb806e372a78cc6850d063c62722c6850d0639127a7c3d707553c662ec84ab0ce53c4e2cc83e51e453af601d8337064a3af232dc6850d020a9c32d4621858a24b22eac687066e0cb434185d51c8609943104ebd9b6602441224d4b8b6e3af46a589fc9d7b0cdc1928089028e09124f2c6870d0a3d3a00dc01b003a27926b9c3df07ca2bd2638cb2707be27324afc2bf12bd31b658583d913c5257e340868312a2257435c895e95a71a1c5694c6593c22c841ec8b0898a726e454f83d91535312e62589cd161e0f6457c4c4b989627141ee8af498970f541f189c8989312ec33b4c4595c20f6c56f4c4390d206dc4014c3fa016206443381b7100112b62568b92987b30f41eb83db15f130f658783e115e930be56f804d152d2e960b38ede93f7161433949f38d0e1a142db859093df16fc2e08a9e93db2c4c57e83d913a121ce2cc8597160d110e6be8443182921be1a98d7290531124223862d0c4e18ac054886f10e631c46368c5116ca3d7462f89ed13de30ec11688290152314461d89f3040e314a4f9c9f3005e316c1ea8f1918cd27ce4f98f13188d27ce0f98c5093df30946288447089200b474d8c5b10e20f5463385771d7a06b46178393034e204478c8e2693db18ac4398447015211244378b6513da02a41508c4718a207cc61d487390de111c05486270c5a112443989ef13e62d9c5b789fb16c20f5c1ed8b5f16c63a6c2bc83c716b23df45b549fb9e1e27de0ff8b5a93df27bc2248447015221bc439862713e631247ae89fb1d3627dc0ff8c3093f727ec1eb81ff188527ee0ff8c4493ef08b441749ef88923d7422380a910de21cc313862d13f227dc1058c3d13de30fa4fbc9fb07ae27da50ac22d187127ee4fc820b186d27e60298ba493ef3c4c016802f041630d2439c447089221cc5ae49f3889221c24f6c05303e2098c05d8fb30b8521ce4388f5d189a27ac4f683d707b6312c627802f0aee15e403983b9002211b4756852090df111c054862b142a21bc6288205188121be10b8449088e18b4313862b015221bc4398c6d18e227be1c98fdc90e70f7c7dd486f888e02a431586270c5a112443788730baa3d6c1e480110016158475689ef13fa27ec4f98c6707c6319462d49f38af2129a4f7c3e507ce27dc2bc84e1077227cc4f784a693ef158462c89f913ee31961dc83bb08fe318e2d9879290e7317c63183e718b921be50a8447015218ac3138449105221bc63285f910e6276c13b885e98cb31b4624c1ff1891285622380a90c56189c31684491e1e2852631cc6118ca111c224857907263f741f28c571d360f1c61b8f7d18c53f76414886f10be17e44ed88729f7731b463883d907ba316c63383c71d3615e46378c3b1efb1a54345822d106128567be8c7118da314462f8209042630ec6298e9b142a316c63783d90d163e0c4394f7d842e3134766c3df10e138c635d8fdc96070d440cd47a189261714334464b8aca0dec0d744db9f3e12542c084db0c961e9c3bc44b5896a3ec22fdcb03040207d45d6441b8b923b32011c41b00461e842fd4e178ac23f0a6d4c53f090529961bd8a649ae71b3c34c47938a6e138471847758a6a15d43ba87929aa709ec7be4ca584fa0c147dd4c8f870a15ac7bb8c87835e047452a4c858a56200a302c6050d7e1a525dac3530d9a0e825d1c5cf07911dae50886470ed5243e1ba81a883d307ac0f485851c2d1ed618387b4868f062c487433f867e0d1a1b6c36d20192a661a88c84935f039454c455b86e6156a497c537135d1cde1b7873692530dbc494436797462ed21b2c36906ce0d9449749199232321c6528251191d24666b98da91aa50d1e1a3891880eb038c03a4bff9fbe209a5f8c5dd0b21091e12383b897c737445f18bf117fd230e461848aa093005400780a69bbf031c07f4a8786aa090454382448d3b152434e4b1f840a2a4a58ccb1f163124661a589188e2f15b438b4b1f963e084c10b8ae49a9b29a47114bb1976235326e8cdd11bbe0f646fc4bf187ae2fc26e8c3df07ca3742744ce891cfd1f7e3ef84d310c501d622c8074a08f149c2928874a08b152472d807d1355410e2a98790a08316a41de503f8cce25ba454c8a9114e133c4b248a989a6131c45448d78a56149c29288d6848f00ec12347178e2e1f547c3c1c30fdd1c5e38b8ed783721f4a5dec3590c9e1a725dbc35701ee00d40cd4bb59a2e354c0fb8bc497632ef45da81ff042a2ec25dacbbd176e07ec5eb4ba39dae2ed40f98ba29daf08240fe8d0691873a6c159407584fe01d244cc1b9037e234a3fdc1c5118919461938ed6855f1944157462390be07143fd45a58c46169431188990386230a311c1c70c4516960de85a48b5f16bc1db4d61864e0c7415a4d2b80aa2e960168072854300b454e429b85420a6a5cdc68304fa3e1a106c20d0432080c5cd420d974a34ac0fa820d173534ae6b081f717ad2e966958d0904022e9280fd01f207e07e41088bb4a07f2e8c1028d06a03f34ec5ff81f71add362680f87f903861f7a123c355006a00e412348b9a06222e426388b69aab0cbc19082b49a9b36246a68d5504322eba6c4cd89178e080c5df4d89840a08046c4503d8b1a116a816c5ab1ed92d1602b80591689402e80581c5037e1fba415c83d04e620aa814d02d205133962b68ce4a053) (q (ReplayFast.packedGroup 6 0x3e3479144fd83ae16147058fba83a70b941c784fb0cb611242e280230036142c28c848b09fa2cdc52283ab0e823afc4ff81d314ce123c0b884f689fb196c2e2859907b21e74737801b042e13f41d58ad489fb085c51944fb8036196c0118afd10e617142f0879b1d7e27fc52e8171081227140e9848f0892142c28c84fb091613da27dc1d70b0a382c1028a9a87b3006c2f043a79cbe0eaa1ccc01b0b0a16c4705839913ba081455843998b3218dc2f0879d1cde1e9c78983a70c9217dc4ea438f803621c218bc21715890b9601182e5164e2b8410a8ac480c716d403142e580462c640e6c01b0399089e56e8215157907ee0168af90b32171400d850b0a320e7c2418b2b0bc21e743cd8e6f1d7e3d3c4ff8a4114c60a945d241d7806e2d0a0a3cae904322752058c70302c9026628c850b0906144c1e0866509722af4562809315a9008e01185ab0bc62b4a031c6850d020aac031402380460264319862f00ca1bac2e885cd0162051c5668b1515b20c5c32d8ad4828f17342e881fd04262aac5598a97062e196c55840b1956a07f456d4099804616ac3158ad10d0e1a140fe85910ba22aba011c62f0132008c4ea40998b560f0434383370d0a0c94289832d06661464016840b1e0e18ac150807700e601444fc826f0b2218cc2e684c305da1c6c1cc81fb15262b6455c895f15b5024e22f8493131d018e7108658804727142ce85ab00361a1c342862b0c6626f44ec8023134a3c2403189e10b9a1642031c9e3138a142c34086830a321a7c0318e1f054e122c4d689dd1d1a11944cb406393c626f4192832d0d0627041cc81d680370c94196833307a602c40a3801b0b56018c74d8f6d18ca024c3158633044e31b42e88c530132276431789d5062e277432d82e513820e644af43178d3e0c5a04cc14707a6018c74d8093003602c43198c6d0b5618ac7b68c6507b22c1434f8099160e18bc18b8b0081330f4c0318e9b0126196c04c43178d021a0c793422787a61bac00d4093803616ac3438685012617442c84093828e0f4c0318e9b016227240498c5280c7006c1138cdd00c5089e00d85ab028e02c41e98325065a3db4632862b044e2c6c56083170c660e7218bc683062e18cc59143178d3e0e4c4364227888e051c00d80b1189618cc636832d064a0e741e985ab0c563db4632850b0b06089c7158e3f1df9089e289832d0d0630fc06d809913b226f47ae89c083af0e3c436409987b22af41098adc812707f456040638a3a142c03189e70c5e10d2031c337064a0c5a00dc063028e02c41e989ed13a22c4c4f380d91d3635f41ee82270516105c22e8c711b6611e44fe8a45003606540aa809300061bdc3784063828e02c41e983250a260cb419981d713ce036474d8d7d085e028403180f501320f7c1f38b0f08ee13bc15880db061230fa04cc0f503ae0c943418333139226944d683db139a11dc2728ca5056219dc0b889e1136212640ca88da80c702c40a381d713ce0f4c74d80d91afa028421780630d02026427d89c9134a0f6c4e6847708f215f44d689e3032a3a3446f44fb8d020f7c1f38b1713ea2c3c23b84790afa2c7451e8b23032a0554345889483af35cc4e483d7138902662c181d71c5617040a380b107a60cdc1928609048a00cc21780991896299427d41d78b061474289832d0a16279c27e81d7086a28fc71985c18e2e1f943f341d7864a0cb40eb44fd828e02c44f38c4b07a60c942858e231dfa03ec27e4583864a144c196850b03a2388c71581a10f0e025c77e80e7002e2d0481987e710ce06ec40c41d19b121f9c43381c11001051e05883d3005a051c0e88f0701b2160c5898c3d00ee014c54f817904062b7a2c1c1d101b200b4783814700a60f4c03b85830b822bf22c1c3d707aa2b2459381790b0507461e981d100ed170654d81ff1579099675e89e683a30cb40a3804f00a2014c0588687066e1a1419981d114322a7c53085c1162616ac2c882651582173412782ed0c422c822e0c1470162014c54f820315be05e42e041d1828e014c0e883db07ae24ac1778203064a0ccc5518a9b02ea2322495c325066617040bc817515ba232620182b08b8302c41e9850b0a3230f46228d7d073e23220e8c147065a013c289805100a602c419b851904ca07442e085cd0b96130c38d81fb15a210e450741fb865a0ccc17681fb14da10e450241fb9256282c0fd8a12925726a454b8ab3155e12641608253125526a621c81fb15d51c6e19685130366142c70f817906122874319857f187d1706196833704ca144c0d98a1f1592299c2c18309034e40da2c1caa703f62b920e8c32d066e051c027805304ca1a1c34285910b5607445648e512051051e01683d300e502c61e980b11a56051a058c0b11fba160c57e8fdd1a96279a2c1c0b107a6085c10285831e1e2a6a2c1c5b70e922a4a0a3c0b1138a0f4c4f385b7066e0c940a383e5994e0912058cbf107ca02c43a483d31a5626e40ff89bc81632fc41f083e507a616d42d885850b320adc058803f00be018402a89b1137227344ea89dd135217042ea89d90bce09542c18f1913c1160e31b82c50b061c6c0f04bf19fba2fc44e883d31a553f762d589e497e30f8c1e98b271d2e2fc47368fbb954e3df60fe8ac897e33c6419683331e1e0bb23a4c6870d0a2fc22fbc5f70e9119ee192832d0afa) (ReplayFast.packedGroup 6 0x1d240e689d08127272404c8b128003008c4f38337064a054c02280930046036402482ab13e60a2c00d845d071e0ff452289d10002074c59c40458126008c06c8049054e0aac4f9801b146a02844e0804502b62b947ee85cd0ba20ff404c8aef185e35f422e874c8143024c01180d900920a9c4f985b90076006c1ff80771a5601cc6be814315be014422e8f9f14b5011601180d900920a9c2db89c1008a2b7c3a480a0808b0124155802301b20a9c51a89c10126056c2db801b0d0e1a14022818115de3cac3a6875508ba1e7c60a8205085a2a5c0a38ec90b762baa0c0c0490046036415389f30bb602861028a968127024c22381d68127012401180d9012619144f3801b03ae02840c041d78092018c01180d9054e2b8474d83ff07fa273410c8b2683031a0434183ad11aa26044c289830aa61adc3ba40938046036402482a705561a14192868106661402024c02313ce018c04985b703ae142c28c8487182a10bc216804882a7305421783f68127008c1c783fd07fe2c62031c2650045012619b83250489008e01180630092024c0a98b1281273f744e4840b0c5609bc58d404980c60124011801b0d0e1a140498af5162616742d581811c3e196c51e8b1d07561d042c885b90b96173458d8b210bce18dc36a418180462b7c01182131581026656f85d104022a7a049c0631fba2b240328b1903fa089c55340638302018a034c05100d1018e2ef80230126018c56f82151581018e0318b188127024c03189bd044e0262049c0490b2a008c00d89c9012639bc3ce85e10b7a27bc7ab8b208303008c0c081fb044e085c58f41fb80ca07ea137c02d0c1e006c19b832d13f22a7454f8a1904de095441d42278a2614642ee8e6d00c23d1416d83cd07a20fbc25e41fb8bbe2c62049c02315ea006c2858519073e2c741d58a3d03f605cc1fc84828093008c00d809315ea2c5c2d88ac10c5e2c4c11389c9005a076c145821515be0e7c1528b1d009228f2113c62f1626060610b8ac081273f740498b310b621d245648aa703fa054e03189d0817b3c3c2ea4093817a1d242d88f0f07e6024a05ec0991526081403189bc813307fc10b89b900c70fcc69540498b320eac28d8e6f0b023e4a011c049098a008c1e0801b0d0a1a04031840f01322bf44e88045017a16d41558e21148a198428f815b08c20a9c0c0874d15ca2ce410082e1154d02f6011809915fa018c02484c50782103c00d850b0a32120c8008b368133018c04c89c5042e2af204cc0230092131403186850d022c6404c85b505560a9c71086608133012426285190a16120c01180630782103c00d900113ba085c56a409393aa085c56640638092131403180928003057424980010e99024e02484c50046006c192850b06661464241809315fa2cdc22f809915ca02f4533815305622914148884c82a701440b3873a817b2b9422f85a1098a0f041928513065a1464084849502a612ec26d82fb072e259204cc5a1003607ec52280250e8e1dec1138a67092a3e22049c049098a14642858483005a006c2df887301262c1c04c8d3914de3e7404980bc8133006c3a78e6f004a292c0fd80bc8127012426285190a16120c1e0851301260c5c084849509760264024801b0b7e0e9c54b8a9b08be0b9218bc093062e10261d38a97042a2a4a1d3c20303fe2ae21ccca530406296a18bc22714a607fc52b4227805a3e72049c0490b7e131428c850b0906006c11380931a721d4c3c1831708be118c5848a390c6e1e8415c82c115ae2b742c281d6862f125428983c1098a146425c898e8127144c1e08049098a14642858483044e12e401680931f3a29c424980998d0226644c7864708be118c4a482a51471024e02484c50a32142c24182270126085404c40938a260f04262851909722bbc0498adc8133026456c422780923d5c2df801b0732089c22f831687330b847ab8a5b042a295a18bc14f1f3d0b960a98f9e8093012417241e1886e1cd20e9c5db039b080455340bd95da085456a404983a6008c32d8049166e2d2c1ec8ab103fe2b52024c31703a601240118b39039a278410b8ad880930c5c32d802300360f640248aa7017a29140bb83f91efa274205ecafd07b22a9c02685c90a161a0c28c80cf08ca0eac2458741017a3afc1cc841b0ba6123c59a867705720784308899480930f6432d801b0b7e21cc0248a9b08120e9c517440980920f640bb83f91372085c54943d98d0a1a0c2ed82db0ce9012632d88730b7e006c02481ff14662af472f8f4e87331a1434186730cea123c16d841b154d0126011801b03ae0a940bb85930b0a0c4416e82db07f201247dd89d0809316fc34186850ce6123c1e0804909520f1218bc02307822c9c2df8b2707320f6418b89cc87b32be400d850b0a3200b41cf848316560f645208f3f054a05cc7dc43d98b320e9a1cccaf9164e166400d850b0a32103c1cf8483165607ec1d38a4083f700b415281731dd2040a0e9c02307820b941c781d3164e07ec20741d3871e0b942e280230036196c20484fb03a627444ee85990bc21e743cd8e6f1d7e3d3c4ff89ad1362075c0bb8dcb08ba0e620e9c2e5071e13ec22485c50046006c0e981d702ee164c27e83d90f3a1e6c7378ebf1e4627fc22e8dcb042e295a27ec1d70b2605dc33283c10036144c28c84fd0986299c4ff874f1cde))) (q (ReplayFast.packedGroup 6 0x19da36bc3bb077a10ae215842508da1482098c5670261051e1ee814685eb0bd46a94131825604c2351c0010d45177635f85dc803f022400f4069805601a2204c4e10811172e1c385ca8a2b14dc28a402786b2009a2d3c5a7061d10a62af890e87bf10a41ef45ab8b563be236acf4914051ace5158ae28d5f155c39b42478b5e091a353c3571a990a6e000829a841b0bbc10646a18ace168c357468786ee246a129ca832011093e1298ca9049e35fa33dc387067119860f9820b1af50a66178827b0531196e22d8f028cb313a45614649976607e45f9450d8d6e25e216dc50d05b518f62b190048c0b151430246218aa61a9a2fbc6c113ad09363db87c50e5e093435342958c2202bc14a42538c1e118c1298251191517ce6208b5d03ee30ca2f5c1571701178e0848ee28577199c15d45e1831215742f0447588ea338469945e1882231ca15dc27b057517762fe85dd0d6214142888e71064217ca2eec31d065239c428485f28bab19b42c945cb8c361aca00fc01f0bea205a2e4c14717c109ae52a826a8b8b189431e40a58022002c05245c384fa0c1415845bb870a1f1a2dcc3850b0516de2d38e728b430d4429e8ce70b42388a2d8ce331682269a2d1c66d0cd616422d0c64b0a3627a22cec5630d920df435745958aca1e122c9c5670d55160e2b287c71a7e06ba2c0c53d1fcd147603689208a3701f40188d3e89b738cc18e81a088cb14ec2b2835f1c46339c81087c7035e01f469f441b80b60f2a204c5611ec10f7e2f58081082901261e6858b0829011e74a800b0f59009601280490cf6011a1d4c44f066f14bc3b54333805e0ee20ffc7b70f8a156a023c8710092011c0ff83a900020ccc19b83a99e1e311219bc3db00023c3c1078a808667083c54241ff808e0124204404d8a261a0c28c8e451891011e023804c817b174456b404d809200045448ae5040e2b22024c04703fe012458983df13a20134027807702f22c9c43883d51f462bf2026ca1f16260f7c4e88513065a1464026816d02f23f8c53383a9164d01361ef807713a101260ff804707be274402480bd166a0cdc1968ac91e1e099c02688428093144c28c82b70bb2393c19984bd02f20122199c16d0093012419943df959200041048a88866701542e141ff87be0ccc000820b03fe29da199c3df06660004105821713690f7e20d8a9307be26f4199c33302da01da199c46500ee05e4199887088cb014c7d143df90e20f7c7878ac0883707e41ec4333866630f21ecc00114f50136129804d14150cce28985191eae12f41e7404d8a3a144c2858519049e40e2024c337065a390c13385dd0f49011e319802580022a3c1998b2308ca2cec0248a4f008e2c2c2d18583165a0f5401287411d7e0f6455a804d08363c6c247859516a10f6628d83331646119459d8583165a01245278001151e011c58585a307aa00943a08ebf07b2278c23085190a16121478f85811eae29cc26d897a87b3000454781f71e562ad41ec8b508b070004547858313c6082456d458388ca2cec28d804700920ccc0008a8f0a1614640bc8adb03e62ad42e885811e02122c27c404788ca2cec0008a8f008e1b5c2e8859c808f0ccc59184651676146c2d48f6d16a217140248a4f00022a3c3438685165a124c2c185930ea6164437e85d1156a07dc02689e3005e011c53982c51e81160e59683331646000454785830b3b2ad40f98ada8b2b1a1434185cd0ce5160628985190b01164e20d83c5156a012c78f8a728b033c7c1ec84c288cb0004547820b15b50cce0008a8f06662cec0fc8592866701245278001151e0c9428583330a32173c7808b4f056a0a4c2c08b0b091611944a345818d0e1a142c045939e1e2ad228dcaf10002146c54745838d0e1a141ed83d516762c2c2e885818b52164228fc02b00a2059c038404980022a3c0248af10a37081c56d404995b60004547820903e6278c0248ab48a2b114427084828a0332b45c281451721126e454849a89fb1d2c00c44fb801e3bda24dc96712da132c45543198702048c18286da83c3155c33f844f0a4a15d43c487c50eda1a94350849b0632078226dc49916a112a62b186aa87070e0c35844378ad610da231cc931f6e36da21bc6c31d5d0fe635b8fde87ef285c19c42e785ce17b21f2c3071c4d0356297844f01aa1daa1d6c3071ca50eae1938e50862f0d3418b422f9a9207fc68741ed83da08bc37d43a7821a31da1d0c37d0d8639d21cfc30307350e662a4835f1fc20e8430389aa871f1b343038fec862f0c0c7cb42fb87124042172c30900f10b8e2a98e3085c33aa42ba42db8a2a15fa031c0631b350aae2b084ba84df0dec70e42659b3e34541198c4c844f0de476142158aca084e29e857e84030e1480841fb8a0a388a0ebc3791c95074e1a78f36839b08ac63441819ba20f741f383e31ba5054e2b38520828f0f541ed8be481430f845f9409987121b1c049c34d0739000e0ca81570005018e6d5849919d901260298f3e808b0d447d340278cae3292011c7070ae9006e29d886e8003006c00085df0046036402482a71631006e000802301b2012415380630076006c289832d06660ffc15089f91a5601cc6be80511f860b8c1cc81b312fe255408888fa8003008c2db89e7066e0c9400083ff004e0f92000c0450046036402482a713e616dc00080931fba) (q (ReplayFast.packedGroup 6 0x221a2c8c4e30b46164430b85928d47253c4a683a51295073e2b39002811b08741aa808d04822a1c31a80a5039e1a8a2d9c275108d091e1db85b3048d017e22884b900be3c2a4e2c545177915462a88411087927066be82428f5f04942b487af1de526e60198eda909b0ec420740d381a61ffc3f180d1109919ee341821d0cf526b62a88fbc8bdf17bc4d1c085082924fe49f89750c8e25a24bdc625144d259e30888429253218c4358a111091181e30386ec8227141c08948b7910e1d164288a1110f919ae43e88870c8e2142303cfd115210efe2c285cd077e103a269c87d09a61fa22dac36906e624a2081c9a71d0e040a08fc129023d0e1e04a89a2843f0ca45a0821e825f15a41c28e33035e04bc52a41db903603f60dc880280eb19ac0dc880301fa1e7c03a835b01fa076c35a8fc50c0e1d141c3886c83b716d41c7888700ea0d6c07e8387111201d42da870d06b6067c07e887d1036076c3db8a1110a1076e1d6835b0e1a0de416f821d0f8a3fa43078a470b0a076c769823e8cdb06fc434466b81fa206a1c3c21d0ace0e1c30d85cb0cd619b44bd411f823e005a03ac0750b6a0e3c0e9883591121adc44347d9920e1adc482407581fa01d43cfc81b01d706f43f440758b6a0d6c14f80eb00ea210c2da879f1f92222407e881b1c560eac43b479f8b6a0a7c43e88430b6a074c44488510f33221c0ff8a1087570dc4057876480eb38fc13680ed061201d43e185070a0a025400b812902f6015426183ab14d5183610f83388c0f03f412645b581fa13ae434824d837e206a07ec569135a0d6c07e8385043a38cc0d780b3203a026c7d6819a81fb26b4126856906f606bc097826f136603f427589668a17191c45b40fd86f62d041ad80b91506003407e8b0289d715a41bd81af025e2d040c68b3d043e2a0c7348b030a160a72126c24d064f21a4186c1c70fd10ab613a8834849b26b480981251c5604d42b6824d061a116407687c301be13ac225424da0220c9c8098125135a0d6c1568135135a0bec2b6901106c60ca43cf8569049a16d4369424d8ada1f64306885b049a2222156c45901da1f0c06f817b055a13ac150424d8cba154c33f8869108621f44288887067609ec1a0864714222d3412645b59c560d6c0c686070a92396c34e8799048202542da84151f5d18360c685491cb63f844eb83df0c1a3eba4d6c9ad136b21a44d8c1c5100526b64d989ab900626a60e187e8934f004c00581028733025c3658398934b05ac38c4465870a1192351c6a304d1268e04d80169333154437e4087870a08741ad82df03f622c452a8249010e38ca0fdc11d01c207ea166c2cd0f95263e0528ed4930b0ed42444981863a2a0a4bfc6b5008925ee2ff8ed31c990b7e1ad82de92db1b1c8014781843a18b43188a47048216140ed46df8dbe1e024b3c37b1c6903ae075809b160525963428ea08b7314f42dc495f876212224a4c31315fd251e6fa86d90f7524ae1ab877c8f0f295471e422784f63f02074c3510a8603a44d18e2301fa29547178226825b39ac3c380e9012e04b445846c387121a040c68353086e1b0c4df82611e5a242a490c385190e16ea3bec53d19ce388c01883810efa01f43e347398e721082218c5ff08611d963088764871f15241c7490f8d8e19ba358c6d100890b3e2ec82ce8ca7159c22885410d021a547388653063a0c8c35090250d61184e2d983b68bbb1ad41ce43d18a823ad434a42cf87a23a9c02d82ce89c7184c2ee44bd944e11442b582cf09c612f228dc37b0ad2146c13741b38ad240740d9409d812e027400b479f833e0c7480841338a8604cc80e8e830f3d1aae16786ab00b6021452a80b881bf01f40be80df0052005a2eac6170ba9138e26184e31c85146e28d81ae91ab15443c848c986fa1b1c73c445988b204bc0738f4a91630e1452a81aa91573a0c79848a986a20dec2d848959e9a15d23c6c6e30f1a15d2439cf171cb60cf428d8f7690df10b41e38694907718447d5453b8a761b3c2bf46c18d823fd240cc6cb0f1d1bde2b086f6902f3a0400b83b50909200601285208fcf0f241e5858500160eea3f2c3bb0a29160636285808bfb1b141e48fb10bf91f5680981251e1a11443d7c4bb0bb20ada2dcc35b0e160254711809b0b711eb629d86cb0afd17f630b84a88bef1b1429e818b0ac61a0c2fb8fe11cb6405c2d685fd0c4e0f7c31f84a88f4f161c20a47a5805e015403847a1809200341dd46eb8dd60ee23cfc3b120311e563688f708eff13b42bf441f8efe107a3c1c6c90afd1aae2b48fc28bd317a43c186bd0d551e0e2f489750d6e25da218c21d063e0a0c12084311c991df62b2812d035d10b621685ae8c131824733477586be411207ec01701fa040c04a8fe48ed709ec71d47558efa1eba3a9c029009e3b6c4a28b0c8e9f05c416e83108e9b1e5434c474b8a0a06ba3a4c1a70fa91d0645881fd041231f212dc37304b51cee23784f88e6f350c39b8d7703ee302a39bc21103f22ee238dc3590cbd17ee2fd8d631a5a07dc5ef47079aea35040fb8c088e072dbc1198c168dfb14a47da8a108df7159431e8a2c8def114427084bc806f279c01b84888d571aec44544819f9e3fc435543eb87d612020fdc1fb035d1bc61f482b68dd7002c1e544278102109c756447b867a17dc23d8a008d3b0d7c34e46db860e) (ReplayFast.packedGroup 6 0x184405786dd0586097222ac6cd05c909862ab826084b338dc12c436f8686086c1b7428389ca114422285a281cb0a0c072845487a31afc271890b0156174c1e843a1889e0e82305c6c31eed10d64e3831b0869180630589c485db3cbc17645a38f5e404a1b7c6110d5d073e27186bf039e0dbc35085a30c9a19422eac6bf0baa190a1cac6010cbd0da61b483948cf709ec1788fda8cdf0e4c33746638cc636d2337c3911b15198e1c68dcc8ca71c3c1b640e381c603c400b41cf89ca11440e7401b80620b1c00d90490f2e389a20ec43f0ec210722f4c45109c214dc2b287850b7602cc0978e83155a22aa0cec63d033915ce2b988ba8b9317e42e48fde84b7086c139855f04b5172651187be88531554803425b8c2202bc12d42c3858610a22d2c6d11ee9121e29b848685ef0bdc45244af86420884521419d8d8a02ac4858389031a158c341853d042a11245418f171eee067425785ef0e7515ce35c88bc8adf09f415a44d797c606042e444d38cc622b223ec18b06b619ea21bcfd70ee50fde3968258874325e408788e0873f1ca415d407f80fe21da168c34d073d09be3818bac80ff071c03f41d18d6a3d6203fc1d105a209bc03f86b512161994055860f0ad6063434181ff038615bc2b98f771e2e02b42f7810912de26b43b186e311ca1274226852111a6150c4b4426f921e09ba168c1d113fa23244fb42858786252a130c10f0cce2b2a0e8c07f0d6a074413082851efe1d5a142c1ff00fe074435a826113ae15b40de8573067a27fc23e8e7906ee04ec33b87df1201098603f81d113fa070c2f888d283a31ad42b685e903a219bc142885e83a306f43ec407f838e01fa074c56b071229d47bb407f80fe15b416883a104c203a443981d081d30e840ff82d104c2220c267854f01d1098603f890f07ee133c0ff807f04c2070c26943f783fe01fc2b581c307ee236c454903087ef01fc0ff82610386243c26b88dc87430e841fb85a51cb602240ff81bd11e6133c2a7807f0d7e3f842fa85270eb215d21fbc1ff037a0b441d088f3099e153c47143a183fe01fc32984cf11920e840de81c3113e231a130c56b07122d0478b8f77031a1a0c1a98437141a09841fb42d190d2074c03f42b18b16291a03fc1c700fd04e61978321056103a648b879112e901fe434888904de03a40de838f1cb615241a88a4300fe41247638775067a1a040ff8883031615b436689d708fa04e41bd8f6715320ce41688a2a82731b3426781390d0e219467c40e981d207fc44184cf0aa6149c44d857491c3199c7ec40e9917e154c0ff8883099e149c2ba87890f8a25e407488b79c5a216a074c78b0f720dec71a88e101d222da470c7890f8a232e2ad884291371e2c3dc88871fbe20ba446c2e112f1217e0e188e08fc340fc4a847df920e2234477866719ed194e0de890083c3199c0f044d791aa232a269c8cd11aa237a193c7c51262156c4bb41ff826621da0e7c541204e194a099c1330d6a07fc0e78327117a04cc19384d30d7622b2269c327026607fc51286b5039e26e2193c1330d6a07fc0e7875702661ad40ff81cf0f3e19bc0e18a25113504ce3f4813303fe071c19388688267071c3cf81ff025e00341c28569035e01d4137902109a61f8426b87df0266217a269c8a909a620bc50588d51115282e2a98791110d088e2f7822308291d663c58759084128165ff886a94071fbc04588089403079c13442238446099a0f1c00103c527fe48386bb11e9238e47b879111c5230635a871c864f159c4b641ff864e07fc46489aa917f06f440d425986d6096244fc1d311aa23020ffc1ff10ed09660ef825883ff07fc421489b900e1adc40241ff864e07fc44bc5f10f3d09be0e1880283ff0c9c03a889f03fe09bc056889b13720dec73c889691370c9c0ff826f015a227c0e1837b1cf227fc14288e083ff07fc45e81ff113607fc4dc83aa83ff06f448381bd0fb201d40ff489f8fd20c9c44f86b500ea22fc2b488a91c8e134c500888b11aa20ca500c0ad0df522fe0de8075120e06f435a81ff920a06f447381ff1fbd227e35a8075064e2804501826f015a225e37d889f117e225c7ef85f901161ce2501ced71135280635a81c313fa09bc05689ff8df623824fec1bd1f0d223e10d8f808f4b0dcc33f8ff6853b3e4414e47658d8e3ada3a9c88b1fbe20ca3a0c29d1c69130626087f28df70dcc3b246d58ea63c122c8c3890df5132e3a0888e86df1afc2c840d58996035215dc36f05751a5e1f687a48543102c1504655809e05220f0c4c703c10aee08782ba84d70e14135464f83161b52321c6bf09c60d644fe864f0a0e1a5c30086550b46190a4fec3590c9e1a624fcc2e10ab527de0de88f48fc31f840e3886110d621b482188268fc31fac3f687d720861f820f1c21d03c5211e42380af103d27d64f9881a93db0dbc4f649f3815e210a4f6c373106d1836144860c88673a6c2198240937322ec35b88bc88c707ac7e785d10c69093e1278462850b1adc14244fd93da12fa142c1c311bd078e0f1828509fa0ce2218c21d069e26e2142c28503ca10c20a9c68302a527be2c48e5493db115c33a49e3805e00ac24249dd80a201547e149d99e1e3c4417449b99cce26e41204015802a003c16581b293a33c5412249cd9ab236c40fc8d2293932cfc25c494d93ee2d9230bc8690d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x9e0cd80270df600de6c481a305160974819856d0c9e079c0d98a8b0a9a15ac00980b5201e220c4588109006e126c047886d10aa0e84431408f915e228c0f088a6806f071c3f181330fd9009e145802706ae09b40d180ed1c7e1f0c2828037011e02641c290110e7a38cc64783ab146200cc73982e505020ad201bc0271c7e14147a487c3034609b40cd828b011e02641c290110e9638cc73f8f05176e00cc01b80db19ca15b4369844b0e0e02fe7a28f1f081d00de013826d03460a2c04780991e921f0c71f8505070a38cc73f80331e0a066c39e856d0da63b1c354903b03de17ea013c19b0516402c04c83852022220c013861b1eee323c53f8a270166003c07882e5017e131426686230a3a061401b8ce4817f0a2c80580991eee29fc1c290111542323c30d8a2705ca15ac7128a311e2e3a9c078800f01663b6434180bf0ada033406d8fe3024e038c01bc037059d038e39880e2824f049c4f383af1eda407a093c633088a0aca071c4150a950336145900b01323ddc53f83852022323c17280f1019a186c5138a310ad60e145678281064207641578b111761033630d8a2714623b6409c40278516066c8058099070a4044013873d04fa405418c8305024e048c28780b311da038c0f2825f04c60332013c19b0ada009c36982d10516402c04c83852022220c33b82cd02f61334311844501521bbc63a417b833609fa013c28b0336402c04c856d06b209ac1828123004e05ea135c19b04d609fe145900b01320e14808827f110509ae145900b01320e148088883098a339426680f5154a195c3c78ebb0c46122431289e707623554135427f83360b442a7888d10aa07143fb417b870a40440d580b3016a038c0bf817b09ea076413f851c8567028431140cd819a05ec79a826b005a0aca168c807038a21b2166c73b038a144a0e4c2cd12f1066e14582d104ba0c0c1a681c90ad63ddc78b8785016626ac248864f14d2066c71686b283930c0c14582d104ba0de41a6856d08b2068c2488e9f144a3a4445c84f703921fa403f8a490a8e02d41a48f69168e0a941b3445985a226aa181c79f05a3390404740eb90b60784444408f903606fc4348e7d0cda03ac07e81a5011e1e7a0e4c37906061164168408f851615b42b3808f10863d24184834d03923fbc14a885a839306e40e4887a8acf0c2422c807889fb044437340eb81d606fc0de84fd04da22b227ec89901d7115407544d7806a3f4222cce910da50b3e2b58a31059e11645888f6d1d32257a22cc883109a407c153c4cd10e100de1538036830b02cc05a8184882f187c33c41399ce604e456743ab8ad6172a1a3ca311ed908be2c285870c01079e2a383470d4d051e4e68147045d06067d2826903ce3e520a3c661139902865f184d70302051c050439b9d1e3d0a1b9c3850bae06aa1a4c619140101be029806e855f28c4157867885030cbc140861d04cd0b961318abb147509e627e84ba83670e1422c8a8b14aa38f40d9425d81321e7a099c6e70fb9023e44185c91086023c14e841702663bfc12e8835069a105c09983091dfe06e403a825d075607261b88189100e20cc07687c3043602240e4425d8372105c099826d1005072644587530cfa0d242fc81c8811f1724421829d011e21dc17281b9176a3d2477f834d00ea201c3f88805069209742f687f6811f0a740ff85c9069a210c04c856d00ea2ed40de85c11cd6023c3eb87eb0a8e0d2471182790fda1adc12e8e2d0fb90a7604c881a84b30dcc12c862084f30d34341837d0d8e159c757829d073508de2a989f883931edc3df872f0e3e09e40e482368b93172404c85d5037e24022eac96f0b9319b404c87230b921aec35e85d5120d17263918741108602640e28715118a07fc47e807506ae03b40cd80890b92239a38ac9050e2a1fea391c09911e91c5613681fe84bb06242ad87c90f9a1f3c391871504b91af647a86bd12091d0604c90331e92402a172c6b505c90616071818481330264421438b8b1a3bba04cc09910a106861e1894281d30b3c7bd8a268133068404c80e907123942074c38b10d102660748099034103a60d0856b071206346c48f771e2e2d04074835714920b2c5cd81ff027906860d0838b1c8221a239dc66506321f82289c66711a106861c589a910d206843f44491892207fa0d0c34d06f606342b6807f1112200c0d18e2b1492151c7b481a1092222e427b8b411106144c39686770c221cec28d8e188e773e443a0472d86f60c0c5a2900e8a37199c42d44918a8e3da428d81a08877104480d849108751ca631380aa8717210c1c58850820f041c4d8438b87160c3413689b08df701fc3f4438b8716185c4d88729061a3d243e18e3f05be025428282491cee06b405688770df62222394c38b0c2e0c347a487c301121ca2139c27310591ca6443882f0b9221da373c66712f21dc447246a99e923a243e14535838e1f6a146c5350cfa0d0c04586a91fbe1edc3e0872f0dce0a32387c3711f991c0e29f88168dbb25340fe8217188d1aa62fc808b0d523f7a361c5a7061e16b431a431b86363b4431a4435914210d2357c20518f919363268ba91a8a081468646a1863e0332343cbd902aa331a328c3610671193632681f904222eea326cd7903ee3032321c0390775138e6008e11040a35c2161c0c31d9509761ba867f0436) (q (ReplayFast.packedGroup 6 0x2d4731802714fe1b1c48589b3146207742b5892314b218ac0a34015813a0e242b58023016a094c05a80df013a0e242b586830046063401380c91eee049409884510976005473184bd00b61aac14480b902a6020c2a0865081930274064802706c202d406582cb14fe0e24341818d02f6049a064c09d00461afc39483d0816b027417d809d0ad6172c06580b5004602cc74080e7004e037c06480eb016a03a40598aa10ad6172c319884d0492005c4d780e5050e0cbc20b40eb94fe323c518802f061e1222073ced90139032e7bb809c8193032406540df8046032407840cb8ada112a064c09d01923c5c08e856b07122d040118683031a032c06f84530d8e26fa065c09d0192008c29f83890ad61a0c0c680cb14be2a0c290845308da26fc3188aa88197027479280c9804602742b5838901ce03240658f7681cf40240758a8281af25ec48540c981e60274073802701ae0d840648f1682f73a2c144822481930e24341818d019229f2079c09d01ce009c06b836100460e2434180f31e2e06340918121019228c419c830f04423a044c2824881e7009c04e888301ae039c642854f004613147bb8575016602d43c48e810eda3c5c332853f0212048c124849d14620ed4226830f0915039e093809c81af027478b809d01ae008c0918e8b14623b6429f83890ad61a0c0c68a5f0c7e174c35f80aa81af035c04e40df8a7e1484209870281af1afc485409d81ae008c04e88830ad20494786866509ca114425d83c11112154c80980ad202208041b186a50f9a1b9422086110aa220f206bc023013a0a0c44140cb89ca114422287ae813b039c04e80230196067c18f89af063a03bc804829f1cb2035c0bd80df0212048c079885b04f60bc477140df81be06aa0bdc023013a03c62b680f0822f06bc13d82f10bc503ce4308a05165e2152073c09d0196008c80480891cb220cc43d875311161efc2fc875b01cd027601180cb033e0c7c4d79009063a150c14f8e590dd203ac04b809d14be09240d5804f00b215b43698027205210d471440cb905e032c40189b506f6222448d88770116221c1fc85f90e7103c6278844a8197008c4da888906f614fc24780f112f2216c091873d01ca143c2ad80cb108503c6642854f0f9e1d742ba8445054d032e45880cb0f6a03cc1da85db1e6a122a071c54f0875036e1798116819b133411b408f8676038a011c02301b60bec441854f10e605ec4c4808f01e2261c06687c10eba33942ba40f190e6264a066cfdf1249023e01180db02f629fc17d80cd11063c5c0848f77015a21cc48784c70a9e0264292808f033603c443c885710560d020cdc8451042235441e40cd81b63c5c08482fb1106131c2a78525019a0eaa0bdcf17023a0e242b582fb0d0606342a380eb14be14843988127921618b451340db90fa222406d80990266008c09387752026220c80a80db1112131c2a985250aea1e243e2897913f224b206dc1270402220c06d84c702f606164cc888682f7009c411884b11aa214a06dc0230402220c22784c7024e22242a98525112a036a093c127004603ac04c8139911204ce3cc8842824f008c0758889024e220c4d98135026620e441388550c220962099c0231112049c441813520261ba472d809704920cf4070809d02721314099413980b60d7c01384bf1e723972099c0231112049c441833d01c2396c04e901300b615a437480970492033c1af85530a4a15d429287890f161f143b482e30cca130c226846b0c8a3972093c0eb098e154c29289f9108503ae37480eb023a1e1c12440eb870a22c40d780e103f6143c35040e7884221ea06dc385067a15248108e5b06be033c0708a4308d6088432289d70b8a1a7206bc02710a1032e18382e68047032c0118a7f01ae20b4073809901b6061c0e2887510b220fc431821b06d6182c146887e81cf035c01180db038a3c9443140db8ffe035e0118f1702123ddc05682fb0196235c06d80991006071406b88830a9e131c2278337011e182c078887881b7008c78b81091eee02b417d80cb11ae200c0e288831e4a023e2a780f110c1008e43e88030196235c01180e7004e036c04780ea81b7032c46b880301b6008e07381c5004e0b44413884910c2154c0118f6a81e3131c20885750f121d7c3b6843f156e2392071c2f106d1032e43e880301c60bec441854f1e2e04740848a7f1eee15ac0e28187004e131c22780cb01e225b436380991cc6242c06b81050cca0cdc526849d10622174422876f04f60dac7c740f1909221ac06b833681c7200c071887d01cf07140c38027098e220c09a89b3040221541688827109220e43d287c90ab5038e43e8803004e038c07380eb9366220c227885101ae0cdc44340e7838a061c01382d11252209c424833f10d619fc3db80d7066e113c4418135040221542da888f1071038e0e28bb510d1036e4d980eb11050336332878d11c9032e1c48f170ad61a0c0c685451db2181452f80ca811f0d4c2f6405d898e0ea201bc4c70df9009e013852b0a4a149c047805d006e03340d187e3037a2052066c0270a561494293808f00ba00dc38b405d80fe22440d188b2806f009c01b81a3190900de04780270ae214942948523190a0d5c711803710fe079c145825d01ce2a2c458805d0e5a06cc579856d045e13dc5288366811f009c2918e3f1909) (ReplayFast.packedGroup 6 0x264421409f802a210204cc33d06a21b345c68e5b1fc20e3c2fa80cf01120a2c04c80eb101102661a886cd171a0cf472d8fe10bea033c044838f01e20a544124087802a2642041c015110901d63658ff480bb113c29685e0804f017403a80831342009c3678ff481070d447e3808680eb25d400a805d06be01d44b9839919cd01d600a86c112e1017602e8075010e268203ac0750d6a01747f08e5b04760d44340818b067a2e344eb80c506720df414580bb108e3f8472d8351067a2e344eb823d053e405c03c81eb02e6132a02ec97505160174079886c80eb00541458555017601d41a8829f0106021c4cf8909131a265c42386d103121044296844f14522e34399865312c1021e7af803681070d4405d828b091e062c3408e5b067a408407086cd071e275c7f08b8d03aa3b1c11d80c502820ce41be8847190631ec041811103cd020e0e5891080ff072c419407592ea02ec72d8e59011201743658fe10bea03cc47c896b12c6211c227852d1452178202ec01510cd00de00a899a804f267400ac015061a009a00ac027038a200c041801500ba021c01b405d804e071440180cb0106232c041801500ea3a146728e2b208e220c2a782e0806f0934013c0271352020c00a807f10d20d3c1d6870d1f8a0de401b8609013e1e0201bc0cb0106005403f821d10d20eb402e8373004e01d44418037069614ac0c984310bea1a443db87c50a1a216a03fc083002a01d4441803700fe0d3c2f6805d01320dec1cb82ef019627b4421885b03be143433381c880ff009c041801500ea220c295819301920b4441c807f088a0334311407f8106009c064819305a2005403a88830a9e14ac071886080bb039c0134037804e26a40138083002a21a40738f750d9a221a013c803006e046c04180e910d21fa403f8e2b004e21443f4807f0a8e3da406781bd010622fc07e888300ba032c17a812d10b503a601b811b10d21fa43cf80fd1106133c06588430a52020c11b40379006020c00a8e85006e046c03a88830a9e14a467185750f121f14041801500ea220c06480e90a1a222201bc11b11a6020c00a8e8501da021c4318075110603244368811031213f401b885481db020c00a8e8500ea220c2a78529019221b44318839098e27e201bc083002a01d44418e8510c6113c2638e2b10c20d6c2a785290cfa00dc2ba88490f121e2c07687c30e6a1ee42e180890c8a119c20c868c8237054c46f8153010606145da86cd00fe1f4c00a8455023506164698153910e020c434838f176a005437d412d903621f41a8812c828f08741bf89651cae07940f185ff048103f64d9815281972224064c0fd0106009c34181470712032404c8a8d01963ddc52a8b3d1369051e06584ea81fb03240658083028e03f40c280150a6a03240658848830b032404c8e2b010e1bea0a3c7f5038a212207ec0c9019621240df880c806f153c04180368193051c06480cb10e613aa064c0cb0192071c43440c98196020c07e88870a520d140c281b906b638ac0ff9033110615ac1c4854f0b6203220dcc0cb03b9061607e808300ea051c1ad819f19ca061443e4147819626d206bc0d7048903f604180150fd1032e46480cb10061b1c4d480831eea0052065c7170106074c00a40838196020c3ab40cb8196070c40d40cb819606940419033037209b40d280832015032e30b808381fa032c04188c10539032e07e80cb010623ac512809881fb06e44608147019609b407e40cb906a07440e187170386020c77f80ca8387020c35a8aa1013106e642880838372020c3ab41b9810606e444b8834837306e41a886b5171a011404188351fc20cf472d838f0bea033c04480f1105d06e604181b90ead046e7b88329023506e60e18803037217c440d41fb8e4a13220e1c0831069048e28d8888820f06341ad8b4105be07ec30640838d6a020c055860f121619945508107121e074c78b8803108620bc0e187e90246216c1fb82208107206c0dc81bd020e074c1be86b5105e1fa44018ae7008a0c1c42180bb13e61ab442d81df1412020a083c8690c2e1ad4083824c84430bcc113421b8cfe19f44d04201801a0ee2041c3430105079e0e588e882f705ec4bb41ab87962e4c02d81aa83c309240d641dd83ba224a064c8b90a1603220eec1c51159038e30889f90ab61f243e686e501c5076e2da893306d6254a0ecc3a30909073678780a0839309ec16440db84f6036a0d9c6670391066e297876a82f7123c3f041058ad204120a9c3510921051e145825c80ff050c03f411b86ba046a098c3fb10dd049e2ec83be820b13943ea40f388f617da05ac6850e9902761fd86d6802b02740dc80b5002a0a7c4014015802a20ba072c3211f49005643e80b501ca049c0798027002a214408283430c8e206c0c48a110f7a1c9c3db867d0262210c10d83710e5e09ec42d8765027104c61a183511d9e3fbc177829710b5049e0798883098e153c01388870dfa2142082c88701e702d401380e510a2396c3668353067a2e347f085f50112033c02280f1908608e442d40eb901a202c11c880e81d33fbc42d40e78372206a072c01503b5037e06f90350462285206fcd3d039a369a065c80d03721fd2064cfb50d1d02d605a88688107086c1388082816b06fc04ec0151035020e13d82f304ad008e082818f1dcd005604e80151eee))) (q (ReplayFast.packedGroup 6 0x7460da87e8839b0dfc17641cb8fca145401c87928393022c41641c7838221a20e2ccd502aa2fea0e1cf550afd047e230811e837f06fc5be8c8903ee32020dfc1bf16e607e45b841bf84221aba0dec1bd1ada07dc69a41bd8422081468241b9870612020cfc57d027e12a20cdc3550add064615a827d0625063e665815517bd062623c82c2830b32ec0ca8c4682f7124c24a8cfa81c70c040714177827e3d94254415d815e38e438741478cde198a08cc5630f0503662b084e90a7501ee03d86de80b316bc4e040438a6e1dfa00cc501195a17aa00bc0170646054c0c5818d0b81005e0a38307002e0cd41bc80d904ce291c02c8e6d205e174400c8035008621c206cc017028e0de4191839d060e07c47218871061218a4021811901b1010e021817903d9054e3688fa681b30cac06c81ec8233013c08c414786f20c8c1cb401786460de41cb8309031e064428e824b002e01640a3401f803e27aa0a3c3311e0e18542cf41418b42020a09cc67717b904ce343815f02ae2e22096c4051d81049e0ae80148243164c1e4411f87c2399439f4015802a1d0a08ec0151315046e00a84d8822f005426e4111802a137a083c015127103f66e481f91abd03ce2be840e81e321a40dd881a81df029448640ed8a7a38fc04b40eb8aca1f1c50d858281c70be442a40e1863a08a206bc53d1439032e01388832026038c808409780c2009c44180830a7a025c80980cb2021025e041853d004e220c274809701d2111c06b845113c6181a06bc083004e220c27485610a7a15fc318844701d2038403089470cba221c3358871105e21f443b83a50bf237ca04bc083004e220c27485610a7a15fc03080d701d2025c22386330c5a28dc05d831d0642099c78789470143028443840d78106111c0418027110613a42b0853d0afe18cc0708083004e220c27485610a7a15fc35a80e9012e251c362862d01ae21c40e6826881d3112404140e1804e220c041856109d21eb204bc0ef1522402427286ed09ae1ba40be8eb3012e047a05ac42f1be901861ad80271106062c04184e90ac214f44a2819f1c560b7c2bf8e2302521ad406780e1043a018402d804f1faa12fc25d82ef0a32115c1698ea308fa09e42c285cd024e324405086cb01d101860708083004e220c2b0853d09d215fc4a281290c7a18b41a480b504d2018413c40e992aa25044c1819b12f90386066835b0106067c01388830ac214f4274857f0d6a160406bc851027221f2066c2c7010501d600a895a804f009c02ecffb0105009e0138850808b15944904027804e01d435a804500ea035c06d808300ea1ad406b80cd0892009c2328e59067a396c4eb8fe11fea033c04486450bea21a4444805d11de23fc47d81fb0531017633f887d00ba21da066c027010601d406b86b5019a036e44380eb10d1035e041863d004d03361bf853d03160d7c72c89d71fc216b432f8965043a3fd4257407580ea009c064c6b1010501d604180270c7a01d443480c910b6222440d8565070a045a064c0270c7a032203ac0831f66206c2ac81890106009c1bf8075110e18f410d853d019a03bc2778e852012111c417808910ee3f7c29885f908221edc3df87350eb611340ec8422819b009c041837f00ea221c2ac81890c7a086c43e8745089e14bc3db87350822111c43b40b583160d6c3858095028d01d629e818b06be396416380750d9612bc05a89d7072a3f82064c85b0cf62222062c015124d023e00a8902804f020c7fd802710a100de00a884e804f00dc0478083004e036c0778936806f032401b808f010614f40138fb30aca026406d80e90189032e18e8447146d032622e808f010614f401385a11f66159401b868905160d6c4a282df0192388c008812103c2016402d80cb018a1ae449e40c594221edc49e8b291259023e06680e1018a009c01b808301323ecc06b80db01de09cc04740d78d6a24bc06b40cd81c2009c01b808301320332075c6b9111103862478027006e020c04c8fb30b420314344828b0cee05ec07080db01de197449f896b129e24545a4836e81c3009c04185a1006e0264062853d0aca036c07080e98d6a08540b5844701cf1c640d780e3863a28da070ca11064e1eda06dc53d0aca1eec4c08e22818b009c01b8083013214f42d08fb30aca1a24145835b128a3a1416f8e23002204840f0805900b6031406540d78d722652047c957011e2652066c68911121ae409940cb891e19dc32e893f02f6360467f8e0f092a386c2798177050a0af46e740c99e2e047409083890ad61a0c1ad82df020e087c1c380d681333c5c7bb85810b2205ac03e87ba806f009c04185650a7a221c1af833d00ea0b1c3d68a371349009e40d8099006e009c44488430d720324742825b105d032601380370132031644486b90d1204cc43e40999036020c01386890516123c2c0844909de02ec2fe865d10fa27cc43886470786328201bc81b004e21a414f80831ebe0d443688b8d091e19dc14586890cba048c01b8881107e0a5442c40378176191c4f98caa804f210c44380830a7a009c145818b01e601d436582c71cb2396c4eb8fe101120f7c2d685f50cbe18ec2a6888910ee21f4417867f089e08d4390881b0312140a013c02710d2026449d802710d202641a880370da22e3406288f10c22036a062c3510da22e3414a895c8133) (q (ReplayFast.packedGroup 6 0x2c21c8215016e2dd200ecbc304e2363c66e8c4d0c5e090c11480c5088e096c3dd86ee800f00fc5ce80071a22007410c8d18803b00fc5ce807d07e2007468b803f00de2e72003c01d007e2e7468b8007033e3464037c2711a2601bc7948d14800f01bc68a83f1007e2e740038cb100de345403d8cdf003a345c0a88d19002a0fa4689400780de345401f8b9d00f6337c00e8d1702a202e468c819f07d2344c04382051a3e340415480bf1ee6045c3bb8e6d0df20ae400387e9060e025c62140bf817200fc03781111a2902e60378d15003a345c01f8b9d00f6337c0a883d914f202e413882971a2616a41f58039084a347c06e83bd1a02117423f84b51a423dcc31b85c7058a046c3aa8668817301bc1f88d1480f700fc5ce807b00fb041c68a407b803a345c01f8b9d00fa344c138807b07e2346203ec07b1a3200fc5ce801d1a2e01f403d83fd1a3101f61338b3f1a2901ee03d803f173a007468b819f0bbe180c10c80bf1a2101ee01f8b9d003a345c0cf806f07d23452037c03f020e2e72025c07d1daa04bc05c403f823a007468b840b07e60ffc68c8d151a2600fc68881271962012c24a806919bd012e00e8d17023a102c68c803f1a220ffc68983f31a2a16fc1018d01024e32c4015806f00d2050c66f81170096030201fc11d02f60fcc68a807b007e102c68c83ff1a2616642df8ac6807f04742058d1907e634542df83ff1a26007468b879d0f3639bc75f873f04e632c401f848c80f705ec00e8d17091e12540a6801d1a2e124c24a807b1a4105367708cde823b007468b811d1a2a099468c82451a2600dc4e941218ac21ea208ec0551d26346400e8d1704da344c017805500e504467a38602820f007468b80e904cd03067c28272810f117c50387470ef6044203dc2dd19bd0076074801c808302ec05c80570c95007600e8037888e020a00ec121029a00745ce8179020e346401b8d1304c634541758d1119be3484160804100f615f42748d2300f20f3c1c882e90d4501ee0838d19003a2e7401b8d1304c634541758121029a05e46888cdf1a420b040208087044a0472020c4ef09ca01d41e782e8806f048400e8b9d02ea32c40bc8d1108060ccc68f8abf09de00da00ec14d19be041c68c80651d9a24740208d151a2633f41e38cb11a3e0074060859702de1bac05a842d07720edc2558c331a36002c2c28d211eb61bc42de86371a3a31fc2f3807a82df048408384e5079e180a0a6c121020e34640b78b9d1d9a12b468a412180ee041c30181071a3201dc5ce8ecd1e1e3452083c10702422e742068ef50fd234440a6815719be147c6584107810604845ce840d020e34542748291846a220a01bc291006d048604181071a2a101c4898d131e3a32c40aa84470495041e3a88b9d020e3bec66f85cf0de631fc38c889d02961d22083c3f50b9e1bcc31586331a46347463f813f1e1e34840908d0104d21a7c12a8106852f067c1388d1904b6344a0a7c161029e2e62142c53d004e3efc441427d90ee20bc2fc888684bf221c43b880310fa1a4c4174185830a07d47ff41eb84be036a0bdc083089205ce13e808302f205b436882951c9e05cc7cc844701de192c7248309060e220c14b817b0c5e18ac05e85ab04d2090c0f5417b850a05ea0f5c6ef13ea07aa142c447050a1e541a783291e420382142cf9b0dde11d41058284852f05e40b6827d01061b4414a8173088e3e6436d8eb103a61bbc414411382263efa14acfbf051b141c0898f1105550a2e2b186c50afd09361268814851333340ca8c5a850f34ec69a82451a61079e28481e6850b313c6168495189909f613e80ed03c50a0e6c98d9d048a3692140cd9104ca363a076c0ed010509fe13a87f284fb05b4041871904fa112454e427d82da020c2b281af070a398c38c427b83aa3db208bc3d3022d04461e9811084e70f4c1e2427187c621c2136c3e110e109ae268887084cf0f74438426587b621c2131c3d710e109161ea8870833f0f9c438417b82f609120aec3ef033d03e62ae815c81d703e40754261843a12ba125c401049506e6510809680b337d402c41899ffa06e20b5c16b0311076e1b281da84bf2064041412d8b5204b200dcbb50035088e042822284bb1b14254425b8b52190a12ccf0b08a2272212bc4d510e1094e738871b0d2909363ff81b710c5018e0318495092633ba0bdc17b19ea1264709424b8fd213bc752424999d6018c24b8da0848b33cc6fc84971c0d070e2b081c281f7050c44187e9091e3e64122897905ea1f2c371826101f509164bf89f3047b08f47af8888847b220c1b687110dc61cac3f482bb04c23e6407dc85101f621f211dc86905fa214211cc18d01e100060008e9b1afa08de21287a8846b0f0c438422f999205545ed422d8246220a114c265045230dc1168c60845308ac1188d36844f038c17b88ac80cf019c4384225874a21c2110c4a109fe127a10fc34d06f615945a089e90c961b440a983171ea506764f78f6c813302640ce421b9b22246406f859b1b4d07fe501881283f72d540a58c2683e30f2c00880130cb50066280814d003107b617f884883d7308460c84951845079e288857e80c33fec03041c7838e200a0f2c3bb18c60ee20f1cc43103505f6274817c83c30ac420a41dd9d1e0f320ecccaf02962e22080c10108de3d8a0eac58913f5) (ReplayFast.packedGroup 6 0x2bc04a40d5888e389c0d280bb01d203540da87e9060e118c0bd88b501c602bc26040e3815e20f206ac7fd0fe602bc40288cd0ffe0894296855d082217e420e40cb814e310a064c53709de0a2a062c0f10fd102ce05787f3036e20e2053c0830d8a0a143f481bb01063d7c4344099821603e204ac555046a08842088436810314dc276847908da11dc4614069916e020c7fd87e90102042c03488770822032407c88428103050440d40698192020c7af89671111018e0dd8868809f013c041405780c60922027c447009e020c030853d0195013e04180b3009e015c06b80f712560d5c673853d0fd205040c580950132038c51b80a70d6601a43e38081065a1292059c05712560aba04dc1f10b1a0f2204cd0291cfe16ea02bc0830132025404180e30212013c29e87e90282015c81484650b7616541c28261016611240ee80e7018a1ad404d888304d603547d083150afa0a7a06ac26b01ce1eec45580cf00ce059438087b9125209dc418882d01aa208a04dc1410fd2015c04a80e7010640a42ca853d04c20e1402784650892077409a85e90616251c04d40c58106050404a80572052165429e8261070a159402780e30b7611240ee8a37064a02cc0c5857f018a220c09a84a51d5a0782062c7e901ce03ac4558e831f420c541548155018903ae24784f881cf0e340f640c5846a2f4a04dc65d0cd60a6202bc0950106038c0738057018a14f451b8199009e1fa40a083150135039e04a808301c6013c29e85650fd205040d884db0efa388c5218ec720920c2c09e8f8b09c201a2071c53d0aca039a062c0830f76030c07581410106396c29e85650afe03a43dd80c319ce0c74071804f1d2e049c18a80c50476019c5df40eb81061eec673831d01c60c842b2853d09b615f4079863301d6040a079c08301c6295431980830afa013c07981dd014103ce041857d009e05040798e630fd20e6c0348135061503ae0418ce7063a1eec0758451089206ac08340e39d3a11cc075406980d2361c0b08bbe80d3057c0b18bc4809f013c028806902921eea027c5650e3206bc027831d1665026e04d815f02ae2e0a04dcbbf02aa32f204ac08306b61df40a080610fd2038c087870b012a026c29e8e230b060e242b281f706262efc0b080671b0e139c33b822d1b19043e1ad877d02821c2c04a809b0a7a388c2c183890b7206cc087885504ea20da0d9c5b310d9043e1ad81410e16025404d853d1c46160c1c4810f058e036a087c35b0efa050403087e901c616e41588883021e06cc0ef82ad10710ac61ad877d028201843f4870b0aca14f471181f7012a026c2dc901d0e323fac158827510850ac641c82b112910ab617a8e61055a068c41f42b18892019a157c141062507de32a8069035904be157812f03ee09946ea42af9bc238441318dfa85532e146608913197d0a6614c8dc6854f36646d182451b590a665ed89131b7d0a5e14c8296853f2f546dd89131b850a7614e826704e2377214ecbfd048a2fba14cc29917d609145fc429b9226380a14cc26704e2376214bcde51bfe244c602428d9b0636141228d8683af075c7d34117822e366a141c4b11f61086e00e821b189d0a0635a857b100109ce321847f03b316140ec8011079906460c8831484ab378c6eb826717d1087610e825504ca3b34600425597ea067c6fd423797f624746ed421d981638441338e048433305c70689131bed08561028c0117ce09b46054205840a37840cf8dea840b24741388e1083f707ec5fa8c01048a2f9a0fdc1fb1bc2099c6ea41fb84e2244c6fd41f7825e37aa0ecc587076610520a2c1fb02aa05145ab41cd83b205540a28b9682f3050c0694175810613a40958305051a060a0b7c5050a0e3b7425c4151846a10f20a6c26317a504be13682451c09049e6cc8da312262f3a00bc379043a0d3c3e88ed3002e3ea4726823f05363f2a06fc0df04ce08a208ecc5b048a319a08bcbc512263642088c267048a2f02083c2830502098c1368d9a81bb1ecc77240c58ae622b2060c6f30c5609a205fc271033e316a05ccc1104da2fba05bcc0f04da2fb204fcb7704da2df2047cb5f16c209145b14087810e325c64e82631945021e0438c9504da327a043c24504ca326203ec07d04e2099c0cf8c951d26326203ecc97123a244c6518e93193901ee03d8c5904c6317203dc26504da315a013c027110501d67b8834f06522742037cb7d16ca111c4c7403f807e09941228dec807f384c1318de6803f2fec603824517d9007600e8ba3003a001c00f803f0b9e0f34005904117823c3c3798baf16ea18ac5e5826904aa027c49b8447044a24d201fc5cf079a002c8208f0f00f5007e00e8f0f167e1bcc317806f04e2007c7e986f700ea33746748c8d1a9e00fc6cb40758dee090c2f980c5000e08cc0fb8d56803f0074317806f1e1e001c25a807b0b52337402389e50486111c03a801f018901ee13881f71a9d01be2e78f0f167e1bcc4dd89bd00de12d403a807b035a2cfc5c786f316ea26f44dd85cf079a0044787807d096214dc0d3808e80fb2dd4756826913e901ee2288f011b5101d611b804680df2ebc5c78b751fa62f3437b803f858a023c03a80af039a027a00ec62f003a099c1228bc119ba001c5e4824304ce09145e08cdd16ba08cc3158bcb018a33745ae85a90c66111c1dd86ef001a)))) (q (q (ReplayFast.packedGroup 6 0x11846a382bf119d001e1018d3a800705ec0158199005204d40368023005a022c0348109000602f408d81691a6632d423088ff000e09320b4c06d0046000c05e81f5040e354208dcd2f03ea3592001c02b005201b4016808b0212123c0a18003023609b41078d2e8237083c69940039ba637e41438cd118be0a3c23080030dea1de408d412d9b72370c6e2811f198101ce074807280d30464084810308a227744f181f700d201ca045c1190212022c4ee8fa2811705a40968261005e05ec0458d351a4e0ffc039805304063412045c27507fe0e8c130817b011600bc039805303f2357213ac12d04c200bc10783ff00e6014c0fa8d6c84c300bc02a83ed00e5082625f85cd023203dc13c407d80fa08240f98bb884bf11440fb425d85f60c24125c05d03c509261c9838d1b823152041c3e50105006e00d8082803b007404140c98192020a030c061010508fe1408082847b3e0c041417d82fa020a040c081010508861428082843f0a5404142179c2e020a089c1130105084e155808283ef3de404141218242020a020c041010507c6125808281f703ec04141ed843e020a0f4c4870105079e0f380828387070c04141e584ba020a0f0c1e50105072e0e5808282030404041415d82ba020a0bbc1770105077e7df808281af035c0414045808a020a0eec947010507462d28082836b1e5404141b18daa020a0d5c7ad010506a62548082834b164404141998cb2020a0cbc59d0105064e204808282eb20a404141719f32020a0b7c64b010505a6221808282cf27a40414163925e020a0afc9590105055e44e808282a7276c04141518f8e020a0a4cfb30105050638c8082826f389c04141358f76020a095ceed0105049e75880828233158404141178aee020a088c4e10105043e2778082821713b4041410989d2020a081c537010503e6365808281ef1b1404140f38ac6020a075c5650105039e368808281cb1b2404140e38afe020a06ec57d010503662bd808281ab15e404140d18a7a020a05fc539010502e605c8d91123a2f1205cc19f04da2f02058c5cf1e1e0adc13440af81061ad473d80da804b03a40418025065a15f43408683073a036a050c23b09a5025e20780a080ff045c03f81111b1d01fe08b811104e22f0a03ecba703fa342a034c16701b9008e04180690d6a0094095856109d215ec03e817b13b204dc7e182ab005601fc28b8097004501f6274812b03060c14183809700f901a603480ad9e66020a034c12b00d2020c27482851f7e044c0be818302de05d43389023079901a609580690105029e63580bf16d5027e0cf82711bdd026605c8c08811737140968db880ff0f947fd807d9f66078a037c04310ee22240c980831d62074c414808b105d010e00b80430106389c18486d10326206c42885a5125e097a021c04306961fa40da80830da221dc29981931036216c1bd85a501261bbc42880d104be065c7998705073e220a021c0431036020c1f281d08087020c3688317069621dc29981930aca192c2d281351f6601e4084882f11061fa4177808b10a2097c0688043032e09ac03380b10e1101a6274829480370b1c377401781060694034801b002e1ac44fa401780d2006c0568083000e1fa40da80170da202bc3f98fc502a620a407240698106001c3f486d1034a0ddc1ce83512055006e00387e9036a200c0378083088e001c3f486d1034a03a41a88ec51f321ac4034839d0062006c05d836300fa3ccc335865d134e3b7c63c8b0d02962dfa03ec7e91106156408681a9047a1c4c42b88370dca029a037c083000e1fa40da86d1034a03a400e806f0d62084c05d8561110604ec1d3406f81d2020c3688447000e1fa40da801d03ce0b6c00b8095100e1ff43fb855f06ea104408581a90e261b9421e843f046a184444187f30ac23ccc7e281530e3a034c0548325020230a200ec26b04ae220c2b08f3304261ffa00bc08301123b1422380070fd21b4404a801d069e005c0da839d100e1ff43f983770822184404c87f6802f0d3c04186d1034a3bac7268627002d0076041844701123b1437740078106111c00386d1050a1bbc00380890106389c0bd830706121b440d28795069e3f1403a8329017608fc0f488b501aa020a003c0830da2001c7e289f301061b447138309000e01d40d28fc50176111c3ca832901d20d3c21982c702f60c1c1428095003a01bc052807d013e2dea03ac62f00e901be27484ef0cee08b4335865d1955007607480e1183e2d4c317891d1849001e0418e2702f60c1c18486d1050a111c0d2882901520c6c00e800716ba2d4c5ac81f304162d6c778806e800f01fc0038c1d0be608447788c5080ff085c0fe82091862306c7788c3a803b020c3688e2706120a144148447015205ec04a801d034e2d5c0b48b5510a2389c0bd86d106120c6c5ac8b6f16d20c1c03f82930d3e2dac5b6867701b21b0a00ec0e90106389c0bd86d1050a111c054830910520c6c00e81a701c607f41048c311e3e30aa071c0e90106389c0bd86d1050a111c054830910520c6c00e8217041230ea00ecb5d034e30b40b88c4f003a067c62840d58da23f144f94095812a032e31e8082814f1564057841102a1025604184470d8a03a405380cb1d621a6c2ce81d30c1e18ac41486270cca035429b8f330192046444187e9098a06d408687fd0fe6) (q (ReplayFast.packedGroup 6 0x3c20a845b0171008666c8ecd19a500260098001004207ec06e80d5043200ec084810f110600dc315803d07260124738823d02a604ac75c80290011012643b8221046a3754112886310fe01bc3ff403d9b2a244c6cf403b8026019c3f44033903e207402187ee804300dc01080010026337474d80df048620ba010c03302860082019c0251e3a045c2d48005013a003c005803703e23a940e6813301e2044409e8f1f09f60b540a882231cc5008601b81f0802700dc0008013043a07ec66e8b671d362e9c08a8bc88027004c06a80dd00022fd43f481df0521004e0098c0b0076008470f803301ba305c5e4811700fa174478f81891e0208f406d816f002e206a01dc0dd182e2f641c8813710d100ce009862b181500860098c0b0c56037460b8013181604cc5e48393039a3c7c5dc8b89182609440108b67026a06543fc81d70fe5008606e8013181600ec09980331792073478f8bb91826094460b800500fa3c1c8168021006e035c00481a9011a1a7c49e4033979207340998f1f1772304c128803d006601f201ecc1717920e4c5c48b67026a00f40ca87f30ff2399c38e8ed08077045c4ea80051e3a16a40e68133013a3c7c01d8bb9179207cc5d340158072031c3d18dde802700042ef80b7006e3a6c5e4820b174d000600280010746005410a80dd0092275460b84ad027e002403687e9039a004c0ae8c130d3e2222009c0d51eb63d94009800b0222129c07f84270f4501b600a80010746085402480dd000a275406a811702ae077c087858b006e026a024c91d1e1e01246bb40158c662e8c08c85cf056e2cfc0008005028202b403680e301a202fc43b8225002901b65d180ad167e173c15b81411d26004408c8f0f027e035425180b9006e18ac20a887703ca03042c78587044a20fc12988ff049e005c06d404983fa36ba000c037000202d403680051e1e01246b481fd1b2901263f3811901860784006800b079a01242c283b708e2072a05acb31160216a44f2406d80022f9c60585a90b9e01b437083ba80db16a44ea800517463a4c00583bd084a0482000c06d17ce27540028001001212d405a85d91f62030c1e6800b03c102d605f84250505000605a8c010bbe001478780bd0232000439b40bd91062e4c24b8b96816b02d40888d7d0bbe3c3c39b40b58fce001405a406d80da019c05e40c384e61b6205ec19f0bbe02f406183cf09c5030e0cf80bd000a046400082111a7902f600280b50fd2043c08486ea816b035408b842501e202e425183cb0792004c81e406d8bbe081405a84ad0fd233c42ef820501ba37dc06a81171602042420d813f00da3d940bb8c9b001237c40d3869f103d02d625680b4816f02dc6f58be71d9a375205bc0bd123a098c5fa40b599e2052c5f34051807e3802023c11b003f011c00f806b00a2021e11b82631d9a2fb2028c051022211e414881c480e3021c048405180a22fec0aa8cd5006e33f2028c42d001235f405a8ecd16da2eac119805100722e2c09a8195119a00dc123817880a300dc1dc4047803e050c7098e070236303c4898ded01aa052c0aa8cfb19b605ac23c8039018602d43d1401f82861314135801f008e01540388e0700a200fa038c4c504ca09b46ed8051805e01c402884bf1105015602a8bfb04ca303a02ac267033e381a023c161003e047c08c805513c202dc4ef80fd017e011a02ac01f0286015434b87ab02b2336c1368cce823f09ac44140fd8232007c26289e1016e277c07e810308a2017c29081d90f4103f600f80b70db205645c54047884a1484259814e803f131401b801f0ea203f40b08877003e1bcc5d181190c56011c78782591bce24641348225107d03f600f8c07167e053a00fc0fd04d6046c08f8267003e3a940c98882823f2fec0ad827119aa096c6ed411b828601da07ec14301fa01dc60340fd9c02244c6f3825b02aa335a078c103022e11b405c40bd9c0a244c60540a381160e4c03f409f8232040c22880b88133026404f8e15123a37a2016c0a31c12377448e8bfc800f001c12a82450059028e05182631d9a2fba05cc23f0a42038c012c3250049028e60889131bdd022e14e8de905363022043c00d1ff100a60138029045901ce16b81ae80db06340a081af00b6106c1c28f51094d01ae6038e131d9a3802034c0b91b2636941388bc680a703c4051402d9226300a003cdfd04aa09c45fb4003800e000a015c13703c500a60a481e2800f022c0bd8109023201447ea805500d6014c10990130046141c07180070412021c6b68cf3034e247c6e24007800e00a413682031ac900a61018d6a800f36e41368dc28007022c034817b0212123c0a1807300da00a4016802b004606640bf800301fa001c05e8d25023e34a207eccc1197e330c3a8826d198902f624780070bbe04b473680bd03f2356a05ec5df023e03f2003c135000e12dc6dc8dc308c2005647f80170499001e0038db90ea236f2003c0070ea218cc0e14007826a37242308fff11b1000e084817b00e600ac0bf8029026a01b4011802d011601a40a180031cda12dc3a88007002a02f4107818503ea35bc23088d8817b083c09a8ded0512359c15f88d0802b083c0fa8cba800f04d405e8007196632e41368cb6800f00540ca8006817b30e461d826d186900566818d07002a3422003c007017a080c69840bd84da) (ReplayFast.packedGroup 6 0x16341e5800b1eca393c1e780e7002a060431a8fcb0005003e00088830026003c000802703c600660b981368027003c01b80130032032419981068033004c0a480010cee041c009800f005e2a5402b40138292003c01b800110ee004c33b8123003200bc199804502c6039c0ed88891086155411a84111075006601f80511bb609b47034013806e21dc00780f71e2e02ac7bb80c902da189c0d88333026e04bc1248868801f00dc0008097001e05244418013034a032410040138cee048c009400f806e025c74d80011106003c0098019010600a407b815e8033048c07980f7019602ec240800280270154035400f8002220c01b800f0cca025c74d81d50c860edc01286730bb6004c80f820d04ca12541338020802706f400f401183a2039c009400393ea06fa000c037000603a4000818b01a206e403081dd00323aac04f4001800603a401180010022039c08281e280033a6c1998ea50c260ee41db85af0002002c2c2802b047a09f4123866b03de1932015c5af0666000407c805904f90046056800301d23a6c08483331d4a184c36c8df50b5e08f400880590dde00ac0168d610cd500b602c81750c8100ae5b58c6b033e31ba008c0e900060edc2c283b900160f34074802300060edc4f781090385000e084811903560044001903b0cba03a40118109023200ac092901305f60adc13c402b849600561848136800700d408480e9000601a40748003002a0004318862701d200d408480990442025c01b801103be141c2d1802b1e7a07940f18017006500ae0848221022605f40c185d9079a408c184825d01b500560748109006a000c04b8f0f002a00dc08c85f5005600b472182b700b618d42c589a3047e12cc0be86dd0062012a016c5f5000600b401a810901d2404c0768097006e02947ad8038805b00ac2fa8003006a004408480e9014e404c335802d00ba05d401cc1e301ce18d2015c0030bea08c40158089202620bc016c06101c206d40f1402b811203a401a8109012e390c31a80d901ce06e441780e12022078a001c035006e04240748119000600ac073863101da078c0929013036200b40d780e10ddd00b61e0802c805704240748221005500d607481090c66088401a802b843e04940b6802a806b04240748633006a022c3178001044218ac0088023023206ac0ef80a30386141c2db85a3052e1a2c01c8127033900e662188f6806b04240748633044218ac317803700223c3c3798e95167e02c4052811302fa060c81690230612090c814821a8023042412f80f50206114424180e90046046400882590b4e18e42e681cf0ce9004608480e9023200d40d58010806b097c10b851f012d0046084825f01ea040c2288483071603a401181191e760f3400a80110252017c01b804d061e1e9c258402d80f60472012c4530c7207a200fc6491741006601a80390269005600a8019164a09c457d4019833e247457b4015939e272c13689c2802701d403c834f073a0ca40e980cd0c5e005c12082a502e200ca006c01511110026087810b00ee002400980dd001a00647bb8f170156242c3d882a317610066004800f812a206a006c00d01ba003a006c00911920032009c00901e6044408580f70c5607941c18346801f01e4004837d01e606bc0cb80e501261d3a006c10f20561fa2004c10f0fd2003c004810f021601dc088800d0026006402981a3062a02845ee827b17ae04fc01d40199112003400981111106155c00784c5103640ac0868375034603ec0b8835110a2216c06782ff06ee059437f87c50bba1a92009c10b00cd003608580670222003c087810b00ee006400f800d021e042c03b8111004a09ec009830110d100960888883021e042c03b8c0f1df608d45fd401f81d605bc016401981d6003c004810f021601dc08885df003200940d781ad0702106c33b801e805b06bc1c08313044e04e2012c5df0222042c01286771e7a0b7406e803b005a07ac11d403b829a2f42012c4ad010d00860098b94801b003400cc16f021e0444085813703da12b43a78046802b200c0218886801b013c088800f021e042c03b827b03a207b401b882f1da202a40064013981e2f5c16e8676801f043c088888302461fa4009804f103606ec00788688027200c0e08869205617c44448887006e010a007c37706a2039c1ce400981ba0022006cb6d175608ac5e64009806e044423b800908f2043c08580771d36003c049810b021e01dc00481110fd211dc23c81711d36003c09b811708da040c0068017036a0e741908323017201c4009816f02ce0b642f780851fe60102009c0a903fe05140ba84fb1ede18d2007c7e906ee0dec6b0831102760062006c311026d002623c846d08ee043c08580770206045c004800f0fd23a6c0068315062606440d18d6103360c8c03380b900e202a4062807305ba20bc057826e801f009408b8479021e10bc2158eb3031a014a006c009022e0444441847908da11dc087810b00ee040c3f48e9b01020064050822f047202e425680710002063c3458067173e2e145e982930341002608b846d08ee042c08189b7047a1a640488323001a3fe405c4005848608a44174001800200140098009043a02dc00a800f0fd1005606a8117000a050c0aa802119fa11e42178425002a02e2007c03701aa045c084810f076e0ee42c48587001a))) (q (ReplayFast.packedGroup 4 0x24c0e880a901d6063400087e901c6079c081810101a601dc5c38b5504ae072400e4005800605bc0c680e900020354252800909f1000e00087e91036005c031400181d2000401b80270006131408780dd01aa220c43b880310fa061c29985550822113c1128005019a04c400d80a913e2107a002c87710fa089422784110aaa200c2998187110e19f4214841f0ece065423440038002220c0018037000e18bc74d8cdd00022e8c11a8004800f000c00380cb001618bc0008027006e003a005c00d000e032c0008003174618cc01380370116002c05480cd01b500360068001000618bc3198027006e03bc0b9887710d209240a3400d8002000c5d1863300fe0a9c00c8173051a0e4443440078026001c0058019000205cc0018ba30c6621a400682a707220a32006c0190002000c3178027205209fc12180e1054205440db90368017004c0008003174618cc0138037011e028c00d800b001a21a2003c00100062e8c3158633004e00dc07780a9000e01fc0518011003e02ec81b80b30029007e3158633015606cc3088838802b2ddc5bd824516f1004601b80108027000c0008ba300ca18bc3198027006e028c0058869001f054c006400b8c5618cc0558095024e2042001c001001e106c5c980270282078c000800f08362e4c0a083c90b0a) (q (ReplayFast.packedGroup 1 0x19c001804f000a00040e387e8800b000c01b80e901ce059c1bd839d064a001c0028085134617bc7fc85870b16179431a400790ee0dec073839d064a) (ReplayFast.packedGroup 0 0x7480010fd2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22650 : (runProg 6 (evenMask 217) (s22650,get4 s22650 0) p22650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h72 h80 h88 h103 h104 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s22650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4763 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z997 20),Z6086,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1858,Z6864,Z1858,Z1858⟩,⟨(R u120 Z2771 120),Z7780,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4888 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z6368,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z7089,Z2182,Z2182⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z508,(R (R Z5300 u60 60) u124 124),Z508,Z508⟩,⟨(R u20 Z1430 20),Z6552,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2306 45),(R Z7489 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3433⟩,⟨⟨Z615,(R (R Z5780 u60 60) u124 124),Z615,Z615⟩,⟨(R u93 Z1591 93),Z6748,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),Z7630,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4799 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z6150,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1948 u40 40),Z6892,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2839 u103 103),Z7846,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z293,(R (R Z4988 u60 60) u124 124),Z293,Z293⟩,⟨Z1344,Z6422,Z1344,Z1344⟩,⟨Z2214,Z7142,Z2214,Z2214⟩,Z3232⟩,⟨⟨Z543,Z5480,Z543,Z543⟩,⟨(R u93 Z1486 93),Z6596,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R Z7510 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3534⟩,⟨⟨(R Z721 u80 80),(R (R Z5872 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6797,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),(R Z7658 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4821 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),Z6208,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6959 u88 88),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z408 1),Z5058,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R Z6460 u88 88),Z1370,Z1370⟩,⟨Z2240,Z7239,Z2240,Z2240⟩,Z3293⟩,⟨⟨Z564,(R (R Z5614 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1504 29),Z6682,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z7551,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3632⟩,⟨⟨(R u16 Z789 16),Z5988,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1765,(R Z6819 u88 88),Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z7696,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4850 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,Z6260,Z1190,Z1190⟩,⟨Z2151,Z7004,Z2151,Z2151⟩,Z2997⟩,⟨⟨Z486,(R (R Z5191 u60 60) u124 124),Z486,Z486⟩,⟨Z1406,Z6508,Z1406,Z1406⟩,⟨Z2269,Z7311,Z2269,Z2269⟩,Z3326⟩,⟨⟨(R u16 Z583 16),Z5707,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1552,Z6722,Z1552,Z1552⟩,⟨(R u109 Z2409 109),Z7582,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3682⟩,⟨⟨(R Z962 u17 17),Z6024,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1832,Z6839,Z1832,Z1832⟩,⟨(R (R Z2649 u56 56) u60 60),Z7749,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4769 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z1001 20),Z6119,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u104 Z1862 104),Z6868,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 Z2776 120),Z7786,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z247,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z247,Z247⟩,⟨(R Z1304 u81 81),Z6380,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2186,Z7101,Z2186,Z2186⟩,Z3158⟩,⟨⟨Z512,Z5312,Z512,Z512⟩,⟨Z1451,Z6564,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z7495,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3454⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5800,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),Z6759,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),(R Z7637 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4803 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,Z6167,Z1098,Z1098⟩,⟨Z1960,Z6910,Z1960,Z1960⟩,(R u120 Z2871 120)⟩,⟨⟨(R Z297 u72 72),Z5006,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1349,Z6430,Z1349,Z1349⟩,⟨Z2222,Z7169,Z2222,Z2222⟩,Z3237⟩,⟨⟨Z547,Z5521,Z547,Z547⟩,⟨(R u93 Z1490 93),Z6634,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z7515,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3572⟩,⟨⟨Z750,Z5960,Z750,Z750⟩,⟨(R Z1735 u33 33),Z6803,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2551 113),(R Z7669 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4827 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),Z6218,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6966,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R Z2967 u60 60)⟩,⟨⟨(R u65 Z446 65),Z5093,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R Z6472 u88 88),Z1382,Z1382⟩,⟨Z2244,Z7245,Z2244,Z2244⟩,Z3300⟩,⟨⟨Z569,(R (R Z5640 u60 60) u124 124),Z569,Z569⟩,⟨(R u29 Z1509 29),Z6701,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z7556,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3639⟩,⟨⟨Z883,Z5996,Z883,Z883⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6824 u88 88),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z7712,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3882⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1197 u88 88),Z6274,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2158,Z7017,Z2158,Z2158⟩,(R Z3023 u60 60)⟩,⟨⟨Z492,Z5221,Z492,Z492⟩,⟨Z1410,Z6516,Z1410,Z1410⟩,⟨Z2275,(R Z7333 u88 88),Z2275,Z2275⟩,Z3339⟩,⟨⟨Z594,(R (R Z5735 u60 60) u124 124),Z594,Z594⟩,⟨(R u29 Z1557 29),Z6727,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z7592,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3708⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6050,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u104 Z1845 104),Z6844,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2708 113),Z7753,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4773 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1005 20),Z6126,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6873,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u39 Z2807 39),Z7818,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z270 u8 8),Z4912,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1323,(R Z6402 u88 88),Z1323,Z1323⟩,⟨Z2191,(R Z7112 u88 88),Z2191,Z2191⟩,Z3182⟩,⟨⟨Z531,Z5453,Z531,Z531⟩,⟨(R (R Z1463 u84 84) u124 124),Z6578,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),(R Z7501 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5844 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u16 Z1625 16),Z6768,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7645 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4811 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,(R Z6186 u88 88),Z1111,Z1111⟩,⟨(R u104 Z1966 104),Z6946,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u120 (R u104 Z2880 104) 120)⟩,⟨⟨(R Z321 u8 8),Z5014,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1356,Z6440,Z1356,Z1356⟩,⟨Z2229,(R Z7203 u88 88),Z2229,Z2229⟩,Z3261⟩,⟨⟨Z555,(R (R Z5539 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1494 93),Z6656,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z7525,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3591⟩,⟨⟨(R Z774 u80 80),Z5968,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1753,Z6807,Z1753,Z1753⟩,⟨(R u113 Z2555 113),(R Z7677 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,Z6242,Z1155,Z1155⟩,⟨(R u109 Z2110 109),(R Z6976 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2982⟩,⟨⟨Z471,(R (R Z5135 u60 60) u124 124),Z471,Z471⟩,⟨Z1389,(R Z6480 u88 88),Z1389,Z1389⟩,⟨Z2251,Z7259,Z2251,Z2251⟩,(R u120 Z3310 120)⟩,⟨⟨Z574,(R (R Z5660 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1529 93),Z6712,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7569 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3645⟩,⟨⟨Z927,Z6008,Z927,Z927⟩,⟨(R (R Z1817 u97 97) u103 103),Z6829,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),Z7734,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3886⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u20 Z1202 20),Z6288,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2170,Z7026,Z2170,Z2170⟩,Z3045⟩,⟨⟨Z499,Z5256,Z499,Z499⟩,⟨Z1414,Z6532,Z1414,Z1414⟩,⟨Z2283,Z7357,Z2283,Z2283⟩,Z3376⟩,⟨⟨Z601,(R (R Z5744 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1567 29),Z6734,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2448 16),Z7613,(R u16 Z2448 16),(R u16 Z2448 16)⟩,Z3719⟩,⟨⟨(R Z988 u81 81),Z6063,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u104 Z1850 104),Z6849,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2720 113),Z7759,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4779 u8 8) u72 72),Z35,Z35⟩,⟨(R u20 Z1009 20),Z6136,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1930,Z6885,Z1930,Z1930⟩,⟨(R u120 Z2820 120),Z7828,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z283,Z4926,Z283,Z283⟩,⟨Z1330,Z6410,Z1330,Z1330⟩,⟨Z2209,Z7131,Z2209,Z2209⟩,Z3207⟩,⟨⟨Z536,Z5462,Z536,Z536⟩,⟨(R u29 Z1475 29),Z6586,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2323 109),(R Z7506 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨Z714,(R (R Z5860 u60 60) u124 124),Z714,Z714⟩,⟨(R Z1654 u88 88),Z6777,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2525 49),(R Z7651 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4815 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z6196,Z1121,Z1121⟩,⟨(R u39 Z1996 39),Z6952,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5044 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1360,(R Z6452 u88 88),Z1360,Z1360⟩,⟨Z2236,Z7209,Z2236,Z2236⟩,Z3268⟩,⟨⟨Z560,Z5580,Z560,Z560⟩,⟨(R u93 Z1499 93),Z6668,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z7537,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3613⟩,⟨⟨(R u16 Z781 16),Z5980,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R Z1760 u97 97),Z6813,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2575,Z7688,Z2575,Z2575⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4842 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1170,Z6250,Z1170,Z1170⟩,⟨(R u109 Z2122 109),Z6994,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2993 u124 124)⟩,⟨⟨Z481,(R (R Z5175 u60 60) u124 124),Z481,Z481⟩,⟨Z1394,(R Z6488 u88 88),Z1394,Z1394⟩,⟨(R Z2265 u60 60),Z7278,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3320⟩,⟨⟨(R u16 Z578 16),Z5697,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1533 93),Z6717,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),(R Z7577 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3672⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6016,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1822,Z6834,Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z7738,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4874 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1254,(R Z6354 u88 88),Z1254,Z1254⟩,⟨Z2177,Z7065,Z2177,Z2177⟩,(R Z3049 u124 124)⟩,⟨⟨Z503,Z5267,Z503,Z503⟩,⟨(R u20 Z1421 20),Z6544,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2292 u124 124),Z7382,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3422⟩,⟨⟨Z611,Z5754,Z611,Z611⟩,⟨(R u93 Z1581 93),Z6739,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 Z2472 104),Z7620,(R u104 Z2472 104),(R u104 Z2472 104)⟩,Z3726⟩,⟨⟨(R u20 Z993 20),Z6076,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1854,Z6853,Z1854,Z1854⟩,⟨Z2754,Z7776,Z2754,Z2754⟩,(R (R Z4757 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z998 20),Z6106,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1859,Z6865,Z1859,Z1859⟩,⟨(R u120 Z2773 120),Z7781,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z6374,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,Z7094,Z2183,Z2183⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z509,(R (R Z5304 u60 60) u124 124),Z509,Z509⟩,⟨Z1440,Z6554,Z1440,Z1440⟩,⟨(R u45 Z2312 45),Z7491,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3434⟩,⟨⟨(R Z616 u80 80),(R (R Z5786 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1592 93),(R Z6752 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7633 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4800 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z6154,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1949,Z6894,Z1949,Z1949⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z294 u72 72),Z4991,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1345,Z6424,Z1345,Z1345⟩,⟨Z2217,Z7152,Z2217,Z2217⟩,Z3233⟩,⟨⟨Z544,Z5488,Z544,Z544⟩,⟨(R u93 Z1487 93),Z6600,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z7511 u88 88),Z2329,Z2329⟩,Z3540⟩,⟨⟨Z722,Z5954,Z722,Z722⟩,⟨Z1712,Z6799,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R Z7659 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u88 88),Z6210,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z2067 104),Z6961,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z2942⟩,⟨⟨(R u65 Z434 65),Z5062,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1374,(R Z6466 u88 88),Z1374,Z1374⟩,⟨Z2241,Z7241,Z2241,Z2241⟩,Z3294⟩,⟨⟨Z565,Z5615,Z565,Z565⟩,⟨(R u29 Z1505 29),Z6683,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z7552,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3633⟩,⟨⟨(R u16 Z790 16),Z5990,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u39 Z1770 39),(R Z6820 u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2587 49),Z7698,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3879⟩⟩,⟨⟨⟨Z139,(R (R Z4852 u8 8) u72 72),Z139,Z139⟩,⟨Z1193,Z6268,Z1193,Z1193⟩,⟨Z2152,Z7006,Z2152,Z2152⟩,(R Z2998 u124 124)⟩,⟨⟨Z488,Z5211,Z488,Z488⟩,⟨Z1407,Z6510,Z1407,Z1407⟩,⟨Z2270,Z7313,Z2270,Z2270⟩,Z3333⟩,⟨⟨(R u16 Z584 16),Z5724,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1553,Z6724,Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z7587,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3683⟩,⟨⟨Z979,Z6028,Z979,Z979⟩,⟨Z1833,Z6841,Z1833,Z1833⟩,⟨(R u120 Z2660 120),Z7750,(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4770 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1002 20),Z6120,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u104 Z1863 104),Z6869,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2777,Z7789,Z2777,Z2777⟩⟩,⟨⟨Z267,(R (R Z4903 u8 8) u72 72),Z267,Z267⟩,⟨Z1307,Z6382,Z1307,Z1307⟩,⟨Z2187,Z7106,Z2187,Z2187⟩,Z3169⟩,⟨⟨Z518,Z5418,Z518,Z518⟩,⟨(R Z1460 u84 84),Z6568,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2316 109),Z7496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5808 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z6762,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z7638 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4804 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z6178,Z1107,Z1107⟩,⟨(R u104 Z1961 104),Z6918,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u120 (R u104 Z2872 104) 120)⟩,⟨⟨(R Z299 u72 72),Z5007,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1353,Z6432,Z1353,Z1353⟩,⟨Z2223,Z7170,Z2223,Z2223⟩,Z3258⟩,⟨⟨Z548,Z5526,Z548,Z548⟩,⟨(R u93 Z1491 93),Z6644,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z7516,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3575⟩,⟨⟨(R Z771 u80 80),Z5962,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1736 u33 33),Z6804,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2552 113),(R Z7671 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4829 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z6224,Z1148,Z1148⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R Z6972 u88 88),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z447 65),Z5096,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R Z6474 u88 88),Z1383,Z1383⟩,⟨Z2246,Z7247,Z2246,Z2246⟩,(R u120 Z3304 120)⟩,⟨⟨(R u16 Z570 16),Z5653,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1510 29),Z6704,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2381,Z7559,Z2381,Z2381⟩,Z3641⟩,⟨⟨(R u20 Z894 20),Z6002,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6825 u88 88),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),Z7725,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3883⟩⟩,⟨⟨⟨Z176,(R (R Z4857 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1198 u88 88),Z6278,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,Z7019,Z2159,Z2159⟩,Z3037⟩,⟨⟨Z496,(R (R Z5244 u60 60) u124 124),Z496,Z496⟩,⟨Z1411,Z6520,Z1411,Z1411⟩,⟨Z2277,(R Z7334 u88 88),Z2277,Z2277⟩,Z3351⟩,⟨⟨Z595,Z5737,Z595,Z595⟩,⟨(R u29 Z1564 29),Z6728,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),Z7598,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3710⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z6054 u88 88),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1847,Z6845,Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z7754,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4749 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4775 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1006 20),Z6128,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u109 Z1906 109),Z6874,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2815 120),Z7821,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4918 u60 60) u124 124),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1327,(R Z6404 u88 88),Z1327,Z1327⟩,⟨Z2197,(R Z7117 u88 88),Z2197,Z2197⟩,Z3183⟩,⟨⟨Z533,Z5455,Z533,Z533⟩,⟨(R (R Z1464 u84 84) u124 124),Z6580,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),(R Z7502 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨Z671,(R (R Z5850 u60 60) u124 124),Z671,Z671⟩,⟨(R u16 Z1626 16),Z6770,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2522,(R Z7646 u88 88),Z2522,Z2522⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4812 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z6188 u88 88),Z1114,Z1114⟩,⟨Z1969,(R Z6947 u88 88),Z1969,Z1969⟩,(R u120 (R u104 Z2883 104) 120)⟩,⟨⟨Z340,Z5022,Z340,Z340⟩,⟨Z1357,Z6444,Z1357,Z1357⟩,⟨Z2230,Z7205,Z2230,Z2230⟩,Z3263⟩,⟨⟨Z556,Z5541,Z556,Z556⟩,⟨(R u93 Z1495 93),Z6658,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2338 45),Z7532,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3593⟩,⟨⟨Z776,Z5974,Z776,Z776⟩,⟨Z1755,Z6809,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7680 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4836 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,Z6244,Z1158,Z1158⟩,⟨(R u109 Z2115 109),Z6986,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2989⟩,⟨⟨Z472,(R (R Z5145 u60 60) u124 124),Z472,Z472⟩,⟨Z1390,(R Z6482 u88 88),Z1390,Z1390⟩,⟨Z2255,Z7260,Z2255,Z2255⟩,(R Z3313 u124 124)⟩,⟨⟨Z575,Z5662,Z575,Z575⟩,⟨(R u93 Z1530 93),Z6713,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R Z7571 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3647⟩,⟨⟨Z929,Z6010,Z929,Z929⟩,⟨Z1818,Z6830,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z7735,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4866 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1203,Z6292,Z1203,Z1203⟩,⟨Z2171,Z7029,Z2171,Z2171⟩,(R Z3046 u124 124)⟩,⟨⟨Z500,Z5262,Z500,Z500⟩,⟨(R u20 Z1415 20),Z6534,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2286,Z7364,Z2286,Z2286⟩,Z3385⟩,⟨⟨Z605,Z5746,Z605,Z605⟩,⟨(R u29 Z1568 29),Z6735,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2454 16),Z7614,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3721⟩,⟨⟨(R u20 Z990 20),Z6064,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z1851 104),Z6850,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2731,Z7760,Z2731,Z2731⟩,(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z6142,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,Z6887,Z1943,Z1943⟩,⟨(R u120 Z2822 120),Z7830,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z290,(R (R Z4934 u60 60) u124 124),Z290,Z290⟩,⟨Z1335,Z6412,Z1335,Z1335⟩,⟨Z2210,Z7132,Z2210,Z2210⟩,Z3208⟩,⟨⟨Z537,Z5464,Z537,Z537⟩,⟨(R u29 Z1483 29),Z6588,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R Z7507 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3506⟩,⟨⟨(R Z718 u80 80),(R (R Z5866 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1655 u80 80),Z6793,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),(R Z7653 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4816 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1131,Z6198,Z1131,Z1131⟩,⟨(R (R u39 Z1998 39) u40 40),Z6953,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5054 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1363,(R Z6454 u88 88),Z1363,Z1363⟩,⟨Z2237,Z7221,Z2237,Z2237⟩,Z3274⟩,⟨⟨Z561,(R (R Z5584 u60 60) u124 124),Z561,Z561⟩,⟨(R u29 Z1501 29),Z6672,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z7546,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3615⟩,⟨⟨(R u16 Z783 16),(R Z5982 u88 88),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1761 u97 97),Z6815,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2576 49),Z7690,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,Z6252,Z1172,Z1172⟩,⟨(R Z2133 u97 97),Z6995,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z2994 u124 124)⟩,⟨⟨Z482,(R (R Z5180 u60 60) u124 124),Z482,Z482⟩,⟨Z1395,(R Z6492 u88 88),Z1395,Z1395⟩,⟨(R Z2266 u60 60),Z7281,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3321⟩,⟨⟨Z580,(R (R Z5699 u60 60) u124 124),Z580,Z580⟩,⟨(R u93 Z1534 93),Z6718,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7578,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3675⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6018,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1826,Z6836,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z7739,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4875 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R Z6356 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z7067,Z2178,Z2178⟩,(R Z3050 u124 124)⟩,⟨⟨Z504,(R (R Z5274 u60 60) u124 124),Z504,Z504⟩,⟨(R u20 Z1424 20),Z6546,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2293 u124 124),Z7386,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3424⟩,⟨⟨(R Z612 u80 80),Z5768,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1582 93),Z6741,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2475 104),Z7622,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3729⟩,⟨⟨(R u20 Z994 20),Z6078,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u104 Z1855 104),Z6854,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2757 u56 56),Z7777,(R Z2757 u56 56),(R Z2757 u56 56)⟩,(R (R Z4758 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4766 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z999 20),Z6108,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1860,Z6866,Z1860,Z1860⟩,⟨(R u120 Z2774 120),Z7782,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z6376,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,(R Z7095 u88 88),Z2184,Z2184⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z510,(R (R Z5310 u60 60) u124 124),Z510,Z510⟩,⟨Z1442,Z6556,Z1442,Z1442⟩,⟨(R u109 Z2313 109),Z7492,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3451⟩,⟨⟨(R Z617 u80 80),(R (R Z5787 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1593 93),Z6753,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R Z7634 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4801 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1091 u81 81),Z6156,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 Z1951 104),Z6895,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u120 Z2868 120)⟩,⟨⟨(R Z295 u72 72),(R (R Z4999 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1347,Z6426,Z1347,Z1347⟩,⟨Z2219,Z7154,Z2219,Z2219⟩,Z3234⟩,⟨⟨Z545,(R (R Z5491 u60 60) u124 124),Z545,Z545⟩,⟨(R u93 Z1488 93),Z6630,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z7512,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3563⟩,⟨⟨Z724,Z5956,Z724,Z724⟩,⟨Z1723,Z6800,Z1723,Z1723⟩,⟨(R u113 Z2549 113),(R Z7667 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4824 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),Z6212,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6962,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z2946⟩,⟨⟨(R u65 Z440 65),(R (R Z5070 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,(R Z6468 u88 88),Z1380,Z1380⟩,⟨Z2242,Z7242,Z2242,Z2242⟩,(R u120 Z3298 120)⟩,⟨⟨(R u16 Z566 16),Z5618,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1507 29),Z6684,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z7554,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3635⟩,⟨⟨(R u16 Z793 16),Z5992,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1789 u33 33),(R Z6822 u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2589 49),Z7699,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3880⟩⟩,⟨⟨⟨Z141,(R (R Z4853 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1195 u88 88),Z6270,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2156,Z7008,Z2156,Z2156⟩,Z2999⟩,⟨⟨Z489,Z5213,Z489,Z489⟩,⟨Z1408,Z6512,Z1408,Z1408⟩,⟨Z2272,Z7318,Z2272,Z2272⟩,Z3335⟩,⟨⟨Z589,Z5732,Z589,Z589⟩,⟨(R u29 Z1554 29),Z6725,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z7588,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3684⟩,⟨⟨Z980,Z6036,Z980,Z980⟩,⟨Z1834,Z6842,Z1834,Z1834⟩,⟨(R (R Z2678 u84 84) u124 124),Z7751,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R (R Z4745 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4771 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1003 20),(R Z6122 u88 88),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1864,Z6871,Z1864,Z1864⟩,⟨Z2778,Z7790,Z2778,Z2778⟩⟩,⟨⟨(R Z268 u8 8),Z4904,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1315,Z6386,Z1315,Z1315⟩,⟨Z2188,(R Z7108 u88 88),Z2188,Z2188⟩,Z3179⟩,⟨⟨Z519,Z5422,Z519,Z519⟩,⟨(R (R Z1461 u84 84) u124 124),Z6574,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z7498,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5816,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u16 Z1623 16),Z6766,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),(R Z7641 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4806 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z6182,Z1108,Z1108⟩,⟨(R u104 Z1962 104),(R Z6920 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u120 (R u104 Z2874 104) 120)⟩,⟨⟨Z300,(R (R Z5009 u60 60) u124 124),Z300,Z300⟩,⟨Z1354,Z6434,Z1354,Z1354⟩,⟨Z2224,Z7177,Z2224,Z2224⟩,Z3259⟩,⟨⟨Z550,(R (R Z5529 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1492 93),Z6652,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z7521,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3577⟩,⟨⟨(R Z772 u80 80),Z5964,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1749,Z6805,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z7672 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4831 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1152,Z6231,Z1152,Z1152⟩,⟨Z2083,(R Z6973 u88 88),Z2083,Z2083⟩,Z2978⟩,⟨⟨Z455,(R (R Z5099 u60 60) u124 124),Z455,Z455⟩,⟨Z1384,(R Z6476 u88 88),Z1384,Z1384⟩,⟨Z2247,Z7251,Z2247,Z2247⟩,(R u120 Z3305 120)⟩,⟨⟨(R u16 Z571 16),Z5654,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1527 93),Z6705,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,(R Z7567 u88 88),Z2382,Z2382⟩,Z3642⟩,⟨⟨(R Z908 u17 17),Z6004,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6827 u88 88),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z7726,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3884⟩⟩,⟨⟨⟨Z182,(R (R Z4858 u8 8) u72 72),Z182,Z182⟩,⟨(R Z1199 u88 88),Z6280,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2164,Z7022,Z2164,Z2164⟩,Z3042⟩,⟨⟨Z497,Z5252,Z497,Z497⟩,⟨Z1412,Z6524,Z1412,Z1412⟩,⟨Z2279,(R Z7336 u88 88),Z2279,Z2279⟩,Z3359⟩,⟨⟨Z599,Z5738,Z599,Z599⟩,⟨(R u29 Z1565 29),Z6729,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z7599,Z2435,Z2435⟩,Z3716⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z6056 u88 88),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1848,Z6846,Z1848,Z1848⟩,⟨(R u113 Z2714 113),Z7757,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4750 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4777 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1007 20),Z6130,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6876,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u120 Z2817 120),Z7822,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z281,Z4919,Z281,Z281⟩,⟨Z1328,Z6406,Z1328,Z1328⟩,⟨Z2198,Z7128,Z2198,Z2198⟩,Z3205⟩,⟨⟨Z534,Z5457,Z534,Z534⟩,⟨(R (R Z1465 u84 84) u124 124),Z6582,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2321 109),(R Z7503 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨(R u16 Z682 16),(R (R Z5851 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1628,Z6773,Z1628,Z1628⟩,⟨(R u49 Z2523 49),(R Z7647 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4813 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z6192,Z1119,Z1119⟩,⟨Z1975,Z6949,Z1975,Z1975⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨Z343,Z5036,Z343,Z343⟩,⟨Z1358,Z6448,Z1358,Z1358⟩,⟨Z2232,Z7206,Z2232,Z2232⟩,Z3264⟩,⟨⟨Z557,(R (R Z5556 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1496 93),Z6660,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2339 45),Z7533,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3594⟩,⟨⟨(R u16 Z778 16),Z5976,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1756,Z6811,Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R Z7681 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4838 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z6246 u88 88),Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z6991,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2990⟩,⟨⟨Z475,(R (R Z5154 u60 60) u124 124),Z475,Z475⟩,⟨Z1392,(R Z6484 u88 88),Z1392,Z1392⟩,⟨Z2257,Z7263,Z2257,Z2257⟩,Z3318⟩,⟨⟨(R u16 Z576 16),(R (R Z5669 u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1531 93),Z6714,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7572 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3649⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6012,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1820,Z6832,Z1820,Z1820⟩,⟨(R u113 Z2613 113),Z7736,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4869 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1206 20),Z6350,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2175,Z7036,Z2175,Z2175⟩,(R Z3047 u124 124)⟩,⟨⟨Z501,(R (R Z5265 u60 60) u124 124),Z501,Z501⟩,⟨Z1416,Z6536,Z1416,Z1416⟩,⟨(R Z2289 u124 124),Z7377,(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3413⟩,⟨⟨Z606,(R (R Z5750 u60 60) u124 124),Z606,Z606⟩,⟨(R u29 Z1569 29),(R Z6736 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2456 u40 40),Z7617,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3722⟩,⟨⟨(R u20 Z991 20),Z6068,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1852,Z6851,Z1852,Z1852⟩,⟨Z2734,Z7761,Z2734,Z2734⟩,(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4782 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z6146,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1945 u40 40),(R Z6889 u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2828,Z7835,Z2828,Z2828⟩⟩,⟨⟨Z291,Z4960,Z291,Z291⟩,⟨Z1336,Z6414,Z1336,Z1336⟩,⟨Z2212,Z7138,Z2212,Z2212⟩,Z3209⟩,⟨⟨Z539,Z5476,Z539,Z539⟩,⟨(R u93 Z1484 93),Z6592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z7508 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3530⟩,⟨⟨(R Z719 u80 80),(R (R Z5867 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6794 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z7654 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩⟩,⟨⟨⟨Z87,(R (R Z4817 u8 8) u72 72),Z87,Z87⟩,⟨Z1140,Z6200,Z1140,Z1140⟩,⟨(R (R u39 Z1999 39) u40 40),Z6954,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5055 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1368,(R Z6456 u88 88),Z1368,Z1368⟩,⟨Z2238,(R Z7227 u88 88),Z2238,Z2238⟩,Z3280⟩,⟨⟨Z562,(R (R Z5585 u60 60) u124 124),Z562,Z562⟩,⟨(R u29 Z1502 29),Z6678,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z7547,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3619⟩,⟨⟨(R u16 Z784 16),(R Z5984 u88 88),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1762 u97 97),Z6817,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2577 49),Z7691,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4847 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,Z6256,Z1174,Z1174⟩,⟨Z2136,Z7002,Z2136,Z2136⟩,(R Z2995 u124 124)⟩,⟨⟨Z483,Z5181,Z483,Z483⟩,⟨Z1396,Z6496,Z1396,Z1396⟩,⟨(R Z2267 u60 60),Z7285,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3323⟩,⟨⟨Z581,(R (R Z5705 u60 60) u124 124),Z581,Z581⟩,⟨(R u93 Z1535 93),(R Z6719 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7579,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3677⟩,⟨⟨(R Z934 u81 81),Z6020,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1827,Z6837,Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z7740,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z6362,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,Z7082,Z2179,Z2179⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z506,(R (R Z5282 u60 60) u124 124),Z506,Z506⟩,⟨Z1425,Z6548,Z1425,Z1425⟩,⟨(R Z2294 u124 124),Z7390,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3427⟩,⟨⟨(R Z613 u80 80),(R (R Z5771 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1583 93),Z6742,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u104 Z2478 104),Z7625,(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3730⟩,⟨⟨(R u20 Z995 20),Z6080,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u104 Z1856 104),Z6855,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u120 Z2762 120),Z7778,(R u120 Z2762 120),(R u120 Z2762 120)⟩,(R (R Z4759 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4767 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1000 20),Z6118,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u104 Z1861 104),Z6867,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u120 Z2775 120),Z7785,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z244,(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),Z244,Z244⟩,⟨(R u93 Z1299 93),Z6378,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,Z7100,Z2185,Z2185⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z511,(R (R Z5311 u60 60) u124 124),Z511,Z511⟩,⟨Z1445,Z6560,Z1445,Z1445⟩,⟨(R u109 Z2314 109),Z7494,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5799 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z6757,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),(R Z7636 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4802 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z6162,Z1095,Z1095⟩,⟨(R u104 Z1954 104),Z6901,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u120 (R u104 Z2869 104) 120)⟩,⟨⟨(R Z296 u72 72),Z5005,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1348,Z6428,Z1348,Z1348⟩,⟨Z2220,Z7165,Z2220,Z2220⟩,Z3235⟩,⟨⟨Z546,(R (R Z5500 u60 60) u124 124),Z546,Z546⟩,⟨(R u93 Z1489 93),Z6632,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z7513,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3566⟩,⟨⟨(R u16 Z729 16),Z5958,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1733 u33 33),Z6801,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2550 113),(R Z7668 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4825 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z6214,Z1146,Z1146⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6965,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z2965⟩,⟨⟨(R u65 Z441 65),Z5071,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,(R Z6470 u88 88),Z1381,Z1381⟩,⟨Z2243,Z7243,Z2243,Z2243⟩,(R u120 Z3299 120)⟩,⟨⟨Z567,(R (R Z5635 u60 60) u124 124),Z567,Z567⟩,⟨(R u29 Z1508 29),Z6694,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z7555,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3637⟩,⟨⟨(R u16 Z796 16),Z5994,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1799,(R Z6823 u88 88),Z1799,Z1799⟩,⟨(R u49 Z2590 49),Z7702,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4854 u8 8) u72 72),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1196 u88 88),Z6272,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2157,Z7016,Z2157,Z2157⟩,Z3018⟩,⟨⟨Z491,(R (R Z5219 u60 60) u124 124),Z491,Z491⟩,⟨Z1409,Z6514,Z1409,Z1409⟩,⟨Z2273,Z7323,Z2273,Z2273⟩,Z3337⟩,⟨⟨Z593,Z5733,Z593,Z593⟩,⟨(R u29 Z1555 29),Z6726,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z7591,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3707⟩,⟨⟨Z981,Z6046,Z981,Z981⟩,⟨Z1838,Z6843,Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z7752,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4746 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4772 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1004 20),(R Z6124 u88 88),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1868,Z6872,Z1868,Z1868⟩,⟨Z2787,Z7794,Z2787,Z2787⟩⟩,⟨⟨(R Z269 u8 8),Z4910,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1321,Z6400,Z1321,Z1321⟩,⟨Z2189,(R Z7111 u88 88),Z2189,Z2189⟩,Z3181⟩,⟨⟨Z522,Z5437,Z522,Z522⟩,⟨(R Z1462 u124 124),Z6576,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2318 109),Z7500,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5840 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1624,(R Z6767 u88 88),Z1624,Z1624⟩,⟨(R u113 Z2515 113),(R Z7643 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1109,Z6184,Z1109,Z1109⟩,⟨(R u104 Z1963 104),Z6926,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u120 (R u104 Z2878 104) 120)⟩,⟨⟨(R u39 Z320 39),Z5011,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1355,Z6436,Z1355,Z1355⟩,⟨Z2225,Z7183,Z2225,Z2225⟩,Z3260⟩,⟨⟨Z551,Z5531,Z551,Z551⟩,⟨(R u93 Z1493 93),Z6654,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z7522,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3589⟩,⟨⟨(R Z773 u80 80),Z5966,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1751,(R Z6806 u88 88),Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R Z7673 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4833 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z6232,Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R Z6975 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2979⟩,⟨⟨Z459,Z5131,Z459,Z459⟩,⟨Z1385,(R Z6478 u88 88),Z1385,Z1385⟩,⟨Z2249,Z7255,Z2249,Z2249⟩,Z3306⟩,⟨⟨(R u16 Z572 16),Z5656,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1528 93),Z6708,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),(R Z7568 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3644⟩,⟨⟨Z926,Z6006,Z926,Z926⟩,⟨(R Z1815 u97 97),(R Z6828 u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2604 113),Z7730,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4859 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1200,Z6284,Z1200,Z1200⟩,⟨Z2166,Z7024,Z2166,Z2166⟩,Z3044⟩,⟨⟨Z498,(R (R Z5255 u60 60) u124 124),Z498,Z498⟩,⟨Z1413,Z6528,Z1413,Z1413⟩,⟨Z2281,(R Z7341 u88 88),Z2281,Z2281⟩,Z3375⟩,⟨⟨Z600,(R (R Z5740 u60 60) u124 124),Z600,Z600⟩,⟨(R u29 Z1566 29),Z6730,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2445 16),Z7612,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3718⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6062,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u104 Z1849 104),Z6847,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2719 113),Z7758,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4778 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1008 20),Z6134,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1924,Z6877,Z1924,Z1924⟩,⟨(R u120 Z2818 120),Z7825,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z282,Z4920,Z282,Z282⟩,⟨Z1329,Z6408,Z1329,Z1329⟩,⟨Z2199,Z7130,Z2199,Z2199⟩,Z3206⟩,⟨⟨Z535,(R (R Z5461 u60 60) u124 124),Z535,Z535⟩,⟨(R u29 Z1473 29),Z6584,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R Z7505 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨Z696,Z5852,Z696,Z696⟩,⟨(R (R Z1653 u80 80) u88 88),Z6774,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z7650 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4814 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1120,Z6194,Z1120,Z1120⟩,⟨(R u39 Z1989 39),Z6950,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5039 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1359,(R Z6450 u88 88),Z1359,Z1359⟩,⟨Z2235,Z7208,Z2235,Z2235⟩,Z3267⟩,⟨⟨Z559,(R (R Z5569 u60 60) u124 124),Z559,Z559⟩,⟨(R u93 Z1497 93),Z6664,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z7534,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3596⟩,⟨⟨(R u16 Z780 16),Z5978,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1759 u97 97),Z6812,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2558 113),(R Z7684 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4840 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1169,(R Z6248 u88 88),Z1169,Z1169⟩,⟨(R u109 Z2121 109),Z6992,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2991⟩,⟨⟨Z478,Z5158,Z478,Z478⟩,⟨Z1393,(R Z6486 u88 88),Z1393,Z1393⟩,⟨Z2260,Z7276,Z2260,Z2260⟩,Z3319⟩,⟨⟨(R u16 Z577 16),(R (R Z5690 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1532 93),Z6715,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R Z7573 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3651⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6014,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1821,Z6833,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z7737,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u20 Z1212 20),Z6352,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2176,Z7061,Z2176,Z2176⟩,(R Z3048 u124 124)⟩,⟨⟨Z502,Z5266,Z502,Z502⟩,⟨(R u20 Z1418 20),Z6542,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2291 u124 124),Z7381,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3417⟩,⟨⟨Z607,(R (R Z5751 u60 60) u124 124),Z607,Z607⟩,⟨(R u93 Z1580 93),Z6738,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 Z2466 104),Z7618,(R u104 Z2466 104),(R u104 Z2466 104)⟩,Z3725⟩,⟨⟨(R u20 Z992 20),Z6074,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1853,Z6852,Z1853,Z1853⟩,⟨Z2742,Z7762,Z2742,Z2742⟩,(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4783 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z6148,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1946 u40 40),Z6891,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2831,Z7844,Z2831,Z2831⟩⟩,⟨⟨Z292,Z4965,Z292,Z292⟩,⟨Z1343,Z6416,Z1343,Z1343⟩,⟨Z2213,Z7139,Z2213,Z2213⟩,Z3216⟩,⟨⟨Z542,(R (R Z5478 u60 60) u124 124),Z542,Z542⟩,⟨(R u93 Z1485 93),Z6594,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z7509 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3531⟩,⟨⟨(R Z720 u80 80),Z5868,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6795,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z7655 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3799⟩⟩,⟨⟨⟨Z88,(R (R Z4819 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1142 u88 88),Z6206,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u39 Z2001 39) u40 40),Z6958,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z352 u103 103),Z5056,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1369,(R Z6458 u88 88),Z1369,Z1369⟩,⟨Z2239,Z7238,Z2239,Z2239⟩,(R u120 Z3292 120)⟩,⟨⟨Z563,(R (R Z5605 u60 60) u124 124),Z563,Z563⟩,⟨(R u29 Z1503 29),Z6681,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z7550,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3620⟩,⟨⟨(R u16 Z787 16),Z5986,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1763 u97 97),(R Z6818 u88 88),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2578 49),Z7694,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4849 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,Z6258,Z1186,Z1186⟩,⟨Z2150,Z7003,Z2150,Z2150⟩,(R Z2996 u124 124)⟩,⟨⟨Z485,(R (R Z5190 u60 60) u124 124),Z485,Z485⟩,⟨Z1402,Z6500,Z1402,Z1402⟩,⟨(R Z2268 u60 60),(R Z7308 u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3325⟩,⟨⟨(R u16 Z582 16),(R (R Z5706 u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1536 93),Z6721,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z7581,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3680⟩,⟨⟨(R u20 Z941 20),Z6022,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1828,Z6838,Z1828,Z1828⟩,⟨Z2628,Z7748,Z2628,Z2628⟩,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4887 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),Z6366,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R Z7083 u88 88),Z2180,Z2180⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z507,(R (R Z5295 u60 60) u124 124),Z507,Z507⟩,⟨(R u20 Z1427 20),Z6550,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2302 45),Z7395,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3432⟩,⟨⟨(R Z614 u80 80),(R (R Z5776 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1590 93),Z6745,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),Z7629,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3733⟩,⟨⟨(R u20 Z996 20),Z6082,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u104 Z1857 104),Z6863,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2764 120),Z7779,(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R (R Z4761 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22650 ok22650)
