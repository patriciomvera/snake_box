import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 1269907) (lf 105564793733166) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 9076536752677232869390) (lf 4362592287) (lf 4362592287)) (lf 16577781959)) (node (node (lf 84122371432583) (lf 117657408552976) (lf 84122371432583) (lf 84122371432583)) (node (lf 90671650296583557193433100) (lf 1044920335097200652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564237449) (lf 140750642741316) (lf 14564237449) (lf 14564237449)) (lf 132507192074417)) (node (node (lf 9346855575561) (lf 131951596797976) (lf 9346855575561) (lf 9346855575561)) (node (lf 132504104607919) (lf 747687708499165220) (lf 132504104607919) (lf 132504104607919)) (lf 103366625961301253300994070) (lf 2056427)) (node (node (lf 1237015) (lf 7084360459103108497438) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 118757658394704) (lf 100617327796375) (lf 100617327796375)) (lf 1826975) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 105014031999119) (lf 7896071254737473241142) (lf 105014031999119) (lf 105014031999119)) (node (lf 70922862534705) (lf 96767089967126) (lf 70922862534705) (lf 70922862534705)) (lf 7449976939)) (node (node (lf 24740957888523) (lf 8855256889685120040976) (lf 24740957888523) (lf 24740957888523)) (node (lf 8707709976289488437388) (lf 1071941932995690510) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15839297676) (lf 135255768875116) (lf 15839297676) (lf 15839297676)) (lf 9224480056519836713138)) (node (node (lf 792713258540826760) (lf 1277980) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11289920813158069854226) (lf 1130522264866586662) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 53332287332377) (lf 3219847)) (node (node (lf 118207768879239) (lf 100067101294636) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288719541) (lf 1130538762775740532) (lf 106115288719541) (lf 106115288719541)) (lf 942181) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 125355869642884) (lf 117661971955796) (lf 125355869642884) (lf 125355869642884)) (node (lf 178127595274309) (lf 107763145932836) (lf 178127595274309) (lf 178127595274309)) (lf 1080994218402152620)) (node (node (lf 11611021453) (lf 86871619387416) (lf 11611021453) (lf 11611021453)) (node (lf 105015240155303) (lf 16845553686) (lf 105015240155303) (lf 105015240155303)) (node (lf 1513271053890756624) (lf 8560172045895129923620) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 13798700558169410289718)) (node (node (lf 15944596496403) (lf 7896017197248293535772) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593337364) (lf 1130533260654116912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 778333) (lf 3293449)) (node (node (lf 13745439023113) (lf 116561118134336) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 90169349013516) (lf 1564861) (lf 1564861)) (lf 7852564549) (lf 3440961))) (node (node (node (lf 11208302727) (lf 6346382602065745772560) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 698139315498287116) (lf 3154485291) (lf 3154485291)) (node (lf 1468229559387742214) (lf 107763951239216) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 62129856946281)) (node (node (lf 96216999387275) (lf 7896017195049270280216) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622125) (lf 16845946950) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632852) (lf 9002983982254581809200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248985305)) (node (node (lf 117110136283283) (lf 94568603549726) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 1071964473856475204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510321749) (lf 3277079)) (node (node (lf 119307280507017) (lf 7896017206044386557996) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 8560027917512914272268) (lf 1548349) (lf 1548349)) (lf 7986815079) (lf 3244363)))) (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (node (lf 10478164998020038606860) (lf 131953073193006) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516151) (lf 9932767252) (lf 516151) (lf 516151)) (lf 1621357445551800420)) (node (node (lf 9731907717) (lf 7084324422609508073488) (lf 9731907717) (lf 9731907717)) (node (lf 130303739125901) (lf 1107970729880502284) (lf 130303739125901) (lf 130303739125901)) (node (lf 118760544960648) (lf 14496235600) (lf 118760544960648) (lf 118760544960648)) (lf 141303419347121)) (node (node (lf 44531361898505) (lf 7084261378811794538524) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030833297) (lf 972867689868099620) (lf 132503030833297) (lf 132503030833297)) (lf 135804250415303) (lf 1720439936224313406)) (node (node (lf 47832447000599) (lf 98966650126366) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 138004682096720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 70925010280529) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459918) (lf 116560447045686) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664705568816) (lf 135249997512726) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1126030764565946538)) (node (node (lf 9887652990688889487364) (lf 105562780467216) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060943) (lf 10403086356) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966907023) (lf 135256305746036) (lf 14966907023) (lf 14966907023)) (lf 16443662549)) (node (node (lf 96766755192968) (lf 7084324429206577840156) (lf 96766755192968) (lf 96766755192968)) (node (lf 12282388627) (lf 1071947981182058534) (lf 12282388627) (lf 12282388627)) (lf 1549291054346960920) (lf 3293443)) (node (node (lf 118209782145171) (lf 131952938975276) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 6124994647185017716744) (lf 12953526455) (lf 12953526455)) (lf 1925349) (lf 3211577))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 1324087980348203014) (lf 10402988040) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1745093) (lf 127554355527716) (lf 1745093) (lf 1745093)) (lf 7449960495)) (node (node (lf 11611119757) (lf 123155503644696) (lf 11611119757) (lf 11611119757)) (node (lf 131404458762415) (lf 792718756635082774) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430150867) (lf 9076680879959936892964) (lf 14430150867) (lf 14430150867)) (lf 16577781943)) (node (node (lf 46731190542357) (lf 7822239228152575868956) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 1130538758212337712) (lf 103916265447589) (lf 103916265447589)) (lf 12765570287955020955674) (lf 3244301)) (node (node (lf 48929945346057) (lf 1736788) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056381) (lf 108861046964236) (lf 2056381) (lf 2056381)) (lf 16443580645) (lf 3547567))) (node (node (node (lf 13355835527) (lf 7822122127965194256400) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 738675560435449868) (lf 11611234443) (lf 11611234443)) (node (lf 1630343) (lf 127555160834096) (lf 1630343) (lf 1630343)) (lf 62129856716849)) (node (node (lf 96217938927759) (lf 7896026202248525037592) (lf 96217938927759) (lf 96217938927759)) (node (lf 62126769446959) (lf 16846094424) (lf 62126769446959) (lf 62126769446959)) (lf 9003002018649834406084) (lf 16443449529)) (node (node (lf 99516071190661) (lf 116558836432926) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772698647) (lf 108862053679174) (lf 31339772698647) (lf 31339772698647)) (lf 1810645) (lf 3391773)) (node (node (lf 828746454143238280) (lf 7896026213243641315372) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 90169483231246) (lf 4094074925) (lf 4094074925)) (lf 7449927751) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 105565196386356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 6125057704176870785044) (lf 12953575607) (lf 12953575607)) (lf 197919610052710)) (node (node (lf 1138699) (lf 7084333429808762830864) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 10403037198) (lf 130304007577741) (lf 130304007577741)) (node (lf 127557845942408) (lf 127557845188696) (lf 127557845942408) (lf 127557845942408)) (lf 1153054011731837104)) (node (node (lf 44533509398541) (lf 86871887822876) (lf 44533509398541) (lf 44533509398541)) (node (lf 1080961229026328720) (lf 792724804284579878) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 9076798002144061571222) (lf 8657838145)) (node (node (lf 84023517546404981246148614) (lf 105563719991326) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 1130533263338471512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12987084341976450662480) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3162487) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 8265096213702441074752) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 7231862349700968775702) (lf 141300197695665) (lf 141300197695665)) (lf 1639371844329701420)) (node (node (lf 95118293049483) (lf 131951059927056) (lf 95118293049483) (lf 95118293049483)) (node (lf 61027123585063) (lf 1130500273425743892) (lf 61027123585063) (lf 61027123585063)) (node (lf 14899789966) (lf 7231871364596804927524) (lf 14899789966) (lf 14899789966)) (lf 16443416757)) (node (node (lf 3422724115) (lf 94568469331996) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579237) (lf 1130504673351368752) (lf 31339638579237) (lf 31339638579237)) (lf 1777879) (lf 3449251)) (node (node (lf 118209782145159) (lf 131953073193006) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416622745) (lf 118756383326216) (lf 12416622745) (lf 12416622745)) (lf 133056612319460) (lf 3391803))) (node (node (node (lf 1543626759) (lf 5829855753602429288464) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 1130504670667014152) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295801989) (lf 135250937036836) (lf 14295801989) (lf 14295801989)) (lf 132507192090799)) (node (node (lf 17043571204103) (lf 7084324427007554584600) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384938639) (lf 16845668388) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 8560262117887677497380) (lf 14430134419) (lf 14430134419)) (lf 16577896681)) (node (node (lf 46732801187861) (lf 8855301932278463594524) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 101165472284728) (lf 103915996881045) (lf 103915996881045)) (lf 1810587) (lf 3408145)) (node (node (lf 48932092846101) (lf 1835104) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056383) (lf 129751768203276) (lf 2056383) (lf 2056383)) (lf 15906676933) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 7822131135164449013776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981860438154) (lf 1130500272888872972) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430036103) (lf 140749300564016) (lf 14430036103) (lf 14430036103)) (lf 70926084153425)) (node (node (lf 10671480971) (lf 7896071238244798824472) (lf 10671480971) (lf 10671480971)) (node (lf 62125695672337) (lf 16846258284) (lf 62125695672337) (lf 62125695672337)) (lf 9003002018649834291348) (lf 15638143161)) (node (node (lf 117108525670533) (lf 6641602572536254922782) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258007) (lf 1044943975603830854) (lf 65424633258007) (lf 65424633258007)) (lf 794719) (lf 3522845)) (node (node (lf 972878684850667656) (lf 105564659515436) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559213) (lf 135249460641806) (lf 12953559213) (lf 12953559213)) (lf 6912794663) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 8855401024664405458996) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8560027921910960783380) (lf 12819292319) (lf 12819292319)) (lf 1908967)) (node (node (lf 11476770955) (lf 7822230214356251344912) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 882790748645785614) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906414733) (lf 135254426697816) (lf 15906414733) (lf 15906414733)) (lf 7852679219)) (node (node (lf 79724190736521) (lf 100066027552796) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 891803996086911014) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 141303352131776)) (node (node (lf 87421443301511) (lf 117658348077086) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 1130538761970434152) (lf 35737953558553) (lf 35737953558553)) (lf 140752589668568) (lf 3506479))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 8855401031261475225664) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 7305658333195195957270) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16175177957)) (node (node (lf 95117487743109) (lf 7895909108658213191704) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 85222083919892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 7969822192339821985828) (lf 62128917192721) (lf 62128917192721)) (lf 7986896983)) (node (node (lf 14161191059) (lf 95667980976156) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 96767425773616) (lf 31339638464533) (lf 31339638464533)) (lf 14564368537) (lf 3178761)) (node (node (lf 7896026202252887867526) (lf 105565330604086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 7969786148149640167432) (lf 499755) (lf 499755)) (lf 7047258149) (lf 3522875))) (node (node (node (lf 4764917767) (lf 7895891089861657165840) (lf 4764917767) (lf 4764917767)) (node (lf 126455515504774) (lf 1130533257969762312) (lf 126455515504774) (lf 126455515504774)) (node (lf 1630279) (lf 118758396592166) (lf 1630279) (lf 1630279)) (lf 16040943791)) (node (node (lf 9961376916589078724614) (lf 7895990173451506008088) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8781505959783715651726) (lf 11812429872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 972874282441506864) (lf 64327403610181) (lf 64327403610181)) (lf 17249001657)) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 1130534360702631992) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2056403) (lf 3178773)) (node (node (lf 84122774184073) (lf 8855220876281263800364) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 6789140486433576091660) (lf 1400987) (lf 1400987)) (lf 15369543845) (lf 3227975))) (node (node (node (lf 1188959098322862084) (lf 98965710602256) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055082509) (lf 891797947766325260) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143175) (lf 140749837434936) (lf 15638143175) (lf 15638143175)) (lf 132507192107241)) (node (node (lf 11745222791) (lf 8855392002071987912728) (lf 11745222791) (lf 11745222791)) (node (lf 106114751783085) (lf 16510050422) (lf 106114751783085) (lf 106114751783085)) (lf 48934106488855) (lf 1108019664322756792)) (node (node (lf 7822230220957885309074) (lf 94568603549726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957927) (lf 1130534361642156102) (lf 101717107957927) (lf 101717107957927)) (lf 778271) (lf 3473695)) (node (node (lf 253979) (lf 98967723868206) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 7231862345302922264590) (lf 12684992669) (lf 12684992669)) (lf 15638257831) (lf 3277145))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 1269899) (lf 7896161322331974303790) (lf 1269899) (lf 1269899)) (node (lf 532543) (lf 7969786151448175050766) (lf 532543) (lf 532543)) (lf 16577781927)) (node (node (lf 9731907719) (lf 131951059927056) (lf 9731907719) (lf 9731907719)) (node (lf 90673421238059478307651620) (lf 1130531059214909452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15637979273) (lf 13288210502) (lf 15637979273) (lf 15637979273)) (lf 141303419363505)) (node (node (lf 26939175854093) (lf 86871887822876) (lf 26939175854093) (lf 26939175854093)) (node (lf 132503030849681) (lf 792723704772952100) (lf 132503030849681) (lf 132503030849681)) (lf 103367511432038939215151126) (lf 8658018415)) (node (node (lf 30238650343447) (lf 7822230222052832739358) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 138004279394384) (lf 105015642742935) (lf 105015642742935)) (lf 1843297) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 855771350710796430) (lf 8855301946572114755638) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806208975238779568176) (lf 108861718052886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449960523)) (node (node (lf 24740957921293) (lf 100065222246416) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 1130534357884059662) (lf 1433647) (lf 1433647)) (node (lf 15839494284) (lf 140753327095916) (lf 15839494284) (lf 15839494284)) (lf 2007157)) (node (node (lf 79724123619464) (lf 6420241642551826022428) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282405043) (lf 1044926383417786406) (lf 12282405043) (lf 12282405043)) (lf 1549291054346977364) (lf 3227907)) (node (node (lf 118209782161559) (lf 105564659515436) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107974297) (lf 76974940848136) (lf 101717107974297) (lf 101717107974297)) (lf 942187) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 125356406513796) (lf 131955623329876) (lf 125356406513796) (lf 125356406513796)) (node (lf 178126521409540) (lf 108862657576996) (lf 178126521409540) (lf 178126521409540)) (lf 1957999)) (node (node (lf 95118293049477) (lf 100065759117336) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 738675561106538518) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513271053890756624) (lf 8707745998485074772004) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16577880279)) (node (node (lf 29139004465171) (lf 8855247889082935050268) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 1071953478740197424) (lf 101716973740197) (lf 101716973740197)) (lf 761939) (lf 3326217)) (node (node (lf 31337759301653) (lf 1572928) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 91268860657676) (lf 1548467) (lf 1548467)) (lf 7852564517) (lf 3473729))) (node (node (node (lf 13355786375) (lf 6641530507245635469328) (lf 13355786375) (lf 13355786375)) (node (lf 3020251147) (lf 1130484879725854732) (lf 3020251147) (lf 3020251147)) (node (lf 1468229559387742214) (lf 108863462883376) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 62129856946225)) (node (node (lf 9731956875) (lf 8855247886883911794712) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365777) (lf 1269840) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307530437) (lf 9076770958549554233392) (lf 119311307530437) (lf 119311307530437)) (lf 17248985273)) (node (node (lf 86321931657349) (lf 95668115193886) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 1098986071620747332) (lf 1499191) (lf 1499191)) (lf 6510321693) (lf 3326231)) (node (node (lf 101715094446217) (lf 8855247897879028072492) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 9076536751577721241612) (lf 4362575925) (lf 4362575925)) (lf 7047274567) (lf 3293515)))) (node (node (node (node (lf 155659) (lf 3162467) (lf 155659) (lf 155659)) (node (lf 103914386137229) (lf 100067638165556) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 118757188632596) (lf 4228243487) (lf 4228243487)) (lf 1621357445551800420)) (node (node (lf 10268778629) (lf 7822194185559232315408) (lf 10268778629) (lf 10268778629)) (node (lf 103915728511141) (lf 1130538755796418572) (lf 103915728511141) (lf 103915728511141)) (node (lf 127556637982856) (lf 15838576720) (lf 127556637982856) (lf 127556637982856)) (lf 141303419314353)) (node (node (lf 44533509398543) (lf 7822131141761518780444) (lf 44533509398543) (lf 44533509398543)) (node (lf 132504104607889) (lf 1071946881670430756) (lf 132504104607889) (lf 132504104607889)) (lf 119311441649815) (lf 2105473)) (node (node (lf 30238650327059) (lf 100066161770526) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 138005084799056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738600517712) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 117659958689846) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664571351088) (lf 140747555733526) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1941613)) (node (node (lf 86321394720907) (lf 8855391997673941401616) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 738675560972320788) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040648847) (lf 140753863966836) (lf 16040648847) (lf 16040648847)) (lf 16443662517)) (node (node (lf 96766755176584) (lf 7822194192156302082076) (lf 96766755176584) (lf 96766755176584)) (node (lf 16308953267) (lf 1130534359494672422) (lf 16308953267) (lf 16308953267)) (lf 14564384981) (lf 3318163)) (node (node (lf 100615985488007) (lf 1409068) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 7305586267904576503816) (lf 12416639129) (lf 12416639129)) (lf 1925351) (lf 3277113))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 1324114368627269638) (lf 16845438984) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1876165) (lf 129753378816036) (lf 1876165) (lf 1876165)) (lf 7449927727)) (node (node (lf 6346382602072256233604) (lf 131951596797976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403519221903) (lf 882790749182656534) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309199059) (lf 9445615761434799013924) (lf 16309199059) (lf 16309199059)) (lf 16577650871)) (node (node (lf 46732801155093) (lf 100066027552796) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 1153059505128341552) (lf 101716973625493) (lf 101716973625493)) (lf 1827037) (lf 3162383)) (node (node (lf 48932092846103) (lf 123159664394326) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564851) (lf 9395896332) (lf 1564851) (lf 1564851)) (lf 15638241477) (lf 3178821))) (node (node (node (lf 11208417415) (lf 8855139796094808195088) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 747682759690207244) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 129754184122416) (lf 15503909063) (lf 15503909063)) (lf 62129722695761)) (node (node (lf 10671497359) (lf 8855256894083166552088) (lf 10671497359) (lf 10671497359)) (node (lf 62125695688721) (lf 15570526312) (lf 62125695688721) (lf 62125695688721)) (lf 8117540287063797563540) (lf 17248887001)) (node (node (lf 117108257235077) (lf 131951999451166) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508519) (lf 138001997496390) (lf 65424767508519) (lf 65424767508519)) (lf 14832803997) (lf 3440925)) (node (node (lf 972861642219094152) (lf 100067101294636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 96766553096206) (lf 4094074909) (lf 4094074909)) (lf 7449927719) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 7896161325630509187124) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 6789140490831622602772) (lf 12953575599) (lf 12953575599)) (lf 197919610052708)) (node (node (lf 1006739467) (lf 7822203192758487072784) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 747682759824424974) (lf 130304812884133) (lf 130304812884133)) (node (lf 181426532737034) (lf 129756868477016) (lf 181426532737034) (lf 181426532737034)) (lf 1153054011731804336)) (node (node (lf 44533509398537) (lf 94568469331996) (lf 44533509398537) (lf 44533509398537)) (node (lf 8855301943827497320592) (lf 1130500274633703462) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 9076770979996205891734) (lf 70926084087873)) (node (node (lf 87421443301523) (lf 8855392005370522796062) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 1130538760896692312) (lf 1515577) (lf 1515577)) (lf 12987084341976316444752) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069726666756) (lf 8855392024062220468288) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 869299194305118384) (lf 7305649325995941199894) (lf 869299194305118384) (lf 869299194305118384)) (lf 16175177963)) (node (node (lf 10537246859) (lf 5829873772398985314328) (lf 10537246859) (lf 10537246859)) (node (lf 61026049777679) (lf 828747553519894548) (lf 61026049777679) (lf 61026049777679)) (node (lf 15973531790) (lf 7969741127546529169444) (lf 15973531790) (lf 15973531790)) (lf 134705544077493)) (node (node (lf 82814444134824463330082835) (lf 6715398554930970476572) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579221) (lf 882802294390292528) (lf 31339638579221) (lf 31339638579221)) (lf 14564384921) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 1425454) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 135249057988616) (lf 12953526425) (lf 12953526425)) (lf 7315726437) (lf 3440955))) (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 1130512367248523272) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369543813) (lf 140748495257636) (lf 15369543813) (lf 15369543813)) (lf 16175194343)) (node (node (lf 25840603766799) (lf 8855211858086892765208) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 11141341222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309182611) (lf 9076843009546522525732) (lf 16309182611) (lf 16309182611)) (lf 16577896633)) (node (node (lf 46732801122309) (lf 105563585773596) (lf 46732801122309) (lf 46732801122309)) (node (lf 134702859460757) (lf 972878684984377400) (lf 134702859460757) (lf 134702859460757)) (lf 1827027) (lf 3457297)) (node (node (lf 48932092846089) (lf 1966192) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466539) (lf 135249326424076) (lf 1466539) (lf 1466539)) (lf 15906676901) (lf 3342661))) (node (node (node (lf 1122313) (lf 86871082516496) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 828747552983023628) (lf 1417261) (lf 1417261)) (node (lf 14564253893) (lf 12348686392) (lf 14564253893) (lf 14564253893)) (lf 62129454063665)) (node (node (lf 11745222795) (lf 8265006119719660945432) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446929) (lf 15973179502) (lf 62126769446929) (lf 62126769446929)) (lf 1761367) (lf 1153056760913527000)) (node (node (lf 117110136348821) (lf 7084324430306089467934) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 1130531063107223622) (lf 65424633159703) (lf 65424633159703)) (lf 6510338079) (lf 3359007)) (node (node (lf 972878684850651272) (lf 116559775957036) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559197) (lf 140747018862606) (lf 12953559197) (lf 12953559197)) (lf 16040927463) (lf 3424599)))) (node (node (node (node (lf 80273610948740) (lf 3195245) (lf 80273610948740) (lf 80273610948740)) (node (lf 10551960965571011592206) (lf 117659824472116) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819226783) (lf 9002749779680795328532) (lf 12819226783) (lf 12819226783)) (lf 16175145189)) (node (node (lf 11476787339) (lf 98965710602256) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 891797947900542990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15906611341) (lf 140751984918616) (lf 15906611341) (lf 15906611341)) (lf 16577896691)) (node (node (lf 97316511015053) (lf 105563585773596) (lf 97316511015053) (lf 97316511015053)) (node (lf 3691421747) (lf 1130512369261789222) (lf 3691421747) (lf 3691421747)) (lf 53332287348821) (lf 3162371)) (node (node (lf 100615985504407) (lf 131951999451166) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 1130534364192292972) (lf 35737953542169) (lf 35737953542169)) (lf 140752589652184) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 117660629778496) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231119024) (lf 91270471270436) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132507057823917)) (node (node (lf 9731940485) (lf 8855139800492854706200) (lf 9731940485) (lf 9731940485)) (node (lf 97318524510375) (lf 972862741596012564) (lf 97318524510375) (lf 97318524510375)) (node (lf 184725470445649) (lf 8560118002699601379364) (lf 184725470445649) (lf 184725470445649)) (lf 7986896951)) (node (node (lf 14161207443) (lf 6715425576528734748700) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 138000521101360) (lf 64325255864357) (lf 64325255864357)) (lf 14564368537) (lf 3211529)) (node (node (lf 7896026205551489900678) (lf 117659958689846) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 6051171644292049518604) (lf 516147) (lf 516147)) (lf 7852630117) (lf 3350935))) (node (node (node (lf 4765048839) (lf 8855121781696298680336) (lf 4765048839) (lf 4765048839)) (node (lf 126456052375686) (lf 1130534357481406472) (lf 126456052375686) (lf 126456052375686)) (node (lf 179227241136199) (lf 135251071254566) (lf 179227241136199) (lf 179227241136199)) (lf 16040911023)) (node (node (lf 9961448974183116652550) (lf 8855220865286147522584) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 16845766704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 1153018270220681264) (lf 48933972254741) (lf 48933972254741)) (lf 16577798329)) (node (node (lf 117108257235091) (lf 8855401011470265925660) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 891820488761327684) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728667) (lf 3195157)) (node (node (lf 101715094462613) (lf 95669054717996) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 7231862344203410636812) (lf 2056363) (lf 2056363)) (lf 9003074085041038983332) (lf 3260743))) (node (node (node (lf 1188963496369373188) (lf 100065222246416) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59926672416805) (lf 1130512367516958732) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564253833) (lf 13153992772) (lf 14564253833) (lf 14564253833)) (lf 141303419363565)) (node (node (lf 11745353871) (lf 116558433779736) (lf 11745353871) (lf 11745353871)) (node (lf 97318524526737) (lf 16846340214) (lf 97318524526737) (lf 97318524526737)) (lf 65426915254295) (lf 1153056760108089528)) (node (node (lf 7822230218758660702340) (lf 7822203200455068467230) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 1130537660177088582) (lf 105015777091751) (lf 105015777091751)) (lf 1843423) (lf 3490079)) (node (node (lf 221203) (lf 100067235512366) (lf 221203) (lf 221203)) (node (lf 1564735) (lf 7305649321597894688782) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 1286173) (lf 116559910174766) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 6051207677487115059220) (lf 4228309039) (lf 4228309039)) (lf 15503777959)) (node (node (lf 10268778631) (lf 1179664) (lf 10268778631) (lf 10268778631)) (node (lf 90673421238059478307651596) (lf 1071941932861472780) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143113) (lf 135253218738246) (lf 15638143113) (lf 15638143113)) (lf 141303419347177)) (node (node (lf 44531361898509) (lf 6346391615862070296604) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751766673) (lf 828752501791981604) (lf 106114751766673) (lf 106114751766673)) (lf 119311441748167) (lf 1720445434319323198)) (node (node (lf 47830836387863) (lf 7896017198347805163550) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 138004547862608) (lf 135801968320663) (lf 135801968320663)) (lf 70925010313305) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 999886538786652302) (lf 105565330604086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705601592) (lf 10066984982) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040960235)) (node (node (lf 24740957888517) (lf 7822284257551779889168) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941189316623) (lf 1107970730014720014) (lf 26941189316623) (lf 26941189316623)) (node (lf 129757137633420) (lf 135255903092846) (lf 129757137633420) (lf 129757137633420)) (lf 64328208916533)) (node (node (lf 792713258540826760) (lf 6641602571436743295004) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170899) (lf 1130531060959739942) (lf 12148170899) (lf 12148170899)) (lf 1549287205854937112) (lf 3260675)) (node (node (lf 100615985488019) (lf 116559775957036) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 9076428662987640897544) (lf 12416639157) (lf 12416639157)) (lf 1594336947366314084) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682631049348) (lf 131955757547606) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178127595151364) (lf 11006509092) (lf 178127595151364) (lf 178127595151364)) (lf 7584211051)) (node (node (lf 10537246853) (lf 116558433779736) (lf 10537246853) (lf 10537246853)) (node (lf 131403519221927) (lf 747682760361295894) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 8781532974780047196196) (lf 1728595) (lf 1728595)) (lf 16577880247)) (node (node (lf 46731190509587) (lf 98966515908636) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740181) (lf 1130534360165761072) (lf 101716973740181) (lf 101716973740181)) (lf 761883) (lf 3178765)) (node (node (lf 48929945346069) (lf 123159530176596) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 96766418878476) (lf 1548459) (lf 1548459)) (lf 6778560549) (lf 3506497))) (node (node (node (lf 10134610055) (lf 6715317483540607893520) (lf 10134610055) (lf 10134610055)) (node (lf 7181017131) (lf 698140415009931276) (lf 7181017131) (lf 7181017131)) (node (lf 1761479) (lf 11811815472) (lf 1761479) (lf 1761479)) (lf 62129856913489)) (node (node (lf 96216999387271) (lf 98966247473176) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695688749) (lf 2056272) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307415701) (lf 9445705840024416354352) (lf 119311307415701) (lf 119311307415701)) (lf 16443580633)) (node (node (lf 99516339658901) (lf 98966650126366) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772796967) (lf 1107993270875504708) (lf 31339772796967) (lf 31339772796967)) (lf 6241820701) (lf 3424537)) (node (node (lf 119307280490633) (lf 98967589650476) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 9445471633052583362572) (lf 4362575917) (lf 4362575917)) (lf 7047274535) (lf 3178833)))) (node (node (node (node (lf 1161938600137375748) (lf 3309923) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 121506572181645) (lf 7822284277342989189172) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 135249863294996) (lf 516143) (lf 516143)) (lf 1621357445551800420)) (node (node (lf 10268844169) (lf 8855211853688846254096) (lf 10268844169) (lf 10268844169)) (node (lf 97318390243469) (lf 1153006726154289164) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874094915720) (lf 16509747280) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 1153054011731837160)) (node (node (lf 26939175837705) (lf 7895918118056491204636) (lf 26939175837705) (lf 26939175837705)) (node (lf 864788446912544912) (lf 1098968479434702884) (lf 864788446912544912) (lf 864788446912544912)) (lf 9076798002144061571270) (lf 8657969249)) (node (node (lf 47830836371475) (lf 7822284265248361283614) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076626847213796245654) (lf 135250333057104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12987084341976450695256) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3195253) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 6125057705276382412822) (lf 106115691389105) (lf 106115691389105)) (lf 1639371844329750628)) (node (node (lf 95117487743115) (lf 116557896908816) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 747682760227078164) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040845455) (lf 140753998184566) (lf 16040845455) (lf 16040845455)) (lf 16443547861)) (node (node (lf 1204243) (lf 7895981168451274506268) (lf 1204243) (lf 1204243)) (node (lf 1089971177462849682) (lf 1098969578946330662) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 14564384981) (lf 3326211)) (node (node (lf 118208171532423) (lf 100067235512366) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 96766150443016) (lf 106115288703129) (lf 106115288703129)) (lf 1990887) (lf 3309881))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 1324114369164140550) (lf 1130494775062216712) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1613957) (lf 130852890460196) (lf 1613957) (lf 1613957)) (lf 13503521126143666995246)) (node (node (lf 1171471) (lf 1245208) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 1130512368188047382) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 8560181053094384680996) (lf 14295916691) (lf 14295916691)) (lf 1112522164304265398)) (node (node (lf 29139004465157) (lf 7822284264148849655836) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025317) (lf 882806692436803640) (lf 134702591025317) (lf 134702591025317)) (lf 1810643) (lf 3244303)) (node (node (lf 31337759285257) (lf 131955757547606) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 118756651761676) (lf 1564843) (lf 1564843)) (lf 15638241445) (lf 3195205))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 1130494775330652172) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 130853695766576) (lf 14430036103) (lf 14430036103)) (lf 62129722695729)) (node (node (lf 11745239183) (lf 100065759117336) (lf 11745239183) (lf 11745239183)) (node (lf 35737416605713) (lf 16846225512) (lf 35737416605713) (lf 35737416605713)) (lf 9003002018649834406036) (lf 17248886969)) (node (node (lf 117110136316053) (lf 1294366) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 972886381565771846) (lf 65424767508503) (lf 65424767508503)) (lf 1810589) (lf 3473693)) (node (node (lf 972878684850667668) (lf 7822284272944942678060) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094009373) (lf 9530114062) (lf 4094009373) (lf 4094009373)) (lf 7986798663) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 990895282651873420) (lf 8855392017465150701620) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 7231862348601457147924) (lf 12953575583) (lf 12953575583)) (lf 16175145191)) (node (node (lf 2885804043) (lf 8855220860888101011472) (lf 2885804043) (lf 2885804043)) (node (lf 130303739076749) (lf 1130494775464869902) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611397) (lf 130856380121176) (lf 15906611397) (lf 15906611397)) (lf 1153054011597586608)) (node (node (lf 10035389090457605750796) (lf 95667980976156) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1080969475564880016) (lf 1130504672680280102) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 9076798002144061472918) (lf 17248952545)) (node (node (lf 100615582834835) (lf 116558836432926) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 1130533264412213352) (lf 35737953558581) (lf 35737953558581)) (lf 1153045214564942040) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3277175) (lf 10000343173) (lf 10000343173)) (node (lf 1315106070263537668) (lf 116561118134336) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 9445602264933595545776) (lf 8560027923010472411158) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507057873069)) (node (node (lf 11610988683) (lf 85772107743256) (lf 11610988683) (lf 11610988683)) (node (lf 91276186993368266130636814) (lf 882790749048438804) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15973728398) (lf 7305703376888051138596) (lf 15973728398) (lf 15973728398)) (lf 1103514964915290292)) (node (node (lf 10134659219) (lf 7084333436405832597532) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 891809493645049904) (lf 29140480991253) (lf 29140480991253)) (lf 14564384921) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 131953475846196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 140746616209416) (lf 864792845495992472) (lf 864792845495992472)) (lf 7852597349) (lf 3473723))) (node (node (node (lf 4764852231) (lf 6641512492847125954576) (lf 4764852231) (lf 4764852231)) (node (lf 100067236438150) (lf 137997836746760) (lf 100067236438150) (lf 100067236438150)) (node (lf 15369674949) (lf 96768163708966) (lf 15369674949) (lf 15369674949)) (lf 132507192058031)) (node (node (lf 25840603750411) (lf 94568200896536) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715651750) (lf 16845684774) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1089988771796639890) (lf 7969786164642314584102) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17249001705)) (node (node (lf 83418980840614172431630340) (lf 7896161312436369653788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 1130522266074546232) (lf 134702322458773) (lf 134702322458773)) (lf 2056415) (lf 3522833)) (node (node (lf 10330573028832560988180) (lf 7084333445201925619756) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466523) (lf 140746884644876) (lf 1466523) (lf 1466523)) (lf 16443547845) (lf 3162439))) (node (node (node (lf 9739988966106397196292) (lf 94567664025616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 1130504670935449612) (lf 26941055131661) (lf 26941055131661)) (node (lf 15637995717) (lf 118759604551736) (lf 15637995717) (lf 15637995717)) (lf 70926083956785)) (node (node (lf 96217938911367) (lf 8855301930079440338968) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124826914795126800) (lf 16846274670) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 48934106587207) (lf 1153056760913526968)) (node (node (lf 6641530511650192507012) (lf 7822194193255813709854) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855638) (lf 1130533262130511942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778327) (lf 3408159)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 6125057700878335901710) (lf 12685058221) (lf 12685058221)) (lf 16577798375) (lf 3490135)))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777399830) (lf 131953475846196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864796144030826654) (lf 9076536755975767752724) (lf 864796144030826654) (lf 864796144030826654)) (lf 1908965)) (node (node (lf 765696608578928779) (lf 7822239221555506102288) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8707709976289488486540) (lf 1130512367651176462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15839494340) (lf 135255500439656) (lf 15839494340) (lf 15839494340)) (lf 16577880275)) (node (node (lf 97316511015049) (lf 116558702215196) (lf 97316511015049) (lf 97316511015049)) (node (lf 3557187603) (lf 91269867634726) (lf 3557187603) (lf 3557187603)) (lf 48934106603545) (lf 3187075)) (node (node (lf 118208171548823) (lf 95669054717996) (lf 118208171548823) (lf 118208171548823)) (node (lf 1405154423445291032) (lf 1130537662727225452) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 843877) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 98967590576260) (lf 131954281152576) (lf 98967590576260) (lf 98967590576260)) (node (lf 1153027620096901296) (lf 96768029491236) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16175177901)) (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524510351) (lf 1130533258775068692) (lf 97318524510351) (lf 97318524510351)) (node (lf 184724396580880) (lf 9076626836764408348708) (lf 184724396580880) (lf 184724396580880)) (lf 7986798679)) (node (node (lf 7748434236364146507923) (lf 7084360458003596869660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 1130522265537675312) (lf 64324987297813) (lf 64324987297813)) (lf 1843417) (lf 3227913)) (node (node (lf 7896026205551422750854) (lf 131953610063926) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 6051198665889813790732) (lf 417835) (lf 417835)) (lf 7315693637) (lf 3375425))) (node (node (node (lf 9597689991) (lf 83572547584016) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652230) (lf 1130537656016338952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167271430) (lf 140748629475366) (lf 179226167271430) (lf 179226167271430)) (lf 1080995317913796782)) (node (node (lf 9961448981879765196806) (lf 95667712540696) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 8781505959233624260750) (lf 13154607172) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 8560262124484747264048) (lf 64327403610133) (lf 64327403610133)) (lf 16577667257)) (node (node (lf 99516339626131) (lf 117658213859356) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 107762542051396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1126021967398977690) (lf 3277077)) (node (node (lf 119307280507029) (lf 7084360466799689891884) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056347) (lf 7305649320498383061004) (lf 2056347) (lf 2056347)) (lf 1892455) (lf 3293511))) (node (node (node (lf 1188963496839159814) (lf 105562780467216) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 59927477723173) (lf 85221547048972) (lf 59927477723173) (lf 59927477723173)) (node (lf 15637995657) (lf 118760409858116) (lf 15637995657) (lf 15637995657)) (lf 132507192107185)) (node (node (lf 6420178585566483398790) (lf 8855401009271242670104) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132503030849709) (lf 17181139072) (lf 132503030849709) (lf 132503030849709)) (lf 65426781003799) (lf 1153055660596461752)) (node (node (lf 7822230220957683957892) (lf 8855220868584682405918) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 1130538759688732742) (lf 101717107859607) (lf 101717107859607)) (lf 1827031) (lf 3522847)) (node (node (lf 1286299) (lf 7822284274044454305838) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 7969732108252646506510) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 10478164998020038606868) (lf 117659421818926) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 90169885884436) (lf 4228309023) (lf 4228309023)) (lf 1908841)) (node (node (lf 84122371432581) (lf 6420241635954756255760) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292645) (lf 1130534357749841932) (lf 97318390292645) (lf 97318390292645)) (node (lf 127557845958852) (lf 140750776959046) (lf 127557845958852) (lf 127557845958852)) (lf 132507057856689)) (node (node (lf 26939175854089) (lf 6715326497336932417564) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607917) (lf 882795697320525860) (lf 132504104607917) (lf 132504104607917)) (lf 122610110881991) (lf 1720445433782452286)) (node (node (lf 47830433718279) (lf 8855247890182446678046) (lf 47830433718279) (lf 47830433718279)) (node (lf 7010591510958326464662) (lf 130852286480464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 70925010313297) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (node (lf 999903581552459926) (lf 8855392018564662329398) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705601584) (lf 118757322850326) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 16040943787)) (node (node (lf 9887580933094851559428) (lf 8855301925681393827856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 61026184060967) (lf 698140415546802196) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040845511) (lf 140753461313646) (lf 16040845511) (lf 16040845511)) (lf 13724904574675183108148)) (node (node (lf 96766755192972) (lf 6715389547731715719196) (lf 96766755192972) (lf 96766755192972)) (node (lf 16308936883) (lf 1130533259983028262) (lf 16308936883) (lf 16308936883)) (lf 1549291054346977304) (lf 3285391)) (node (node (lf 118208171532435) (lf 117659287601196) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719513) (lf 78074452492296) (lf 106115288719513) (lf 106115288719513)) (lf 1892581) (lf 3178809))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1130480481410842632) (lf 1368103) (lf 1368103)) (node (lf 1459221260487139332) (lf 118758262374436) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 7584210991)) (node (node (lf 11610988677) (lf 117657945423896) (lf 11610988677) (lf 11610988677)) (node (lf 105015240155279) (lf 1130494776001740822) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 9002893903664964468772) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 29139004497941) (lf 7084369465202851627036) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 1130537658700693552) (lf 99517816152213) (lf 99517816152213)) (lf 778267) (lf 3195149)) (node (node (lf 31337759301641) (lf 131955623329876) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 101164465455116) (lf 1548443) (lf 1548443)) (lf 15906709733) (lf 3522881))) (node (node (node (lf 11208351879) (lf 7084252365015470014480) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 10403020812) (lf 11745468587) (lf 11745468587)) (node (lf 1892551) (lf 118759067680816) (lf 1892551) (lf 1892551)) (lf 62129856913457)) (node (node (lf 9731956871) (lf 7084369463003828371480) (lf 9731956871) (lf 9731956871)) (node (lf 35737416622097) (lf 14496784472) (lf 35737416622097) (lf 35737416622097)) (lf 134704470204565) (lf 16443580601)) (node (node (lf 117108525703317) (lf 105563719991326) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638441930791) (lf 1153029267149291588) (lf 34638441930791) (lf 34638441930791)) (lf 1843421) (lf 3375389)) (node (node (lf 119309428007049) (lf 7822239236948668891180) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575901) (lf 6051207674188580175886) (lf 4362575901) (lf 4362575901)) (lf 7986864231) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 7896071253637961613364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516127) (lf 140747421515796) (lf 516127) (lf 516127)) (lf 197919140266084)) (node (node (lf 684626317392527492) (lf 94567664025616) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304007577765) (lf 698140415144149006) (lf 130304007577765) (lf 130304007577765)) (node (lf 127557845958792) (lf 17180917840) (lf 127557845958792) (lf 127557845958792)) (lf 1085498367919587504)) (node (node (lf 44531361882121) (lf 8855148809891132719132) (lf 44531361882121) (lf 44531361882121)) (node (lf 1080969475564880044) (lf 1153011674963247140) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8191327264458147414166) (lf 8657969217)) (node (node (lf 47832447049751) (lf 8855301933377975222302) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 140747891277904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12987084341976450695248) (lf 3375405))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338053) (lf 7896161332227578953792) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744817) (lf 6789140491931134230550) (lf 141300197744817) (lf 141300197744817)) (lf 1639371844329750572)) (node (node (lf 9731940491) (lf 117657408552976) (lf 9731940491) (lf 9731940491)) (node (lf 34637770711055) (lf 1130494775867523092) (lf 34637770711055) (lf 34637770711055)) (node (lf 15973728454) (lf 6789149506826970382372) (lf 15973728454) (lf 15973728454)) (lf 16443547829)) (node (node (lf 1543675923) (lf 8855211860285916020764) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1107976778201088038) (lf 1482805) (lf 1482805)) (lf 119311441764505) (lf 3350935)) (node (node (lf 118209782210711) (lf 105564793733166) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 9127460872) (lf 12953526453) (lf 12953526453)) (lf 1990891) (lf 3359035))) (node (node (node (lf 4764803079) (lf 5756068777307456864272) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912193109417990) (lf 1130500272620437512) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369674949) (lf 134151425392676) (lf 15369674949) (lf 15369674949)) (lf 16175194347)) (node (node (lf 17043571204107) (lf 6715389545532692463640) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015105872015) (lf 85222218137622) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309215443) (lf 9445624768634053771300) (lf 16309215443) (lf 16309215443)) (lf 17249001717)) (node (node (lf 46731190509573) (lf 7896071240443822080028) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025301) (lf 1130512370469748792) (lf 134702591025301) (lf 134702591025301)) (lf 2056413) (lf 3326223)) (node (node (lf 48929945329673) (lf 1753174) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564827) (lf 127552744914956) (lf 1564827) (lf 1564827)) (lf 16443613413) (lf 3227973))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 792718755963994124) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 135251742343216) (lf 15503909063) (lf 15503909063)) (lf 62129722499121)) (node (node (lf 96217938911371) (lf 7822284261949826400280) (lf 96217938911371) (lf 96217938911371)) (node (lf 62126769446957) (lf 15838961772) (lf 62126769446957) (lf 62126769446957)) (lf 9002984002601856041108) (lf 17248755897)) (node (node (lf 99516339626117) (lf 6420241643651337650206) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633258023) (lf 1130522267014070342) (lf 65424633258023) (lf 65424633258023)) (lf 6510338135) (lf 3490077)) (node (node (lf 7969822186296669536392) (lf 8855301941074556616748) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559221) (lf 118756785979406) (lf 12953559221) (lf 12953559221)) (lf 7986798631) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 8117414155484147122316) (lf 116560312827956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 7969732111551181389844) (lf 12819292335) (lf 12819292335)) (lf 16175145191)) (node (node (lf 9597722763) (lf 95667175669776) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 792718756098211854) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832672909) (lf 134154915053656) (lf 14832672909) (lf 14832672909)) (lf 7986913395)) (node (node (lf 10035389090457605750792) (lf 98966515908636) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1080969475564863632) (lf 882796796832153638) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 9076798001593970114710) (lf 17248952513)) (node (node (lf 118207768879251) (lf 8855401012569777553438) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 1130534363923857512) (lf 31339772813337) (lf 31339772813337)) (lf 123709958095064) (lf 3457327))) (node (node (node (lf 11074084997) (lf 3342711) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 8265105220901695832128) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 9076536757075279380502) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906726061)) (node (node (lf 86321394720901) (lf 7084252369413516525592) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122169894) (lf 1130512368053829652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130856783495310) (lf 7231952429390097743908) (lf 130856783495310) (lf 130856783495310)) (lf 2023543)) (node (node (lf 12013707411) (lf 8855220867485170778140) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 1130512369932877872) (lf 64324987412517) (lf 64324987412517)) (lf 1777877) (lf 3547567)) (node (node (lf 7896026205551489900690) (lf 1474612) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 7305658325498614562824) (lf 516157) (lf 516157)) (lf 7047258181) (lf 3506491))) (node (node (node (lf 2617434119) (lf 7822104113566684741648) (lf 2617434119) (lf 2617434119)) (node (lf 126456052433063) (lf 1130531058946473992) (lf 126456052433063) (lf 126456052433063)) (node (lf 14295801989) (lf 11140726822) (lf 14295801989) (lf 14295801989)) (lf 16175194287)) (node (node (lf 81604190059559036492267526) (lf 7822203197156533583896) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 11811553307) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 9445561724836340236336) (lf 1744981) (lf 1744981)) (lf 17249001689)) (node (node (lf 86321931657363) (lf 8855392004271011168284) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 1130533261190987832) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1826971) (lf 3490067)) (node (node (lf 10330573028832560971784) (lf 7822203208151649861676) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 6125057699778824273932) (lf 2056371) (lf 2056371)) (lf 16443547813) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 95667175669776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59926403964965) (lf 882790748511567884) (lf 59926403964965) (lf 59926403964965)) (node (lf 13356277897) (lf 135252279214136) (lf 13356277897) (lf 13356277897)) (lf 111225898279995991998988336)) (node (node (lf 10671480967) (lf 105563317338136) (lf 10671480967) (lf 10671480967)) (node (lf 11216124835161333661712) (lf 16509747227) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 65426915254343) (lf 1153056760913395896)) (node (node (lf 7822122132367603810436) (lf 8855211861385427648542) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730988573316399126) (lf 1071965573368102982) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6376054815) (lf 3440927)) (node (node (lf 237595) (lf 131952938975276) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 6789140487533087719438) (lf 12685058205) (lf 12685058205)) (lf 15638257863) (lf 3211609)))) (node (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 10551960982613777399822) (lf 7822284278442500816950) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 90170020102166) (lf 1581121) (lf 1581121)) (lf 1974505)) (node (node (lf 1155085) (lf 7896026197850478526480) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 85221681266702) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14765555852) (lf 140753058660456) (lf 14765555852) (lf 14765555852)) (lf 16309182643)) (node (node (lf 97316510998665) (lf 131951865233436) (lf 97316510998665) (lf 97316510998665)) (node (lf 7717953587) (lf 972868789379727398) (lf 7717953587) (lf 7717953587)) (lf 53332287348761) (lf 3195139)) (node (node (lf 100615582834823) (lf 98967589650476) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937314840) (lf 1130538762373087342) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 876645) (lf 3277107))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 125356406571173) (lf 8855401042256591503444) (lf 125356406571173) (lf 125356406571173)) (node (lf 1613893) (lf 101166076067876) (lf 1613893) (lf 1613893)) (lf 15906676909)) (node (node (lf 10537279629) (lf 6715326495137909162008) (lf 10537279629) (lf 10537279629)) (node (lf 131403519221931) (lf 1130538756333289492) (lf 131403519221931) (lf 131403519221931)) (node (lf 184725470322704) (lf 7969876235535350530084) (lf 184725470322704) (lf 184725470322704)) (lf 7986667575)) (node (node (lf 1220629) (lf 7822230220953321111580) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 1130531061630828592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1777817) (lf 3260681)) (node (node (lf 1253401) (lf 1490998) (lf 1253401) (lf 1253401)) (node (lf 11584834534455200006170) (lf 6051207673089068548108) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7315693605) (lf 3408193))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 1130538755527983112) (lf 1400875) (lf 1400875)) (node (lf 179227241013254) (lf 101166881374256) (lf 179227241013254) (lf 179227241013254)) (lf 1974385)) (node (node (lf 87420906365067) (lf 7822230218754297856024) (lf 87420906365067) (lf 87420906365067)) (node (lf 1450033) (lf 13288824902) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 8707836077074692112432) (lf 64327135043605) (lf 64327135043605)) (lf 17248985321)) (node (node (lf 117108525670547) (lf 131951865233436) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 972885282054144068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810525) (lf 3162391)) (node (node (lf 101715094462601) (lf 7822230229749414133804) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 7969732107153134878732) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449944167) (lf 3342663))) (node (node (node (lf 1188963496839159812) (lf 116557896908816) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 59926403915789) (lf 972862741059141644) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638143173) (lf 135253084520516) (lf 15638143173) (lf 15638143173)) (lf 141303419363561)) (node (node (lf 1187857) (lf 117657945423896) (lf 1187857) (lf 1187857)) (node (lf 106114751783057) (lf 17181925504) (lf 106114751783057) (lf 106114751783057)) (lf 65426780905495) (lf 2056435)) (node (node (lf 7822230220957885309060) (lf 95668115193886) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669479) (lf 1153030366660919366) (lf 135802102669479) (lf 135802102669479)) (lf 14967038111) (lf 3178789)) (node (node (lf 1302683) (lf 8855301942174068244526) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 8560027918612425900046) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p27894 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c609781c5032138be6cb80748017002c06d45a38c9a168c3604d578ae2355a40dc83d103538b62e084df0d4d38ae10c81b48e9720ec3a54821906620826c3cd8705e938a604880da8f5f210c3d783be9c4f04bc0e284db005e0552712c0c902ed388e70a8e0a9c43387403b4de989f237a270fc59d08bd38763a187bb0fbe11726f4c5f11bd2386e1b48dfc9beb016c6fa8dfc89e31b2c1c644ef89de15342784e198d8a16c2707c05b1c1d37d66fa878c9bd337a42304e1788be385606d8dd70fb137de2b582108f9b1f3441e805b1bed361e6c387869c2700bc26d812f088e06443e5875f90761d7a708c3690499383e6f98de900fd38361618d469bd337a43ee4e0b8bd2117a704c59d1b091f463dd88368e571cac3e84831907620c26fbc7d71b3d368e6fb807680ff17bc6d1407d80fa000403f4e0786fe096a69dc1db1a7538162f88d849c071da43ba4e0184de0f7a6c7cd8f0f9937fe01285149bfb17c41264d4b8bf2352a6fdc2a5049537e63ee8de9049537de3a18df58f761f7c6cf4df38bda13dc2304df1858a351a6f7c6970d8137b640b860e9bd7349c3eb4de98ffe1e2a6f1c7dd1bc618222d7c5af0cb9379e2d9860e9bcb37843074de38ffe205a6f0cd791021377e153824a8a2b170426c84468a27144c2a985149bbb136c223476186e61d82305c7bb1032182a6edcdc1009e205c3a0c07b071f1ffc3a0438d871a0f2c1c74dd986d609346c486109baf20cc3a64dd58026003c0d94dd3801e06d26e8c24b1b2e01ea3b0c5e500ae09321b0c8230ec10d761b083c306b9373e0fc8571081e1c1467a821c9b9b15f4232850c9a4b01bc6924dcb942237261f183e513c906ee38889d0836f06ec00b81b69b8f00f411e4dc5880215cc6b64dc3826a05d2683c7150b3120ae00c80b31a0d1e4e41587929b83178c3074dbf84c20ae26dec5d9048936ee04b80ca9b7303c400d4db78832106c12e4db5882e0e1a6d9c135036916a62d385a90cb9340668082b8844f07fc6b782269b631eec40c4daf8ba220a26d6c17306b536ae04b80fc9b5315f42ae413b83fe04ec2ae4d5d82be36a2423c4131ab9166e2a584ae844f160411345998b36152c2cc47b9909a0efc3e487b890730dd442387a590721e926d4c56b085108a620d8228842b07f410a4da789961a82416c7d7107a20b26d2c269003536160278d849b470dac1264da1882610ca38ec7390e3a1f5422f4d9f8be2117a6cec05b08c1366e19183de9b3317fc2d84d979a061ce26cac5ff00c209626c9c05d1ae12e9608881131749364603c87818f02363e41e873a9b1b20543cec8330f39362e306824b1b13340c40847eb8ffe1faa6c3c83b0f35361622f8d8380f236063ea883b0e7135fe13382d29afb0174258469d8b621bfc34e855c9af7200c2c64d7990761f526bbc551093d165e2db84448af715ec2cb4d75867216e401682349ae716dc3074d7184ce026c07e4d6f826a05da682c4191a0935b66b1858c9ad715a4224849e9ad307e420381830439359e30f86949acb163c6b1c4271ac3201440387c49abf07fc1134d5d84ce0be416c417f8a061cc43bb417982f2004c0bf4d5b801600140534d59806e10f62eb834d048510ee21e83c108751c8639d871f801a1c8438f4d578b1e35563838d5399e6200268bc2f91a2d1d9641c87649aa3199c2ef861098af013c0878c571905353e2dc823298af0434087804d0092011c6328bed18ae0b0c6a6c60504b1352e1be825a9a930a3c2e982409a8f17e412c4d458d8216843074d438ad2128a6a0c6b10df134fe19183889a7b1e143d447f990762042393c7270ff2149269dc13503711eae41187aa9a73011400d4aa38ad21572417cd390c1d1d6e41e875a903f20ec40f472b8e5620ba550caa31542157269cc8130f0b20f43c0472f80820d540bd42c18e5e1e1204ec20301390aee16082bb07bd34c641187f88efb1c344fb47378efa163c39b88088ee734c43b94d378c860b6269ac135036534ce07d82d89a63210c4004d2f82e2057c00d4d2d82b605ac00d42138ad6084a695c56909d508a62c081ff01f608a2691c1fd1a4534a6302825c8e9320cc3a44d2183fa34823aec8230eb92076419881c9a4f20f43e64d258c0a096a3f8c8430fe11fd63b488028f2320fc3c847f3900e1fd2398c7310fe5348e2b68d2187e6085268fc7d10ffe1e0a68ec3f10ea51fde3e6883d0fed1d462b687509a3716dc222860f1a331f3441e8812905318943204677905219da420c26705a920a642088431051345e1f8843299e30eb46784d15818a08523a9c26705391cce39987530229344e3df8769907e1da209dc13b044d1e8641f87a09a23131c2814d0f8646343613383f507bd342e1fb81650851342618a829c9a0f085410883f702f534160ff819b044d340e41d87868f8f1cdc3e3480b8e3a202c2d24d018e0e2126424879790561e5a3cac8430f2933fe09a801a99fb07fc1144cfb899213b267cc7bd19ef210c3b94cf590961dee403877a99e7210c4204cf187de10ca677c42719db210442187bc8ea307f406483f904291cd639a876e885707dc0518209022a1da441f8750842707f40b38212885307f410943b788560edc2144ceb83ee158c1f382068b2707e42b98401043916462c985410b2133a61cc83fd0851339e31483d90ab9) (q (ReplayFast.packedGroup 6 0x38dc3388e3480ff30ec03f8be88ec3015c708474d8862314a0a0ce7d011d01fe23b806308f6311403f81410ffe1d346688cbf1a362f7a3a6c0630ffe1d346208c490bca35cc4098d271d2e2efc3b08be30db239ec3f58be48e9b018c3ff805318821d345f08105012600ac3e887cb0fca110c25e88c38a36148446347d18e961c6c06c812d1c551d362f285b71ae61f44150881306c6349c69d874c828311dc23d81e31972311a03fc47b188e311423b805308f626ec03f81411186047c62485e51966204c4088d271a0609345ee8e97177e0da45ec4bdd98620da465b48c3828201fc0318053011e00d462485e5180a3624659414180c601fc0a0811f1bd231242f28cb31026349c62087d10e9b3a5c5de407f80fe30b41c6874d196e32f465d87618b6e1d823a6ce810396230a03fc06300a6050408f8de917ba1d346608cd317c220f403f8093005604b473f474d8bca014c5ee883d025a1d3465887d106d630723a6c053199230545ed807f0126009c73f414180a6018c0478013006600d40da81b904320d8c3a68cb102822f8408288529377014c23b8c451376378c62485e5196620446818c3f1c22307a602c5e517ba384461887d11809378e0ec8cb99892179462087d1180d26ee0298477137632f46698cc90bca32c43e88e8103b230724ddc477197230b41c6837309f626ea65cc5ef00a611dc23d81d919720dac6208cb11891356e71f86731cd9184e71f86731a06184a665c5830e31331e22f86651bc532ce30786110b6a16dc3388cc70d9e332a657c811182f35e46cf4c138bc6117c2db8de497bb32ec2f28cb897af2f745eb8bdb1b3e16dc6bc88111b8130460298093020a367c6fa87d906c6375c0db821901b105060a08c11195e32ec73b8c12828332cc60b8bdf19a2014c013810501263a5c3e587cf0e361d240a08d5a982307446088bbd1832346e2f28d1a996316dc150474d998232c45ed80530bca093408280930e991fae3388589098313043f586109d37301c61f81d1188d05860b0813c9d3316d43074e978056165a74ac6730c2137be1b98dee9d2717042234e91986e036a747c10b187933362f285f119993a361f984289d171f6c69885269d1310641114e8786d237d265cccb7182632ec3e88cb89b2b0c9409e4c379bae1c8a61ac2c51b2930be3db87ce985b30d46178c31186e30b42db805310193a161d5838c8c272044308c6130b3a1842741cc43188e13e460f42258b020892740c36906d630da73fc7290f15387e70f84449cfb004c41e4e7b97d204145e04e799a32396a736cd891cb51d363a687889c7f014c71f4e638bca092a3f5c7eb102d396e2db860c9cb31bf434d86fa9c6b314c3678c4e86a70d4c2744e1b804e384e26d84429ba301546e84df99bf2367a6fdc0270e3d37a609a883c9037154c258462d903618b26ecc0ab003537466cf85f1054a37e268dc02b1a3534562598ce7858a210e2ff8258907f1c5c21d483d836a06e420c858119f920ee0e28e12906b17946ec4833809a3742215c3ed0855208e2f28e5a901f16cc71a480d8bca3962403c05b1bd120163808ce68fff00cc73647fd80ba398a3fdc0491c7d1fa60268dfa8fc7016c70d420783ee081a10fc1f9043d1f262b68d14841307dc104421d83f2087210dc1f904351dc63e487708eab1f243aa4133900e04ca3ddc80710091cb63dd872c8e9f1eec3a747438f761d0a3d8c7ff0f611ca63ff87288fbb1ffc3ee47b3907e1eca392c83f0e49152642185488643208c19047e1904620d2249c83309251ede41987e88e8f20f43a3471b90761c6a2d2c80f0b491ed640685a48a931fec2a447b38ffa1522249c7e109251ec63f18492877f1edc1df479f8f660efa3abc7b5077d1c963d883be86431e7c19041338eae04ca006c72500191c8e391800c8e371c6c00647298e520032396c72d001937de0fe8df69c1701547054dfd80b637f26d3c6ff1b4d367e02d8d9e9a2f104c68b413d840204f2350c6ff0d41083e0fe820e842307f4108421783fa085a314c7010c5108960ff8224845707fc115422383fe088a6a5c06b1a9538360338e0c9a5301bc6944e778bca1f4273ac05500b62fd2739c3d3079a0e22738c5e31bca116a737c193003539b608f808e81bf037c00d42a18bca395c126429b85360f141504e6b8d961be2734c6570d1d399e09f81ec9ccb14543fb85289cc704740474e4b805e392a730c0ed024d1d862f08e570ec1397e01c84868ff3152c25844618bc611843fc8dc09a1f105c687476f8ede0efc40387b68fab0cbc0bd478d80c2381a3c3c7bb0f1911863c387d5049a11841b184f303710de61bc83de8e9b20cc3a680d89cbb03f41868dab062a026c344829e9cb70a9c3338d8a8fa300bc6b98d191c951d8e36087d10ec5396603f8e579b12183a72ac57d0a210dfe1bf8e538c06095a728c581095d393e12d825906f20aea415c56d1055393640187ed907e1fb2725c5b71bb93926026860f1b62391a40cc4fb06e62062708c5e51c211c762f1871c9a8b040403c48378bc6117a40cc5e5049a1e343dd8819106e3512723c021039e01ea722c0f30035390e27c84609c830df46924e3f8bca37ea71ec5b70bbe38ee333860c9c73043403c4e378b6a3702703c6031c0d182e30587429b6336c43a14e358cda1832719cd8f00f5) (ReplayFast.packedGroup 6 0x184260dc4c91b51306601885c51bba0ce43e982c10469305660b877e982732bc3064c1183b2023a602c5c50466347c2234c018bf217345ffc25b04b2090c687824097fb17641214bfb8bb209025fcc28d04811c9e36e84f90e4e1f6a5fbc05f03be023a5fac037047920be6ba85b9105d2fa6030808e97cf1e1411a4be5871a072c1b488e897c705945efc3f70ada10a25edc0310b722f66306881317af349c2224bbd8b72183a5ddc7dd102e17946b947d58062111c11a84d70fa926ee2f28d5a913f013472348598be2016c1538df8908700bc70947ff8c0a03b412c47f78c7a1a3a3e8c2d10bfe097206fc13501be36ca3c6c2d110851d3673c8e968e5b10641c546dd80b2390a002c00517d1148e01585228c2716343d988028a4712fc3f387e51a4e35e470f44ff80aa382c1548e14898309bc2d844bd8aa612d225dcd190c21093e409860880ff155c258400580fe001402a8c47090a12046248c131881078e0308d1480ff001422c807f00c214640f1843f090e17e412c825b05460d8c25e824f0f1a12ec62844bd800a116403f8c4500c23454747424f80fe001422c8c4500c214640f1843f090e17e412d825900aa12f4260824f18a1130661f85190fa206fc0e58e9b1bd2307a25ec0610bf2096c1b182590546162462984bb0daa314225dc0550bda37cc27b87d70fb21f6c6938dd70fc2036c36080030b421112127c4b30cb2187470c41e383c631042418c4883c714640028c4508b201fc30384870bc6015422f8d7910222efc0f18e7b0932312a0f1c0550bc6117c6bc88111d2a178c02a845f0fb21edc0f18665097d078e0308c4d19ce30f2002c005049e310a0a0c09904e100162918c43188a0014339810b00fe12ec26084770c0a01846928259082e0d8c339810b05be31040a0865703c505062db82a30282313416c80330bbe09b4304801b102620440968d270e961d7c7258c071bd2307c02880db0006111c29084fe897701fc0308605188a001412c808d0ce6042c25e865711050016002807f00c2093c68a8cb4849f11ec623400580fe0184622824f1d1e39ec6218ce70ffe11f423b8d25189a06fc6248c4106c6177c33285b70c12204c40a8d270f6e392c60381d9183e014425d85b710262044693875f0b2e110400284ff8a360642127c24f187905066218477189a31045e0866502823a5a127c07f00c2339c12784ff0965148e62184ff88fa3122127cc4500fe0184673824f097b310c23b8c4d1882177c2db860906c320541a7c7b7097d093e62286651899079e20a843880ff01fc5f440dd8d6213a203fcc3b01ba374403f8c3c83c727340f0c51f1195037661d80dd00fe311461e86131891050661784be80ff01fc5f440898a521fdc221407f987601fc0f08485188e31140298d9f0fb634c40f1824f0fae1d1c693847d090a0d3c0a08089023e2f040f380930056029c38f8443040a04b426b8176869f39ec01987ff002e017c60f8e8306c2149c29181cb038a135c26c8c3f180e05ec1a78c4e86c3162425c8c530d1623f40e586ed187d05066228d9f0fb21edc0f1824f0be211f424284bd02822f6460f8e83187e072c42c424f890a311c6cf87db1a621f5c69381bf049e076460f84f90a4a149c26c8589189e1b7c629424f849e14a429384d909b613dc60d86d11839093e2c48c0718a600bc28a86df189d079e6038e1b1781078e2418c408283017c0a041e180fe037623e8c4280ff01fc0f180dd17ea2ffc5fe8bfb199a39d42408bf90a7e16dc3e68e97177637044088d031af2118c3ff805f17ce384427f8bf70dba300206ec1e300fe31145ef8487187633346218d9f1af220440f080dd01fe39ec6248c41177e16dc62586090522197c338874d062d03766668d9f0fae1f7c3ec8dd71af220443968c491b3e35e440887d91bae1f5c6938053199a2efc4dd811f03ce037406c82a30566000c2cb8cc3198a0a4433e831083cf047c6cf8d791022079c3ef878700a62ef46208c1f0b6e06140c18609113e093c32f83a906c12ef642c86dd183e13fc62849bb9b3e35e440887d71a4e33346208e9717791cb60f3878700a6017c3ff8e7b0e5a26ec06c809317b62ef62db86090ce21bbc5f249bb9a4e014c10c81b5036e36cc0968363049e035438f89bb17b600bc5de49bb9d2e009c60a41e183c231246cf87df0f0e333461f80531376384461841e19b3e1f646eb87df00a6017c0f087ff1cf61cb46088bd697c310c43418314937716dc30788131022349c4dd8e9700be07843ff8bd697bf120462341e383c62fa23e8cdf309ee3a2a0f1cc3b00fe14642438ccd0fa2078c624472d80be1ffc5f0809301b208640da8db3025a3064013872c86c30a8c18a41e3988a078c73d8c431b3e12646bc8c4b10222efa0f1cc4503c60d845ec8c431b3e1f643db84bc97b314646228c430b123a0c60f8d9f18a61f6c3f08bd897bb1da46754bd98db21b8c6288def189d0d8602f87ff1cf6310c6cf87d70fb2375c0298bc10126036410c81b51b6604b46fd8c0683c7077c0f1836086e716d43044361837e014c28c8c451886301c7418c1f1b3e1f6c1b08d311c62149c1b9858918a21b6462947d18fa231225dfc5b30cd618223e8c07f0fa126ee0298d031af238446cf8c328fd733b438347d1988a310c61f8d9f1af2383c4088c510c22))) (q (q (ReplayFast.packedGroup 6 0x3d4e3e68cb89ea30804101806f003536462e280311b2208ca7a7c1fd0aa2080c065803f09393d360e3807c9e9714dc24740d78e96340c12480d703161c6a69dc5e51a753d262bc821e9e8f16cc3064f159e2a2d727a2cb39170e330c58e4f4399f210926a6c06f1a993d063df84229e7f16e466947c38f261f0a79ec2a510ed203e6d8880e9e7710845464d87854e361c6614f39839213e47154a919c5e2b645338103021a2a4402e8a489e6f00c444a424f9b1216e41274ab38756068c5594f35995e37b2799c3d9079e080c0ff80fd09560b523f3c4591e55148e7028b16800f00ac25f85230fce001c3a380a89c1301e439d8d271c121112717c551093e08041018c41889a006a55dc669097d110e693871f028a110a559c6cb071529de55d81d3156529ae2e383d50ab618942d886e70db61a82453c04d1c5e330a44acc411a3e32e2448ca6b16522c6427f8a929113007c0128a76910f221c446888905ca229a446c2e105d22232443c887112a0bbc4484f318bd236126c1c3a506b529a6011801f14d10b6e02082da88c7360c2314f2f9e4e2b2a78acf151cb534f60278d3c9e5b01e40278ade9e57155c25744ff8126040c27f4e1780aa385a231c04f08c50d561aa817c9e5318946cc4f27840207fc28581b49e4b16dc2dc8b33008a2c0a791c5e10c1d3c8611b82969e3f013c78ec1d300f501d602581c100e93c6e049810301513c661be8dd4958708040ff81bf039a07045828ac306fa06ca78bc5731dd13c566d880789e2701346614f118552040c17a4aa195420aa41528b289543155c2a8855b15260a9c5504d979b2e01e2787c40108493c362f18d849e170804101801a9b8318140378dc09e1318cc31c85b09e0f1c042ae4f058ac639b2781c44d09213c060d381ad00350b6e1aa82da9dff09b416c4efd883215fc0d78d5e9df7158c76e4ef98832066c1114ef78afe06746af4ef5883206ac1114ef38ac63b743fa858c9de3158c76e87f50b1d3bbe3b98590822b164408a87558eaa2022776c61708d6121a775c0c5042d3ba610f8ee78ee61632772ccf319ee103c762821f0c86033425b4ee38afa12da770c4c90afa11942958dcd0a1e3b7e35b81811b9d3b761f680a304113b6e263851d09c13b5e1f282e11dad0b6e2eb824485af0b6c1e682d69bef059c6fb4ec387ee3b0a76cc0ed0cae0c0c16c4ed784c20a1276ac16709d53b4e0d081f09da302fc1084ecf88e212c275cc3b31d713b361f783ad086d3b2e03382549d9334942594ec78c8e3b1620785790e0d3b0e0b2820e9d67104c75945af8b5a16ba760c37d00d634d269bc0cd1a6d3afe2098ebd875e10da11fc5d3047d1e663bd87989d771c5c73b4eb987e610da75bc0bf1a453ad6209830108713ace17f8cf09b6b09446da4eb18c7618d42d84eaf88061c1273cc7171cf1140e3f985029d270fe405e820f02ae058c040801b1b4a3a4c08e809c9d5702e47554ead8c8e1c1a755c0ad00353aa6071809c9d4f0c8c1ad4ea58d6e06041c64ea382da13b2750c7a50eed3a7e2ff82569d3b019c16c47ef899a04f23b8c7710fdd3a6e1d984329d2702f4107829d052e058c747c5d30485390e1f882f91c853a2e264850e9d070c1c740c717076610ea73fc16d06b539f6033801a8cef191c33b4e7b8c7a030414e4e79875e10ea33bc6770e0d39de20883a9086d39d6207870519ea087a736c147040d393e1e982989c9705cc2144e43882610e271ac6bf0e0938ce18d87ae9c6303a416c47f38fe6212a11ec041047930e60c08bb78d6e0e2a5d5c5cd047d2ea661c8bab00b601645d44bab98722edc02b8baa9873012c026804f187138ae02685f100f636042314c418b8a310270fc1d91b65386e2e6803704811e060e68c3f0f0201f270cc0311976347c28a4cff80ca33fa709c11300f938462f8824a9c170e3c03e4137826e0cb2138c27107bd1f4603387d09bf716e4011873b0e721e146818d4f046a398c1f482610ead37be011810d1b22362262bc07b18ae01f23abc5e5009a398c126831b080a0ae43cb87569bdb17942dc8c488f1f38cc28a44df89be3a4a3c6c0670f190abe2f2860e855716e401185e500921cec39c87851a06353c11a87fb1cc6093418d83e905560abc3d7878f050937ae0108ddc9bd300f412044c38b12130a6f1c5c3067a01d43c08234997f010465f47d58b8a1f526efc57f19f9375e210839e9b8317640228bfe9b5301041a8823d07f2370a6c6c0410bae0d541214d898b7231026adc0791a8b0e3c60e4d3d8bc6008c69dc5b90a0d346e00f8d8484e3189c1384d15803e01246a24cd3803e177c087860b8cca141e30580788a0b141c282855c99a30e3c6f64ccd83a601f2663c5df198d33262e28ddc998b01146004cc38bd6377a660c279015132fe2e68cbd8696090a65dc33b0b8608d265cc5c5088932de2f4801f021e361265ac323071532ce69e839c9963305c39c42b38bd6013408482b3189f01e46cb824a869301ac60042bb8516393c2d3824304820d0c14382bb07be0dec12a428b85160d2411e4c4d850e0f7a625c0491c16360403b4c498ce61832621c45f1bd61112620c02904f208ca61fc02f18770ce411a4be797ce204a619c323082e0e2a618c2f51b1a1842617c197027930b601b80611801307e2e68240849f1e141274c1d902e) (ReplayFast.packedGroup 6 0x37cc54485f50e7e34c46818aef14fa38bc22c8ad909ae149429484f90b122994546806500d610843f446419536148e3f387fb08b22b6457781f50b8e155c31286790c82126413982950182213c25888630a46044c58e8f531651148e0278d910a45218e10181ff05a2019c07e4855822629da427c04f188a2c1c0898e088ff738bc0fa845900fe0194033804f152201e439c8d79009e381422e8d77158a13e423f8b1e8fd311644488aa11c211d0657781fd0406032c1398295160617142f0c4451a3e08ca210c5571eba03e425842ab85562b621c2c84f039a1d043c142ab8556003c7178aef03ea0e14795437f8be237e2155c00f1c5e07d41bf8479009a17dc01e803b007e00740078aef0b8e0aac2108aab1572044c2cac0790e76349c65c4421809a0074210873b0e72349c6818cc3088a00f457785c5070a2c2a210c0791c8e044c5c043858b8e189433c80c70c810aae0268aef156a2c1c5ae8b5f0556044c72388a71bc61ce45b08b631a0618942d8869b16ca17bc3f484ab15310dfe56981f50bee003c717803d007600fc57784790842044c1c28a6b06fe1bb45c38b8d0e062e3a210c1f5001e38bc01e8ad308f200fc00e85e10ff621540e7807d0e761cfc69387850f5610845a68cc9160910860078e2f007e00ec01e83850ab61544275801d10c62c1c26d84df161a1b7c1e38557079e154421a8595161e10842c48a3090c70ce44278cbb16c61b7c6eb8b6690ab2d7c5848b530f0317143c0484f8b8a30fa3ffc7ff10aa052443147ff82a2052c42747fb8ab615440078e2f007e00ec27585f715de0f640fe83cf14d634946a682d90ffe21fc42f814902a2214c1d188788bc3003c717803b15510e165ae8ab9188a2d4460c8b808557073c5af81bf03823cba0facaeb14de2bbc0fa82ab004a2ca2155c1f5150229bc15583850bc22a7a1c2ca6f150207d415583850bc33d4401f8b5c870b2a040fa82ab0ff6080410183851a7231145c38b39163a16e42f0438596662c5c1c2804d16662a64083807916662a8454b47fb808e01bc3fd42ab83ea2a041558a93008e1fee0348b390ff62c72549c2ab03ea2a045498a9f963a013459c84ab0ff72a7c0838d970ff52a4e15585b7087e07d45408b39070a2a845498049152e2a960838078952f1ce41c78d03102e398c5674a9395262e1c2f0c04d10450e167998b8701fe177c3338b1d009a3c52155c1f5150229bc1558a9715de0e142f08812952f12ac59c8a77820e2a7a155ca8114de07d457782ab0e7617866938b7085573d4401d803d0b6e29dc03c82ab09560e165c38e3d15b10aae0248a9e83eb2a045378b35164600fc01d803d03ea0aac56c8673070a12ac2f085b70c2229de00781ff1026205c6938785071e111c03c807d009606fc54b8aa71e323c9c53b4a97955a2b0a2f0c1ff160e2ad42dc8b610bbe183440988170f0a0e3c6ba807d00ea2d340df8f1915950e16339803f055600f401d8aef070a2c1c55a8a990b72012403c873b071e1e1440b82350c1a0cf42f085df16c62d9454b8b60870b19cc01f82ab0b2e07fc3e98d270e86204c03c807d1cb6012402581bf0bc22a3c55283851ba92ab60a58234952f189434d85cf1b310aae577811302122ccc54b84ab1686177c3328e5b1ec6204a0facb23001e2a040fa80ff022604247998a9683eb29bc591803b001e2cd454081f500f201f4026804b037e2ab45628f27039e2c7a0faca6f164600f401d803f166a2a0404f838f102e310c155804d03e90aae1c788170e76349c5778b11162e2b3c55686730c4a17f426f8e5b165a17842e78b2f0d3616c20fac5b90e761e1411a8d4f07d20e3c40b87391a0607d46f68d3b1cc6199413082ab0ead310e5838b03160216dc33985e50c192c8e59a8a8114de2bbc10082031ea212646218d3d00f21cec39c8d271a063d6c2cb8b170ff6006c0348b229a7b080410180470035310e57781fd040603fc08980cb1e4a347c7ad4b3594de2a6e59a8aee950329bc5778f2b15022a6c59ac02509322b7254dcaef03fa080c54d8b351a7a03fc0658b7104e60a543e98c43188934f659a8f0d16d12dc62cb8b28966b044c59a873b1e592cd66938b350b2e2b7259ac49915dd2a6e577800f007e00f405d8a9b1a4e165c5ad8b29160e2c6608986731a792a6e54d87d7106e2b7a54dc20303fe013c026804916322a6c16880fc95032bbc59a804f16e22a0403c873b1ec7349c7adc4990b2e2cca792caef04e60a546a78b0296e3013c5778a8101fe2bbc0fe820316e2032c24c8273052a2ccc2cb8b030fa6310e1608d4e96e300fc5998f250bc6310a594c49916b92c8e24c8a989503009424c8b3294df38bc59480671eb62a445378b7115022c8c7b0c01f1c0929be717804715223d842f18d8508be007c3ec8a6f14fa1edc33984be9ec33d6c717804715222cd45b4867316e229e400f8d5a9ebf17c43f44f5d8c4a19ec32e4b299eb601fa567cb23165238f458b40d7953e2b3c53e8b1d1eba007c04982a501ad3d7668a8a669eb711a4717489191222c4274ec3a5076206da703c03d1eb50dfe1ec83cf06fe3a747034d49808a35225d5c28f1755002e00581909c5b00ec091472b8e5638b27adc5d3052a09027acc0371a913d5e6c78e469eab1f2c1518f5486ab139c1aa4f559a06092a06bc0d70e71)) (q (ReplayFast.packedGroup 6 0x1c2267ac40b1d59210613382d3108203343218cf51e913a86030825a86ef3a841bb4ead8c8e2d4c67accf51d893a8e2ba8aa89a670bf41338d32957718ec55d4d33883634ca688c51d1a213a4e36581af07152c8e2b58b229d13032473ec56d094539ee2bf861f0a62119424784870072023c02f80f71ceb206c2874e539ca634a412a806b0a2539be6948ecb096539b61918dd11a1e1bfc7364d338cae34ca711c3cb064a18c66be8cfc8c5f190c711459f8c62167c3174e6d8646343c20b870115b1398e30f853f0df9396e358816d06b9393e2fd86cc9c9714fc0f94acf87ea2b3c1ab4e458c3e123a71ec1931af938d631e829a84df09bc3144e2f8f863b5a712c4650911388e06684b49c3f017403281ea962f2c5c426446d88da144a708ccf5043930e65398c39043937de2c086571bed12962a684a49c131da41768df89b0705b41928d829bf31efc2134df781f612d269bcec51a6e3d226f6cafd15fe343a6f1c54b094537762af8d0a9baf1c0413583de9ba30fd411c86af06b12d4e2bc8b529b7b190c3474db9833239ba6d6c0c9041d365e04f8ec29b2308e4357835c8e671ccc3bc4d8383261fba6bec0f71b7134f6205821e9a7703e47224d0d84020c9468640f58a6607c2077c0f501dd347e11b816906b933260b78eea961f034c2058b0e99731e4c3b64c578c7a1a32626c44b0941312614f8689052d310e0358258987f080c25784b5183f11a407e4c0582ba05bc00d4bfb9a26109a5fcc19b04552e3e67c8426971b0fdc6d64b8799f2087a5c0cf011abd1956298865496ff00ec7124b7787a60f141ac40ef81de006a5b8c15900352db619386a08e571cac26f4b6986b20d6c020824096cf0c9400d4b658d5e1bd2599c56916652d8e0b68b2c96c3057400d45518aa23d3c2514b5f807a307a5aec10f17892d6e19383de96a7034c10f4b51959e0d7a5a6c23905352d0e7a18d68884733e4211434387ea0d0c6264b3980c2095259ac31318e12cce224849c965f0c5c6384b2d88922ca629c84ee964705cc10b4b1f8d622b7a53ec56b14f92c76135862895bf14dc56f4b178f8e1092588c5391da92c3e2bb821e961b0fe4064829c96170c546384b0988320f7a583c03d17f12a3e1fb8a8e960b063c2bb821c96070fd40b980c9042d2c060b684ee8bb7112c2ed4adf889213ba56cc5b11596094c1c44acf87a60a7a565c6c50d9216c2564c64f0ca616c2396c3230e592b161fb8428958715f425a4abb87ea0bf411c82670531195623285128ca3194432a85b0914f229c7494ab98bca3d1a55ac04d1e392ab602a8e229557178c624482b802220aa53bc6b114ed2aa62068eac8f1315bc3c445c38b6a3c8a19ec5c306792236173888c912b008c44a4075804201d2553c5791ce92a861f58e6c953f007c62b4a9b861239ea014c02919712a660188c0483f700bc6ee413383f604ca539c57914e529be2048a6e952f00c465c4a9380b6384226fc02f09bd076e0ed8ec09523017c70f4a8f8ad6392a546c6630bd20aa4310864c8f9307f43e44a8987e6084a115c581045509162e98244950b01145fd4a81808a36f2288c40f19ee33cc2884a7f882a3bda288c57914e6087435b81810a2129f62148215012e34ba53cc171042d29de19181731b0529ce207870494df15d471a4a6b8d8a1b247844a698af233dc679821d06da1c12115c41b01f608aa532c71114c315c42c648a7817a3b0a448c0bf1bed22262b785630b19218e0d78e8882ff05fc10e48558aee061410e484f81d6048a423c51f0b2110ae178842a8ff715cc386858f1aae20043218cf7108e033410f47e98b021f9e0758cfc8fab16343d5cd530e091e2628d8d108e831ac47514641833610641c345e185aa0b6404b8e7c8b2b0fd472783588a5314a425a45578ada0852294cdab00d212ba122c03d052a0912291c0230b72376a261c04d1cc50a4e2e982930481108669387850fa90f3e2b48c1a86d3017c09a81d903710cf619e82348557016c66341f586d20a8206bc5891395001606b8a49000a020c2948f0a800b14a4785852903ea2bbc2ab855b00c60184042805d00be143c1e78a910a4612641558004879f0f3c1ec82d303fe21dc429886f110206145648ac5054a2a3a155c20303fa032c1398aef0a460aac210834f8b8a0d3a0fac4c308f607d2261c1f5098614a600780331c5d148e0fe8203052a032a261c5571afa3c2a210cb5b162e374454c437f80b60dfa1a7c0310bc10aae5818b3300621d020faca4901af035c2918ade81af0aac10182010036035c0fa8aef08ea0aac7a88ad907b20f3c023806905a61084703834e884317dc261434f90aa10841a78b5d1e8a00946cb4421961610845b0434f8cd214a4661834f0f1114a65808b170843008c2ca40d785562b642918e2f152210840238b691ea201b403480d68987189433c865c884335dc71780471522148c56c81f515de11d423f8a7916da007c03c873d0f6e14a42f984c308422dfa261c675098514a655d8b768a472b6415581f515de08040fe8459009e148c00f80210c8238bc548888914d2298453e847f197e29fc53981d300fa1ce439e873f1af21edc3d58df3151217d4294817d065e2aec54284211e760e7a294c1f50c82148c00f802114c2222423f8a7f009e2a445348cbf14e6074c03e87391af2) (ReplayFast.packedGroup 6 0x1a3c2488495093208521a2c56d0939026e1fb81fd00d2083c10a83450a9e0f7c04d8c0498db103c78b4c6183023972617c0bb00350586192816092c7158c4904547985e0eec2a38ee9081626ba2a3d00512c2259c2a38962985f3c5c7d5896112ce38bc4b14bc5864a30ba5d7cbeb020e042c5d74bad88921242577cc65187a31a462a8c6d178a2bbc5d64af38022003c07e4aef809a3cfa575c51b1b892b8e0f981f102b206f2569c5630ac22562533c03b16e129265778af315c62bac5698a4918c2299a802d00312cd3eae78b90049dcf0f9c1f289308ee71dcc10e4beb97d63eac6324e5d8ae63b9c10e4c7da04607ca605ce5d07ea0c32395cc0b192e1cac63e5025950a3fc42484cd382d205646be4b5187ea00fc0218b50979b2f346488c89192a31646498bb118c316cc0268cd28bdf31bc62a8c61178a31a42f7874c97472e8c5e5810d175d2e8e088811317452d766328b5d1759408e0ac81691a7540860ce85330a1d3cae03280671e55407e1768960a03b21ec5828880934721dc4d1501b87ee07f4804cb6707bd268e4d79009134526761db8877933a21da80cc63d1d11405e5ad8f32a02b21bc4b382e712c5155e05f8556a00b40144b350138ae61004808c58f0ee6087a2a3c3ff07ca09847c285471ad9403e7a1821ea01b102c78b45478f7a151c3d7500b87fe3e144bc500985c621f2803cee905da21ba802cee92007258c17089609dd315cc2008ee8a0030e6443d4fff8f76164243bcffb10ed267617682e713393ff61f2888e9ff70b8443a4d3799e633dc13382fb082e34da7d8c017001e05f2354c6a91f61350e0608d429b8f102c42a423f950a08fc6e384a09ff314ec69681f28fcf160420a87e686831a8c1a04ff786363f827fac19f04a20e321c2c025070906ce7f781b284e3006419482709fe7030c0b1820e9fe300dc0474fef8032005c07e4fed8956121a2eac5d50d693fae09a8222842315b40b182109fd31ac473f4b818afe2e026d6c3f91b590dfe643837f18b929e62b583f9018629e2384c4090e112d4e2068b529f7f105c7df4fd588223f527f3c7bd1f093f8e2be85108423031410846c38d863f8a7f2c6c3099e14327f1c6c71e113d966be8f6500351a76300869c9fc309841f4872483cf0fcc0f34b0d8c7a2c321a0c13f06813f4e41486251fa53e063ba87790e4a1e5c18c8f8105690ef605a829e870f0ef418c838705690dd61cb83749c671014719469f8d3e13441964fdf8e16390a639c32b07112c5e2a584b48d43100c58b44d389a61a825e3cbc718e6044462f4fdd99ee33cc69b47098aea1c227edc465091d3f663b48fba9faf0e6c7b48aa09fab0ea421a4e9b882a3a6a7e9c5a70cb920e60c488389fa30ca41c54fcf882a0fc421c4fcd830a0752419c5f110653f2e2fb85b09f9333cc5544fc78a6e1bf241cc4090d7e20e45374fc58d461bd27e1c25105a5369e19586a91b4d3f0601b82429f7f33dc6798c3907a634da7dec6570d213eee1f5856502a2081a7dcc3fd084934de2078d369f6f00d40ba4b05880e2c122fac5f50d993ed63b4820697fb01145fe4fb38602104c21a4fb18d5a16c27d7c03d00760d5a7d6cc89176204245f74fab82122eb2141c3e505053ea66b78f929f4f0d6c02083589f4b15e4207821c94d3103c5344f49881e3d227cfc3f71f3d3e8e29f84909f433e4c01b83569f3f05946f48ec29f3b09b4059809c9f371adc2328f2c9ceb15f473a4ec99d920b5a7ccc52b09923e5e2248d2a847705bc11d835c962f2c5c3834f9584da02727c9c3571f060902384c6bf0e113e467b687069f1f0c8c35786ab15b138063808e008cb3196432d85b09f1b2f0c6dd4f8b899214ac2b48f5b889213a25e8c6431d892f3e0d581a500350b6616c806b05a50dc6204857914e60dc410e4b5b8dfe2d6a5e1c03b007a0d7216ccf5b05b12f065e18bcf17462f045e88f89804616e411a878510262ae2717ce2f1f0933262b683f719913e1e268855c8c6316043184f8587ca109a282c5051dc50e1e123838696c31ddc3b281d4958b2a3c1fb81fd0ada2f8c3e4882b16c22b12749c4191d252e363588b8c99f71ac42b58cfa9bd33e0c6f4835686df0dbc15a4c398af2103c67b8cf318713e0e1ab85d706b5388e2c08e2296130c8c5844f2f99722d4a2bbc5770a3a3cba67dc17319f532e63bd83be96d30d642e98b68850b32e41424f81848e0e220d9c06503653dfe130828099f714b467d4f7d8c3e1bf27bdcdab001e36ea7bcc41519f93dde2b4849c9eeb1abc3558ac89ee735342594f718b0212d27b7c5811a093db639a884a9ed7091c15a47218e4201ea235c46b0a253da668984249ecf131c0bfc57702fd3d762b28f5c9ecb0664112481d903a20527b1c56507ce3d760a482069eb7196c12d82d29ea7105421b4f4f88ce12ca7a3c6150df53d1626786c31e771aac5b64f339d6218a42d84f2f898e05fa708c40f0af238447624f2d8a6a144a420c40f10813cae19183869e4f1604792cd5f00ca33f2791c3f502de030c1074f1d8066023a78ccd7d04453c566b88dab05393c362328f0b8afa12ba581c56b1605135626a855c9def15dc2078a6f031e3842775c34707bd180e0cd86030c813b5e09f81ee9dab16046be84b49d8316046af8e3d19f9180e1c5860304b2019c1114ead8d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x8e41fa8469092e2b241a384d302ee006c6d280b10539125e1fa859506b608e4577416f96fe1fac01f868307ea19ec327867f0b0207fc722849108ca11a47ba816f107a1be42ca823915921a74193835b092e0a741e68feb1b4920f633d8f750db20ec40b7844b1592089471184d310792dfe01f8f7096ef2db45aec5b104d63cca5a8c6e30db22db47584b238ae235923f5c7eb135f14dc30f8bac8fd700fc3f5867b1ee11fae01f8581135e1faa4dcc3ed040d26be7bc822906191eae3d5858e934715c453284031aa921f64dc8405135d1fae38b87eb0b0200fc30f868f1cd2268c591853f19fa2fac62f841910a6400443e4b238c3e16042488a851eea33f4584c3cb07820d6212cce9f1dea0962577c327159129260b281f2933b013441a47eb8b0200fc7bc8229061a00fc2c08f7904520e4c385899d0c8619fc37183a50db21bbc1d88e9f0fd52676376868e8fd7268c73d87eb19b22ee466f8cdd19c6300c66a8ce1021201242dd82a10d7e22023f5c495133a100c1a2c5710fd5011e2c88d61076d00fe01f8047095619fc7a54047807e19ec341804707ea193c32984ab0cae19fc1a28a4915de3fbc5798f750b2a08e42d8832706b62bd40bb4aef807e19fc023867b0c9e194c255848f09161b5c370816f15de388c2698d7c949300fc023867b1d110d1601f84ab0dde3912023c03f095619fc7a58a49007e1a0c32b867f0cf61c5c5848b230aa20d145f1882b01fa011c032806713462a1461e8c5f18d231ac62a8c210b7e07d2584ca49007e12ac33f80f101ee2c24591c4ab0cfe19ec247848b08961b5c3708f8d094615345b68ac89613332424786e11f552bd629f848e95df122c22585b0949300fc34184ab0cae19fc33d87170db21bbc4d18c6718d231ac6378c630b6613dc738403f949218f4599803e95d715542574ae98c3e1a3a568c3ef1b412b062b1886c949300fc3588a49151e3e346b54a4b87ee2c8a0b0c4cd02c1292601f86ef134f1bb45d649a183fe2c2249ac3fb044d24a6602842891e30f9c10448c392ce407c437487789a22f1243ac87512520b9c491487585da0b8c49a48518c0a3c2240ccf49120517be2e485cd06b114a66338bb1192a316464b8c91009a16d441144d58ac228d2254ccf91f0903e61fd8c911762324c62386110b6603e224ac49511de147c51744958a42146c47843fb918623ec163c51f14810a4e28d88fe844f32445d88c9318b23e2462340f980462f9a01fc03f0b36391430f853f0dde1b8407c87f70d120bf425184af051a16041ae8fef16fd05be0228b5081f300fc30f848b1c8a1b8437787170b362a141ae804302de1a2418680f901e63eac6dd84a282df1a3c24c8495110900fe254806908ce0a4c344803f09aa05bc17e82c70a7e11cc37786d70dc2089c29484a0844f0fd40788b671ba20d6c0bb84d3044d0b1e149816f05fa35341fa84d5007e1c5c345868908ce01a42548491058e0fec60585291ae230fc11c84a30c523ccc2a686ab16b62db4565841c87f70fd40ff80f116ce37441fd835906ae1aac6698227844e0f3479943fb9ba20fd438b868b0d121c2c14682871a723ccc3558b5b09a60d6c1fd86b7027e05645e688510ae21c14422876919d6270a163c2fd07ea1c5c1d883a50db21b8c1638c0b1ae230fc20e8239202d0b1e1fa81ff01e22d9c163835f044e05dc09c83cd07a2157424b8c48858f08e41438d3909a63cca0b7c03f15a61c5c14980cd0e160c3407d85ef00d213541498717061a03cc5b3803f01f61a2413782c31b762b4c345846508ce1c2c32f832f09222f345428bc1103231f469d816f07c2112c2d886ab09a60d74565813f10a2081c3b3887519ee028c80e82c690eb26844d38ef712c1214645a87d58a4224720b7c30d058636ec32f832f178203cc5b3816f1f521f5240cc6d90dc6128c225854d0ba11f565608af515da292c5728ad100963cfa26ac2930d1213541fa82371c5e1bbc3708bc316ee0a7a26ac03f15a61c5c14980cd0e160c3407d84d50bdf1464636896c89ab0a4c3458f02858f21442908870857b15c43ea416f81e60b1c17e82bd058636ec5249008807f0a4c3458069007e13540b745d196da16c20b7c71707ee1a240b780f305fa2d9c6028f9289ab1a2c0348465007e1c5c34483a50db21bbc692816f01f603cc16382bd1d3a406c5748aed1582292c56a8afb009620620b7ce89061900fe1fb816f007e083c248803d0dde1b841ae403f87ee05bc01f820e8527119438585ef05261c5c29f861f07622b4c248868f202a1fdc24c81f303e2125471e886f10ea21f442f887f1102408c1f6887715d512565d18b5c85271c5c14942cf864a1352149c5ef08ce1c2c30f8ad30d1e405416784910dde1b5c3709005092a0f041fa82931b762bbc1ae8d251ade0e2a24acb6906b6374431a817709a616c2167c61f0d1e18ac00284670952174424a87f70c6612641208aef1a9a34941678d3b1e121a7419183a51f1e134a577c0cd15de2e8c4d1887510fa214c43f80fb0a42401a80ac4671c5e11cc37786d70dc22f0c24f8f090a9a2db2802c3271e1138be30f8f0289ab0f5c19384d48bdf0fdc03480cd0e16197c6648e2f0a3211cc23c87170dde1b5c3708fab012e03c40798d4d0bde085480a855f18d93eae1fb8b67180a0d6a717c3f70c3e) (ReplayFast.packedGroup 6 0x9cc0268b3f021a361c3348b8297f732c47234b858e021bfc7e54a63803e00845314355808a0d52406cb27133a3282330cbc30bb21c041ee85550a9e1a742fe880d173e1984650480d978617f45c28b9b165616cc026880c970b19843328b8497db007c087807897d71b1c2864bcd83a214925e2c665166e17f45a24bc38e021bfc2ec85b08b7716ec26c8440978318446a8867317112ee613d8232854b014c1528ba697631c447574baf8e2e0ebc7d94bad87e6083a360c4f70bda1b025d3c5e51b152e8e01a8e2c97030fc4183843896ff0ffc174842707720ae25bbc6471aad2dc620085731ac92db60c18d69072e2d825aec6691b0d2d4600f8e389623008c03c4aef851a2a12574c04d00f12b9e1468b5e95c717c46ce4a778daa1b6c63c4a6797f633aa4b1c51b111124d62b9870d0b1e354c53948779ea610ec1f883108f5715c43d548398ad213a2415c4d91cc91fee20a8b808f7310441d484328ddf060c2038e5c8dd70ecc38b8e628dc70044007808b1ff11b5e701821c8d072a8470188548b370c6c41c441d85de3e12144c323074639fa0acc2610f722aa207cc3eb040d026e20682bc807f056401f80f9051210c41818683074a02fc1fb8123042a03ac2cd841d01351a2e3e383b6851300fc07c86ed0dde0a245738128851303e437686e3007e05643478ae3016e02ac703812901ce0a2233dc56b162118ee0118f1e8c6b07f441545d187ce1b5a2cac3f714ed0cf6016833c87b30fac78243c781e63e52002c3d9000a18ac1e3829c88c3016c2304529881e1fea1afc5791dc9037e03280de85130fdc6028b6706bd056607c83a501f214a437781590cfe2b9a0acc03f01f21c5c0ac83090a521bbc07680eb083a04ac1fa86ed0d1e18ac31a863b051200145ad848f08ce16c2294c15910ee00fa0acc0f9074a00fc29483030d161a2434180f902b21bbc2ca80eb01ce038c08d8e6f179a3f6c24881b707f611440b0801a8b2b00fc2948683060639bc07c81590dde1b64371868b0d12197c58b85d1093a2b0c22483fa8a5300fc49a852886c30f9c1b04529807e04ac07c85290a321bb42ca80f9007e04a4376870b0d1e190c25586ea8a5300fc09480ed01f2197c37183a50db21bbc3768ecb0a5219ec2e840f9807e03e418480c1025524d6075812890ef0c2409440f981f21a0c33f8643007e1c2c095812901d612ac05f86eb8ae2299c4b1858d0d0b146424744ad8ae235542c640f9895a00fc342811b0d161a240ac832f0cbe128c25084491e1a166c2398a8501f11a1601f84b308ca12b41818d4d162e1a2c34481590cbe0cbc24e844908e62a1449a44ad807e04ac2568ae90d0a16522a3c58101d612d2256c4ad0c5600fc43b80e301ce03b407580cd0a321c2c38b86e10256027c5e18fab12c6151a256c6eb0d1d125e1f6820882b312b40ac867f092e2b9e255848e95c704ac01f4a67900233cc762896c92cf3db467548199f220822256c49702b212b4255803f0d061c5c0758571019a1464385812b013e02fc4b1858d1002200c67b8ee50ed220644788966892f0564341887682b300fc1d8815901ce038c29f81f302d22dc20acc03f092e1a241d884b3162e14fc25180bb015e07cc0f8815900da006a36bc3ed13e1125e24b861f0fed125e30f8717007e1a3c43b86d701da03ac066862b0a7604ac5f1809f15a6125a43bc129007d1b5e09585958932124224bc70b0a32151a227c3b11cb50d867b482088133056443b403f807e02641b086830d1212cc58b847309390d8601f849684df034c806423988ce3c22113c40110a905de0358db282df034c69e409982de026401f81770d061a242598b1706c207cc0f8806d094602d4533417782de026401f82270cf605dc0f981f102d2056457183f500da369400d80b5053905de0b78099044e19ec32b803f02ee09bc7ba85950dae08e47a28ac884df05dc5a88d4d1c89089e01f80990fee09bc25e85f70c361b5436f8b7682df0ec40b7809915de0c1c17e803f0d062dfc2598d4d097a1a2c344865f0dc60e9436c841d16da089c34184b30d16119c232849107f6113c5ae4227865e2b9c1a1822696ff155425a4aef95de00fc5714aef876200fc57781770cae11946a686d716a32fbc6338f3d18b12bbe3768099007e119c25e8b510d1d2b8e247826f8cfe12ca065c57d0a1d02661b0826f02de0264327861f091e1244232846915c6112c5658f750df1026601f861f06c209bc0b781f1096601b425e8b1703e605940b48f4f092211945718aef0d12112c25180cb013218a42d88acb1e752bbe3478f0914d63cea503c7730b1d269e30285b09103281428d8a0690ff28d428d8a3a907b26643f5c51b13291cae2b987670ed233dc401821f0216163a1b0c03f0e5619fc34181770cbe391423286d706c11cae39586b1007e12f458b8f5a8e5700fc259865f0c3e11941fd83608daf220428f885286c33eb46448c9106c21842137c9a707621bb436c83a50dc600fc32f826f0cf6195c3418e9f0ba205dc269c87f0a42214a137c71707621bb436c86e3007e125c344830d04de134a2e8c32f044e325c64c834b150a1a5c39544d389663d3c2349025096a176c2a985d0892f22140bbcbeb175e2e9c0898bec82df05bc29b816f16fe1a0c33d87eb0b0200fc37786e10dae14fc2588595046e)) (q (ReplayFast.packedGroup 6 0x16e455542f7808a0a9c7a88dc0854f0a9c57242d58b66182440e859e854f3084153848118422f0c16a860113390b561b582d505ee181c6108d4117f90dae16a82a7184217642a785591ab213b216ac2a71842176438086ff08ee31a461082a708ee2bac6108aef054e120423b82f705aa2f0c5fe8a850aaa15642fd850d06d62dbc5c88b3d16422e4c31e867300b6273441a86bf16aa0e944de436b8aaa30842ec82a708ee12042ac8bc30bf6143457782f70c0e0b54542836b0b86142c6c68c490df10dae61085d9054e11dc5e185fb15de0bdc16a85dd17fa0cbc54286ff0712356432d8ac906d5170e2aa8c21054e11dc24085590a1a2bbc17b82d5150a13742e18d590cb617cc31e8b7516ae2c9c7078ca08cb72cdc5988b131c1e2d222f9c67313a5142e55b8ab1157a142c55f45c396f62e745a38ba10a1718f433984f713990e261c48b9d168e18f41b543898b6a0e24339836b0c1218f44088b75164e32846bc805b1be50e2659b8b131692016c34b8df3105a1a9a1b5c673138d0bde1538c2109062bb2153c2d5184217642e182a718920bdc1b58389170a198c6a48b94871330845e185dd16ea2dcc55b8e071a9217cc2fc802114f62cdc5bc8c9716350dae17b8c210bb20a9c6248bfd069a170c16a8bc30bba2a1413987010dfe0dac5ba8b7b156e381c6a485b5004229ec5318b370ce62e0c5b58b1b102a205c6cc879d071e2de417a8f1100ea0a8c54e8acd06fa3b2a1b5cc2115de30842ec89a715aa30845e185fd178a2ff417b85d9134e298c2aa854f0e020f7434e82a7069a170c16a85dd009a19bc03c838f102e2e2217bcc210b860b545428273178629645298e071a922e142fe8a47149e295c5e28a5b0222324461842a78b8630845e185d90e020f742aa83d10a9e0f5c40682a714a629444d3869d0bfa29341c48a5f06d626b2153c5c318422f0c153860515c10a9e4068a630b863084542827317860a9c3318b73166e2c6c2f9804d16ba2de2153c80d14c6170c16a8c21178617743308e0705ee29ec59b8b4f1636007c3398c4f009a20d41538b7d0bf62de217bc60714c630845e185dd150a09cc2ec80450e020f742aa83d10a9e0f5c34e85fd07122f14441865b05ee2cc45ac8c9716290bde42c8b1316562f046188815102e0aa43ce838f152a0bdc54f8f4d037e073480081d3158e2abc590850b01bd216602688351692361c5cf466198422a141398bc316ea2d045ab8b270bfa19840268d87173520362e182d51842176438083dd0aaa153c6a48b7514b22d5c5c289a70d3a2e54330880c8b87170c6108d4905aa2bc22e1c4590e02308437f85d918d230845e185c310b2293c52a866914ae17cc52d48598b860b5453188590ce619a44d88b9b1656381c7b08a5c936330845e185f3172a2c947038f611505216653182d518422f0c2ee8b411c0e346c53845c385aa30845e185c314da21645a08b3f1c0e17cc5388cb7168921666108bc30b8629b453182d50bba21642f985fb172a381c32d8d8490b326c461085d90e021bfc42c8c3d172d29b622c8c6b14ad170e2e18a6d149e293442c8a5a94db0b5402789b11a8a298c03c801f14ba381c6318b4094c70b54089810f1682381c5384a5d94e2216454349b185aa2c9c5958e07196e29b22e1c60705aa30845e185fb0b86013c4d88b271626381c089865b1ab526c6610804f178617ec16a866f15b6013c089871d15d119be3038c210bb2008432d8e0719422af441a8c4916ad196e61085d9003e298c62488828b8730845e185fb17fa293452f805b106a29441a68a5d195e170a16acc21178617742ec85550c5619bc5cc8c3f0cb6295c33585b305aa294c25785ff1826293216aca4f07b60f444d385fd149a1a3c52d82d51361196e6108a850c560f6c1e48b99053a2a2c53a8c2117862ff4022855507ae1564258865b00ba046404b80fd011e34e46698c899b7204f2545caeb14eb11dc610499d8bf62baa441ca8314da2a2c4ce8a748cdf19bc0398c211786220c5cc866318d6123a5cccaef1841220e303866f00e630845e18467091d13b662484ec8cdf30845778c21178632242ff84730bba19bc33585b30c1a20446bc888302262cdc6cf8b12910719bc3358c2119622a1431583db07920a7406088828cdf30846588bc3191217ec2ff847308fe14c45b98b3f164a2e6433789cd0d7e37d2658cc211912176437f8ac8991330842398aea888b32242224b838bca044c3398b82992f0a9c6274c958bfa16c2608c05f18212e9e0268ba699270a9c2614c9185460a9c6a68a4c9913363c5744c4f821a01346274c7d8a2a34646b94c6d80aa20da635c5f315d531a66cc8aea98c721645cd4c5f83961c9a0ddc1bb138531660278021039a01ea62ac7cd09bd31260208cbc987f173438086ff187b18642d84c218a9e127c703849c93630a9c4d84663970a17644d38b250cc62a12577c54f1a922bbc25149ad94b629341ed83d105aa26b45274b858b9a2e124d6c2a71359302e6a2807c934f1c0437f89a69807387403d4bc58ce619945a24a558ce629525c5c7dd106d2e265e18b6b0b6a2e2c74a8b4696d72dac306867317892dae59d8b6b0bfa38ec5c44b8b8b6a2e2a5c1c60d1b622ba2331c2731786013459f85fd172e300c5418295172a2e0c33181131b0d300e5e185fd172e) (ReplayFast.packedGroup 6 0x14042c884590972274c30f8449140d0f0608a896d0b0a158477089c8842704544b685410ac6248475b89c3080215844e480bf149626dc44888cd0b0a2b343de83e3138a273c2648cf307362e440c0879d0d6e14ac72a41158ac624842b089c9022a2214441855702e2057c1e08630822b16142b089c90ac624842af8b6d13a612e410989c315120fcc20a87511d1a34844668a7d1356027c059857f05e234bc4e7851f0b22045440080cd19e63bd453789be84272db44e984b901fe16142b089c90ac624841798403165e26ac53c83f9160636b410989b702be233456687c50f7635f44238b93139d2cbe2c1841f0e3209cc5974b6d8ac227242b189211782270c2c285611392158c4908b6d08062ebc2138f8507c626ac58189b6975f100c2c285410f7a33cc38386430ac227242b189210abe112429b8581096a03dc0788b311a5e006c26684ea96db0b7c17382ed136626ac586c267161916162c285878e22270a2c2c5850b0e1c2c2b089c90ac624842a285430a822a241f98eb7119a221438689d3178225b45b689b7175e292c58189b3013e26ac399c2e30e652db65e289cf0a5a13245e189bf16da04fc7cb4bc3881e10447ea83a90d960b7c1838301135626cc1f48bc316a52f16207818510aa05fc35b86bf137e10447ea83a905be0c1c18089ab13660fa45e1c26101a63e025e0c3f3082a2dca4d6c44f150a26b216ec37d05b9291e523858c970f030471a42a99e920aa47624a4d87ce10042b98a4d084e04145c34a6787ce054453346778ae219da5dcc3e714cd2c8e201871116452d262328b48956312e4558473396d6034c3994bb18612049a2b2c4c70ac92e8e13c8a98974315cc6b44b9f88b206042804b9d8ae21c1a5cdc521166d2e663928f40972f0fac7eb4b95867235d40e88cb286eb0c6c1ba47558162030c00d4117822e1d542c74b938afa11942584b919e8608725c7c32307460d6a5c4c40105ce2e3c0b74b85830a147c72e4b8181d608925bec41b01d2088a5bdc71918e12de673a84b30302190c7084b778a3e16325bac5311b992dce2c08a7d99fa3c9453e4b718ade2cda00cc019002e3eaa5b7c51f11112dae2b9816e850b028c1428efa96c30f9c0518e09092d2d661cd8b588ee31c4456647538e221dc22e9c4650195138628d84c70b16393427042d384ce0b4c3a985d3052d20b61d881ec8c031804326437b87ce20b41bd4b5d99ee164a5acc40116af2d8410e477188060af22b2c56502a21dc22bbc1850aed2d561be8b3888c7008c0898462969f022c042801a9693206c6e64b478d96068c79644478056111a222c02508892d1604b803b19fd085667e83c104292d064e88ad993861c4c4e945ab8b560e9419185ad0b4e2b62552c049154918963128c94967f32345f8810917652cf629e861f0de52cde2b0858c96631134062849e9657131c2b7850087af0f5c1e482a706ae1ad23b9c195033e23121bcc5730ee6162a12bc5ff058a0de412b4b278bca01342dc8023164e0934595807b072e2f9c1574b2b8b723342593c5e50b72395a592c04d1bf604ea16bc30305ad2c860848d8496370e9469f4b1580823002589c06b04420e0c69a4b118ce6044c6054aad9eae37aa527c059198d28de1ca8fb89067074c41949cb8052363c5f6413b809a2c4209cc13902760f04214472b88020f9c2b182090ed21cac6fc49c58736293a479c2f309723592002c41704ce0c8c6878d0d040600147d7801b1e563f0a464c093155923160578c2e8a3b02dc6ec42c79746006c055817485270a4c28e82c713891476290851d13950a4e46282931191125624a88f28ba7174c79440039c2e000c6c24a318026374a34dc69b18e523ce5188a370a3a23ca580c3a318652bc616f83931f7d2bbe1768f8495db099c55f4aeb81d23be2572c3231871011e25c82f3008d2b862b18a651ac20dea56dc4b90b212b565ee8802959b0f8c1cd8424958f0e9461c4abf883638c255ec7f514c92ade7748dc5055212b22cfc57f0b3d0dee1f3837a95631c345bb4aaf881e215428f8eee8cef0bac206867694f7104453d4a9d874234fa54ac57115512a2e20a8b80950f04fc1034a8387da3d7253dc3a1196929d638b861f0df50566206815894e307e42078f2e94db187c3494a6388260c042194a5587b62952431c0e910c50e9e1d38d1694bf108c1134a5d84f60d3a2cfc0e90b3d296e04f812694b3100420e4a5787fe109a52ac2a70531294e046812894a30a9c1ed83c905f20a62330c2f90cc1293e1138cf91e1d29362b183e716e12926203818f1ecd291e6b08424940f14dc24349cd88161a0a4dec2a717fd26c620c819b196926b6358853b16011dc67dd877109c1269e7018fba933b15b405f8216904f0fbc41348838ada3b4242cc57f204120d604681f2905b344c103482786460e841ad481d882a3af240ac40d0959203625c858e8f9b0234524479d8ae22ec23a7c2f91a391a9e35a86fc8cdf10546ef4663875a2b42330c4131afd196e1858e808c03209c3a780da8b7f16fc5dc45f38e32326a2e1c573080e281a2cfc41b19f915561f78bae8a9f0fbc21c437b880610921bcc37b06f11436024810900f113e602584f88a1716e430644f98046071c03d44f7984e30942c48c2a89db13b461184fb190913b627c84f718510e263e68a9686d7))) (q (q (ReplayFast.packedGroup 6 0x31dc6f28069193a178c01c800318de1b746148bf7023a042e6368bf080eb1dfc0018c6f1eb232842ec8039048209cc0348c9d191a19ac2f182d4800701a464e8075190a178c00184f3191a19cc22d87dd1839000e001848100ea000c0858c510bb201140348c8d04aa32743398c851932178c6068293185213b436e81c50fba205c1b98ca91ab207b446342938486090464e867305262fdc16f86f90d56274c56487f685273264046840518ee07441498d07119510160468d59195213744e38715052509560348c9d000632343398075190a32642f1810b18a2176402282551ab2090465482730b6a18244088d790dba30a45fb80ff0ce630c41518b5505ef367c62d42559a82090a03ac4770007000c5f88069181a2ecc010807504aa32145d98c5b009a3274646811300f21ce46818c9317fd09565d9807518b630340108bc5191901d60018bf10f4a01a464e86671a8a3034646802102263cc403a807d190a30a40e68e4118ed042e0018bf100d23274606810b1942095440987851b1212645e94255993a0954642836b1919095664e84ab04a9042e2228c5b193a00b433685bf0f0a204c28585df0f49000e0348c9d000631442dc810b176611dc6428c8d18da3784555410b800631440348c9d009237bc085825b97a612646504255994a177c333850a8217000c6288c0d005a1e0c2df400380d2327460680030002009c0108bd31766042c2ec804515f2018417b8e07137a321465085ff194a2a345c58824800717640228069193a2be40018bb304aa018417b89bd190a17fc02a8ca5106e13fc3ec8bd31042381c5468ca084ab000c5d98069193a042e62d8e3f0f161f7423b8c6d1909000e0348c9d181a041c03681cd038231dc614800318b638fc3c5838f15d1000e1be8e4100d6095412d8c8505461774001406d96223232034cbe7191a01a45f8805500da31bc606810b08b22be4241847f176632640108e05039e316c03b873b0e721e146bc845f08ba1674276806b1a962cbc63b8c3b18a101b623f806c83bf312c652406d80da120c5d9406d993201a46068021039e01b45f88073167e2f9c038c04900ee1ce46bc8d9f1896316c6f88ca480db303464c81cf004201a45f8804900e601c4614806d00d6321462d8b3f1b4501c66068c99039e0084034818100e632640ef847500e1077e5f8804900e601bc64284ed167e3882034cc0d03be019402e806900ce30a45d98c8518b600842cc41df880a11d4642879f18a2120c5d98af9165e316c0ef8c0c8f3f1e7c64647fd8dce31da3cfc79f18b630347068c6f005a120c23a8bb3190a044c79887a58f1a32923cfc2ab19191d5e5ee8c768b333ce4202c47f19310aae02d8c9d09062ecc011847f19320134155873917da01ec5518bd28557016c64e847504fb305c64241df809a2fea02dc05b17a61264650866b03be2ecc2f285b90c1a204460b877e83bf016c5e984450932328433585e50b72033457b804d00462ae45d388131022205c3c28d03071e353c11a824d00f609f413b831b080a1e7c3ab87a505560dd464281c901af11cc64c405b819a111457b805b176601340878f3f1649016e2dc844518de047401c8477190a016c6638ca5059612043fe8c99190a016c2dc8cc7194a1114637880718ee077c5f0851309da32b42cc80d6900f1794403882f181a0764614477f88ee3212222c44517662f04642877f08ee31fa3bfcc8d0efe2fc45e08c8517fe11145d98bc1190a17ac3348bdb08fa32725ffc4ab19491dfe64689bb193a2f04642844508fa2eca222c77f18fe1714646811308892e0e5c18c8c8eff01345e08c8517fe32742f2877f198638fc65284ab17e12ffe5e08be788ea32123bfcd030efd2f763788c988f071e0c1c78aa48dcb32ec3728ca897832f745d98bc119192f766468023178b044c702477f804616e439c877f102201e411982f10c192f065e08f3519392f0e6578aaa9783305c3e58a97090631fa127c673049d141e33385df02263cc42838c8500963904614438593960e145e98b4518192a8e0e781c9181a2d14614432b8d8a0cac1c5412d89962a8a004c025025a0024210873b00f51e3e012878e975f1c4447b4b9187b21fd45b744a197fa12825c3cbcf04552cf61f38d6c83eb0f9c3de87bf19ee1da42c981c5040d015e02b81f492530e9449447158e2a2cf21ebc6ff07ad2cae28d8b2a966315b459849c587c627125b6c2a71b812c561538b14903b0fbc40e4b51809a2d422cdc3970b3509663c68258965f0a9c6624349854e0d2258ec2a718012a761848b86952b1c3454a4a7d806a304200cc013003129e62088a9c94ab0a9c61645cd8b9a3f02503c3c914a90eee31b8b1c870f0eec1c34443805e110a138c20104e124a620b8f8e87ab0fdc49442598bfe0962167c3d5059d0d0e1538342922b0e9473642bb854e0aea3a0c53b0e8122461d88fe88b0b0f3c03f8203040211c4462801b08ae35da2afc4c90a56174a2a0c1671b590f062008aee84273efc48a41158ac615842a089211392161408a896d042622141e089cf081e3bdc4df855f119a059c5448dad138626ac1f282ed1712109c4d987bd082e33dc2c9821f030203347ce853b075630e40f78329169d157e08a896d081e0f044e78213110a16142b089c90a8615040c2851f10aa1ddc67b87311002) (ReplayFast.packedGroup 6 0x1d7c0258009032101160018c7f1c3232a45d981d3191a2cfc666873f1a621b7c65685890a4d008600f8bb3009e2be401080671c1a1e3458a8c6f194a31442f484631919008600f8bb3009e000c63f8025167e387403c401f80c200d46a382a3003e04d453e847d003603fc0708c8501222fc402a8e1508b9007e57c8a5518a230a423e8c8500b2000c63f845d0fae349c54b4003803e2ecc00184831939000e00f8bb3191a00846428003008a314402b87dd102e0dac637805b03c6316a02dc0570fba205c0228c510b720aba001c04518a20084642801f1766323402b87dd102e0dac63785b90006016c08e8c5b14fa30d46148a4f1949015e0228c51003e2ecc64684811932008464285e300061b746368c2917e229f408e811918de093c5e94045800601146c68ca8808b008464285e3003e2ecc2408c99008a30a436e87dd102e32341b98bbf0ce632846a48c6e808b176400f8bb3004232142f1800300862be457d813500be076469c8091008a316c0478241048636a407f8da5068e0f7c1c18b1316722fc41518e16808b007c5d98003026a07640228ca90b6a017c010846119090116273872e8043007c23b8bb2803f008464e8be70006008464e804518a232fc63b8af90086015c614834918b6013423f8c9903a604fc57b806917e22d1467f8bd30122007c54f8721106638ac39d873909ea1d1c6818dfd06ce0d940998c8d021e029c05483ed04c20efa034c04518a2008464e8af90006010c02b8c290692316c2f8847f193232fc63b81d300d231bc5738bd3191a007c59040699ebe041c705878a80af000c0108c9d08fe32640228c51197e31dc0e98073030207c402b851309da231a02bc02108ea3272022c021193a2f9c0108c9d08fe326402784590046011461484ed0392300a022c04518b6000c0108c9d08fe3264027802300e6010c09a8d4b00d631dc00d81d30c76024439d87390e7a1d1c3c2874b0f6e323402b8bf1167e2c8403880db097e167463782e50465015e7068b4518de2f4c5d28cc0808b323401185f116420aac5f840218042316c0348c8500e6000c2258c8d00ae31440228c4900ce01ac63b8bf1167e30a46368d811e99015e0108c5b00d232142f1802316422fc40338101163231ba010c44b00ae000c0108c4918a1008664680210e72340c26182a3071e205c39d878500ae179403984450046353c285805b18de09cc32f86710cd632b465084310932048c189402180e60084628813b191a016c59f402180ae008400140578bca000c63b806d164e31bc628810d00ea2f4c14682db195216d474c8057102230a46bc8b4500e62cfc6cf807d190a074c06b410d8bca000c39c838f1a06205c3b08e99185232a409a82db0ea20d5203ac04d038901b663b800300ea2f4c0368c5b0bca2c9c5a88c51071e36340ed406d80d232140278def18a201140358c29038e01b203ac003021a01d4034c06f00d1043663b8c5b164e31446c68e07195232842da866d00ae0a946148b4517e101d66428c7700ea011403581de80eb321403a8ca50bc63144011878d17e22c846464045820231bc0348c850bc6000c2ec8c4918ee01145e9801f021a3612022cc85008a077e61481c70bc612646468ca1101e384a022c003008604d400d81df193213940ee804483bf01cc303868483b7205c74c8ca8820304046738ca4820301a46428075809e32346638cb70b66096a034caf9191a01a465285df0cca01d46378b6d18a2008c2858817071e14345f882c31a9901d6646806908e6326430282df1622000c02181d3039231dc614813503b60df400d8db704ba03bc77f4069991a11cc64c86050006339c6378b1103a6072463b8c2903b60df42538db70fa233f2022c6351add00862ec8c4880070084642800318ee01d40348c9d181a12045d9804f04a9008623980748007000c6378069193a0084016c5e305263212010c075000631bc6068af915f600b462d8481176608840108c51008a17641458b6d05762c1c1208c8500ce01ac5e9828717e230a412b81010382077a110c07504421ba46544221981a0cf43c2881300d22ef464e41c597da3232016c1c518a208845d98069193a3034016807508e63234642805b16422fc2110c48100e907160018c6f008a17641208af904860d0c5838bd3087a32a403a8069193a30340e28481176507162da804d004e183c1508811102e0d8c681838f049601ec03c8d15054606fc0e080ff17e230a411081b280eb000c6378069193a303457c8c9900ea2ecc0e28c85051e31dc14982c518a2011421e8b6d1952316c2da8e48858b01a464e800318de07146428293193201d45d98c0d0b720b147248c5a858b01a464e8075176616e40018c6f038a32141478c77052630340108e4100de30a46738d4d009632941618c8d167e182a149c5e50bbe316c652806f19cd0a3e0e28c8500d2327464c80751766000c6378c0d051e3144593882f172a316c2ef8363194a0b14694428f80d2327464c807517660714642800318de303457c8b6d18b6179444f838f102e379c3088ca10cbe0a3c64686651b5e32920e2cc0d00ea2ecc0348c9d009e071463b82558e3a31620e2c069193a303464c80751766073c01081c518a2011421e8ca90b6a376a0e2c1cf0a4501d664c807518a211dc6428069193a178c2dc8c0d105e)) (q (ReplayFast.packedGroup 6 0x16dc5ec401d800631fc0038c9d0b6e0024637802b17a600c46288e07194219b430688111af2204c693802f181a3634654844109b218b464c862108f63294642878d021500260018c7f000e32742db800919423234335801f0c1a2f643a6881310220074017803117a6349c6818c0d18a2047c146844105b62fd46548a7d069613646148c7719321d840f28be918b5007e0038c9d0bca177c00f8c5a80133d646288045194a30d462d8009000e32742f2800318fe00c40248ca918fa326423d8028809319f40018c7f0b9e20a4139834e808b000c63f8f5918a200c40038c9d0b6e177c5ec8007193a19946464041839a3032016c007005a327201ec00318fe00cc01a803717a6303462884db174500860038c9d000631fc2db8bc28013000c63f800717763272003c00718b6008462880091766000c63f847d07123212010c0091766015c0048bb308fa32140038c5b000631fc0108cbf1ab201146064021804214640048bb308fa321470d800718b6000c63f8c77007a13cc2898ae30fae1f6c6938d31008230346c6813514fa32a475585c109b2111c5e9404189b62f3201ec0091766001c62d847d190a000c63f803d181a0104022cc551951010663b81d1191a000c63f84db005e02242c486df195900f663b800718b600245d9847d190a17c470d85cd07ea000c63f8afb1b1a32a426c8c5f18520da45488e73134100860048bb30a3211f464285cd065e001c62d800318fe017c0428c2909da144c6cf87d70eb6389c6068cbf17ca31da004c00918ee000c63f800718b600f40108c0d039e01343c780448043008401e800918ee001c62d800318fe32fc628844518de1a043738ca9008213646508a990b8e09cc4144041888a31bc0018c7f0b8a1464026802515f22bec65484d91bfe1e3c54c87cb0fa606fc0e4827304fe340c3a182c118522f4c09d8235026a00ec07f832f02ea05ec188820b041a0a8c16482bf09d209241ef84cb06c604da010cca500423284310800318fe16f40038c5b0bd600f40048c77009a009457b8041197e31440248ca909b237fc3c78a990f961f4c0e48d0310160b04125824d0d3208d41588fe10f460dd2024c0090ff901060038c5b007a000c63f8021194216f4606804d15590086652803d001231dc0038c5b009a000c63f802118a232fc6068aad1c8e170439c8ca91a060d347898bab18dd00866528c8d000e316c026800318fe111463786870bd600944e582b317a62fc4148811b00423d54188403d8eae00260038c5b000631fc01280090f160e3c3ee8ab5193211e40144009800e316c0018c7f004a00243e587d30e862ad464c847904f900260018c7f007a32140048c5108f232646ff8ca91b1a210c606403d801231440038c5b009a000c63f80250fc62a4c6fe8c2905460d8c01e87df0e86316403d8079181a06fc07f8041026a01246be81b2809301cc59f403d800e0bda004c0090e76349c01040299b3e3212010c003152e31fa004c00718b6000c63f8025156a326423c8c85000e316c60a86e4800f00840038bb3000631fc0048c0d005e2be4027802918ee1e04628804900b2019c3c68b1d194a00f4798812b190a214c23c81f280b3001c02780290092002401081291c96214a024c009181a000c63f80071766013c0148c770f023144010802f1c1a2b9c5f88bd30092024c03b873b0e8e110c053404f991a2ecc0898b3f1c1a31ba014c0071766352c614804b000631fc0108009181a00bc03b873b1a4e137c0224021800e2ecc0048c0d039a070463b8d4b1851001e0018c7f001230340178af914aa01846288d47054600845e9800717e23234082802918de30d4652847d11923212014cbf117a6000c63f82791e361d243e78028800f00845e98af914aa3144706878d18de32946468279000631fc0888669000e01a2010c00318fe2be452a8c510b8a01846a385f91d42105c1b18009181a00cc0108e0d0f1a0b3408c85e108fa023c6428485032a32646148059009d00865f8802100b601a623e8c8480b730a4028800318fe2be452a8c510b8a17e475083630012303422c804f00af121464c404f89da20ea010caf914aa31440048c0d1a9631dc0018c7f090a306464c401f986a3292004c5f900062be457d800909e6007c5d9848500c23a8401a847d1932351c20b84ed026a076453e8a910702006c06f8cfd04da154c2a583df013a082c16383531add007e0018c7f15f201cc01280211852012c00f8c51197e2c546c68c7700ce32a40e38b3f0b82013c03b401f804230a46468057003e31da02bc00318fe171401284f9009f2f5c39d4021991a17e40018c7f15f204d46a5806b188631dc58a82a318a2008464284791932074c0278bf11c1a2d14637889517a5013e0018c7f004a012408489cb00f62f4c39c803b0e9638a400d402195f201ac58a8c511a9631dc09a800318fe3234012807308b2013c4e5838517a62cfc01d807909121cec0ee84208013000c63f8009197e31440188d4b185200845d98485193211f4642805908ba1f5c6938515008b1b9c6544021801232fc6288c8d003f000c63f80311a9630a437686f1195a1b9c64c8589195207244154009803e2ecc63b800318fe2be40108c8508f201bc6928c99191a2c541b181d318a201147068c6f1e6e044c5e98ccd168a00ec39c8c2903e2) (ReplayFast.packedGroup 6 0x1194226808b091107ae1008f86808700e402181ea83f71d442c1817908c214c43a88583089611940bc857d09e61b2c7f2845f00020d8c6658c9b190e17b422d87d70fb6349c3f081fb0d81112e232857d0b061d447f281790e32326c6078c871e1a2e4c3e88c8f18ba12e46cf87d71a4e210c640844b0d6a32ac26e8a4283f7168434b81fb195617546404461888a117e38c8c0e888f36ac251436d86da02d400d44458ffe22b2221c26b053905ee0bd8878838b15b40e244418ae6404221ec2e705e6236a212c465095d10867df8896880b100c400880914d21f1c0484075874a01d21eacb4f03dd0f461918390879318fc31b85b086db0db400d43b5973622aa1c4c56111590e16201877087071b3c36c835a87030a9c775437d880621f21bac6190c3a16c21b9c46f0d8e144a1b8c45510710db66d2809c8347068c580436b87c628da1a4c1a1069108ce119813886d333cc762864319ee3d241b3c0cd15850d960c0865486ab2004679840306a715c409c434f876a31e21a6c39b0a42291a1a5c4c90ad21d021a4c19700350d1e0cb815703d90d0e1838e78867b14cc00d8b4f1da50c5e36d848c85ef1c3445842318e1a2402117c711115105ee1ca887a802f15cc39b8b6a801f005c007817a844b08bc118822482bf13340af42db9f3a2f3a16ac3a518650b3638b8eb88593105c1d5801f0656096c4288de2858f0fac10442c5882e2b92161c16b03d90b061fc8ff2857f3b04226808b092102c6058854d19123d9215dc3f10766298a120c2f90cc5089639487b4842b1604108856d00920894120821480b70fd40ff83230336106477c8dd719a6016a159ce031df5030e0b180c317590ac65418a40855f09a45e742ab8c7a3ef2154c30704a907961f881e4854b051c0a48a12854312f42668d3a852b0fe45b9429385fa2c32022c2ed00890a461798b22851f348c3e48d5d01662f3c06f428b9e4e2b12143c717050d079e38b81e6850f0c1c2a7427f8ac6257213ec3991685040e3958a4d02060444809425b99e629cc35b8cf71f4a06041c6825118720ca40624257897214a212ac63d1acd03260648d6a849f0fcc0f1424b881e07e45a980d304c22a9c35b8f80827b29ec0bb8a78806f3c8c6858ec302ca15340588db9006e0f2c09e8f6484930ec46c8424588060ba46778aa8848302cc6dc4235881e07e467b8cf306e21eba119c84b019a1dec7a4422184ce105c687884116b6281c1298eb082bf057c7cb420d85f20ebc568420b8eea21145398fa50d6e060453d41e5860e078e38b8fd483bf1ac47c541dd8d62209a0edc6a90dea186c6d385b083b3027c31584a283ab13247f141cf95923b520e6c6cb14f507261d4883e811314bc2b48088838f15b40fe857d17262cc42ae80e301ce134400d41c58afe07f45c9855d166213446be41c18ad63e5c22484cd093e2cc40628d7d08d2206a0cfc6b116c505d62648b931f2e2d146b5417188e2031605980c50035025e04b81eb1c3e00cc00d413b969e07ca09cc707026f190c78641339fca121c2258ac8823f0984018404981e2012208ec2ed1ad9046e1e786ff16663c2429584491dd904660ce853502ca20b2089c4d1034e05746ca4085879e1614101820115ba039c042410d81da2b0a085c71315b504261d981078a7e29d2082c195033e1472080c4151d81037e20d80ef0445035e1d580cb862e3efa054c13f02e2057c0ea81811e31029e38b881c81231c442124089983613241018201011206842388e8a811334b400d845709d5021622b801a80fb13ec539407982ae3d9203bc62b0d1901d61918e9280e311940658f0b1cea133c268867f1fda2b242298d7c80df027c6b5406d8f8e2962034c08d0245019e04681ee80c311945bc405f87de366a02dc323074a3e0c5658cb480b3100c13083e51731015e67b8cf30551013e22485390ad219ec599849f099a132c78480b3169e185c248404d8f762e6a025cc7506da309a024c5810ada35f402483d10792357c67f8428809307f409c855c808b0f94591404189723bc201ec1191e3900de2a58d5e80631034680402f90022e6a016c3f70aad00ae05f856d0b0203ac10a4029817e39f2012c40d1561007e6798cf70af2007c10e40218a7a15ea00fcea514e50076232857d0cae12ba004c4c90a5a15f42378bea800f04bc028871a800701440498e908003001c001800118fe2ecc0128c9d0012204c69385968013001c001800918de00b463f8d73193900260008bb3000631fc012801d102e0e3c5528bf11026349c0048c5b000e32742db8c8d0916044c74b84ab00f201f45e98ca50096141c6148c77168a010200ec007193a007c0038611193900260018c7f00022ecc0128007193a16dc5c14001991a0004650800918de007462d844518a200dc0038c9d0bca000c63f86730e9a00844dd8bd3190a2fc408c8097048a0a540318dbb09360f52000c007193a007462d85e5001231bc0018c7f0b6e19b430682a5102620445f88d27182e32142cb800110462ffa00ec00918de001c64e800318fe2be4030801d0bba178c642847b191a3264339803d0052328452e8c51137a175c65484bb0b7500a60038c9d001231bc6468673000631fc30888131a4e3a5c5e98e07152e314200ec00918de001c64e801d003f19cc646401d803a000c63f8007193a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f467b8cf3043e087406681811586206c3218ead0a2d0a5e3ae800c851b33cc09c426b82922ee2124c2e111a5090e1ff82e11f0906ce7558bb0806b00d43638b48834f04cc4ff82f113a904ce17582e313dd045e67e83cd01390446179888d05da276207ec5a90c49025e2e8820880e314c430f80711c89022632384ac80ff191c40a40238046221203dc8b11d8e21ca01ac46500fe11942be8ac3006a206c23840658692108a02ec2510cc1010e2be8088806b11943fc4023808600d47218531004500e645d852112ad008e01c8035004611d201cc0350086008c21d804307660ebc01a83f100463f542be84651e1a2e4c7f285a91f9e10e457981b3079a090c1b983c90531008e01184c900ba37343688f8a804703f45c980cd008600d401c805d022218640998465060e0b7c3a883f1022e008c73b81a6804711940398b931fde2bcc2be8fe50c320f241f8841f049229dc011828d00c9008e0df807309e6025c5d481ef02fa0cbc1cf87a70f5a35e41c7845d00f6008c667424997263734231854d0945069e0d98c7918ba321c74384f682670f6c62186cb082229ec22f411180860fc41d483af085a1b6c30e86191b9a156c21e405d80ba03f602183070079017601a805d0df61b1c72c80fd021f0f2459940fd80860c1c16f875108ca2e4c24780cd00e6045a02ec043060e00d41d48e5300ba132401e824880bb15f402184651fca0ecc1d78039006a04cc5c983c908c2123c02e8446811f1c34521403d8e1a274a01cc043082a00d41f88437008615fc20a8d5f0cde00f4264808f14fa2fdc01c84ef0da63732047c57f1abe069c26484651afa37342288316807b010c1d4857f082a357c0d383af03fe0fc401e8bf7007211947f2832d1bae03f201ec043075e0ea42bf84151abe069c337803507e200f2032cbb517aa043c647403d8afe07fc2328d7d1fca0cb46eb83750266123422985b0806b14c402180350826083413383f11a2e0ea436c8dcd0ab6112a01ac0430e2e1c2c3a883f1083e13cc5c980cd006a00f45798fef0afa11947f2806500e601746c98f15011e006c6d58297037e0ecc1018e8f065e0f2414f85dd178e045c1cf87a71af2116c6418111179101965c9803d08ca00d4021871707e23c3424786d50c32118c221403d808629fc2bf803517260fc423280f71fca019401e8ff1011e0a5c01c826b01fb0dd42434065882a019201ac0430ea21c2c38b8b93019a0b7c23e8073006a29fc1f8805d01fa080c6d5829f022f2b4c2b881170972274a01acb9308fa0174021842f08620fc47f8808f15e600e401a81ff1dfa11fc7f68f0c88ff1b7c36a861d0c320d7421e8dcc88fb010c2178b9300cb11942be8fe51c4a123c22686d50c32373432a83c90a9a13440328631088d11e65348c7488ef3c0428944758afa14c430f84650d261a547f286531d610f6e6948ecb1d3e3b8a1e7ce590d4d0a7e1e780090dfe0f6c15383c9053d11c6783865c88c736ac032846c88c3153423285d31b9a1fe436581b288bf1b2c37b86fb0b921ad42d6869b18860caa124cc5d08ca321c6cf87dd102e14c46e686d30db60922221c5af0cba0f24221444b889637320d8c251036213c2225c5590d3e0f7a21ec4cf0d3e375c2d844238a66174a1dec3eb12a50eee32b8a6c8087161c021437f88020b9c2118b6a86e3132429680dc86db33dc7d2404381e6010c454804306da323c25c8a3c86db03cc66542ab85fa0aaa1adc6591e1907ae0f58d3a86ab0c8c3658417074a068c65a835b1f4e35ba12ec6af0c361bf2021c043110909266558e37193d01c672f807083f71acc1b8410395fe2bf41e740438206077c02141038206010c7a281fb15760bf432883bb0b6218543fb41fb8206160c38c825c820703cc12481fb0ac6040c1f3835503a625fa1aac1fb0ac6040c12487bd19e625fc54a899a862b0f245a6424981e608a420181fb07ce092421382f305ce2822124c7bf0ed207ec675813f0ac623c404f80431e8a0fd418a8535033a09241b983c90b6209ac68443158b061c6418a8f63087a2c2a1a7c4b90ced0c5664782d18972290a12ec2a31e1a2e4c23282d106fd07ee1aa875115a61d440fd84b901e6257a0fdc5710b1d074e1738a56835b158c08141a18ac6254a0bdc5630ac22532099c5ad0b4e1b1c35a86f28087010c079c5310afa119430f81331e1901c6232857d00e23c0407884b080ab33dc6798f490c5e3b12021c0430992135c3a884f30a5a332c2328dcd0ba61b2c0798c9b190e01543ed8d310a4a06fc6ea817b1b86303a02ac45d1b3e116c02a8c5d0bd22fcc3e88ca682f71f6c698852503a20d3a079c4c90a5a373436585d308ca002426b84f310b2069c0d68c9b0452321c12e8c5d1b3e1f6c6988525069e07440e98c0f1f6e2ed204bc19703420d246d283bc808711943a8817b03f614d42be8fe501e621cc7868b930c860c541b985d3079215342688043094605f404b4315830238420bdc1fb08ca2d1c2be80f3033a216432a84d1096222a40788b4f15ea05ec53b40f383f614d40798ccb03f606fc2be875106e611947f285130a1e0f242688c9b1856321c021817d181e07b436986db1956327c26e85e30e4d010e0638043094908066be836c81e7332c0fd81a1032e08041a4836d016a03cc5ea8c8f062a0444638420183f6) (ReplayFast.packedGroup 6 0x8be4428711045d0dbe1d8853b0d62224414486f70dfa0c9c30a86cc845f01d408c8037085e0ec40cf82e70ade0ffc569822f0a36026c2de86b70d7e26c44a5422f92b20f9c0e987bd19e61e7453786b7136228a208cc1191136046420f822f00ea2f8c1b745c594de22721b7cffb111e01d41d8826107fe3ff421387bf0f7a1e54679886d03ee15c4383879d0e4a190c35b8f71136203341b788a28233046438885c5042a01d22e2c41f1b96074c3df8769128a3bec4f24119823201d22e0c31316f516d609f8b1e823304644e7871107622f8c77381d30f7a33cc537879d0d6e26c44f583b11362074c3df876917c63bec4a541198e2215c41ff81191dce0a360e98201851a1ef203ac20110ba01d410088dd11ca0ff401285630ac222f458188fa87fb15c4122838b87ca2352100c0750e260ff444d89f909720e2c100889a87fb01d41fe85b5112d16fe0668b928b6b1c4c2b88aa9048a212c1f38ffd0f7621b42178439160622b21fec075136612e43898201071710bc2b788471f922002100c5830cbe107c38c82f309721c4c1898cda80eb233444283fd083e160c2da8b4107fa16d450e8a09074a01d41ff82e7139e15bc28f85bd12be16546648a430ac235b41f289f70646106415e86b7071634fc0d2806b040116f62b18b3c8b6b1c444db8075139e26cc1d285b51002202467987950f8e074c1dc82e707fe15bc20c87070f3a190c35b8d3f048e0ad40668f708b6b0ffc28f83a5083213b421c8b6f0a8616042da87bd03a6090c2de8595203227ca2decee712b216ee31e8b328b6b15bc67987f10e0e1e7432186b7095e2e7c65a43fd87fa107c451822f073215c40c489cf085e3ff409b86a087fb16d420f8583145a28245a082e707fa33a43de8cf30ae206242dcc707026e273a2dac9b30e2216d22dbc61f0a6e1ac42b4844916661bcc24386330c721a720b8cd7d02e212d425886390c4916d617385b30b6a20243e38ce9137d16d608a84ec8b6703cc4e741718ada15fc6be84a302e212c2250c0c10c7a128454e45af8802297a2d6ccf9044d16ae05f81268b531dcc2ae88c48b43350c09683c88b3b06547e84599818235aa2cbcea90a62048a2c2c53b075607ba1c3c0cd070d15ee27b87f30e1103661f38244806b03ac01a405380a630dc06c4579811a04aa2bac0871b71124e249872289ef15d427b456b9f4207a22aec32902b61fba2adc0eb0445154e228884486ef063c1bb8b0484eb09d43d740fd81d6160407e444d81d6160425180fd896a03f425843c7845606ac0d288c5078e127c2268b868a9f10640758581044612d40d581a50962231407e84a28507115c24f41d985060764140454d8f7a090a2a5c12f029e000a2a4c7991b7d14ae29780870a5503d604680f48a7b106430142d985f6099c16c453181ce006a297c7e917020f340c981991b723aac754452b970203ac0c981991d560482293ccff03e10b66575841b05b11496190801b01ce01a2291c0810035145e1918f9e8a2b0234725451183023b5a190c2691d510036190800c8493144412488f48a230ba417288d0890b15e40fc84850a2108861fa82208a1f100c3b3876900ae37e2286c2e1072a0c6c02c450b892217dc244450787261bda281c8c109ff23fc27ccef711d9062628f857108121afc0c485430579136e2b18474831329bc0c484da89ef062435f8d10855f0fd40ff8419074a0c8c7538fa706b2375c6e8835115960aba27ac6b11f8d13be121897e89db15bc5bb41118222221a275c97d05de25ba273c2e9125d0a96152894102962552272c3d912bd138611d899089bf100c56642af855e1cb226ec02514790a5620c8294850f105414344db8d7e140a26cc0f1179d133e53d8a79146201ac6d98f92898b147c7e644c38c862c5a25dc6a31db50b6607482d916f912ae3f3890c8107020c0924475881e2e120e4c30b039108ee2058b84836324541ee847483531b2c20b81fd07ee0e9421683231e8a0b540d88e010b6206a44948f830476006c1ac826d06a10b5e13683c50ad6085c16b80e51a5d07d62018b6083870f9c2b18573080207d42c68a4703863972253c40107ca09f224dc4b9070311941c0448d814a000a245c76906591216262854883cf0c040f344838e2227c2240c4171b3511fe32b830301da3b2216bc41706060b5c77f82511a5d11f6388899088eb0e94002446385d61d9a0fac3e708c607d4787876703962d72231cceb07ce07d40e88f0e88c3249452c894288bf0f94482445d8e1a257a22dc1f70ede3b72229c769150511462068ff6889710342b8838f16a5111e5cd87f51505110e1468766887b11bc1af44238dde28b21c0c5710b1e20041afc57d06bd070e0e18ad480e311940384091880602420bac52b02e9011e3898046848b1c3c122407982c601e20fac56303e9069e2b78422822304440d3413385ce04ca088c0ff022103f62d780fc86a30d441c042a98e2e0aa221cc51b16e1017e208805e825b1bfc096434f8e1a0d3a218c71115c10ef61f183bc885f008c4e7442d882e16aa211c56109c10a161f68284800b0fd400243db8ac6162a018c0cd00610e7e5cd8968871f1dec425813886eb200440480570d150dce2b183e7148d0d9e1cd83e3148d0cb642287751d8a3d2418bc64306cd0bae2078298853f1bbc512429988ca)) (q (ReplayFast.packedGroup 6 0x31c567862b10da0d3c4af4037814e10541888cf08067254c01b81651d860ec403b8e230066392a03bc3b11f3d00d61d1840d06463be44d88641019a1adc123870510920ad200cc04d006a00643f3802d12a5006601a804d00ee1c2c40e804d006a01dc5d7804d006a01dc4a98ad90e1605c454790190b02273c664856d07ee07fc51a81b3059e190c3278f750af6289420c83a51d4e00641ac8d7d06a212c40a08f7d08e6127a0b8ccc902e22b62089cf6b072101de03b88f700ee254c664811302e2273c28f840d031228942ca84d5095a190c0d9ccc900923dc2089c07712a615b466485830e3206cc4e78023022633ec189811109aa22a45a5802514661484672840d03fe12b43218d7d0a0906ce454851f199206240d98561144a165451a41b3881a009404d84ad145a1adc32183a50e5a13647b841719e8a044c2bf817080ef06cc03b88bc8367105414581b310da03cc143852102ea2b4c0128956836721b44e7851f081a0ebc157871703662b4c15e86b70c3e114c37a42af939e147c143c053100233cc54a895e80ef105414540538b2200fe25c895e806b013403b80350e1620745d7870b103a2b6402980890ba228d47ae876719e603cc0758581096a190c01f8a3b0e1228920c9c1df147500d603b8563009a103401a80a70112160c2a38643095a03cc24a4035881a158c3f381930b06151c32184ad0a3200d424a4193881a15c42b1856901fa151c2268d430c86027c2e88818811307fc2c085d90a8d01de026808900ed04661718118811302241a988a8811300f4385808907da098477d80a305c604643b3876d0c561fc43c98281045a029c47b85b3036628d427b8a250c3e114c1d2868d0bb61bd43628ac8811302240c98bae811316cc3858089050e06cc51a861f08a6315c15786430af62892229c61f0d563dd472883cd84721a321a9c0a705ed06ce2c081ff0b6d0226053848280ef01dc0448353036610342b88563139e0f34256809b0b1a191c35f880312021fb452189f7145a052425d82ae83670d4c2068563139e06cc256809b0c8e1afc4fb8a2d0d620aba1e6c51f0a36215c01288f886a710342b88563036612b47798647116106ce4e7851f10ba158c0ccc025120102260ba80230ac60224012819913ed022620688b109a602220ccc40d1df61d9c679835282eb05d42af4077809a03cc03b89cf081a158c0cc84ad0c8606cc30f87f7060e270a0d9c0a713e1066628f88f703270a1c46a407780ee273c2b783fb11123bcc40188ad08a6217203bc1ff0b0217644e7861f0d62064c47b885d0e2e0b8c03b8118832715bc2b1851f03123bcc04d88a311521adc1d487170de904c62ec8f0c80eb190c2a3404d809a27e403a8131009a06640c983e70ae209144da41998e2204c402680750366064e5c0819303320f3428e8916836701d4098804d0ac603ac5c08193033206cc1e6809f11e21da43df8243133d0f363f483cd1702213c7548574826304c4026807500562512098c711009a01d42ea83ff01d6160425a864302620f9c2b181d1095a237c28d88e08263160407584b1096a17f41f381ff0bb21684098404d80ea086402641ab87ea0a22026c075009a06ac01689388357013403a85d5035611c423d841f01d6160425a864315b2100c2b184ac88e31ac42b48563083e07fc2c180eb0b0203f4258812d089a153c25a8f770bfa1b3404f840308e21c6456c836109c6141a23dc5dd0a3e148450141ab8e2207fc07585811ee2190c2ec85e0807f03ac7b8864f1eea16042588419074a156c0d281ab0c3e23142f186f90dea11ec01f45e394d6313456545e18ac6100c2efc3fb0959177646b851b11b11766329812d15923c2422a8f768bab01d40758b9289cf1c4c480435785c2139a158c3e7084e1efc3b483fb0b7a15bc4fa82b111fd0d1617082e913ed0c561f282e11efd095654a8a2d14de256a026c7110099014e1848254809b014c03a804d07ea1fa429783cb02d208dc1d8835684d309a404e42b7862a16c2026c05300ea0adc01683ff117a15c40ff80eb0b0212d425886430bfa2e742d0884b009a256215bc05300ea15c41f3824507fe03041f380eb0b0212d409386430612074448040538e2201d4029821981d62e040c98199118a01a2029c075005a01d402980eb0b0212d4498864307fe0d1412141318b0203ac1ff841f096a190c09881d10491014e07f8ee701d6014c1ff88d501d63dc43218ee703a3158c2b884ad0d422e740e8896682630d1421340538ac60ffc10c82e104c2090c5dc87bd0f7e1e543b488f1004e028409880530c863dc2029c2b700a60ae2098c1f702621eba2e4c5631289171e56085bd1ada0f94430422f8d7e29bc3f9878883eb158c38881f482330984142407580ea046411785c7085e226c4fc856f07fe174c3a889448b8f01d408c822f1136046403a822f13f2107c6e5871303a61efc3b489e51df61722117c22f085e008c1fa80370b8d174e389856307ce23ca2e3c56f0cbe107c2c1871908060a2456985c7112e036443645c78e2612e4479858f07ce20047e48938845f197c20f811106261c4c2c18b7a823326cc03a8119085e08bc2e3889a8b9b1b146d345c7943a1c4417383ff0b8e172610a89448b8f15bc2de851b0c7a2ccc50b4289876214ec358889105121bf437b83270be9) (ReplayFast.packedGroup 6 0x5c60a480111181056647b814982b2005c4d9801102e21c444c881490b762a3c20581a110aa1dd43b489f112a60fb42da820682932644205817102ee28d442a87770eca1dd43f6857712a61adc26a870b029207320bbc751132205c41fb870b09aa102c42a87770eca1de43cb87750fda28d44f885770d6e05dc454899d027e07362628edb07261a8c30f86f482ef102c069870308bd05c64b681150475056600b89b3002205640b881fb11ee05dc460890107fe15bc17481cd046222f40d6859910b908c627983fa839b16f445e417783f62a3c48084f307f60c3447d417195b2147c0b8875102ee08ec0e1822715a633dc4af88010216166443641778a3e15bc4cd83ff05d216f448841718ea206842704159802e26cc008815911ee0ff4480415982e22b640ac856306a206844988345081612a41134159847605620b8c171039a2a3c56c8176839b07340fdc4e711ed07361248171081623dc0e68a8f11f507362b785610a360e2c6b641778816215467b88010f7a08ec21c84d5048627ca0b8c8c102e2056454782ce82e3266c389899082b3073c27688090f8e402c4c840dd9d4628ca047c56f0b1a3974404818f0f8e28b44738a59119d021e09f840b0ade13cc11d81850a862d5c0bf83930d6e32d40bb8d3e81030154400402987da158c2b981f90c8e2a540ac8e11108a0c640c08769150e15aa00bc9cf0013002422380291366005c0798087004615cc5f182f702de1df43ba87691df6117200bc017001200a41d68f450a6a1c5c12e8170802f00a40048087002d00c64018769100233dc1f68497040e027c04040179366111c0048be306962b4c00b844b1161005e0118573002e223c323826105ca00c45c9408590da005c4af40098052111c1198009061602143858f4508562b2430d86390d2902162238233005200241858eb71366102c0ba80850a320ebc7a2871704ba2b24215408595a63c5c06683af0e2e0d82004c9b305160024239808e801313242b48f450a5a037400481fb087e16c43808084811f0a2c0478eb70516102c56983af04621c2c2b9845d1e1a190c15c81cd0eea1da41dc41cd843a35a40c081cd14590ee654189f7060a10ea15cc5bf081615cc10f87750ef233dc3b4879710023d742c583b90cea0ae2239c70d038d0a2e0ef840b0ae611cc0e38ec710961dec14544739d6e11cc0668ac315a6190c40a4473881615cc10f8f170ef6158c2b0884b1d8e255a119c9b301e608ca1b0cf450afa2b0c2588361159111c678484a288db1b0c346445f85c636fa119c023081615cc11982f702de034c3be877904c20b8c3cb8137057108ce205823288a72004679807a846715cc1198b92889b2d140f84447802225b2215c6910d26185478444259336009443943d380fe266a1e4c5190f990e4620585730b1a171c02b8800805300a44e7437b88162ada1bcc56114810d8630d8b650a120972098c57d1e8a13242968569001207ec78485b115922012021c57d02620f74021435381820c242bc402981e600a21a8c56312210d266b685bd08bd0c462b18561121500a656c8029139d0c362b0807e805300a44e942cd8ae60a6614c87bc851716fc10f42878ac2290a0e3ca430a422402014c9b3002200a40e34217884e1ef46798a94805300a42b9828a805300a404c8535050e0d2c29a8023061a0b3410b87bd0d6e33cc3ce430d859e008c16687bf0ed23b9c488820912f2028c439421781320fdc2b68cc902ca085c05980c5069211b2014c2e907fe160c38c830d0052077c1358258861b008c59a426b918209ac48842cf8ac22652166c24312f1071e00889b3038e264211bc535050d071e20585731726033410f877b10962a52014cf450052071c11b83c90ab21b1c5ba42af93e223dc51a844712a5005e25c8016823f191c08f428b88162e4c78680cd0c86087c3bc8cf70f2e1ef45bf428788ca02345c9848901ce038c62042858ac615844ab4259921603662b880d8848f15f4767423780523f4c78641cf839e0ba41708976839f263c17289728367063c1bc4081827e02020b8c57d159210920b4c3ef076205941668bad079637a2082c32307ee059476181050ad504ee2b184010ae620044018cf70ed2164c10f813b19d505063de87bf05de33dc3b48bb90b26087c09dc54b11e1021e04683ad010e2e4c299816901c6149a043c533106902061d683ef043a087c0c080cd03d215ac040808707a602745b341118ae633dc5348593043e0d841bd818b004e000a053c1110b8101de1f68a8680bf248c1778936802300444d9405b8fea3bea019c563006501364a28ef313c901262c083f30f9201247bc4011802226da01bc5811a9a09642574035900610e2019c4b908550066313805e8023006410c80190066105476683b1006e0404008801302d2347c370813a80670064026807715b200d401189cf00b600cc4548563004a288c35f809b0a36067c519403595b2044401988a9081a15c42b1802513de098477d80350ece288c6798a6f0b7101de00c80770e160ec42298e6280ef013400c803300ee008c4e7814100b6158c053414187ea0ec40b68d830d6222446c88d1f064e073a053ca25146a1afc28d809a80ef013445489f1081a098477d82e3050a1d9c30f862b19e60c346de8b9c806700cc5f18037014e0eb40808169046e))) (q (q (ReplayFast.packedGroup 6 0x5cc072413d80ee00b409e832f00d605fc2aa80e58ae2163440088c103ba230446a88f711da0f942028a64810702745ef80bf180a0394041413d8ac223ea09bc711146901de0168077065e01ac2aa85868263187c27a4077865e01ac09b851f0a4201dc0988a8f027a15cc20089f314820f940d4827d145104c603b81370a42147c28c802d065e01ac773813d0ae6070c200827d030604c44e741839292060c4aa413d8a42147c0bf899503be266203bc077026e147c290813c8307187c1d282f71cd504f60c98a34826f0454197806b02e204f40c18bdf08021bbc3a98ee91cba1adc06681811f3a301409b89be8307070c490414983420a7a09ec17100ee052454784d50dde04f20a4c077034205c42078077065e01ac37782bd1cba1adc0c082d51449049e2c688030ed23bcc24b88a9013e0c0c093413d97be0574664840f065e01ac72e8f17057a060406686b71f3a006c5128137882e09441e8408f9e121a3203bc02d00db0cbc2aa806a805b00b456c802d00ee1c2c1fb832f1d7e01aa016c07702922a3c0b8806d005a23ec2b08bdf02ba33241fb81fd11fe0fec123808e805b01b403b814902e20cbc03581a906ba04dc47a88d3027a00b442d413d859a0f0209bc32f00d605c403b8a8f00da06a4016813c80db04dc03b814917be0574547817119920fdc0fe83fb048e060c0368422848f0cbc035841706460e947008929054e09b400d82511b6a3b7c58d406d83061bbc512806d145104de03b814917be0574547817119920cbc03581a90ae604dc51e8a2d094e27da09bc137013a006c0728246830715cc2b084d513e6129c514414982e201dc0c1826b139e3adc197806b08260a0c4008149151e0fea141c3af19ee2c1457288ec84d7060c03b8eb702e20cbc0358cfb0352240409ec13d11f623b42b08249926a170c35b8364830705c403b8183139e092423a8a8f050d092603b8183139e3adc0b88a8f030a147c23a8389097216441b68800830701dc75b81710ae60cbc0358cfb035204dc5168407071e2e8209bc1830ac204dc5144183830605641c0418383061bbc2e184b909a503862018d6c80ef0cbc03580770e162b641f78ebe80ef038448080e100ee09244af81c3147909260bf899a81c301dc0bf80e10492230447b88bd11aa10041778bb90b6a0ac2124c0e100ee05fc197806b118223dc45e81ad06862172070c17101c201dc207824904d6254c1c5895c84d7158c0e18475147505c60bf896c81c303842b98077065e01ac207817112a624c4773827d14b2252c3de81dd882e0c8c563417181c215cc03b81c302ea0aba070c07702fe26444bc82ef0b06100c38c826b0206265203bc17f00ee05c4460832f00d605fc1d783ef11fe22f446a84f90646082c141834b0ed2217413880e1027e0e0a03bc07702e20774207824993ea24c42b18b8483bb05c403b83af02fe0d6c124820b03ba0d2c3b4813f0d6e09c46e7818512b909261aa8563049209fa1aac40f06a90d6e2078ad306ab2e144e74171875e0fbc197806b08260b2c219407782fe0dc41aa89790ae20d444cc891109da05c440181dd0ed201da1aac371065e01ac1ad86cb06460ebc1f786af0bde0d542968d4086e305fc1b8817713310dc61ad83b90ad211541b843b98ae205fc0b8c171073f1da4401839e86b73d14197835b00d501b620085730ac22e6c5c2880900da27a21d0c583092a0e845108a1f0ac211d21d0cba10dde1dec2b0884b14de28ba1c6c573071a287c5cd843d10010e360c18e110c8611bc2be8d3b096d0e2e1138cf914b10d8650f8137830604dc708408f811e0d76200840711cd038620b83ef05fe0e8421a409d84da0384057809c86b31bbc4a5434b86460fbc267434381da2e4a193c175139d0b2e5c982cb1e1907ae2be81ea80b7016c1ed42a7864612041538358861b1c444a942f7885a1abc355892909823c24328862885cb15a441c82d30939074620181d085a7132c78442b99f6a200a145ce0112510a0e3b48efb11a909c61f68563040d09564018769100233cc2b18edd14de27aa119c497111d0736074841b03fe0bec13383f515da03045ad82d2836b0bec13383f51e4105fe197822900d701ac46641738ac622f20a4c591027b240425c885c80d705241f7806b0e1639dc00881491366005c035803d06860ebc38583ef12da10dc1e5813d0d6215a45848b69150a127209ec9bf081621543bb873109ee2722043c56901ce038c4628283003501ae00b851f02920fbc2b784f3136600441d781cd0816061442a823b0eee150c398817f0a021adc22c817308220c8c0438a7b14f207744138f8300d62b4c1eb81b51d6e04f47f78271096505ce205823b10aa1dec42585610ac613cc0fd8233068605cc124c189129508ce2798a8f04a907ee77b8a28839b052400889b3002e0fbc0e68ebb0a3e07ec2ca835107a507ee28f82cf07a504f619183af1ba210441f781fd1b5a375c565813c839b00440bb801682e71ac438b83af07de292c0b98b8d06ba0f2c1938435160e2d7c2d386cd0de905de0c4898a82e324444ca8a8312f1056651684b9114505260ac871102b2052400b89b302e205dc3588ef711da165445e83e70a1e33ac09f8ade82ef0ffc27983fb11f6158421c8ef7102a026c7748e5d06ea23b432186b7019a06041c98f730719) (ReplayFast.packedGroup 6 0x13cc4d6887e81ab15bc2c688090f8e090c4a9856f0b1a200c3b482610ba2025c052800d881639740c68f1701aa003404d41df8052064c197804b136601dc00b81df135a146c20588ad161e09541718cf71fce25320efc26f072222a2018c32f009626cc00b8193005201dc4d68183081615bc72e858d031e20243e38243144900a60c9832f00ee012c00b89b307de00c4191889103be146c014865b12b20fbc03b832311220954456402987de01dc191889112b201dc1f78323112201dc1d8804b136600a452141df88220c8c19780770762005c2b7827d0b1900c6197804b002e00c428d8077135a07ea018c32f009626cc205801700ee09bc72e818f0062196c4514031865e012c00b856f0b1a26cc2058e5d031e064c03b820d0062252a0c9c32f009601dc00b81df03250a0e4d689f28327064c141804b1366102c4f88ee7156d0a0e191832f00ee0ec4025801707de2244141843913e50a0e208832304fb30e44004193865e012c4d9801700ee064c0efc9ad03bd064e205819284db3774569426b84861f0c18a400d8d72003212ac2b3161d092e171824a84a3107448f42499476063c51242478802091a025c077135a012a123c41d078222c2106c0e51295082e4c58a6f133107a60f981e90a3231820eeca3b036b3bdc51241939cba063c4f541838a3607ea0bfc16507ee07f4191841705162e3a025c07717c6012a082c3a3020905de5788800827715844f941279326146c4cb411185de0262050c563035a1004088408b835a158c200857305de10745dc87bd0f7e33dc3b48593043e125c028812f014a02840aa80db0e961d62025c229011625e4045804b15a601dc498888f13e63acc4f8888f054604ec0768a6512c6146403089f48117022c114896c813315c420183488117022c490400d8ae6163440081f91cba3c5c3d780510019022e569808b0ae6163440187691372125c05080a507da02644008cf7065e01dc0df8177024e100477483730b2601440978405073a1c7c3d4412780ee3acc2b9858d100233dc7a480cd024d05de569808b0ae6163404c804b054622b42aa813b115102660458ad30ae6163440487c7009601dc04c886d12be3acc52c89528133022c56985730b1a200c3b4880119ee012c15184971372029404c88ad028a05c204cc5730b1a20243e380771d66026451a8a59148502662b9858d10061da44dc8145092e02944008cf7054605c2045c08b009608a403b8873132a146c4cc8099046d022e0458519009621b44ac851b02ee2572045c5190096022c0c1817f1159060e025808b0a32146c0a0817f860601dc1d8847f05ee060a0a0c0f3115d022e2b9804b15a60a8c0458141146a290c2008a5905de1ef43df8bb919ee1da42c9821f092e04bc24641418ae61464151851b02fe064c200814114b1064e51d8343115105fe4588a4502ef03b4030408b8096146403b8eb3115a146c4578f45013211940ee404b832605dc2b98ad3011616344008cf700ee0ec40bf840f057a3e9435b81811602249c0c789cf0a6a012a0bfc1770ae62b4c045858d100201dc1d8817f139e0b142b982550b1905fe0bb81930ae62b4c045858d100201dc1d8853502fe11e44f5419382ee15cc569808b0b1a20243e383c11de6200467b80770762064c4e78953160a104c572894a8327022c0bb8077076214d40bf85731de62b4c4a584071cba060402582bc811714640bb857315a601dc0c981b51256146c496809908ca022c1af8e451002203449741b5836a273c0efc51b13e506d60da807702fe27dc4f584b90b8624d40c08f9a836b06b42aa89f08327064c0db8177032606d42aa8ad300ee05fc4af894b097209220eec08b1e1a122424785cb0cb106d60da81b7939e146c4ac41b592a60f043de81a98ae60baa0c9c177032615545698edd0ed2200c3b38cf70ae63bc425c81a9139e2c144b1820b144d06a60bb857315a6118c76e419395a63b743b38769100606b403b83b103260cb44e7419399ee2c144b182c5143d05de0bb82291222064c2aa82290347266c25c85711de1064e569822912223b743b487bf13220bb42018f8482ff1b2c0d14177845225e20b8cfa500063d220aec5910b1a12e414241498ac624c2045c08b1a762e4a09ec2ed1225039645181591de227aa03bc083119900b603b8083005a0cbc0358fdf175d01de016832f00d6160c1068077122a06c457e82fd0e3101de041802d004601da041c02d01061c2c197806b0556020c56c80830e1600b41978e4300d5020e01683f5065e01ac133820d01060bf454d8293036210bc28f80e50292100c08a8b8481cb00b4197806b04ce0fd40418a9b085e0bf40d8817f02ed020e016832f00d608342c187191bda160c197806b005a083438c817f02e2020c2798185036e30aa041c02d085e03046b580e5005a0cbc03582fb02e2020c0e18ad30faa070c1ac40e5805a03046b5802d065e01ac17d83f504ce030414e8637036a05c410683a11e8a0adc0728dad02ba0e32072c3a1029214841b0407782fe140a016c02d065e01ac03b8555175e0394016807703261ac4547813d0a320cbc035855502fe230447b88bd09fe06b41d2885d0606060a0c9c0e5027a0fea0c1c61f0df229ac734413d81e600b2072c02d065e01ac2aa8077175e00b403b817f065e01ac2aa813d151e)) (q (ReplayFast.packedGroup 6 0x164c10f8209013e000c151808d061e04920a7c563080215cc07f8fbb02a2146c3b38769177233dc3df880305c20bbc2c9821f06d6163c0a2c051097e1f94005c74b0ebe002a045c22f0052022c4ef851b17262782045c3e70ae606fc0148145142a091404541458ae608bc1f380ff029e09140a2414f8a3600a45c98a18828b0f9c2b184010ae6296417787bd0f7e2ee467b8769028a053c2c9821f00060822128c401005220243e382011f0908be1f38563080215cc1b98e5d0b1a0e4c0c088030ed2399c1034201933e0bbc4da41d982222564100851b17262572088c00100520444117825103ee0f9c1358571080609f44ba828312f6090c17082610f7a1efc5dc87af19e61e4419a870709860762141c3030cae187c0468fa30d1e1264092427d880615c47dd851b0ece33cc383864315862662117c001045e07b2088c27d022109662018bb902a2264c12c897a84fb000413e8251132a00047dd87690f7e100c4b5841d12c10946485851b04a109f6014826b9306146c5c989848223000408881ec839f073c275425197262432088c001062208740888975157a3eea088c311043a0944088899284a33eec3b4880314c108e601489e4842700a44a2420195a6077a0f7c00103d9003628c800103de05ec2b8858d1002200c3b4821319e633dc0bd80ff00522604506893d13ba3b147a48fa504e2125c1f68643025e053c0018ac304c2283c11a800c83df14640f7822f0ae61004100851903de08bc56984010ae60f8c6e2858d148e20041c98395015508be000831104322994401822d8ed23eec4ca42198002240a0f7c519000207b42b9840103de158c10c85bc83df10042b98029127e24942b08b3707ca101455b8a47100207bc6e242018ac616f42c682df10061da410041df8ae6163440487c703bd08764828111121d08662c682df10061da452d88f0842b00a44c3811112e1084e48d820d9f762702100ca5b058d02ae16f80ab042624620f7c9b305be0e4c7df893a83db00a44b241df88020944489419d813e0b1a0b5c3ab1fea105c2ce801a80cf129469540018002019c4e7819d0abd0006000816b00cd060e3158b3282d707fc2c08169825a05962ec815b895e047e11c8b32820b37dc00840e59152064c4514001842a0002053c4b90ac60f9c1484001800215bc0538f6f04320392053c0010ade086405380010ade16041148d050022249c516894712660fa412240a7882a16041148f6f19fa21944938a2d12660334178811e800308a40338219014e0ecc080810510ee1b3c35f8000814f160c05340df81be056c0f6410582d6115c5944067842a019c082816514fe08a400883eb02d215c40c189ed13fa3bec2068442830715c420181f5051a275a0b4c105045200441f5816514fe07dc03382191126222c452840d0486098428687bf0e4a227418c841915650596082806702ca08a40b481df139e10547b789f30ae23bec77980410ece14646798a6f0306289a0efc01107d6158c4fe89ed0ae210341308efb08b61d9c18c831b19e6287c382819b08320eac5db41698452004408281f700ce086444988af02d2222a0b2c1050ac6019c1f389cf0ade077c0088165080607d40c989d713ce074c173819b08320eac3de8bb91ada088c679813f0a3203c43ce81ef0d6e16745a7416583be004408283e703ee019c10c88930806222c12182e104c205943de87af0336106477c83ab0f2a0e1a0efc10500ce00a40ef81f513be064c5fc89e683bf019c10c80291132064c5fc889c820b2474033c0670ae2012c7dd87670ed233cc4018439166e146411489cf14fe067423281390a261b2c1be40679ede077c0338a7f12a5019e2b08571020a16344008cf300cd077e2c08d050ae208a4008840307c6107c10c820110ea109c3de8cf303be16e2100c40303be273c432857104020daa0efc5610ade146c1f1841f1ada291c43a839510c9064e5378ced06d5060e30f82be82d33dbc0b2c89d0aa61712093c95f097221b2033c0671295041628d89ce81ab27b42288a1e81570b84489405f86ae017a033ca6f12b9012e11480108063063c1174029806200a4197804b002201dc5f1835080630cbc025801713660044014803100ce02ac03b89ad0fd502ae2b780aa816f263412c81268157163440487c704862642033c029065e012c00b8011136601dc033865b135a1fac1e9406780ee26b4197804b002e019c28d802900222652033c029065e012c00889b300ee019c0b4842480cf0cbc02580170ade00c4014801110e63bcc488403180520cbc025801112f100a603b80291bba019c018832f00ee00a41d8804b002e26cc05580d5079202da06ac44f0b2a292c116809f04d606d205bc51b09e622b45878cf70f7a090c43f40ab80ce00c419780770052012c4d980170ade13cc137858d10121f1c12188a9020a0772033c067065e012c00b851b050601da033c077005205941fb804b1366102c1d8826f1cba06044478ec30ad602ac05b81e9064a148a018c32f00ee00a402589b30762005c54481690a2e060c2058e5d031e01fc516402980ee00a44d68ad28053064c197804b1366005c014803106c6077c06a851b00ce01dc4d6895880cf0cbc02580170a3226cc2058077076215bc10682e104862ee43de813f19ee08740c08066841b0cbc025801700ee) (ReplayFast.packedGroup 6 0x400f899080a3007c00688a8808b33dc6798098803f26ac00f89cf008a15cc200805105320f0200fc0450ae601441e087bd0f8a1eec1f28b89003e33dc5828cf3001a000c03e810b009e282406b8a2c803f011402883c10f8a1eec21c87bd19ee2c142b984010b2606041f28b89001a000c2b68a051452105c1d5801f04b60cac065825308e10146006800300a205d44e780450ae600a444d80e50756013c1f2824711621ef412280cb112d0146022800d00a2273c079824706d21ef2028c00d008a0f9401483890802226c45680e50872146c1d588011b8a2adc16f8420808b0114000805102ea2652028c04503de01440018001139e15c4049804f1329024e1f2840303262bbc4cd899513161ef412283ab01b633cc4bf879d0d6e3fd4043c0c51ad50116028804505da0f940798561010d011602880010ac2011425c899a810f273c2b8851b01c1014600680968087100c5234033959605aa006c0030aae0f144418157042202fc7548b4f0b2d000e0008003001a014401989910ac603344f880430eea3d22021c7691dba22a2019c03300a2003400180ab0126010c04380db03b9024e06680291e921dd43b4820d142100ce0068a3d00a2003400180cd012627c401988a881270004001800d00a2024c05240ab800200344c840a5805226444f880cd0066029407688a8814b15cc5088a351f761d9c5008cf71a79024e07180e7010e34b42248539099a34aa028c953001b024c028800d035a2212049c00112f20004028800d0806158c5b0886e80a3000c0288573019a100410f8cf70f7a03b44d582431365014600089790002003405580a503da100c049822d00a1036e0ca855c815700341f38003000203b40e780ab12ee25bc1ff8216815707bc0768563000213bc3df876911e23eec04f8d6b132902960768002801b000c0668029001a08642b98401043e33dc3de80a510c224941f1813d084d02961e0885e801b000c10c8573019a100410f8cf70f7a03b449882431271000e001800d13e102864228775100601f42c6400d8002000c2b8800d0ac626440508edd1de61d9c67b8cf31726026603e89ce801b254c001c099014206b4000800303ea230c20181ad005225c41f385631772109c0a887bf001a25d2050c0031109026649880a50432028417683c10f7a33dc6798593013201543ce857d139e13ec569853b1936319c3448b328133086404c80a0814b24c40508219013215841e087bd19ee164c3e287bb19e6257c4ac810b0f3a14ec052409987821ef467b859319e60bb41f284010ae635b404c879c814b13ec0ea89ce8143000c436409989f616e204bc00110e5001e18d8cb91609000e0038003011a112429c8d6b1666124424480af0cf212f405040938002023422485390a16400c5dc813f16660b4c7cb4007800e025a048c5730ac6163403f8098800f024400380030a32160c38c8103147606d404684490912024c6b54099900233dc7d288030ed2158c1388497014a02aa04bc003012202642b185730b1a200c3b4806f012d02ae097809d99ee05c204cc00712a502460008991000f001c0018519011a11242448d6b08d202bc46284cd0131017e1f1824480a31efc27740278f7e00363b48090800f04540018051001a001c2b980270b19001e20084d7000e158c02f809d07c6109c3de8cf31d8e24e204ec4d7000e158c109405180060034028809d0ac6257a04ec0510292100420e87bd19e602747628643097a12cc050c53901333e5c2348d2c812711a42d440518ae6135c2c68007004f009c0ef80ab1351009e014825113c5001e2b9858d10121f1c40187690802397477481bf14b2009c1f181df1b8a33ac478814d01263c6c0038744804f0144014846119d623c4013812f02aa024c14b400d80020d4400180011336003404c8669134502660008098812301bc478400d801a158c10c400d8b2220243e388030ed215a40008029042a08741f18ceb11e2027c24f8a81188a0ce40484003800628d405080030a360032050c003146a000c06d857302f6028206dc001132102862c688030ed200a44a98fbb1421022e67b8cf300fb01f47d2400d972628ea001c0ff037e0444001865f001a022c11c89a500170f9c20085731f7605443b387690a1e2ee467b80a11006164c10f843905ea0144005879a8117003404a808b139102ae1f38563080215cc0fc85bd06e6163440088030ed2081c104833304e9022e1f3865f080215cc07f81bf1f7605443b38769177233dc40182e10b26022c10f4095805226da045c43919e601440fc87070e0a179c04587af012a08d418f87628117098c1328600801b24c4569891d0ae600342c782130cbe100407f81bf087212fc3f2881f1062022c3de824306d602ac3bd884b0e0e1c142f385a2815710042b98593028a087a045c573001a197c07f858f097e1f943af843904260f9420081bf19ee164c10f80510116098404ac1f9046a1ebc18e81908117014432f80ff097e1f943a583e5037e051406d80950469003610983e50802200440487c71e1e3e141b583930155000e088800d03b2022c00189f30ac610047dd81510ece1da45dc8cf3100626a42b9858f0cd23b12001c1bf02220764006822f0116053c4e3811103b2003404583e70ac610042b980ff14b20bbc3de87bf177233dc3b4814d0286)))) (q (q (q (ReplayFast.packedGroup 6 0x18cc3618499017613a46e1846b0d5102f603b8c450b12311c603852d02f101b603689ce8173101c0d9406d80da00f2055c51b0ac901b62c3865b00da02f405c80ab12da24842b189b7081e1a0a05ec5870cb6233205cc7e70b0d02de3888a10816706145048a3d143a02cc1cd83e3027e16bc6d68344816728f45ac8a1c81573adc2c34099800601f400888e5039a00a203ec02b0fce01942b784f3000623dc4808173077a100c0c9824511da23742a383c70c8615a42ef406580ca01f404180ab1d6e2844055806500fa0264041851f0ade26240c2822708ea38443bb8cf70a86190c39887bd0a02406422c89e5048612cc07689b28157019403e80990106262426d8944813301f4082408d8a3e15bc2c688090f8e2e4423a8385121101f603e808d004e3adc05f8065031202645128991082e06142078b851c22135432182d71db10266032851f07360f8c08a8042811b023403e8eb7017e019404c8a01132210345c28d6b09a90266032808d138a25b2046c02b00fb01945c8807d12a606240e4894a80fb01945c8856f07360f8c4e2891100ea1a82037c3a919ad01a67dd82c700de23ea032c0031199013e00188bc804f0c0c07485aa8027146c03f400d800623da005c8c1000700040018305076614fc529804f0af1000e4e1800d0006000417d80ed0132158c0468125013e23c43b38cf31a6e2f447644003800201f400680650006004c04c853f011a009c200800b0a36005c44080b31435004e0098236801702641f38573048a2812001c00106a6026429f808d004e000c0df80ff1486146c0058017143901962cc8000804f10041f385730ac6291c1c98064801b01a44c8809907ce01a400080ab05f60c2416f82050806109c3e287bb004e096400689b2804f026405582df0ac60f9c2018027084d00360068017001210e405b888880d301a400040b385d2299a056c3f5112102ae000852b12d9003600689b2814b20243e3836b137d01962b180970a223972009c01300c90036006898701b22602002c3a30009026604c83530001026604c800107e20c1449088a7017a083c061812102ae01f4298406589a2019204cc099000202f41fc820f02ae0b0429280008133254c4af80a507c602ac2b98099048a24e2055c001122201a6075852f017201a2052c95f128a02644d9800900020fd42c1871905122b4c0db807e8133000406082fb1cc101fe386807e806f37dc01b4095894208fa004c4f30011000e1398002810706fc041406b865e01aa00bc32f002d024605a826880fb02b4190405985c20162022c71311e5003616c801080030004193800d0ae601f42b18001000600a46b5809f13ca0b1c3b38769011635ea01dc06f058d000e00183b30076041c35b800d00fa158c0008a73108a1da403784968077003403e8001007615cc0488efb1de61d9c77080448123158c458809102ea35ac4e7809f01161d9c119403b801a01f400183b3000214e4046840f007501f6001800115122482000c0011355007e1f580988003272403e801f0006000401483b30dd614fc38b861f079e173c2eb8885136e0fa438b83b31d0231e46518c5306020cc413b896d14e226ca03ec003014a14fc1d9800d003e0254442807d0166273c1a380aa81671584207857303f2146c263826f1e2e0af42568613019e179c049407d910a000c29f83b30ac200a425c807d0936273a03ec51b18ea01f419d8339034d02ae1088d2301660cf2052c0a50156032c1f4856101a23b74062809881a302ac2b080a50ae6103c001801f019614fc1d98029024e257c22087ab0b1e355c06780d10bce20043228cf706d23e944e781b7031a1ae4112807d80fa311a065c5730ac200a44a28edd1de603163b3851b06d2273a055c029003e029444d83e910da02647dd851b0ece0da445740a58002007c43981a3122102662b08151012d01f611e8bf503e5013e046844d1069007e00f8eb7000500ee2b1857303d207c409f81810dae09c200fc01f001a00ec00183b312b2145407a813f030209c41b68766803f003401d801f00060ecc07a81811242103c2b986d71f7500ee04c801f07d201f4001800100522b4c28c81b7011a15cc1d9804f0a2a07c409f8181032a05f401d82070ece33dc10d80cd0245026603e80011079007e03e801f00060ecc07a8197046d007e014801f1435025e2b982b90b1901f60018eb70006196c006807d0ae62b4c07f89210b1a200c3b48fbb0122290a03ec00d01fe00a44a28091143901465058ef71435013e1d985150a7e02347d881f1026a06f2021c5710085007e28d8a16801b00044b640038006007c4f84003800603cc02840038006014402789cf0006007c0288001001a01f421c8a3480fb22a432f85711002200c67b8cf3132207e40b78f491f4a29cc76280cd019e190c2f3809300fa05d46798ec50c8633dc7d281811e9203342078a010492015416484b280fb13543d984fd00f9024e311864d0f62209203ecac3139d014600f8a3d012601f4028801f0ae2000c25c85910b1e146426a8cf502ce28047cb8b31165a2ccc15086ad1051024e03e8051003e15c440088030f4228f46798ec514e6179c006801f19ee3d2406880cf1f4a05bc0148a110c8a0fa450080d7144a092418d818b14d21aec0ba85350afa089419f84d5146a12140a9849280fb) (ReplayFast.packedGroup 6 0x22b4039840f0012005c2078573000e10bc21c80310a36200402b8007114621b40f285bd115101ce004809100e6016c502865f010a273c2b9800711ba02065cd857d0101024e003834c80e70024048840f0ae6001c5b5877b10961c1c321805b00d6024c043800701a62a9c35b840f01a62dac0fc8007142e23ec0fd901900e627cc51a83e905c60984051409396d633dc4008007087216ca048c009081e406400bc141000e00041c48b8510b9002600b80091335005e0488017001225fc0c1834e8123005c00482cf004a25fa022c403008900661f181d2802f21cc004c01900ee26cc00b80090122067c0038b6b19ee200405c4091801200644d9801700ee001c0148ef711420c8c04880ad1155024600384530871002600c89b3000e33d44d9832f0012001c01480770ae6024c0b68aa90c8e212c708877b03023d240b080cd16060244560807f0a3202cc1d683d48167001c01483f50b061c641444093800e005c4d985731552212c3dd843911590216207857303f2001c2b0851b098e0af478b84ad0c261af40678092803300644d94061800e2aba00cc061000e33d40428287064e01840038cf5010a158c143807b0ae63bdc51681e10032257c48080c901660ea44fb841107d2092a03dc07b12bd02160308b6b000e33d43ba826f017602140f08326810b01ec50e8769000e00ec04240bb800e09bc5b5877b109633d467b8801081615cc05d80bd01822e6c09c8a3e8183001c09c88fc817b001c21c851f11f102ee0038001085e02e621c8a4280c3018444b407b800e15040004061913601ec45780b900c222c205cc175071101862b9840b000e2aa4425877b043e01fc28c80cd000e0184457407b800e22c403d8647108a212c70887690f76061421c885d115a00042a08ac1007621b2022c3e3008902de20089e511ca16b457740b1800e226c0d68944815f001c055c00311c902a60418a10812b05d44ae401f800e146c00f403d807a22f2047c91110e6174c4cd406d800e147c02389f705da0edc3e0876500d901e628f806d815214dc0e04015800e0054000405b800e1d4400040358ed200d2025c4d50a82068201ec00711ee21740d688c0805b2e444364019800e2dac67b880115b62872003c02d0032001c025847c805b006456c803d00f201b401683b10b120064385861f01e604c429f8e630df6273c09b8e591eea1adc04786c9149202aa01ec01901761c2c01e805b0556120a02dc0bb007a006400380b700da00b41d8870b00b6273c7a2853504ba194430f846d0df5016e00c8007016e01b401683b100b6006400380b70e16146c098813680b713cc03680bb0032001c05b802d0ae61c2c02d830d07ee05fc1b780ab04da02e201ec06d0032001c05b802d0ae61c2c4d9801700122dac67b8801007a120c3a881ab061a025409b403d8032001c05b8017136601b401682550e66365c1864019803200f204ac51b07b500660038079012a004400c896c812b0fbc3858eb48033006418381e500f2001c38583ef00da00b41d68fb30012025408486eb0d56393a00cc0bb000e1c2c03c83ef00da00b41d68fb313662dac00b800906de02bc3bb873102121adc00c89eb031e1e244f9401980f201b4016870b0dd61abc29f861f021203143808a6b0d1a154400c40af81761c2c03c83ef00da00b41d68fb31366005c12a8be3124101e64db8007800e00f200ac0b102ae01e405780150ea902c61608ec107960fe410780b1085102be2c0816302ae01e46be8116800f160c00381ba81571c445124007800e0c0438583ba812b1c2c53640879e1a273a031c61f135e112429b815f090e018c04340078b0e025400389b2812b1d4404a4007812a012400385b2814710441d48f80800f26ac20680bb0e160fa4171826112da07e458780d3000e02bc4df864308220ea47c086c50d92187c04740959242025403680a3139e10bc05d89b307d626ac06180bc814724844d9809501a202ec154840d01821db43c9873513560fac0fb82e304c2028c08c8281077e18ac19b80ab16662722068c0bb0e160ecc5458f5307860f8429e8921136626ac05ec1f71df609843b38e33137d025605d806d012a02f421789b3124203043b38cf716d625b2060c5631dba0f6446a40bd817a25fc49c8563081e1a0c46e40bd9242158c4b689cd119902562d980951272025415480bd01822812065c769058d02f604a897f01761c2c4ed8efb0ece33dc58280bd13f5025605d8095019624445878775055207e4385893105c602bc22881090c3e190c4a58a6b0d19032e15480cb132a030606080aa8197095458789a713e5025649082a907d602ec20680cb12f22c3c3bd884b01a227ac38480070d7e0ab404a40d18e1602f2065c183023103161d58acb0df5030e0d783a9006e13c2060c6a30dd502f629d83b3166618cc5358f4703b502ee0368884815f2dac069840b0a91001e0fc8006812b0c6c203837680e70f8c1cd837e80db00f42c3865b00ee26dc2c3806d0cb63adc49088cd028e01dc04a80bd00e6162429080c1153227242248c7a80e7161c185870b08760e4c036865b1d6e248446683d90ed61d943b38cf7028e075c03981290256033405780bb0ff63d244b640c180da161c32d8eb700ee025449088cd028e02f41858c0918ca05e413d8279099214b42b48c8b1796)) (q (ReplayFast.packedGroup 6 0x202467987c70e0e0e14321801f025a056c00a401f8ae21034003880119e61c1c321801f20323c344e78571081a001c4008cf30e0e190c00680090b0212bc22c84b5019a004440487c7070a1924325870510061fb43f887950026166c35c84d5146a27c40a58b2b1db6098417181870d4a0ad42d287870499007e4008cf30012004400688090f8e0e1400aca951479004e006840d0ae200240088007002601243f38015115e21b400cc44307b10056004800d002601243f380190021004e009800d081a15c40048011000e005400f85470112190c5ce8845109621343b487bb0f8e0f645cd83851299007e00a8013001a06fc0048011065e001c00c89cf02ea05e42228071181d0066003802c802b004c2d9800d0012004c015840d0ae2004428f8063000e22a41c48366802700342b880090022001c00980490fce0054457817500320f643b3876919e6200c54a83b480332b04435807310d1005656080071722147c03f886a8027003420685710012004400380130ac62e441ec8b970ece1da46798803152a2e6c51c81751465004e0098009001a10342b88011000e00542a380fd0c862e74425884d0f761f1c5cd83851666253200ac86700be21aa009c009005615c400888a900be22c2006c009003207fc2c080130e2e003409685d91ca2187c1e6400d8026007c0048011002a16cc00688fa802b007c00a88bc8027007c009801502e6066200fc0190012040400f80090032001c000801301fe10bc00a80111d062b4c0128921001a290a009c01900121f9c42e801900121f9c0808013003f0ecc3714013802a001c00080191d0610bc56088b1002622b200cc01f005e00d40038009002200643df8769002a22f42b18068806b23dc017c01f002a03fc0038001085e00242068571002200bc1f182450032064c3de87bf0f8a33cc3b487bb0e0a10e435b80350c7a00dc01d8b33145100ee0cd8e84806b00240088a4300f6158c01d402f81fe001c000842f00120044017863d12a600345998a34805f001c000804b09b9007e00a801f081a15c40048011000e23dc1f1824510ba01f42a38643173a1a8442283950ed200bc45e80891f7623ea017c8fd1dfa23aa00fc0070006000421780090022007c0728ef90336036c07b80f11a5a2d3c2c2401f800e000c000842f10da22b4006c0070019005600480151199003601a8fba801300344bf800d000e0024001806b131200f4017801f001a05d400389111722266201ec009000e000c035800d131200bc0068007001205d401e8065133100f62b8803d07c609144cd403d9d6e2642017c01f001a001c004800300d600bc48889890ae2001c1cf83d8805f007c00680070012000c03589891d6e10342b882cf132200bc4ca401f801a0024005c007001500364d980070012000c035800d007a007c02a8007010201940568007038601942b183eb07b2051c3b38769012e33dc02b832d1f4a2e8451d81cb14560c2c38b806e8103001c032809080ab0024006803d003e001c001806b00aa001c00180650ae6024c50d8081142d024e2b1800707d60f640a380970ed20cb41fd4055800e01940018092803f007c05080550ac6001c001806b01462a84056cee11435028e00387670ed233cc1968ec71489028602a80070123000c77088fe80ab158c003800300d608ec04887690076239200fc563000e000c035801f0126015419687691542285c0398a1c8127001c47f88fb11ca3f6419640558ac60a9402a8a1300e6286202ac563000e0fac1ec80970ece14846798ec7147d007e0038563000608ec02a801f11f50156471801311bd00f60068007001200f40328095000e000c03288bd0ae62564040895c807b00340048055012a001c01e81851c22191c4af4055807a013e4ac8ad300e6257a01ec007009d00360048017001900be1f18092801b15cc2058007001200f4001806b001a00bc05090190afa01543de824309be2792050c00700120194001806b2032372452083790126286a017c007000600f4006806511fe40642be88d500aa1532006c00700ca3adc0068a3b0ae6001c2be8a3500aa00ba01ec0071d6e15cc001806b007a028405180ad015e2874003800300d62a5442587bb1736285a057c007081615cc1f1839b0d420c5c80740ad815a284c50c856100e502b62b9800707c60e6c1228375173628fa051c0070ae6000c480805f015d028675b800d147a28d426a80738a4201fa006c0071d6e003201ec007000600f40398475138a06142b08e110c8e2852039c007000601cc1f188e480e715cc003824511f2158428d837a807b13cc0038583092a00f423a8dc70ac21dec42580dc807b23d4477856100fd005e05f8d6a801325b44d980a3002e15cc004800708162dac3bd884b0e0e190c01e89cf02362b0c7858203183d00f6003800900e602840518ef716d633dc40080ad16de095401e88ed03ca2352056c0a10146002400b807301a622f428f8537166635ac5f7863d1ef5028e44b8073014201ac0038ac110ba21b444d823b07b2122c4e740a1802e002400385bb000102462b98007014101ce00b8063001100c608d89ce802f26cc00b807315a615cc004800708162dac137877b109600c438386430122021c0038ad3046209ba048c00701a62a9c35b800712b206b40848a348063146c2d94017912e) (ReplayFast.packedGroup 6 0x273c49883e9004e164400e8126804f0e5c18d88030f4200ea00bc009000e0004008802304ce009c444880119e600d42098016806b001c0088027111220046798a6f014a2892013c027000e00041f8800905f2104c74d8034804f00440078007003f254c0c9894a8027009c009801f0ac6001c2b8858d10061da41ec83a9001221747798d1711a900e668b80088027004c01340358012099c007800712223f7440085910b76049a013c0070ae200e401385630b1a200c3b483d91199009e01c800f077a00bc0048007006a00fc201802d004e05cc4af8df702ea24444e2827e807300bc0038001003e004444488030a76158c3b480f9027e0b1c04f800900720bf431e829b17fa019a01cc007005e14ec01c403f801e254a01ec19b0586037a013c0070972009c2c840398b0617ca01bc02d116d00d60078ac1005a219a018c00f006a22da017c00f15a6001c2b8858d10061da400f8fbb1391006e0ff841704ce0fc43a783df018e02d419480ef00ba006a016c3e3001e001c021839b1169009e1798d62803f003c490401787e20be47ee8e9b0415004e0038009074e0002007c00f002e004a007c013001e00bc0418009003e147c29083431425007e017801f000e020c007802d00263adc3a88dcb001200dc0138043073215c44c48a170062282a01bc0131d6e00bc041800f0ea2372c016801f000e15c420182011ad900b62b08a16803f004c75b8036802700b4007802f0106262401781bf007a00e40098009003e003c0418007052607f408d80b7139d00f601c801f001e00bc04181fd0012001c50883f30602046c0f180508073004c004802f003e0a4c0078083000e00e401e898312e215c420185610a420f9408e403d805e020c0078a170026002400f865f0546021401f4039805e003c0418989003e004c004803d006f003c054802e8063103c00480070ac214845cd8dc502ee291a00fc01f001e00bc0418013143a262425c806102ea286a00fc013001e00bc0418a1d1312285c25c852100c2007c50d4013801e00bc041889a801f004c031800e802700240078df70071003e0078017001e05d40078031005e004c1cd8009000e273c28f83850b361f043e287650f76211c0ac8417006e00bc009839b00f100de4cd804710e5003e00983e3005e0e6c0048007006e15c43508643021a001c0098571005e0e6c1f186a10c8600dc20f8083037e00242c187190072106c07482230aae220c63c8135078a003c16e81b88073001c017857100260e143e287bb173600c44ca403780260f8c017839b000e15c435086431e1a001c017857100260e143e287bb17361ef467980310012273c2cd884700720b4401b4039800e171425c8a26806f21c411580fb16620b6a018c031000e00bc00989c5064d00c6017800700260e6c1f18f0f0ae61a8432187c50f762e6c200900f019a27145618a408027002401b801d0026270c01780370012001c4e7859b0062079c4c540319386002401c8036802700bc01b81fd002600c4003811508e9004e00989c3006e002401ec3f3007a00fe00e89ce807b0024180865f0546001c04281e303f5004e01789c31d6e0fcc01b8009000e0c04009859b03c6228a01bc9d3007e00dc1938007005e166c4df4037807a00fc0ba89c3001200bc01b84b9139e01844b6403f807a00bc0df803f038e270c017851f139e3adc2178521001212e42b689f305962e4c1788b3b166207aa01fc009045225b401e802f007e273c00fc571005e001c0d488011736007a01fc00708ea01842b082d0807b270c75b888480773e641a08f8a80730c04127403787e60a3a017c05b119900b611480088057001c3de87c501163ffa012c17511fd006617e82208027002432b8f0d115d00460038001000610ba004c009136500362b88044801300240ff8581002605a400680130022005628f85b280230054006801300120124569840d0ae20044003858d095a026c40186430d6e1da43f683d9010e2b4c003859b129625640a58edb0e2e187c1d48fc48027003400c81750026147c4e74013800e004c0128009002a01242b8858d0b22158c01f4025801a002400a8049002220044018cf30ed22a5427240198012003400a8049002600440158ad3000e15c40ae851f173606fc20680250072006451f402b8012003400a80490022200c3b483d9009d005600485810026003400881ff000e0054016812d02ea273c5c8851f0056176408f8e508057001c0158052805b003400a80090022001c0168ad3005e00d640188090ed21f1c1ec838512a500b6006801301fe0054206857100120044003802b1736057428f89cf085e3bf409c8133062621144268ad70f8e0e1406a402b9002200c4048cf30ed21f1c54a83d9070a254200ac0090b0207fc015812d02ca0024015800d000e00540098175139e147c2c884b90022166c5168a3d08320a541cd806c8057001c0068015005600b4017c4ed0b6500b60068009005640640038571002a2e6c0098581081a00442a2813b09aa09841f482e3048614341cd8b310f7a28a4350805919e61e5420c864306321c1425a8ed50d6e03340d2811280570034004802b0a32147c4e781c51e1a2e4c59884650e0219742fd80f108ed00ae003800d0ae200545cd8013003f0b442c84015801a00242c0840d0ae200440ff80071002))) (q (q (ReplayFast.packedGroup 5 0x1c016852107b21da4401858f097205d4521402d800e235402089008057009c28c84f30a3e0fec224802b1202187c2438b3308ce18cc35482e48057158c2b88009000e010405384b911aa23dc2c782f907e220046798a6f0f7223b2013c85d0a3e14844e781751159007e006800b003b003c45e851f0a42273c0ba8958801b001c000800d076600e2006c00b001a007c00380010046004428d80070002002400e8027032606b42dd8a2917f220f2013c007000216ec43f401d8022146c00385190012009c0c981ad014e266c521801d1459009e2b180110ade1464004800710fe28f425c858f100233cc0458a6f13220074512401f8022146c00380010012007c17c83f11d36158c28d8007115a21cc009c08b002635aa00fc0070002004400488ad01ca2ccc6b5863f0c6e031c05a8032801b002c006800700020044007800910da16ec093895f003e104c17c83f11d3624444208ef71296094c2e6810e803f00440078009000e0ef44a9801f08060bcc213802b17f22442006c0110a36001c000800f00122b4c434800d129a0be41f882a91d36255c12b890a801b003c004800d12ae0bf430f863d1cd100761d5803c802f001c28f809880271d9c0ce400b8012001c009801d005a15c400b81f70ac60fac2c6880110061da41ec802705fe00bc204831b095a1ebc321825f157e002a017c007000622fc03e859f11d1009e2b880070ac61634401876907b2000c0134017805a00740038013001e002400b802f0062062401a859f122100d600784aa8063003c3f38906802f004c00e80070006003c01a8031031200dc00b817515a5005e0038013000615c400b4037801e257201ac00f129500b600e8007002603fc007802d006a00dc569894b0312025201bc0ff005a00d4003800f06b100d607f802d000e000c018c00f117900b62b980090546001c2b183eb012e16340a681431002200c04e80ca803b001c0098571003a158c2c6800700120a8c07f85631002200c3b482c701f205340a1809d07b2000c460807d10c623fa00ec013003a00b43f3800f122100be0038003001e0024459807d0b3e22e2016c013003a002417f8571000e0ea47df8801022a163200ec01d02ea00bc00380130006003c13f802d129d00be0178013003a15a4004800f00620f1c007800706a20232018c007138a068423a402f800e004c001800f02e600da00ec571000e004c001800f15a6005e01680310b19004e003802f0026005c2b8801d0ac61634401876907b215c400385630b1a2004679885d11da3bcc537842f11a9009e47b88ed072a10c200ec02f0026005c0078009000e22f44a58189085e) (ReplayFast.packedGroup 4 0x228a002c2fd00320f74002400d800e00040148077001209040078003002215bc006801313162644204808e8027001c000802900ee00241208003001a002c0088ef7145a06d405388a2801b002400380010052099c03b824107ea160c38c8afd15fe1202005c00f0016244400380010052002417e80770022003c77b863d140e00144a5400b801e24440038001005201dc0048241001e160c0088ef70e3237b44a54001800200543f38013002a00340038001001628441f3807503a100560058989002a00041a18008802b001c0068563002611d40058a1a8027002c00380ab000315c400d80010026002c0078007002e239400a804c8037003c005801d002600242e4842f0002001c4728475031218f44c48a0b14a2006a00ec00d0026002c003801d002e007c0d681f5020a25c200fc00b142100060098009000e000415d800700020076009800b001e002450880b11a662622009c00b0012001c0068563003a15c450e889b097201044f2852900250076006800b002e28740538a10802f002c44d401384522622006c00b001e2512005c01d001a002c009851f064e007a009c0070006007c0128563003e001c00180170026230200fc007000600241a183fa803b0034005800700060072006c00b001a007c2b88027005610bc4e780f30ac6)) (q (ReplayFast.packedGroup 1 0x440058563001a0bf4002800f1322262c35f87530b7620f2007c007000200a40d88008800b000403b8011000e000c014800904823bdc0028a25035a) (ReplayFast.packedGroup 0 0x8567004100064e880090452001c000802900ee002412080030046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27894 : (runProg 6 (evenMask 217) (s27894,get4 s27894 0) p27894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h80 h84 h100 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have u63 := (R (R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126) u127 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s27894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5540 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z7093,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2615 113)⟩,⟨⟨Z172,(R (R Z4793 u20 20) u84 84),Z172,Z172⟩,⟨Z1116,Z6078,Z1116,Z1116⟩,⟨(R u100 Z1859 100),(R (R Z7452 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2873⟩,⟨⟨Z354,(R (R Z5052 u62 62) u126 126),Z354,Z354⟩,⟨Z1236,Z6350,Z1236,Z1236⟩,Z2211,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z512,Z5236,Z512,Z512⟩,⟨Z1400,(R Z6602 u104 104),Z1400,Z1400⟩,(R u109 (R u103 Z2423 103) 109),Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z767,Z5657,Z767,Z767⟩,⟨Z1624,(R (R Z7295 u16 16) u80 80),Z1624,Z1624⟩,(R u49 Z2682 49)⟩,⟨⟨Z255,Z4845,Z255,Z255⟩,⟨Z1147,Z6154,Z1147,Z1147⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z7481 u16 16) u80 80),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,Z2942⟩,⟨⟨(R Z400 u80 80),(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1278 u17 17),Z6424,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2255,Z3320⟩,⟨⟨Z547,(R (R Z5315 u20 20) u84 84),Z547,Z547⟩,⟨Z1440,Z6704,Z1440,Z1440⟩,(R u49 Z2492 49),Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5841 u62 62) u126 126),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z7401 u16 16) u80 80),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R Z2782 u126 126)⟩,⟨⟨(R u102 Z289 102),(R (R Z4935 u62 62) u126 126),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1179,(R (R Z6236 u16 16) u80 80),Z1179,Z1179⟩,⟨(R (R Z2055 u36 36) u39 39),Z7525,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,(R Z3023 u60 60)⟩,⟨⟨Z460,Z5121,Z460,Z460⟩,⟨Z1330,Z6476,Z1330,Z1330⟩,(R u45 Z2297 45),Z3357⟩,⟨⟨Z567,(R (R Z5366 u20 20) u84 84),Z567,Z567⟩,⟨(R u93 Z1484 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2530 49),Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4753,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z6034,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7424 u16 16) u80 80),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2841⟩,⟨⟨Z329,Z4985,Z329,Z329⟩,⟨Z1203,(R (R Z6316 u16 16) u80 80),Z1203,Z1203⟩,⟨Z2159,Z7670,Z2159,Z2159⟩,(R u124 Z3090 124)⟩,⟨⟨Z495,(R (R Z5193 u20 20) u84 84),Z495,Z495⟩,⟨Z1359,Z6554,Z1359,Z1359⟩,(R u45 Z2330 45),Z3427⟩,⟨⟨Z600,Z5437,Z600,Z600⟩,⟨Z1500,Z6953,Z1500,Z1500⟩,(R u49 Z2577 49),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z695 u16 16),(R (R Z5582 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R (R Z2649 u36 36) u60 60)⟩,⟨⟨(R u100 Z180 100),Z4802,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1131,Z6094,Z1131,Z1131⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z2881⟩,⟨⟨Z360,Z5062,Z360,Z360⟩,⟨Z1243,Z6374,Z1243,Z1243⟩,Z2223,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z522,(R (R Z5245 u62 62) u126 126),Z522,Z522⟩,⟨Z1408,(R Z6616 u104 104),Z1408,Z1408⟩,Z2452,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),(R (R Z5691 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1631 u16 16),(R (R Z7305 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R Z2731 u101 101)⟩,⟨⟨(R Z270 u38 38),(R (R Z4857 u62 62) u126 126),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1158,(R (R Z6174 u16 16) u80 80),Z1158,Z1158⟩,⟨(R u103 Z2021 103),(R (R Z7486 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z5091,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),Z6434,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R Z2268 u36 36) u60 60),Z3325⟩,⟨⟨Z554,(R (R Z5323 u20 20) u84 84),Z554,Z554⟩,⟨(R u124 Z1446 124),Z6766,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2507 113),Z3582⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5970 u16 16) u80 80),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R (R Z7405 u16 16) u80 80),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,(R u63 Z2802 63)⟩,⟨⟨(R u102 Z293 102),(R (R Z4947 u20 20) u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1183,Z6246,Z1183,Z1183⟩,⟨(R u109 Z2110 109),Z7529,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3034 124)⟩,⟨⟨Z472,Z5131,Z472,Z472⟩,⟨Z1344,Z6488,Z1344,Z1344⟩,(R (R u45 Z2312 45) u61 61),Z3375⟩,⟨⟨Z574,(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),Z574,Z574⟩,⟨(R u93 Z1488 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2550 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z6046,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u100 Z1798 100) 103),(R (R Z7428 u16 16) u80 80),(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,Z2850⟩,⟨⟨Z334,Z4996,Z334,Z334⟩,⟨Z1210,(R (R Z6324 u16 16) u80 80),Z1210,Z1210⟩,Z2183,(R u124 Z3094 124)⟩,⟨⟨Z499,(R (R Z5201 u20 20) u84 84),Z499,Z499⟩,⟨Z1368,(R Z6570 u104 104),Z1368,Z1368⟩,(R u109 (R u102 Z2360 102) 109),Z3452⟩,⟨⟨(R Z612 u80 80),Z5448,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2587 49),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R (R Z5606 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),Z7202,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R (R Z2653 u20 20) u36 36) u60 60)⟩,⟨⟨Z194,Z4815,Z194,Z194⟩,⟨Z1137,(R (R Z6110 u16 16) u80 80),Z1137,Z1137⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z7468 u16 16) u80 80),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,(R Z2890 u104 104)⟩,⟨⟨Z369,(R (R Z5071 u62 62) u126 126),Z369,Z369⟩,⟨(R Z1250 u84 84),Z6402,(R Z1250 u84 84),(R Z1250 u84 84)⟩,Z2238,(R u63 Z3274 63)⟩,⟨⟨Z536,(R (R Z5266 u62 62) u126 126),Z536,Z536⟩,⟨Z1412,Z6636,Z1412,Z1412⟩,(R Z2460 u16 16),Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3850,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z901,Z5733,Z901,Z901⟩,⟨Z1650,Z7310,Z1650,Z1650⟩,(R (R Z2760 u38 38) u62 62)⟩,⟨⟨Z281,(R (R Z4899 u62 62) u126 126),Z281,Z281⟩,⟨Z1166,Z6188,Z1166,Z1166⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z7491,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z5100 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1309,Z6452,Z1309,Z1309⟩,(R u124 (R u100 Z2276 100) 124),Z3333⟩,⟨⟨Z558,(R (R Z5336 u20 20) u84 84),Z558,Z558⟩,⟨(R u124 Z1455 124),(R (R Z6786 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4734,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,Z5988,Z979,Z979⟩,⟨(R u100 Z1753 100),(R (R Z7409 u16 16) u80 80),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2817⟩,⟨⟨Z305,Z4955,Z305,Z305⟩,⟨Z1193,(R (R Z6296 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z7546,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z478,Z5144,Z478,Z478⟩,⟨Z1350,(R Z6502 u104 104),Z1350,Z1350⟩,(R u109 Z2317 109),Z3393⟩,⟨⟨Z581,(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),Z581,Z581⟩,⟨(R u93 Z1492 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2554 113),Z3639⟩⟩,⟨⟨⟨Z139,Z4777,Z139,Z139⟩,⟨(R Z1091 u81 81),Z6056,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z1809 103),(R (R Z7433 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2857⟩,⟨⟨(R u103 Z341 103),Z5006,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1217,(R (R Z6332 u16 16) u80 80),Z1217,Z1217⟩,Z2188,(R u124 Z3098 124)⟩,⟨⟨Z503,Z5209,Z503,Z503⟩,⟨Z1376,Z6578,Z1376,Z1376⟩,(R u63 (R u45 Z2385 45) 63),Z3458⟩,⟨⟨(R Z616 u80 80),(R (R Z5462 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2591 49),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,Z5639,Z724,Z724⟩,⟨(R u93 Z1591 93),Z7209,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 (R u100 Z2662 100) 124)⟩,⟨⟨(R u65 Z226 65),Z4831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1143,Z6130,Z1143,Z1143⟩,⟨(R u102 Z1969 102),(R (R Z7472 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u49 Z2902 49)⟩,⟨⟨Z380,(R (R Z5076 u20 20) u84 84),Z380,Z380⟩,⟨Z1254,Z6414,Z1254,Z1254⟩,Z2242,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z543,(R (R Z5301 u62 62) u126 126),Z543,Z543⟩,⟨Z1419,Z6668,Z1419,Z1419⟩,(R (R Z2486 u80 80) u104 104),Z3542⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5739,Z927,Z927⟩,⟨(R Z1656 u80 80),Z7323,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u102 Z2772 102)⟩,⟨⟨Z285,Z4915,Z285,Z285⟩,⟨Z1172,(R Z6202 u104 104),Z1172,Z1172⟩,⟨Z2050,Z7515,Z2050,Z2050⟩,(R u63 Z3011 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5113 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,(R Z6462 u104 104),Z1321,Z1321⟩,(R u100 Z2283 100),Z3351⟩,⟨⟨Z562,(R (R Z5352 u20 20) u84 84),Z562,Z562⟩,⟨(R u29 Z1470 29),Z6822,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2526 49),Z3596⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4745,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z6012,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1765,(R (R Z7416 u16 16) u80 80),Z1765,Z1765⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z322 u39 39),Z4973,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1198,(R (R Z6302 u16 16) u80 80),Z1198,Z1198⟩,⟨Z2150,(R Z7660 u104 104),Z2150,Z2150⟩,(R u124 Z3085 124)⟩,⟨⟨Z488,(R (R Z5176 u62 62) u126 126),Z488,Z488⟩,⟨Z1355,Z6520,Z1355,Z1355⟩,(R u109 Z2323 109),Z3412⟩,⟨⟨Z593,Z5427,Z593,Z593⟩,⟨(R u93 Z1496 93),Z6948,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2558 113),Z3645⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4786 u20 20) u84 84),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1107,Z6066,Z1107,Z1107⟩,⟨(R u100 Z1852 100),(R (R Z7443 u16 16) u80 80),(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z2867⟩,⟨⟨(R u103 Z345 103),Z5038,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1229,(R (R Z6342 u16 16) u80 80),Z1229,Z1229⟩,Z2198,(R u124 Z3102 124)⟩,⟨⟨Z508,(R (R Z5220 u62 62) u126 126),Z508,Z508⟩,⟨Z1388,Z6588,Z1388,Z1388⟩,(R u63 (R u45 Z2398 45) 63),Z3464⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5519 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z7085,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2605 113),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5566,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7111,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u100 Z174 100),(R (R Z4795 u20 20) u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1117,Z6080,Z1117,Z1117⟩,⟨(R u100 Z1860 100),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2875⟩,⟨⟨Z356,(R (R Z5057 u20 20) u84 84),Z356,Z356⟩,⟨Z1237,Z6354,Z1237,Z1237⟩,Z2212,(R u63 Z3216 63)⟩,⟨⟨Z518,Z5240,Z518,Z518⟩,⟨Z1403,(R Z6608 u104 104),Z1403,Z1403⟩,Z2435,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z5659,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z7298 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2693 49)⟩,⟨⟨Z261,(R (R Z4847 u62 62) u126 126),Z261,Z261⟩,⟨Z1148,Z6156,Z1148,Z1148⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R Z7482 u16 16) u80 80),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,Z2946⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5088,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u93 Z1281 93),Z6426,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2263 u36 36) u60 60),Z3321⟩,⟨⟨Z548,(R (R Z5316 u20 20) u84 84),Z548,Z548⟩,⟨Z1442,(R (R Z6716 u16 16) u80 80),Z1442,Z1442⟩,(R u49 Z2499 49),Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5848 u62 62) u126 126),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R Z7402 u16 16) u80 80),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,Z2787⟩,⟨⟨Z290,(R (R Z4940 u20 20) u84 84),Z290,Z290⟩,⟨Z1180,Z6238,Z1180,Z1180⟩,⟨(R (R Z2056 u36 36) u38 38),Z7526,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u124 Z3028 124)⟩,⟨⟨Z465,Z5123,Z465,Z465⟩,⟨Z1335,Z6478,Z1335,Z1335⟩,(R u45 Z2298 45),Z3359⟩,⟨⟨Z568,(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),Z568,Z568⟩,⟨(R u93 Z1485 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2531 49),Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4755,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1050 29),Z6036,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7425 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,Z2844⟩,⟨⟨(R u103 Z330 103),Z4987,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1204,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1204,Z1204⟩,⟨Z2164,Z7671,Z2164,Z2164⟩,(R u124 Z3091 124)⟩,⟨⟨Z496,(R (R Z5194 u20 20) u84 84),Z496,Z496⟩,⟨Z1360,Z6558,Z1360,Z1360⟩,(R u45 Z2333 45),Z3430⟩,⟨⟨Z605,Z5439,Z605,Z605⟩,⟨(R u29 Z1501 29),Z6957,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2578 49),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3765,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z714,(R (R Z5596 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1567 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨(R u100 Z182 100),Z4806,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1132,Z6096,Z1132,Z1132⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2884⟩,⟨⟨Z363,Z5066,Z363,Z363⟩,⟨Z1247,Z6386,Z1247,Z1247⟩,Z2224,Z3264⟩,⟨⟨Z524,(R (R Z5256 u62 62) u126 126),Z524,Z524⟩,⟨Z1409,(R Z6620 u104 104),Z1409,Z1409⟩,(R Z2457 u16 16),Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z776,(R (R Z5696 u62 62) u126 126),Z776,Z776⟩,⟨(R Z1632 u16 16),(R (R Z7306 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,Z2734⟩,⟨⟨Z275,Z4885,Z275,Z275⟩,⟨Z1160,Z6178,Z1160,Z1160⟩,⟨(R u103 Z2022 103),(R (R Z7487 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5095,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u93 Z1293 93),Z6436,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u100 Z2270 100),Z3326⟩,⟨⟨Z555,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z555,Z555⟩,⟨(R u124 Z1449 124),Z6770,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2511 113),Z3585⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5972 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z7406 u16 16) u80 80),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u63 Z2805 63)⟩,⟨⟨Z294,(R (R Z4948 u20 20) u84 84),Z294,Z294⟩,⟨Z1184,Z6254,Z1184,Z1184⟩,⟨(R u109 Z2115 109),Z7530,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3035 124)⟩,⟨⟨Z475,(R (R Z5136 u62 62) u126 126),Z475,Z475⟩,⟨Z1347,Z6492,Z1347,Z1347⟩,(R u109 Z2313 109),Z3382⟩,⟨⟨Z575,(R (R Z5403 u20 20) u84 84),Z575,Z575⟩,⟨(R u93 Z1489 93),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2551 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z6050,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1799 100),(R (R Z7429 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2852⟩,⟨⟨(R u103 Z335 103),Z4998,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1211,(R (R Z6326 u16 16) u80 80),Z1211,Z1211⟩,Z2184,(R u124 Z3095 124)⟩,⟨⟨Z500,(R (R Z5204 u20 20) u84 84),Z500,Z500⟩,⟨Z1369,(R Z6572 u104 104),Z1369,Z1369⟩,(R u109 Z2362 109),Z3454⟩,⟨⟨(R Z613 u80 80),(R (R Z5452 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z7070 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2588 49),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),Z5632,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),Z7204,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R (R Z2654 u20 20) u36 36) u60 60)⟩,⟨⟨(R u1 Z195 1),Z4819,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,Z6118,Z1139,Z1139⟩,⟨(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R Z7469 u16 16) u80 80),(R (R (R Z1894 u33 33) u38 38) u39 39),(R (R (R Z1894 u33 33) u38 38) u39 39)⟩,(R Z2891 u104 104)⟩,⟨⟨Z372,(R (R Z5073 u20 20) u84 84),Z372,Z372⟩,⟨Z1251,Z6404,Z1251,Z1251⟩,Z2239,Z3284⟩,⟨⟨Z539,Z5294,Z539,Z539⟩,⟨Z1413,Z6648,Z1413,Z1413⟩,(R Z2461 u16 16),Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z5734,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),Z7311,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u102 Z2763 102)⟩,⟨⟨(R u102 Z282 102),Z4904,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1167,Z6190,Z1167,Z1167⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z7494,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,Z2992⟩,⟨⟨Z429,Z5103,Z429,Z429⟩,⟨Z1310,Z6454,Z1310,Z1310⟩,(R u100 Z2277 100),Z3335⟩,⟨⟨Z559,(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),Z559,Z559⟩,⟨(R u124 Z1458 124),(R (R Z6791 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u49 Z2523 49),Z3593⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4735 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,Z5996,Z980,Z980⟩,⟨(R u100 Z1754 100),(R (R Z7410 u16 16) u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u103 Z2819 103)⟩,⟨⟨Z308,Z4962,Z308,Z308⟩,⟨Z1195,(R (R Z6298 u16 16) u80 80),Z1195,Z1195⟩,⟨(R u109 Z2128 109),Z7555,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3082 124)⟩,⟨⟨Z479,(R (R Z5146 u62 62) u126 126),Z479,Z479⟩,⟨Z1352,Z6506,Z1352,Z1352⟩,(R u109 Z2318 109),Z3395⟩,⟨⟨Z585,(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),Z585,Z585⟩,⟨(R u93 Z1493 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2555 113),Z3641⟩⟩,⟨⟨⟨Z141,(R (R Z4782 u62 62) u126 126),Z141,Z141⟩,⟨Z1095,Z6058,Z1095,Z1095⟩,⟨(R u100 Z1846 100),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2859⟩,⟨⟨(R u103 Z342 103),Z5007,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1221,(R (R Z6334 u16 16) u80 80),Z1221,Z1221⟩,Z2189,(R u124 Z3099 124)⟩,⟨⟨Z504,Z5211,Z504,Z504⟩,⟨Z1380,Z6580,Z1380,Z1380⟩,(R u45 Z2386 45),Z3460⟩,⟨⟨(R Z617 u80 80),(R (R Z5492 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z7081 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2602 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3811,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z746 u16 16),(R (R Z5641 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1593 93),Z7212,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 Z2665 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z4836 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,Z6134,Z1144,Z1144⟩,⟨(R u102 Z1970 102),(R (R Z7473 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u113 Z2921 113)⟩,⟨⟨Z382,(R (R Z5077 u20 20) u84 84),Z382,Z382⟩,⟨(R u29 Z1255 29),Z6416,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2243,Z3317⟩,⟨⟨Z544,(R (R Z5308 u62 62) u126 126),Z544,Z544⟩,⟨Z1425,Z6676,Z1425,Z1425⟩,(R (R Z2487 u80 80) u104 104),Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,(R (R Z5741 u62 62) u126 126),Z929,Z929⟩,⟨(R Z1657 u80 80),(R (R Z7398 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2773⟩,⟨⟨(R u102 Z286 102),Z4917,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1175,Z6206,Z1175,Z1175⟩,⟨(R (R (R Z2051 u36 36) u38 38) u39 39),Z7516,(R (R (R Z2051 u36 36) u38 38) u39 39),(R (R (R Z2051 u36 36) u38 38) u39 39)⟩,(R u63 Z3012 63)⟩,⟨⟨(R u65 Z447 65),Z5115,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R Z6464 u104 104),Z1322,Z1322⟩,(R u124 Z2284 124),Z3352⟩,⟨⟨Z563,(R (R Z5357 u20 20) u84 84),Z563,Z563⟩,⟨(R u29 Z1473 29),Z6887,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2527 49),Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4747,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z6016,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R Z7421 u16 16) u80 80),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z323 u39 39),Z4975,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1199,(R (R Z6304 u16 16) u80 80),Z1199,Z1199⟩,⟨Z2151,(R Z7666 u104 104),Z2151,Z2151⟩,(R u124 Z3087 124)⟩,⟨⟨Z489,Z5179,Z489,Z489⟩,⟨Z1356,Z6534,Z1356,Z1356⟩,(R u109 Z2324 109),Z3413⟩,⟨⟨Z594,(R (R Z5429 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1497 93),Z6949,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2574,Z3647⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4787 u20 20) u84 84),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1108,Z6068,Z1108,Z1108⟩,⟨(R u100 Z1853 100),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2868⟩,⟨⟨(R u103 Z346 103),(R (R Z5040 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1230,(R (R Z6344 u16 16) u80 80),Z1230,Z1230⟩,Z2199,(R u124 Z3103 124)⟩,⟨⟨Z509,Z5228,Z509,Z509⟩,⟨Z1391,Z6592,Z1391,Z1391⟩,(R u109 (R u103 Z2410 103) 109),Z3465⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5530 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1553,Z7086,Z1553,Z1553⟩,(R u113 Z2612 113),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z671,(R (R Z5570 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1564 29),Z7174,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u100 Z176 100),(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1119,Z6086,Z1119,Z1119⟩,⟨(R u100 Z1864 100),(R (R Z7459 u16 16) u80 80),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2877⟩,⟨⟨Z357,Z5058,Z357,Z357⟩,⟨Z1241,Z6358,Z1241,Z1241⟩,Z2217,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z519,Z5241,Z519,Z519⟩,⟨Z1406,(R Z6612 u104 104),Z1406,Z1406⟩,Z2447,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),(R (R Z5661 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1629 u16 16),(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2708 113)⟩,⟨⟨Z264,Z4852,Z264,Z264⟩,⟨Z1154,Z6162,Z1154,Z1154⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z7484 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,Z2966⟩,⟨⟨(R Z402 u104 104),Z5089,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1286 93),Z6428,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2266 u36 36) u60 60),Z3323⟩,⟨⟨Z550,(R (R Z5320 u20 20) u84 84),Z550,Z550⟩,⟨(R u124 Z1443 124),Z6729,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z934 u81 81),(R (R Z5858 u62 62) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u63 Z2789 63)⟩,⟨⟨(R u102 Z291 102),(R (R Z4945 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1181,Z6242,Z1181,Z1181⟩,⟨Z2083,Z7527,Z2083,Z2083⟩,(R u124 Z3029 124)⟩,⟨⟨Z466,(R (R Z5125 u62 62) u126 126),Z466,Z466⟩,⟨Z1336,Z6480,Z1336,Z1336⟩,(R u45 Z2301 45),Z3372⟩,⟨⟨Z569,(R (R Z5398 u20 20) u84 84),Z569,Z569⟩,⟨(R u93 Z1486 93),(R (R Z6934 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2532 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4756,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1051 29),Z6038,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,Z2846⟩,⟨⟨Z332,(R (R Z4989 u62 62) u126 126),Z332,Z332⟩,⟨Z1205,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1205,Z1205⟩,⟨Z2177,Z7672,Z2177,Z2177⟩,(R u124 Z3092 124)⟩,⟨⟨Z497,(R (R Z5195 u20 20) u84 84),Z497,Z497⟩,⟨Z1362,Z6562,Z1362,Z1362⟩,(R u45 Z2336 45),Z3434⟩,⟨⟨Z606,(R (R Z5441 u62 62) u126 126),Z606,Z606⟩,⟨(R u29 Z1502 29),Z6958,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2579 49),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3773,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z715,Z5601,Z715,Z715⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7200 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R (R Z2651 u20 20) u36 36)⟩,⟨⟨(R u100 Z185 100),Z4809,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1133,Z6098,Z1133,Z1133⟩,⟨(R u100 Z1868 100),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R Z2887 u104 104)⟩,⟨⟨Z365,Z5067,Z365,Z365⟩,⟨(R Z1248 u84 84),Z6390,(R Z1248 u84 84),(R Z1248 u84 84)⟩,Z2236,(R u63 Z3272 63)⟩,⟨⟨Z525,Z5261,Z525,Z525⟩,⟨Z1410,(R Z6622 u104 104),Z1410,Z1410⟩,(R Z2458 u16 16),Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,(R (R Z5703 u62 62) u126 126),Z883,Z883⟩,⟨Z1637,Z7307,Z1637,Z1637⟩,(R (R Z2755 u38 38) u62 62)⟩,⟨⟨Z276,(R (R Z4887 u62 62) u126 126),Z276,Z276⟩,⟨Z1161,Z6182,Z1161,Z1161⟩,⟨(R u103 Z2023 103),(R (R Z7488 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u124 Z2986 124)⟩,⟨⟨Z406,Z5096,Z406,Z406⟩,⟨(R Z1304 u81 81),Z6438,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u124 Z2271 124),Z3327⟩,⟨⟨Z556,(R (R Z5328 u20 20) u84 84),Z556,Z556⟩,⟨Z1451,(R (R Z6781 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2512 113),Z3586⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5980,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z7407 u16 16) u80 80),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R Z2810 u39 39)⟩,⟨⟨Z300,(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),Z300,Z300⟩,⟨Z1186,Z6260,Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z7533,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3051 u127 127)⟩,⟨⟨Z476,Z5141,Z476,Z476⟩,⟨Z1348,Z6494,Z1348,Z1348⟩,(R u109 Z2314 109),Z3385⟩,⟨⟨Z579,(R (R Z5404 u20 20) u84 84),Z579,Z579⟩,⟨(R u93 Z1490 93),(R (R Z6939 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2552 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4766 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z6052,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1800 100),(R (R Z7430 u16 16) u80 80),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2853⟩,⟨⟨(R u103 Z336 103),(R (R Z5000 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1215,(R (R Z6328 u16 16) u80 80),Z1215,Z1215⟩,Z2185,(R u124 Z3096 124)⟩,⟨⟨Z501,(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),Z501,Z501⟩,⟨Z1370,Z6574,Z1370,Z1370⟩,(R u109 (R u102 Z2364 102) 109),Z3455⟩,⟨⟨(R Z614 u80 80),Z5457,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2589 49),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z721 u80 80),Z5634,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),Z7205,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 Z2659 124)⟩,⟨⟨(R u1 Z206 1),Z4822,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1140,Z6120,Z1140,Z1140⟩,⟨(R u102 Z1967 102),(R (R Z7470 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z2892 u104 104)⟩,⟨⟨(R Z377 u16 16),(R (R Z5074 u20 20) u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1252 u84 84),Z6408,(R Z1252 u84 84),(R Z1252 u84 84)⟩,Z2240,(R u124 Z3307 124)⟩,⟨⟨Z541,(R (R Z5296 u62 62) u126 126),Z541,Z541⟩,⟨Z1414,Z6656,Z1414,Z1414⟩,(R Z2482 u104 104),Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3855,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5736 u62 62) u126 126),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1654,Z7314,Z1654,Z1654⟩,Z2764⟩,⟨⟨(R u102 Z283 102),(R (R Z4905 u20 20) u84 84),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1169,Z6194,Z1169,Z1169⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z7503,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z434 65),Z5104,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z6458,Z1315,Z1315⟩,(R u124 Z2278 124),Z3337⟩,⟨⟨Z560,(R (R Z5348 u20 20) u84 84),Z560,Z560⟩,⟨(R Z1460 u84 84),(R (R Z6792 u16 16) u80 80),(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u49 Z2524 49),Z3594⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4738,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R Z6000 u104 104),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u102 Z1755 102),(R (R Z7411 u16 16) u80 80),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2820⟩,⟨⟨Z314,(R (R Z4964 u62 62) u126 126),Z314,Z314⟩,⟨Z1196,(R (R Z6300 u16 16) u80 80),Z1196,Z1196⟩,⟨(R Z2133 u97 97),Z7571,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3083 124)⟩,⟨⟨Z483,Z5172,Z483,Z483⟩,⟨Z1353,Z6508,Z1353,Z1353⟩,(R u109 Z2320 109),Z3399⟩,⟨⟨(R Z588 u16 16),Z5420,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z6945 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2556 113),Z3642⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4784 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1098,Z6060,Z1098,Z1098⟩,⟨(R u100 Z1847 100),(R (R Z7437 u16 16) u80 80),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2860⟩,⟨⟨Z343,Z5008,Z343,Z343⟩,⟨(R Z1224 u20 20),(R (R Z6336 u16 16) u80 80),(R Z1224 u20 20),(R Z1224 u20 20)⟩,Z2191,(R u124 Z3100 124)⟩,⟨⟨Z506,Z5215,Z506,Z506⟩,⟨Z1383,Z6584,Z1383,Z1383⟩,(R u63 (R u45 Z2394 45) 63),Z3462⟩,⟨⟨Z618,(R (R Z5497 u62 62) u126 126),Z618,Z618⟩,⟨(R u93 Z1531 93),Z7082,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2603 113),Z3722⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R Z747 u16 16),(R (R Z5648 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1604 u127 127),Z7213,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u124 (R u100 Z2668 100) 124)⟩,⟨⟨(R Z244 u101 101),Z4842,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1145,Z6136,Z1145,Z1145⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R Z7477 u16 16) u80 80),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z385,(R (R Z5081 u20 20) u84 84),Z385,Z385⟩,⟨(R u29 Z1260 29),(R Z6418 u104 104),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2246,Z3318⟩,⟨⟨Z545,(R (R Z5313 u20 20) u84 84),Z545,Z545⟩,⟨(R (R Z1437 u20 20) u60 60),Z6680,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u49 Z2490 49),Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5748 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1658 u80 80),(R (R Z7399 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u102 Z2776 102)⟩,⟨⟨Z287,(R (R Z4919 u62 62) u126 126),Z287,Z287⟩,⟨Z1177,Z6216,Z1177,Z1177⟩,⟨(R (R (R Z2052 u36 36) u38 38) u39 39),Z7520,(R (R (R Z2052 u36 36) u38 38) u39 39),(R (R (R Z2052 u36 36) u38 38) u39 39)⟩,(R u63 Z3016 63)⟩,⟨⟨Z455,Z5116,Z455,Z455⟩,⟨Z1327,Z6468,Z1327,Z1327⟩,(R u124 (R u100 Z2285 100) 124),Z3353⟩,⟨⟨Z564,(R (R Z5359 u20 20) u84 84),Z564,Z564⟩,⟨(R u29 Z1477 29),Z6903,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2528 49),Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4749 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u81 81),Z6020,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R Z7422 u16 16) u80 80),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,(R Z2835 u127 127)⟩,⟨⟨(R Z325 u39 39),(R (R Z4977 u62 62) u126 126),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1200,(R (R Z6310 u16 16) u80 80),Z1200,Z1200⟩,⟨Z2152,Z7667,Z2152,Z2152⟩,(R u124 Z3088 124)⟩,⟨⟨Z491,(R (R Z5181 u62 62) u126 126),Z491,Z491⟩,⟨Z1357,(R Z6538 u104 104),Z1357,Z1357⟩,(R u109 (R Z2328 u101 101) 109),Z3417⟩,⟨⟨Z595,Z5432,Z595,Z595⟩,⟨(R u93 Z1498 93),Z6950,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2575,Z3649⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4788 u20 20) u84 84),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1113,(R Z6070 u104 104),Z1113,Z1113⟩,⟨(R u100 Z1854 100),(R (R Z7446 u16 16) u80 80),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2870⟩,⟨⟨Z347,Z5043,Z347,Z347⟩,⟨Z1231,(R (R Z6346 u16 16) u80 80),Z1231,Z1231⟩,Z2205,(R u124 Z3104 124)⟩,⟨⟨Z510,Z5231,Z510,Z510⟩,⟨Z1394,Z6596,Z1394,Z1394⟩,(R u109 (R u103 Z2419 103) 109),Z3467⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5535,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z7088,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z694 u16 16),(R (R Z5575 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z7188 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2628⟩,⟨⟨Z178,Z4799,Z178,Z178⟩,⟨Z1122,Z6088,Z1122,Z1122⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z7460 u16 16) u80 80),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,Z2879⟩,⟨⟨Z359,Z5061,Z359,Z359⟩,⟨Z1242,Z6362,Z1242,Z1242⟩,Z2220,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z521,Z5243,Z521,Z521⟩,⟨Z1407,(R Z6614 u104 104),Z1407,Z1407⟩,Z2449,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),Z5689,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1630 u16 16),(R (R Z7300 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z269 u38 38),Z4855,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1155,Z6170,Z1155,Z1155⟩,⟨(R u103 Z2020 103),(R (R Z7485 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5090,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u93 Z1287 93),Z6432,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R Z2267 u36 36) u60 60),Z3324⟩,⟨⟨Z551,(R (R Z5321 u20 20) u84 84),Z551,Z551⟩,⟨Z1445,(R (R Z6733 u16 16) u80 80),Z1445,Z1445⟩,(R u113 Z2506 113),Z3581⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z936,Z5956,Z936,Z936⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z7404 u16 16) u80 80),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R u63 Z2796 63)⟩,⟨⟨(R u102 Z292 102),(R (R Z4946 u20 20) u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1182,Z6244,Z1182,Z1182⟩,⟨(R u45 Z2084 45),Z7528,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3033 124)⟩,⟨⟨Z471,Z5127,Z471,Z471⟩,⟨Z1341,Z6484,Z1341,Z1341⟩,(R u45 Z2305 45),Z3373⟩,⟨⟨Z573,(R (R Z5399 u20 20) u84 84),Z573,Z573⟩,⟨(R u93 Z1487 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2549 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z7427 u16 16) u80 80),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,Z2847⟩,⟨⟨(R u103 Z333 103),Z4991,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1209,(R (R Z6322 u16 16) u80 80),Z1209,Z1209⟩,Z2182,(R u124 Z3093 124)⟩,⟨⟨Z498,(R (R Z5197 u20 20) u84 84),Z498,Z498⟩,⟨Z1365,Z6566,Z1365,Z1365⟩,(R u109 (R u102 Z2357 102) 109),Z3451⟩,⟨⟨Z611,Z5447,Z611,Z611⟩,⟨(R u29 Z1503 29),Z7054,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2586 49),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z5602,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7201 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,⟨⟨(R Z188 u84 84),(R (R Z4811 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1134,Z6106,Z1134,Z1134⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R (R Z7467 u16 16) u80 80) u104 104),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R Z2889 u104 104)⟩,⟨⟨Z366,Z5069,Z366,Z366⟩,⟨(R Z1249 u84 84),Z6398,(R Z1249 u84 84),(R Z1249 u84 84)⟩,Z2237,(R u63 Z3273 63)⟩,⟨⟨Z531,Z5264,Z531,Z531⟩,⟨Z1411,(R Z6626 u104 104),Z1411,Z1411⟩,(R Z2459 u16 16),Z3527⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z900,Z5732,Z900,Z900⟩,⟨Z1641,Z7309,Z1641,Z1641⟩,(R (R Z2758 u38 38) u62 62)⟩,⟨⟨(R u102 Z277 102),(R (R Z4892 u62 62) u126 126),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1165,Z6184,Z1165,Z1165⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z7490,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u1 Z408 1),Z5098,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z6442,Z1307,Z1307⟩,Z2272,Z3328⟩,⟨⟨Z557,(R (R Z5329 u20 20) u84 84),Z557,Z557⟩,⟨(R u124 Z1452 124),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2515 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z962 u17 17),Z5984,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u100 Z1752 100),(R (R Z7408 u16 16) u80 80),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u103 Z2816 103)⟩,⟨⟨Z302,Z4954,Z302,Z302⟩,⟨Z1191,(R Z6262 u104 104),Z1191,Z1191⟩,⟨(R u109 Z2121 109),Z7538,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3079 124)⟩,⟨⟨Z477,Z5142,Z477,Z477⟩,⟨Z1349,Z6500,Z1349,Z1349⟩,(R u109 Z2316 109),Z3390⟩,⟨⟨Z580,(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),Z580,Z580⟩,⟨(R u93 Z1491 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2553 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4768 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z6054,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),(R (R Z7432 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2856⟩,⟨⟨Z340,Z5005,Z340,Z340⟩,⟨Z1216,(R (R Z6330 u16 16) u80 80),Z1216,Z1216⟩,Z2186,(R u124 Z3097 124)⟩,⟨⟨Z502,Z5208,Z502,Z502⟩,⟨Z1375,Z6576,Z1375,Z1375⟩,(R u45 Z2383 45),Z3456⟩,⟨⟨Z615,Z5460,Z615,Z615⟩,⟨(R u93 Z1527 93),(R (R Z7075 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2590 49),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z722,(R (R Z5636 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1590 93),Z7208,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u100 Z2660 100)⟩,⟨⟨(R u65 Z221 65),(R (R Z4824 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1142,Z6122,Z1142,Z1142⟩,⟨(R u102 Z1968 102),(R (R Z7471 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z378 u16 16),(R (R Z5075 u20 20) u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1253 u84 84),Z6410,(R Z1253 u84 84),(R Z1253 u84 84)⟩,Z2241,(R u124 Z3308 124)⟩,⟨⟨Z542,Z5299,Z542,Z542⟩,⟨Z1416,Z6660,Z1416,Z1416⟩,(R (R Z2483 u80 80) u104 104),Z3540⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5738,Z926,Z926⟩,⟨(R Z1655 u80 80),Z7318,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u102 Z2770 102)⟩,⟨⟨Z284,Z4910,Z284,Z284⟩,⟨Z1170,Z6200,Z1170,Z1170⟩,⟨(R u103 (R Z2029 u101 101) 103),Z7512,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z2999⟩,⟨⟨(R u65 Z440 65),Z5111,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z6460,Z1316,Z1316⟩,(R u124 (R u100 Z2282 100) 124),Z3339⟩,⟨⟨Z561,(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z561,Z561⟩,⟨(R u29 Z1468 29),Z6809,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2525 49),Z3595⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4744,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z6008,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u102 Z1756 102),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u103 Z2823 103)⟩,⟨⟨Z321,Z4972,Z321,Z321⟩,⟨Z1197,(R (R Z6301 u16 16) u80 80),Z1197,Z1197⟩,⟨Z2136,Z7642,Z2136,Z2136⟩,(R u124 Z3084 124)⟩,⟨⟨Z486,Z5174,Z486,Z486⟩,⟨Z1354,Z6516,Z1354,Z1354⟩,(R u109 Z2321 109),Z3408⟩,⟨⟨(R Z591 u16 16),Z5424,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),Z6946,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2557 113),Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4785 u20 20) u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1102,Z6062,Z1102,Z1102⟩,⟨(R u100 Z1848 100),(R (R Z7442 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2864⟩,⟨⟨(R u103 Z344 103),(R (R Z5010 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1227 u20 20),(R (R Z6341 u16 16) u80 80),(R Z1227 u20 20),(R Z1227 u20 20)⟩,Z2197,(R u124 Z3101 124)⟩,⟨⟨Z507,Z5218,Z507,Z507⟩,⟨Z1386,Z6586,Z1386,Z1386⟩,(R u45 Z2395 45),Z3463⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5504 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z7084,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2604 113),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),Z5656,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R (R Z7293 u16 16) u80 80),Z1606,Z1606⟩,(R u124 (R u100 Z2671 100) 124)⟩,⟨⟨Z247,Z4843,Z247,Z247⟩,⟨Z1146,(R Z6138 u104 104),Z1146,Z1146⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z7478 u16 16) u80 80),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,(R u113 Z2939 113)⟩,⟨⟨Z391,(R (R Z5084 u20 20) u84 84),Z391,Z391⟩,⟨(R u29 Z1261 29),Z6422,(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2249,Z3319⟩,⟨⟨Z546,(R (R Z5314 u20 20) u84 84),Z546,Z546⟩,⟨(R (R Z1439 u20 20) u60 60),Z6696,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u49 Z2491 49),Z3559⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z5839,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1712,(R (R Z7400 u16 16) u80 80),Z1712,Z1712⟩,(R u102 Z2779 102)⟩,⟨⟨(R u102 Z288 102),Z4925,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1178,Z6228,Z1178,Z1178⟩,⟨(R (R (R Z2053 u36 36) u38 38) u39 39),Z7524,(R (R (R Z2053 u36 36) u38 38) u39 39),(R (R (R Z2053 u36 36) u38 38) u39 39)⟩,(R u63 Z3018 63)⟩,⟨⟨Z459,Z5120,Z459,Z459⟩,⟨Z1328,Z6472,Z1328,Z1328⟩,(R u124 (R u100 Z2288 100) 124),Z3355⟩,⟨⟨Z565,(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),Z565,Z565⟩,⟨(R (R u29 Z1483 29) u61 61),Z6918,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2529 49),Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4752 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z6024,Z1042,Z1042⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R Z7423 u16 16) u80 80),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,Z2840⟩,⟨⟨Z328,Z4984,Z328,Z328⟩,⟨Z1201,(R (R Z6314 u16 16) u80 80),Z1201,Z1201⟩,⟨Z2156,Z7668,Z2156,Z2156⟩,(R u124 Z3089 124)⟩,⟨⟨Z492,(R (R Z5188 u62 62) u126 126),Z492,Z492⟩,⟨Z1358,Z6542,Z1358,Z1358⟩,Z2329,Z3422⟩,⟨⟨Z599,Z5436,Z599,Z599⟩,⟨(R u93 Z1499 93),Z6952,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2576 49),Z3651⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4792 u20 20) u84 84),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1114,Z6074,Z1114,Z1114⟩,⟨(R u100 Z1858 100),(R (R Z7451 u16 16) u80 80),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2871⟩,⟨⟨Z353,(R (R Z5045 u62 62) u126 126),Z353,Z353⟩,⟨Z1235,(R (R Z6348 u16 16) u80 80),Z1235,Z1235⟩,Z2209,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z511,(R (R Z5233 u62 62) u126 126),Z511,Z511⟩,⟨Z1395,Z6598,Z1395,Z1395⟩,(R u109 Z2421 109),Z3488⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5538,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z7089,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27894 ok27894)
